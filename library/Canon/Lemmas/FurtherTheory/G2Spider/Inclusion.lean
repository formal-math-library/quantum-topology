/-
Webs of single strands among all G2 webs.
-/
import Canon.Lemmas.WebCategory.DiagEq
import Canon.Lemmas.WebCategory.SliceScript
import Canon.Skein.Spider.G2Spider

/-!
# Webs of single strands among all G2 webs

* `FurtherTheory.G2Spider.embedSingle_mem`: a combination of webs of single strands is one of
  webs of both strand types.
* `FurtherTheory.G2Spider.DiagEq.embed`: an equation of single strands holds among all webs.
* `FurtherTheory.G2Spider.exchange_between`: pictures on disjoint strands exchange their heights.
-/

universe u

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature
  Skein.PlanarWebCategory

variable {K : Type u} [CommRing K] {v : Kˣ}

/-- A layer of single strands among the layers of all webs. -/
def allLayer (x : singleSignature.Layer) : signature.Layer :=
  (singleWord x.1, singlePiece x.2.1, singleWord x.2.2)

/-- The lower word of a piece of single strands among all webs. -/
theorem singlePiece_dom (p : singleSignature.Piece) : (singlePiece p).dom = singleWord p.dom := by
  cases p <;> rfl

/-- The upper word of a piece of single strands among all webs. -/
theorem singlePiece_cod (p : singleSignature.Piece) : (singlePiece p).cod = singleWord p.cod := by
  cases p <;> rfl

/-- The word of single strands of a concatenation. -/
theorem singleWord_append (a b : List singleSignature.Colour) :
    singleWord (a ++ b) = singleWord a ++ singleWord b :=
  List.map_append

/-- A web of single strands is a web. -/
theorem isWeb_allLayer : ∀ {s t : List singleSignature.Colour} {d : List singleSignature.Layer},
    singleSignature.IsWeb s t d → signature.IsWeb (singleWord s) (singleWord t) (d.map allLayer)
  | _, _, [], h => congrArg singleWord h
  | _, _, x :: d, ⟨_, _, hs, hd⟩ => by
    subst hs
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [singleWord_append, singleWord_append, ← singlePiece_dom]
      rfl
    · have h := isWeb_allLayer hd
      rw [singleWord_append, singleWord_append, ← singlePiece_cod] at h
      exact h

/-- The image of a list of layers. -/
theorem embedSingle_layerProd (d : List singleSignature.Layer) :
    embedSingle (layerProd K d) = layerProd K (d.map allLayer) := by
  simp [layerProd, map_list_prod, List.map_map, Function.comp_def, embedSingle, allLayer, layer]

/-- Combinations of webs of single strands are combinations of webs. -/
theorem embedSingle_mem {s t : List singleSignature.Colour} {m : singleSignature.Diagram K}
    (hm : m ∈ webSpan K s t) : embedSingle m ∈ webSpan K (singleWord s) (singleWord t) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact (embedSingle_layerProd (K := K) d).symm ▸ prod_mem_cells (isWeb_allLayer hd)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The embedding respects strands drawn on both sides. -/
theorem embedSingle_whisk (l r : List singleSignature.Colour) (m : singleSignature.Diagram K) :
    embedSingle (whisk K l r m) = whisk K (singleWord l) (singleWord r) (embedSingle m) := by
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun x => ?_) :
    embedSingle.comp (whisk K l r) =
      (whisk K (singleWord l) (singleWord r)).comp (embedSingle (K := K))) m
  simp [embedSingle, layer]

/-- A move of isotopy of single strands is one of all webs. -/
theorem isotopyMove_allLayer {s t : List singleSignature.Colour}
    {x y : List singleSignature.Layer} (h : singleSignature.IsotopyMove s t x y) :
    signature.IsotopyMove (singleWord s) (singleWord t) (x.map allLayer) (y.map allLayer) := by
  cases h with
  | exchange a p b p' c =>
    simpa [allLayer, singlePiece_dom, singlePiece_cod, List.map_append, -List.map_const,
      -List.map_const', List.append_assoc] using
      IsotopyMove.exchange (S := signature) (singleWord a) (singlePiece p) (singleWord b)
        (singlePiece p') (singleWord c)
  | zigzagLeft c => exact IsotopyMove.zigzagLeft (S := signature) Strand.single
  | zigzagRight c => exact IsotopyMove.zigzagRight (S := signature) Strand.single
  | turn w c u hw =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hw.symm
    exact IsotopyMove.turn (S := signature) none Strand.single [Strand.single, Strand.single] rfl

/-- Heights of pictures on disjoint strands exchange, with further strands around and between. -/
theorem exchange_between {S : PlanarWebSignature} {rel : S.Relations K}
    (o z w : List S.Colour) {x y x' y' : List S.Colour} {m n : S.Diagram K}
    (hn : n ∈ webSpan K x y) (hm : m ∈ webSpan K x' y') :
    DiagEq rel (o ++ x ++ z ++ x' ++ w) (o ++ y ++ z ++ y' ++ w)
      (whisk K o (z ++ x' ++ w) n * whisk K (o ++ y ++ z) w m)
      (whisk K (o ++ x ++ z) w m * whisk K o (z ++ y' ++ w) n) := by
  have hn' : whisk K [] z n ∈ webSpan K (x ++ z) (y ++ z) := by
    simpa using whisk_mem_cells (a := ()) [] z hn
  have h := ((diagEq_exchange (rel := rel) hm hn').whisk o w).cast
    (x' := o ++ x ++ z ++ x' ++ w) (y' := o ++ y ++ z ++ y' ++ w) (by simp) (by simp)
  simpa [map_mul, whisk_whisk, List.append_assoc] using h

/-- A script of isotopies gives equal combinations of webs. -/
theorem diagEq_of_script {S : PlanarWebSignature} {rel : S.Relations K} [DecidableEq S.Colour]
    [DecidableEq S.Vertex] {w t : List S.Colour} {a b : List S.Slice}
    (os : List (ℕ × S.Instr)) (h : execScript w os a = some b) (ha : run w a = some t) :
    DiagEq rel w t (layerProd K (layersOf w a)) (layerProd K (layersOf w b)) := by
  have hi := SliceIso.of_execScript h
  have hb : run w b = some t := hi.runs_eq ▸ ha
  refine ⟨prod_mem_cells (isWeb_layersOf ha), prod_mem_cells (isWeb_layersOf hb), ?_⟩
  exact Hom₂.mk_eq_mk_iff.1
    (congrArg (ofWebClass (rel := rel) (s := ⟨w⟩) (t := ⟨t⟩)) (hi.class_eq ha hb))

/-- What vanishes among single strands vanishes among all webs modulo any relations that contain the
images of those of single strands. -/
theorem embedSingle_mem_relSpan_of {rel : signature.Relations K}
    (hrel : ∀ {x y : List singleSignature.Colour} {ρ : singleSignature.Diagram K},
      ρ ∈ singleRelations v x y → embedSingle ρ ∈ rel (singleWord x) (singleWord y))
    {s t : List singleSignature.Colour} {m : singleSignature.Diagram K}
    (hm : m ∈ relSpan (singleRelations v) s t) :
    embedSingle m ∈ relSpan rel (singleWord s) (singleWord t) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨l, r, x, y, ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := hm
    rw [map_mul, map_mul, embedSingle_whisk]
    refine mul_mem_ideal_of_mem_cells (y := singleWord l ++ singleWord y ++ singleWord r)
      (mul_mem_ideal_of_mem_cells' (y := singleWord l ++ singleWord x ++ singleWord r)
        ?_ (whisk_mem_ideal _ _ ?_)) ?_
    · simpa only [singleWord, List.map_append] using embedSingle_mem hα
    · rcases hR with (⟨a, b, hmove, rfl⟩ | hR) | hR
      · refine mem_ideal_of_mem (Or.inl ⟨_, _, isotopyMove_allLayer hmove, ?_⟩) (embedSingle_mem hρ)
        rw [map_sub, embedSingle_layerProd, embedSingle_layerProd]
      · exact mem_ideal_of_mem (Or.inr (hrel hR)) (embedSingle_mem hρ)
      · obtain ⟨p, g, q, g', r', h₁, h₂, rfl⟩ := hR
        obtain ⟨-, -, rfl, -, -, -, rfl⟩ := h₁
        have h := exchange_between (rel := rel) (singleWord p) (singleWord q)
          (singleWord r') (ι_mem_cells (k := K) (l := ([], singlePiece g, []))
            ⟨rfl, rfl, rfl, rfl⟩)
          (ι_mem_cells (k := K) (l := ([], singlePiece g', [])) ⟨rfl, rfl, rfl, rfl⟩)
        simpa [embedSingle, layer, List.map_append, singlePiece_dom, singlePiece_cod,
          -List.map_const, -List.map_const', List.append_assoc] using h.sub_mem
    · simpa only [singleWord, List.map_append] using embedSingle_mem hβ
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- What vanishes among single strands vanishes among all webs. -/
theorem embedSingle_mem_relSpan {s t : List singleSignature.Colour} {m : singleSignature.Diagram K}
    (hm : m ∈ relSpan (singleRelations v) s t) :
    embedSingle m ∈ relSpan (relations v) (singleWord s) (singleWord t) :=
  embedSingle_mem_relSpan_of id hm

/-- An equation between webs of single strands holds among all webs. -/
theorem DiagEq.embed {s t : List singleSignature.Colour} {m n : singleSignature.Diagram K}
    (h : DiagEq (singleRelations v) s t m n) :
    DiagEq (relations v) (singleWord s) (singleWord t) (embedSingle m) (embedSingle n) :=
  ⟨embedSingle_mem h.mem_left, embedSingle_mem h.mem_right, by
    rw [← map_sub]
    exact embedSingle_mem_relSpan h.sub_mem⟩

end FurtherTheory.G2Spider
