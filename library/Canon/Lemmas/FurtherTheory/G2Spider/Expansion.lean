/-
Removal of internal double strands from G2 webs.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.NormalForm
import Canon.Lemmas.Skein.Spider.G2.Classification
import Canon.Lemmas.Skein.Spider.G2.Spanning

/-!
# Removal of internal double strands

Where the two denominators of the expansion of a double edge are units, every combination of G2
webs with single ends only is, modulo the relations, one of webs of single strands.

* `FurtherTheory.G2Spider.scalar_of_closed`: a web of single strands without ends is a scalar.
* `FurtherTheory.G2Spider.exists_embedSingle_eq`: removal of the double strands.
-/

universe u

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature
  Skein.PlanarWebCategory

variable {K : Type u} [CommRing K] {v : Kˣ}

/-- The layers that split a double strand into two single ones. -/
def splitLayers : List signature.Layer :=
  [([], .vertex (some 0), oneDouble), (singlePair, .cap Strand.double, [])]

/-- The split of a double strand into two single ones. -/
abbrev splitWeb : signature.Diagram K := layerProd K splitLayers

/-- Two nested arcs of single strands that open four ends. -/
abbrev arcsUp : singleSignature.Diagram K :=
  layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1]

/-- Two nested arcs of single strands that close four ends. -/
abbrev arcsDown : singleSignature.Diagram K :=
  layerProd K [between 1 (.cap ()) 1, between 0 (.cap ()) 0]

/-- Two arcs of single strands side by side that open four ends. -/
abbrev arcsBeside : singleSignature.Diagram K :=
  layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0]

/-- The arcs are webs. -/
theorem arcs_mem : (arcsUp : singleSignature.Diagram K) ∈ webSpan K [] (strands 4) ∧
    (arcsDown : singleSignature.Diagram K) ∈ webSpan K (strands 4) [] ∧
      (arcsBeside : singleSignature.Diagram K) ∈ webSpan K [] (strands 4) := by
  refine ⟨prod_mem_cells ?_, prod_mem_cells ?_, prod_mem_cells ?_⟩ <;> repeat' constructor

/-- The split is a web. -/
theorem splitWeb_mem : (splitWeb : signature.Diagram K) ∈ webSpan K oneDouble singlePair :=
  prod_mem_cells (by repeat' constructor)

/-- A join followed by a split is a double edge. -/
theorem merge_split : (mergeWeb : signature.Diagram K) * splitWeb =
    layerProd K doubleEdgeLayers := by
  simp [mergeWeb, splitWeb, mergeLayers, splitLayers, doubleEdgeLayers, layerProd, mul_assoc]

/-- A combination of webs of single strands without ends is a multiple of the empty web. -/
theorem scalar_of_closed {g : singleSignature.Diagram K} (hg : g ∈ webSpan K [] []) :
    ∃ c : K, DiagEq (singleRelations v) [] [] g (c • 1) := by
  have key : (homMk g hg : (⟨[]⟩ : Spider v) ⟶ ⟨[]⟩) ∈
      Submodule.span K ({𝟙 (⟨[]⟩ : Spider v)} : Set _) := by
    refine Submodule.span_le.2 ?_ ((span_nonElliptic_eq_top v [] []).ge Submodule.mem_top)
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨d, rfl⟩ := Quot.exists_rep c
    obtain ⟨π, g', hg', hl, hi⟩ := G2Layers.exists_grow_iso_of_isNonElliptic (k := 0) hc
    obtain rfl := List.length_eq_zero_iff.1 hl
    have he := hi.trans (hg'.iso .nil)
    have hd : (Quot.mk _ d : singleSignature.WebClass [] []) = Quot.mk _ (⟨[], rfl⟩) := by
      conv_lhs => rw [← webOf_slicesOf d]
      exact SliceIso.class_eq he _ rfl
    show ofWebClass (Quot.mk _ d) ∈ Submodule.span K _
    rw [hd]
    exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 key
  exact ⟨c, hg, Submodule.smul_mem _ c (one_mem_cells () _), Hom₂.mk_eq_mk_iff.1 hc.symm⟩

/-- A piece of single strands keeps normal forms. -/
theorem closed_piece (p : singleSignature.Piece) :
    Closed v (singlePiece p).dom (singlePiece p).cod
      (layer K [] (singlePiece p) [] : signature.Diagram K) := by
  intro s l r m h
  have hf : (layer K [] (singlePiece p) [] : signature.Diagram K) ∈
      webSpan K (singlePiece p).dom (singlePiece p).cod :=
    ι_mem_cells ⟨rfl, rfl, by simp, isDiag_nil_iff.2 (by simp)⟩
  have hx : Strand.double ∉ (singlePiece p).dom := by
    rw [singlePiece_dom]; simp
  generalize hy : l ++ (singlePiece p).dom ++ r = y at h
  induction h generalizing l r with
  | @single s t m hm =>
    rw [singlePiece_dom] at hy
    obtain ⟨t', r', rfl, ht', rfl⟩ := List.map_eq_append_iff.1 hy.symm
    obtain ⟨l', x, rfl, rfl, hx'⟩ := List.map_eq_append_iff.1 ht'
    obtain rfl : x = p.dom := List.ext_getElem
      (by simpa using congrArg List.length hx') fun _ _ _ => rfl
    have hm' : m * whisk K l' r' (layer K [] p []) ∈ webSpan K s (l' ++ p.cod ++ r') :=
      mul_mem_cells hm (whisk_mem_cells (a := ()) l' r'
        (ι_mem_cells (l := (([] : List singleSignature.Colour), p,
          ([] : List singleSignature.Colour)))
          ⟨rfl, rfl, by simp, isDiag_nil_iff.2 (by simp)⟩))
    have h' := Normal.single (v := v) hm'
    rw [singlePiece_cod]
    simpa [embedSingle_whisk, singleWord, List.map_append, map_mul, embedSingle, layer,
      -List.map_const, -List.map_const'] using h'
  | @merge s l₀ r₀ m h ih =>
    rcases cut hx hy.symm with ⟨z, hl, hr⟩ | ⟨z, hr, hl⟩ <;> subst hl hr
    · have e := above_exchange (v := v) (o := l₀) (z := z) (w := r)
        (by simpa [List.append_assoc] using h.mem) mergeWeb_mem hf
      refine (((ih (l := l₀ ++ singlePair ++ z) (r := r) (by simp)).cast
        (y' := l₀ ++ singlePair ++ (z ++ (singlePiece p).cod ++ r)) (by simp)).merge.cast
        (y' := l₀ ++ oneDouble ++ z ++ (singlePiece p).cod ++ r) (by simp)).congr ?_
      simpa [List.append_assoc] using e.symm
    · have e := above_exchange (v := v) (o := l) (z := z) (w := r₀) (x := (singlePiece p).dom)
        (y := (singlePiece p).cod) (x' := singlePair) (y' := oneDouble)
        (by simpa [List.append_assoc] using h.mem) hf mergeWeb_mem
      refine (((ih (l := l) (r := z ++ singlePair ++ r₀) (by simp)).cast
        (y' := l ++ (singlePiece p).cod ++ z ++ singlePair ++ r₀) (by simp)).merge.cast
        (y' := l ++ (singlePiece p).cod ++ (z ++ oneDouble ++ r₀)) (by simp)).congr ?_
      simpa [List.append_assoc] using e
  | @arc s l₀ r₀ w m k h hk ih ihk =>
    rcases cut hx (show l₀ ++ oneDouble ++ (w ++ oneDouble ++ r₀) =
        l ++ (singlePiece p).dom ++ r by simpa using hy.symm) with ⟨z, hl, hz⟩ | ⟨z, hr, hl⟩
    · subst hl
      rcases cut hx hz with ⟨z', hz', hr⟩ | ⟨z', hr, hw⟩
      · subst hz' hr
        have e := above_exchange (v := v) (o := l₀) (z := z') (w := r) (x := [])
          (y := oneDouble ++ w ++ oneDouble) (x' := (singlePiece p).dom) (y' := (singlePiece p).cod)
          (by simpa [List.append_assoc] using h.mem) (arcWeb_mem hk.mem) hf
        refine ((((ih (l := l₀ ++ z') (r := r) (by simp)).cast
          (y' := l₀ ++ (z' ++ (singlePiece p).cod ++ r)) (by simp)).arc hk).cast
          (y' := l₀ ++ oneDouble ++ (w ++ oneDouble ++ z') ++ (singlePiece p).cod ++ r)
          (by simp)).congr ?_
        simpa [List.append_assoc] using e.symm
      · subst hr hw
        refine ((h.arc (ihk (l := z) (r := z') rfl)).cast
          (y' := l₀ ++ oneDouble ++ z ++ (singlePiece p).cod ++ (z' ++ oneDouble ++ r₀))
          (by simp)).congr (DiagEq.of_eq ?_ ?_)
        · refine mul_mem_cells h.mem ?_
          simpa [List.append_assoc] using whisk_mem_cells (a := ()) l₀ r₀
            (arcWeb_mem (ihk (l := z) (r := z') rfl).mem)
        · simp [arcWeb, map_mul, whisk_whisk, mul_assoc, List.append_assoc]
    · subst hl hr
      have e := above_exchange (v := v) (o := l) (z := z) (w := r₀) (x := (singlePiece p).dom)
        (y := (singlePiece p).cod) (x' := []) (y' := oneDouble ++ w ++ oneDouble)
        (by simpa [List.append_assoc] using h.mem) hf (arcWeb_mem hk.mem)
      refine ((((ih (l := l) (r := z ++ r₀) (by simp)).cast
        (y' := l ++ (singlePiece p).cod ++ z ++ r₀) (by simp)).arc hk).cast
        (y' := l ++ (singlePiece p).cod ++ (z ++ oneDouble ++ (w ++ oneDouble ++ r₀)))
        (by simp)).congr ?_
      simpa [List.append_assoc] using e
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ih' => rw [add_mul]; exact (ih hy).add (ih' hy)
  | smul c _ ih => rw [smul_mul_assoc]; exact (ih hy).smul c
  | congr _ e ih =>
    subst hy
    exact (ih rfl).congr (e.mul (DiagEq.refl (whisk_mem_cells (a := ()) l r hf)))

/-- A combination of webs of single strands keeps normal forms. -/
theorem closed_embed {x t : List singleSignature.Colour} {g : singleSignature.Diagram K}
    (hg : g ∈ webSpan K x t) : Closed v (singleWord x) (singleWord t) (embedSingle g) := by
  intro s l r m h
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨d, hd, rfl⟩ := hg
    induction d generalizing x m with
    | nil =>
      obtain rfl := isDiag_nil_iff.1 hd
      simpa using h
    | cons q d ih =>
      obtain ⟨-, -, rfl, hd⟩ := hd
      have h' := closed_piece (v := v) q.2.1 (l := l ++ singleWord q.1)
        (r := singleWord q.2.2 ++ r)
        (h.cast (by simp [singlePiece_dom, -List.map_const, -List.map_const']))
      have h'' := ih (h'.cast (y' := l ++ singleWord (q.1 ++ q.2.1.cod ++ q.2.2) ++ r)
        (by simp [singlePiece_cod, -List.map_const, -List.map_const'])) hd
      simpa [embedSingle, layer, map_mul, mul_assoc, -List.map_const, -List.map_const'] using h''
  | zero => simpa using Normal.zero
  | add g g' _ _ hg hg' => simpa [map_add, mul_add] using hg.add hg'
  | smul c g _ hg => simpa [map_smul, mul_smul_comm] using hg.smul c

/-- A normal form from nothing may be inserted anywhere in one. -/
theorem closed_insert {w k} (hk : Normal v [] w k) : Closed v [] w k := by
  generalize hs : ([] : List singleSignature.Colour) = s₀ at hk
  induction hk with
  | @single s t g hg =>
    subst hs
    exact closed_embed hg
  | @merge s l₀ r₀ k hk ih =>
    intro s' l r m h
    subst hs
    have h' := ((ih rfl h).cast (y' := (l ++ l₀) ++ singlePair ++ (r₀ ++ r)) (by simp)).merge
    simpa [map_mul, whisk_whisk, mul_assoc, List.append_assoc] using h'
  | @arc s l₀ r₀ w k k' hk hk' ih _ =>
    intro s' l r m h
    subst hs
    have h' := ((ih rfl h).cast (y' := (l ++ l₀) ++ (r₀ ++ r)) (by simp)).arc hk'
    simpa [map_mul, whisk_whisk, mul_assoc, List.append_assoc] using h'
  | zero => intro s' l r m h; simpa using Normal.zero
  | add _ _ ih ih' => intro s' l r m h; simpa [map_add, mul_add] using (ih hs h).add (ih' hs h)
  | smul c _ ih => intro s' l r m h; simpa [map_smul, mul_smul_comm] using (ih hs h).smul c
  | @congr s y k k' hk e ih =>
    intro s' l r m h
    subst hs
    exact (ih rfl h).congr (((DiagEq.refl h.mem).mul ((e.whisk l r).cast (by simp) rfl)))

/-- The left end of an arc, split, is two nested arcs with a join at the right end. -/
theorem split_arcLeft {w : List signature.Colour} {k : signature.Diagram K}
    (hk : k ∈ webSpan K [] w) :
    DiagEq (relations v) [] (singlePair ++ w ++ oneDouble)
      (arcWeb k * whisk K [] (w ++ oneDouble) splitWeb)
      (embedSingle arcsUp * whisk K singlePair singlePair k *
        whisk K (singlePair ++ w) [] mergeWeb) := by
  have hc : (layer K [] (.cup Strand.double) [] : signature.Diagram K) ∈
      webSpan K [] (oneDouble ++ oneDouble) := ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have e₁ : DiagEq (relations v) (oneDouble ++ oneDouble) (singlePair ++ w ++ oneDouble)
      (whisk K oneDouble oneDouble k * whisk K [] (w ++ oneDouble) splitWeb)
      (whisk K [] oneDouble splitWeb * whisk K singlePair oneDouble k) := by
    simpa using (exchange_between (rel := relations v) ([] : List signature.Colour) [] oneDouble
      splitWeb_mem hk).symm
  have e₂ : DiagEq (relations v) [] (singlePair ++ oneDouble)
      (layer K [] (.cup Strand.double) [] * whisk K [] oneDouble splitWeb)
      (embedSingle arcsUp * whisk K singlePair [] mergeWeb) := by
    have e := diagEq_of_script (rel := relations v) (w := [])
      (t := singlePair ++ oneDouble)
      (a := [(0, .cup Strand.double), (0, .vertex (some 0)), (2, .cap Strand.double)])
      (b := [(0, .cup Strand.single), (1, .cup Strand.single), (2, .vertex (some 2)),
        (4, .cap Strand.single), (3, .cap Strand.single)])
      [(0, .fromRight), (1, .straightRight), (1, .bendLeft 0), (0, .fromRight), (1, .bendLeft 1),
        (2, .fromRight), (3, .fromRight), (4, .bendLeft 1), (1, .untwist), (1, .fromRight),
        (2, .bendLeft 2), (3, .fromRight), (4, .fromRight), (2, .untwist)]
      (by decide +kernel) rfl
    simpa [layerProd, layersOf, splitWeb, mergeWeb, splitLayers, mergeLayers, arcsUp, between,
      embedSingle, singlePiece, layer, whisk_ι, mul_assoc, Piece.dom, Piece.cod, List.replicate]
      using e
  have e₃ : DiagEq (relations v) (singlePair ++ singlePair) (singlePair ++ w ++ oneDouble)
      (whisk K singlePair [] mergeWeb * whisk K singlePair oneDouble k)
      (whisk K singlePair singlePair k * whisk K (singlePair ++ w) [] mergeWeb) := by
    simpa using (exchange_between (rel := relations v) singlePair [] ([] : List signature.Colour)
      hk mergeWeb_mem).symm
  have t₁ := (DiagEq.refl hc).mul e₁
  have t₂ := e₂.mul (DiagEq.refl (rel := relations v)
    (whisk_mem_cells (a := ()) singlePair oneDouble hk))
  have t₃ := (DiagEq.refl (rel := relations v) (embedSingle_mem arcs_mem.1)).mul e₃
  simp only [arcWeb, mul_assoc] at t₁ t₂ t₃ ⊢
  exact t₁.trans (t₂.trans t₃)

/-- The right end of an arc, split, is two nested arcs with a join at the left end. -/
theorem split_arcRight {w : List signature.Colour} {k : signature.Diagram K}
    (hk : k ∈ webSpan K [] w) :
    DiagEq (relations v) [] (oneDouble ++ w ++ singlePair)
      (arcWeb k * whisk K (oneDouble ++ w) [] splitWeb)
      (embedSingle arcsUp * whisk K singlePair singlePair k *
        whisk K [] (w ++ singlePair) mergeWeb) := by
  have hc : (layer K [] (.cup Strand.double) [] : signature.Diagram K) ∈
      webSpan K [] (oneDouble ++ oneDouble) := ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have e₁ : DiagEq (relations v) (oneDouble ++ oneDouble) (oneDouble ++ w ++ singlePair)
      (whisk K oneDouble oneDouble k * whisk K (oneDouble ++ w) [] splitWeb)
      (whisk K oneDouble [] splitWeb * whisk K oneDouble singlePair k) := by
    simpa using exchange_between (rel := relations v) oneDouble [] ([] : List signature.Colour)
      hk splitWeb_mem
  have e₂ : DiagEq (relations v) [] (oneDouble ++ singlePair)
      (layer K [] (.cup Strand.double) [] * whisk K oneDouble [] splitWeb)
      (embedSingle arcsUp * whisk K [] singlePair mergeWeb) := by
    have e := diagEq_of_script (rel := relations v) (w := [])
      (t := oneDouble ++ singlePair)
      (a := [(0, .cup Strand.double), (1, .vertex (some 0)), (3, .cap Strand.double)])
      (b := [(0, .cup Strand.single), (1, .cup Strand.single), (0, .vertex (some 2)),
        (2, .cap Strand.single), (1, .cap Strand.single)])
      [(1, .twist (some 2)), (3, .fromLeft), (2, .fromLeft), (1, .straightLeft), (0, .fromLeft),
        (1, .straightLeft), (1, .bendRight 1), (1, .bendRight 2), (2, .fromLeft), (0, .fromLeft),
        (1, .fromLeft)]
      (by decide +kernel) rfl
    simpa [layerProd, layersOf, splitWeb, mergeWeb, splitLayers, mergeLayers, arcsUp, between,
      embedSingle, singlePiece, layer, whisk_ι, mul_assoc, Piece.dom, Piece.cod, List.replicate]
      using e
  have e₃ : DiagEq (relations v) (singlePair ++ singlePair) (oneDouble ++ w ++ singlePair)
      (whisk K [] singlePair mergeWeb * whisk K oneDouble singlePair k)
      (whisk K singlePair singlePair k * whisk K [] (w ++ singlePair) mergeWeb) := by
    simpa using exchange_between (rel := relations v) ([] : List signature.Colour) [] singlePair
      mergeWeb_mem hk
  have t₁ := (DiagEq.refl hc).mul e₁
  have t₂ := e₂.mul (DiagEq.refl (rel := relations v)
    (whisk_mem_cells (a := ()) oneDouble singlePair hk))
  have t₃ := (DiagEq.refl (rel := relations v) (embedSingle_mem arcs_mem.1)).mul e₃
  simp only [arcWeb, mul_assoc] at t₁ t₂ t₃ ⊢
  exact t₁.trans (t₂.trans t₃)

variable {a b : K}

/-- A combination of webs of single strands under further pictures. -/
theorem Normal.step {s l x y r m f g} (h : Normal v s (l ++ x ++ r) m)
    (hg : Closed v x y g) (e : DiagEq (relations v) x y g f) :
    Normal v s (l ++ y ++ r) (m * whisk K l r f) :=
  (hg h).congr ((DiagEq.refl h.mem).mul (e.whisk l r))

/-- A split keeps normal forms. -/
theorem closed_split (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) :
    Closed v oneDouble singlePair (splitWeb : signature.Diagram K) := by
  intro s l r m h
  have hp := h.peel rfl
  clear h
  induction hp with
  | @merge m h =>
    have hP : doubleEdgeExpansion a b ∈ webSpan K (strands 2) (strands 2) := by
      refine sub_mem (sub_mem (sub_mem (one_mem_cells () _) (prod_mem_cells ?_))
        (Submodule.smul_mem _ _ (prod_mem_cells ?_))) (Submodule.smul_mem _ _ (prod_mem_cells ?_))
        <;> repeat' constructor
    have e : DiagEq (relations v) singlePair singlePair (embedSingle (doubleEdgeExpansion a b))
        (mergeWeb * splitWeb) := by
      rw [merge_split]
      refine (diagEq_of_rel ?_ (prod_mem_cells ?_) (embedSingle_mem hP)).symm
      · exact Relation.doubleEdge a b ha hb
      · repeat' constructor
    simpa [map_mul, mul_assoc] using h.step (closed_embed hP) e
  | @arcLeft m w r' k e h hk =>
    subst e
    have h₁ := closed_embed (v := v) arcs_mem.1 (l := l) (r := r') (h.cast (by simp))
    have h₂ := closed_insert hk (l := l ++ singlePair) (r := singlePair ++ r')
      (h₁.cast (by simp [List.replicate]))
    have h₃ := closed_merge (l := l ++ singlePair ++ w) (r := r') (h₂.cast (by simp))
    have e := (DiagEq.refl (rel := relations v) h.mem).mul
      (((split_arcLeft (v := v) hk.mem).symm.whisk l r').cast (by simp) rfl)
    refine (h₃.cast (y' := l ++ (singlePair ++ w ++ oneDouble) ++ r') (by simp)).congr
      (show DiagEq _ _ _ _ _ from ?_) |>.cast (by simp)
    simpa [map_mul, whisk_whisk, mul_assoc, List.append_assoc] using e
  | @arcRight m w l' k e h hk =>
    subst e
    have h₁ := closed_embed (v := v) arcs_mem.1 (l := l') (r := r) (h.cast (by simp))
    have h₂ := closed_insert hk (l := l' ++ singlePair) (r := singlePair ++ r)
      (h₁.cast (by simp [List.replicate]))
    have h₃ := closed_merge (l := l') (r := w ++ singlePair ++ r) (h₂.cast (by simp))
    have e := (DiagEq.refl (rel := relations v) h.mem).mul
      (((split_arcRight (v := v) hk.mem).symm.whisk l' r).cast (by simp) rfl)
    refine (h₃.cast (y' := l' ++ (oneDouble ++ w ++ singlePair) ++ r) (by simp)).congr
      (show DiagEq _ _ _ _ _ from ?_) |>.cast (by simp)
    simpa [map_mul, whisk_whisk, mul_assoc, List.append_assoc] using e
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | smul c _ ih => rw [smul_mul_assoc]; exact ih.smul c
  | congr _ e ih =>
    exact ih.congr (e.mul (DiagEq.refl (whisk_mem_cells (a := ()) l r splitWeb_mem)))

/-- An arc beside a double strand, capped on the other side, leaves the strand. -/
theorem cap_arcRight {w : List signature.Colour} {k : signature.Diagram K}
    (hk : k ∈ webSpan K [] w) :
    DiagEq (relations v) oneDouble (w ++ oneDouble)
      (whisk K oneDouble [] (arcWeb k) *
        whisk K [] (w ++ oneDouble) (layer K [] (.cap Strand.double) []))
      (whisk K [] oneDouble k) := by
  have hd : (layer K [] (.cap Strand.double) [] : signature.Diagram K) ∈
      webSpan K (oneDouble ++ oneDouble) [] := ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have hc : (layer K oneDouble (.cup Strand.double) [] : signature.Diagram K) ∈
      webSpan K oneDouble (oneDouble ++ oneDouble ++ oneDouble) :=
    ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have e₁ : DiagEq (relations v) (oneDouble ++ oneDouble ++ oneDouble) (w ++ oneDouble)
      (whisk K (oneDouble ++ oneDouble) oneDouble k *
        whisk K [] (w ++ oneDouble) (layer K [] (.cap Strand.double) []))
      (whisk K [] oneDouble (layer K [] (.cap Strand.double) []) * whisk K [] oneDouble k) := by
    simpa using (exchange_between (rel := relations v) ([] : List signature.Colour) [] oneDouble
      hd hk).symm
  have e₂ : DiagEq (relations v) oneDouble oneDouble
      (layer K oneDouble (.cup Strand.double) [] *
        whisk K [] oneDouble (layer K [] (.cap Strand.double) [])) 1 := by
    have e := diagEq_of_script (rel := relations v) (w := oneDouble) (t := oneDouble)
      (a := [(1, .cup Strand.double), (0, .cap Strand.double)]) (b := [])
      [(0, .straightRight)] (by decide +kernel) rfl
    simpa [layerProd, layersOf, layer, whisk_ι, Piece.dom, Piece.cod] using e
  have t₁ := (DiagEq.refl hc).mul e₁
  have t₂ := e₂.mul (DiagEq.refl (rel := relations v)
    (show whisk K [] oneDouble k ∈ webSpan K oneDouble (w ++ oneDouble) by
      simpa using whisk_mem_cells (a := ()) [] oneDouble hk))
  simp only [mul_assoc, one_mul] at t₁ t₂
  simpa [arcWeb, layer, map_mul, whisk_whisk, whisk_ι, mul_assoc] using t₁.trans t₂

/-- An arc before a double strand, capped on the near side, leaves the strand. -/
theorem cap_arcLeft {w : List signature.Colour} {k : signature.Diagram K}
    (hk : k ∈ webSpan K [] w) :
    DiagEq (relations v) oneDouble (oneDouble ++ w)
      (whisk K [] oneDouble (arcWeb k) *
        whisk K (oneDouble ++ w) [] (layer K [] (.cap Strand.double) []))
      (whisk K oneDouble [] k) := by
  have hd : (layer K [] (.cap Strand.double) [] : signature.Diagram K) ∈
      webSpan K (oneDouble ++ oneDouble) [] := ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have hc : (layer K [] (.cup Strand.double) oneDouble : signature.Diagram K) ∈
      webSpan K oneDouble (oneDouble ++ oneDouble ++ oneDouble) :=
    ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have e₁ : DiagEq (relations v) (oneDouble ++ oneDouble ++ oneDouble) (oneDouble ++ w)
      (whisk K oneDouble (oneDouble ++ oneDouble) k *
        whisk K (oneDouble ++ w) [] (layer K [] (.cap Strand.double) []))
      (whisk K oneDouble [] (layer K [] (.cap Strand.double) []) * whisk K oneDouble [] k) := by
    simpa using exchange_between (rel := relations v) oneDouble [] ([] : List signature.Colour)
      hk hd
  have e₂ : DiagEq (relations v) oneDouble oneDouble
      (layer K [] (.cup Strand.double) oneDouble *
        whisk K oneDouble [] (layer K [] (.cap Strand.double) [])) 1 := by
    have e := diagEq_of_script (rel := relations v) (w := oneDouble) (t := oneDouble)
      (a := [(0, .cup Strand.double), (1, .cap Strand.double)]) (b := [])
      [(0, .straightLeft)] (by decide +kernel) rfl
    simpa [layerProd, layersOf, layer, whisk_ι, Piece.dom, Piece.cod] using e
  have t₁ := (DiagEq.refl hc).mul e₁
  have t₂ := e₂.mul (DiagEq.refl (rel := relations v)
    (show whisk K oneDouble [] k ∈ webSpan K oneDouble (oneDouble ++ w) by
      simpa using whisk_mem_cells (a := ()) oneDouble [] hk))
  simp only [mul_assoc, one_mul] at t₁ t₂
  simpa [arcWeb, layer, map_mul, whisk_whisk, whisk_ι, mul_assoc] using t₁.trans t₂

/-- A normal form without double ends comes from webs of single strands. -/
theorem Normal.exists_single {s y m} (h : Normal v s y m) :
    ∀ {t : List singleSignature.Colour}, y = singleWord t → ∃ g ∈ webSpan K s t,
      DiagEq (relations v) (singleWord s) (singleWord t) m (embedSingle g) := by
  induction h with
  | @single s t m hm =>
    intro t' e
    obtain rfl : t = t' := List.ext_getElem
      (by simpa using congrArg List.length e) fun _ _ _ => rfl
    exact ⟨m, hm, DiagEq.refl (embedSingle_mem hm)⟩
  | @merge s l r m =>
    intro t e
    have : Strand.double ∈ singleWord t := by rw [← e]; simp
    simp at this
  | @arc s l r w m k =>
    intro t e
    have : Strand.double ∈ singleWord t := by rw [← e]; simp
    simp at this
  | zero =>
    intro t _
    exact ⟨0, zero_mem _, DiagEq.of_eq (zero_mem _) (map_zero _).symm⟩
  | add _ _ ih ih' =>
    intro t e
    obtain ⟨g, hg, eg⟩ := ih e
    obtain ⟨g', hg', eg'⟩ := ih' e
    exact ⟨g + g', add_mem hg hg', by rw [map_add]; exact eg.add eg'⟩
  | smul c _ ih =>
    intro t e
    obtain ⟨g, hg, eg⟩ := ih e
    exact ⟨c • g, Submodule.smul_mem _ c hg, by rw [map_smul]; exact eg.smul c⟩
  | congr _ e ih =>
    intro t ht
    obtain ⟨g, hg, eg⟩ := ih ht
    exact ⟨g, hg, ((e.cast rfl ht).symm).trans eg⟩

/-- A loop of a double strand around a closed normal form is a scalar. -/
theorem loop_scalar {k : signature.Diagram K} (hk : Normal v [] [] k) : ∃ c : K,
    DiagEq (relations v) [] [] (c • 1) (arcWeb k * layer K [] (.cap Strand.double) []) := by
  obtain ⟨g, hg, eg⟩ := hk.exists_single (t := []) rfl
  obtain ⟨c, ec⟩ := scalar_of_closed (v := v) hg
  have ek := eg.trans (DiagEq.embed ec)
  have hd : (layer K [] (.cap Strand.double) [] : signature.Diagram K) ∈
      webSpan K (oneDouble ++ oneDouble) [] := ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have hc : (layer K [] (.cup Strand.double) [] : signature.Diagram K) ∈
      webSpan K [] (oneDouble ++ oneDouble) := ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have hl : (layerProd K doubleLoopLayers : signature.Diagram K) ∈ webSpan K [] [] :=
    prod_mem_cells (by repeat' constructor)
  let δ : K := power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
    power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) + power v (-18)
  have e₁ : DiagEq (relations v) [] [] (layerProd K doubleLoopLayers) (δ • 1) :=
    diagEq_of_rel Relation.doubleLoop hl (Submodule.smul_mem _ _ (one_mem_cells () _))
  have e₂ := ((DiagEq.refl hc).mul ((ek.whisk oneDouble oneDouble).cast rfl rfl)).mul
    (DiagEq.refl (rel := relations v) hd)
  have e₃ : DiagEq (relations v) [] [] (arcWeb k * layer K [] (.cap Strand.double) [])
      (c • layerProd K doubleLoopLayers) := by
    simpa [arcWeb, map_smul, mul_smul_comm, smul_mul_assoc, doubleLoopLayers, layerProd, layer]
      using e₂
  refine ⟨c * δ, ?_⟩
  simpa [smul_smul] using (e₃.trans (e₁.smul c)).symm

/-- A cap of a double strand keeps normal forms. -/
theorem closed_cap (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) :
    Closed v (oneDouble ++ oneDouble) []
      (layer K [] (.cap Strand.double) [] : signature.Diagram K) := by
  intro s l r m h
  have hd : (layer K [] (.cap Strand.double) [] : signature.Diagram K) ∈
      webSpan K (oneDouble ++ oneDouble) [] := ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have hp := (h.cast (y' := (l ++ oneDouble) ++ oneDouble ++ r) (by simp)).peel rfl
  clear h
  induction hp with
  | @merge m h =>
    have e : DiagEq (relations v) (oneDouble ++ singlePair) []
        (whisk K [] singlePair splitWeb * embedSingle arcsDown)
        (whisk K oneDouble [] mergeWeb * layer K [] (.cap Strand.double) []) := by
      have e := (diagEq_of_script (rel := relations v) (w := oneDouble ++ singlePair) (t := [])
        (a := [(1, .vertex (some 2)), (3, .cap Strand.single), (2, .cap Strand.single),
          (0, .cap Strand.double)])
        (b := [(0, .vertex (some 0)), (2, .cap Strand.double), (1, .cap Strand.single),
          (0, .cap Strand.single)])
        [(2, .fromRight), (1, .fromRight), (0, .bendLeft 0), (1, .fromRight), (2, .fromRight),
          (0, .untwist)]
        (by decide +kernel) rfl).symm
      simpa [layerProd, layersOf, splitWeb, mergeWeb, splitLayers, mergeLayers, arcsDown, between,
        embedSingle, singlePiece, layer, whisk_ι, mul_assoc, Piece.dom, Piece.cod, List.replicate]
        using e
    have h₁ := closed_split ha hb (l := l) (r := singlePair ++ r) (h.cast (by simp))
    have h₂ := closed_embed (v := v) arcs_mem.2.1 (l := l) (r := r)
      (h₁.cast (by simp [List.replicate]))
    have e' := (DiagEq.refl (rel := relations v) (h.cast
      (y' := l ++ (oneDouble ++ singlePair) ++ r) (by simp)).mem).mul (e.whisk l r)
    refine (h₂.cast (y' := l ++ [] ++ r) rfl).congr ?_
    simpa [map_mul, whisk_whisk, mul_assoc, List.append_assoc] using e'
  | @arcLeft m w r' k e h hk =>
    subst e
    have h₁ := closed_insert hk (l := l) (r := oneDouble ++ r') (h.cast (by simp))
    have e' := (DiagEq.refl (rel := relations v) (h.cast
      (y' := l ++ oneDouble ++ r') (by simp)).mem).mul
        ((cap_arcRight (v := v) hk.mem).symm.whisk l r')
    refine (h₁.cast (y' := l ++ [] ++ (w ++ oneDouble ++ r')) (by simp)).congr ?_
    simpa [map_mul, whisk_whisk, mul_assoc, List.append_assoc] using e'
  | @arcRight m w l' k e h hk =>
    rcases List.eq_nil_or_concat w with rfl | ⟨w₀, d, rfl⟩
    · obtain rfl : l = l' := by simpa using e
      obtain ⟨c, ec⟩ := loop_scalar hk
      have e' := (DiagEq.refl (rel := relations v) (h.cast (y' := l ++ [] ++ r) (by simp)).mem).mul
        (ec.whisk l r)
      refine ((h.smul c).cast (y' := l ++ [] ++ r) (by simp)).congr ?_
      simpa [map_mul, map_smul, whisk_whisk, mul_assoc, mul_smul_comm] using e'
    · have e₀ : l = l' ++ oneDouble ++ w₀ ∧ d = Strand.double := by
        have := List.append_inj' (show l ++ oneDouble = (l' ++ oneDouble ++ w₀) ++ [d] by
          simpa using e) rfl
        exact ⟨this.1, (List.singleton_inj.1 this.2).symm⟩
      obtain ⟨rfl, rfl⟩ := e₀
      have hk' := (hk.cast (y' := w₀ ++ oneDouble ++ []) (by simp)).peel rfl
      clear e hk
      induction hk' with
      | @merge k hk =>
        have e : DiagEq (relations v) (singlePair ++ oneDouble) []
            (whisk K singlePair [] splitWeb * embedSingle arcsDown)
            (whisk K [] oneDouble mergeWeb * layer K [] (.cap Strand.double) []) := by
          have e := (diagEq_of_script (rel := relations v) (w := singlePair ++ oneDouble) (t := [])
            (a := [(0, .vertex (some 2)), (2, .cap Strand.single), (1, .cap Strand.single),
              (0, .cap Strand.double)])
            (b := [(2, .vertex (some 0)), (4, .cap Strand.double), (1, .cap Strand.single),
              (0, .cap Strand.single)])
            [(0, .twist (some 1)), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft),
              (0, .twist (some 0)), (3, .fromLeft), (2, .fromLeft), (1, .fromLeft), (4, .fromLeft),
              (3, .fromLeft), (0, .straightLeft)]
            (by decide +kernel) rfl).symm
          simpa [layerProd, layersOf, splitWeb, mergeWeb, splitLayers, mergeLayers, arcsDown,
            between, embedSingle, singlePiece, layer, whisk_ι, mul_assoc, Piece.dom, Piece.cod,
            List.replicate] using e
        have h₀ := h.arc hk
        have h₁ := closed_split ha hb (l := l' ++ oneDouble ++ w₀ ++ singlePair) (r := r)
          (h₀.cast (by simp))
        have h₂ := closed_embed (v := v) arcs_mem.2.1 (l := l' ++ oneDouble ++ w₀) (r := r)
          (h₁.cast (by simp [List.replicate]))
        have e' := (DiagEq.refl (rel := relations v) (h₀.cast
          (y' := (l' ++ oneDouble ++ w₀) ++ (singlePair ++ oneDouble) ++ r) (by simp)).mem).mul
            (e.whisk (l' ++ oneDouble ++ w₀) r)
        refine (h₂.cast (y' := l' ++ oneDouble ++ w₀ ++ [] ++ r) rfl).congr ?_
        simpa [arcWeb, map_mul, whisk_whisk, mul_assoc, List.append_assoc] using e'
      | arcLeft e => simp at e
      | @arcRight k w₂ l₂ k₂ e hk hk₂ =>
        subst e
        have h₀ := h.arc (hk.cast (y' := l₂) (by simp))
        have h₁ := closed_insert hk₂ (l := l' ++ oneDouble ++ l₂ ++ oneDouble) (r := r)
          (h₀.cast (by simp))
        have e' := (DiagEq.refl (rel := relations v) (h₀.cast
          (y' := (l' ++ oneDouble ++ l₂) ++ oneDouble ++ r) (by simp)).mem).mul
            ((cap_arcLeft (v := v) hk₂.mem).symm.whisk (l' ++ oneDouble ++ l₂) r)
        refine (h₁.cast (y' := l' ++ oneDouble ++ (l₂ ++ oneDouble ++ w₂) ++ [] ++ r)
          (by simp)).congr ?_
        simpa [arcWeb, map_mul, whisk_whisk, mul_assoc, List.append_assoc] using e'
      | zero => simpa [arcWeb] using Normal.zero
      | add _ _ ih ih' => simpa [arcWeb, map_add, mul_add, add_mul] using ih.add ih'
      | smul c _ ih => simpa [arcWeb, map_smul, mul_smul_comm, smul_mul_assoc] using ih.smul c
      | congr _ e ih =>
        refine ih.congr ?_
        have hc : (layer K [] (.cup Strand.double) [] : signature.Diagram K) ∈
            webSpan K [] (oneDouble ++ oneDouble) :=
          ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
        have e' := ((DiagEq.refl (rel := relations v) hc).mul
          ((e.whisk oneDouble oneDouble).cast rfl rfl)).whisk l' r
        have e'' := ((DiagEq.refl (rel := relations v) (h.cast (y' := l' ++ [] ++ r)
          (by simp)).mem).mul e').mul (DiagEq.refl (rel := relations v)
            (show whisk K (l' ++ oneDouble ++ w₀) r (layer K [] (.cap Strand.double) []) ∈ _ from
              whisk_mem_cells (a := ()) _ _ hd) |>.cast (by simp) rfl)
        exact e''
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | smul c _ ih => rw [smul_mul_assoc]; exact ih.smul c
  | congr _ e ih =>
    exact ih.congr ((e.cast rfl (y' := l ++ (oneDouble ++ oneDouble) ++ r) (by simp)).mul
      (DiagEq.refl (whisk_mem_cells (a := ()) l r hd)))

/-- Every piece keeps normal forms. -/
theorem closed_all (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) : ∀ p : signature.Piece,
    Closed v p.dom p.cod (layer K [] p [] : signature.Diagram K) := by
  rintro (c | c | _ | i)
  · cases c
    · exact closed_piece (.cup ())
    · intro s l r m h
      have h' := closed_arc (Normal.single (v := v) (t := []) (one_mem_cells () [])) h
      simpa [arcWeb, Piece.cod, singleWord] using h'
  · cases c
    · exact closed_piece (.cap ())
    · exact closed_cap ha hb
  · exact closed_piece (.vertex ())
  · intro s l r m h
    fin_cases i
    · have h₁ := closed_embed (v := v) arcs_mem.1 h
      have h₂ := closed_merge (l := l ++ singlePair) (r := r) (h₁.cast (by simp [List.replicate]))
      have e := diagEq_of_script (rel := relations v) (w := [])
        (t := singlePair ++ oneDouble)
        (a := [(0, .vertex (some 0))])
        (b := [(0, .cup Strand.single), (1, .cup Strand.single), (2, .vertex (some 2)),
          (4, .cap Strand.single), (3, .cap Strand.single)])
        [(1, .bendLeft 0), (0, .fromRight), (1, .bendLeft 1), (2, .fromRight), (3, .fromRight),
          (4, .bendLeft 1), (1, .untwist), (1, .fromRight), (2, .bendLeft 2), (3, .fromRight),
          (4, .fromRight), (2, .untwist)]
        (by decide +kernel) rfl
      have e' := (DiagEq.refl (rel := relations v) h.mem).mul
        ((e.symm.whisk l r).cast rfl rfl)
      refine (h₂.cast (by simp [Piece.cod])).congr ?_
      simpa [layerProd, layersOf, mergeWeb, mergeLayers, arcsUp, between, embedSingle, singlePiece,
        layer, whisk_ι, map_mul, whisk_whisk, mul_assoc, Piece.dom, Piece.cod, List.replicate,
        List.append_assoc] using e'
    · have h₁ := closed_embed (v := v) arcs_mem.2.2 h
      have h₂ := closed_merge (l := l ++ [Strand.single]) (r := [Strand.single] ++ r)
        (h₁.cast (by simp [List.replicate]))
      have e := diagEq_of_script (rel := relations v) (w := [])
        (t := [Strand.single, Strand.double, Strand.single])
        (a := [(0, .vertex (some 1))])
        (b := [(0, .cup Strand.single), (2, .cup Strand.single), (1, .vertex (some 2)),
          (3, .cap Strand.single), (2, .cap Strand.single)])
        [(1, .bendLeft 0), (0, .fromRight), (1, .bendLeft 1), (2, .fromRight), (3, .fromRight),
          (1, .untwist), (3, .bendRight 2), (2, .fromLeft), (1, .fromLeft)]
        (by decide +kernel) rfl
      have e' := (DiagEq.refl (rel := relations v) h.mem).mul
        ((e.symm.whisk l r).cast rfl rfl)
      refine (h₂.cast (by simp [Piece.cod])).congr ?_
      simpa [layerProd, layersOf, mergeWeb, mergeLayers, arcsBeside, between, embedSingle,
        singlePiece, layer, whisk_ι, map_mul, whisk_whisk, mul_assoc, Piece.dom, Piece.cod,
        List.replicate, List.append_assoc] using e'
    · have h₁ := closed_embed (v := v) arcs_mem.1 h
      have h₂ := closed_merge (l := l) (r := singlePair ++ r)
        (h₁.cast (by simp [List.replicate]))
      have e := diagEq_of_script (rel := relations v) (w := [])
        (t := oneDouble ++ singlePair)
        (a := [(0, .vertex (some 2))])
        (b := [(0, .cup Strand.single), (1, .cup Strand.single), (0, .vertex (some 2)),
          (2, .cap Strand.single), (1, .cap Strand.single)])
        [(1, .bendRight 1), (1, .bendRight 2), (2, .fromLeft), (0, .fromLeft), (1, .fromLeft)]
        (by decide +kernel) rfl
      have e' := (DiagEq.refl (rel := relations v) h.mem).mul
        ((e.symm.whisk l r).cast rfl rfl)
      refine (h₂.cast (by simp [Piece.cod])).congr ?_
      simpa [layerProd, layersOf, mergeWeb, mergeLayers, arcsUp, between, embedSingle, singlePiece,
        layer, whisk_ι, map_mul, whisk_whisk, mul_assoc, Piece.dom, Piece.cod, List.replicate,
        List.append_assoc] using e'

/-- Every combination of webs from single strands has a normal form. -/
theorem normal_of_mem (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) {s : List singleSignature.Colour}
    {y : List signature.Colour} {m : signature.Diagram K}
    (hm : m ∈ webSpan K (singleWord s) y) : Normal v s y m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    suffices key : ∀ (d : List signature.Layer) (x : List signature.Colour)
        (m : signature.Diagram K),
        Normal v s x m → signature.IsWeb x y d → Normal v s y (m * layerProd K d) by
      simpa [layerProd] using key d _ (embedSingle 1) (Normal.single (one_mem_cells () s)) hd
    intro d
    induction d with
    | nil =>
      intro x m h hd
      obtain rfl := isDiag_nil_iff.1 hd
      simpa [layerProd] using h
    | cons q d ih =>
      intro x m h hd
      obtain ⟨-, -, rfl, hd⟩ := hd
      simpa [layerProd, layer, mul_assoc] using ih _ _ (closed_all ha hb q.2.1 h) hd
  | zero => exact .zero
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact h.smul c

/-- Every combination of webs with single ends only is one of webs of single strands. -/
theorem exists_embedSingle_eq (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) {s t : List singleSignature.Colour}
    {m : signature.Diagram K} (hm : m ∈ webSpan K (singleWord s) (singleWord t)) :
    ∃ g ∈ webSpan K s t,
      DiagEq (relations v) (singleWord s) (singleWord t) m (embedSingle g) :=
  (normal_of_mem ha hb hm).exists_single rfl

end FurtherTheory.G2Spider
