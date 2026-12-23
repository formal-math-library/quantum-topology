/-
Non-elliptic webs of both kinds of strands span.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.FewVertices
import Canon.Lemmas.FurtherNotions.G2Spider.DoubleFaces
import Canon.Lemmas.FurtherNotions.G2Spider.TurnedFaces

/-!
# Non-elliptic webs of both kinds of strands span

In the G2 spider an internal double edge, a loop and a face of less than a full turn are
combinations of webs with fewer vertices, when a vertex with a double leg counts twice.  So where
the denominators of the expansion of a double edge and `q + 2 + q⁻¹` are units, the non-elliptic
webs with given ends span all webs modulo the relations of the G2 spider.

## Main results

* `FurtherNotions.G2Spider.span_nonElliptic_eq_top`: the spanning statement.
-/

universe u

open CategoryTheory PresentedBicategory

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.G2.BoundaryWebs Skein.PlanarWebSignature Skein.PlanarWebCategory
open FurtherTheory.G2Spider (Inverses allLayer contains_of_slices contains_trans
  embedSingle_layerProd embedSingle_mem exists_fewer faceLayers_sliceIso fewer fewer_le
  isNonElliptic_iff_isNonEllipticWeb monogon_sliceIso)

variable {K : Type u} [CommRing K] {v : Kˣ} {a b k : K}

/-- The number of vertices, where a vertex with a double leg counts twice. -/
abbrev size (d : List signature.Layer) : ℕ :=
  weight (fun x => 1 + doubleLegs x) d

/-- The legs of the elliptic faces with double legs, up to cyclic order. -/
def doubleFaces : List (List Strand) :=
  [[.double], [.double, .double], [.single, .double], [.single, .single, .double],
    [.single, .single, .single, .double], [.single, .double, .double]]

/-- The pictures that a non-elliptic web does not contain. -/
inductive Elliptic : ∀ {s t : List signature.Colour}, signature.Web s t → Prop
  /-- A picture of single strands. -/
  | single {s t : List singleSignature.Colour} {w : singleSignature.Web s t} (h : G2.Elliptic w) :
      Elliptic (embedMap.web w)
  /-- A double edge between two vertices. -/
  | doubleEdge : Elliptic (⟨_, doubleEdgeLayers_isWeb⟩ : signature.Web _ _)
  /-- A loop of a double strand. -/
  | doubleLoop : Elliptic (⟨_, doubleLoopLayers_isWeb⟩ : signature.Web [] [])
  /-- A face with double legs. -/
  | face (w : List Strand) (h : w ∈ doubleFaces) :
      Elliptic (⟨_, G2.faceLayers_isWeb w⟩ : signature.Web [] w)

/-- The combinations of webs with size less than `n`, modulo the relations. -/
def smaller (v : Kˣ) (s t : List signature.Colour) (n : ℕ) : Submodule K (signature.Diagram K) :=
  Submodule.span K ((fun x : signature.Web s t => layerProd K x.1) '' {x | size x.1 < n}) ⊔
    relSpan (faceRelations v) s t

/-- A small web. -/
theorem layerProd_mem_smaller {s t : List signature.Colour} {x : List signature.Layer} {n : ℕ}
    (h : signature.IsWeb s t x) (hn : size x < n) : layerProd K x ∈ smaller v s t n :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨⟨x, h⟩, hn, rfl⟩)

/-- The layers of webs of single strands among all webs. -/
theorem layers_eq_map (d : List singleSignature.Layer) : embedMap.layers d = d.map allLayer := by
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l, p, r⟩ := x
  cases p <;> rfl

/-- The size of a web of single strands. -/
theorem size_embedMap (d : List singleSignature.Layer) :
    size (embedMap.layers d) = numVertices d := by
  simp only [size, weight, SignatureMap.layers, numVertices, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  obtain ⟨l, p, r⟩ := x
  cases p <;> rfl

/-- Combinations of small webs of single strands. -/
theorem embedSingle_mem_smaller {s t : List singleSignature.Colour} {n : ℕ}
    {m : singleSignature.Diagram K} (h : m ∈ fewer K s t n) :
    embedSingle m ∈ smaller v (singleWord s) (singleWord t) n := by
  have hle : fewer K s t n ≤ (smaller v (singleWord s) (singleWord t) n).comap
      (embedSingle (K := K)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    show embedSingle (layerProd K x.1) ∈ smaller v (singleWord s) (singleWord t) n
    rw [embedSingle_layerProd, ← layers_eq_map]
    exact layerProd_mem_smaller (embedMap.isWeb x.2) (by rw [size_embedMap]; exact hx)
  exact hle h

/-- What vanishes is a combination of small webs modulo the relations. -/
theorem mem_smaller_of_mem_relSpan {s t : List signature.Colour} {n : ℕ} {m : signature.Diagram K}
    (h : m ∈ relSpan (faceRelations v) s t) : m ∈ smaller v s t n :=
  Submodule.mem_sup_right h

/-- Combinations that give one morphism are both combinations of small webs. -/
theorem mem_smaller_of_eq {s t : List signature.Colour} {n : ℕ} {m m' : signature.Diagram K}
    {hm : m ∈ webSpan K s t} {hm' : m' ∈ webSpan K s t}
    (e : (homMk m hm : (⟨s⟩ : G2.Spider v) ⟶ ⟨t⟩) = homMk m' hm') (h : m' ∈ smaller v s t n) :
    m ∈ smaller v s t n := by
  rw [← sub_add_cancel m m']
  exact add_mem (mem_smaller_of_mem_relSpan (Hom₂.mk_eq_mk_iff.1 e)) h

/-- What is a combination of the morphisms of small slices is one of small webs. -/
theorem mem_smaller_of_homMk {s t : List signature.Colour} {n : ℕ} {m : signature.Diagram K}
    {hm : m ∈ webSpan K s t} (h : (homMk m hm : (⟨s⟩ : G2.Spider v) ⟶ ⟨t⟩) ∈ Submodule.span K
      {f | ∃ l, run s l = some t ∧ size (layersOf s l) < n ∧
        ofSlices (faceRelations v) s t l = f}) :
    m ∈ smaller v s t n := by
  suffices key : ∀ f ∈ Submodule.span K {f : (⟨s⟩ : G2.Spider v) ⟶ ⟨t⟩ |
      ∃ l, run s l = some t ∧ size (layersOf s l) < n ∧ ofSlices (faceRelations v) s t l = f},
      ∀ (m : signature.Diagram K) (hm : m ∈ webSpan K s t), homMk m hm = f →
        m ∈ smaller v s t n from key _ h m hm rfl
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, hn, rfl⟩ := hf
    exact fun m hm e => mem_smaller_of_eq (e.trans (ofSlices_eq hl))
      (layerProd_mem_smaller (isWeb_layersOf hl) hn)
  | zero => exact fun m hm e => mem_smaller_of_mem_relSpan (Hom₂.mk_eq_zero_iff.1 e)
  | add f g hf hg ihf ihg =>
    intro m hm e
    obtain ⟨x, hx, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨y, hy, rfl⟩ := Hom₂.exists_mk g
    exact mem_smaller_of_eq (e.trans (Hom₂.mk_add hx hy).symm)
      (add_mem (ihf x hx rfl) (ihg y hy rfl))
  | smul c f hf ih =>
    intro m hm e
    obtain ⟨x, hx, rfl⟩ := Hom₂.exists_mk f
    exact mem_smaller_of_eq (e.trans (Hom₂.mk_smul c hx).symm)
      (Submodule.smul_mem _ c (ih x hx rfl))

/-- The elliptic faces with double legs are combinations of smaller webs. -/
theorem faceLayers_mem_smaller (h : Inverses v a b k) {w : List Strand} (hw : w ∈ doubleFaces) :
    layerProd K (G2.faceLayers w) ∈ smaller v [] w (size (G2.faceLayers w)) := by
  refine mem_smaller_of_homMk (hm := prod_mem_cells (G2.faceLayers_isWeb w)) ?_
  rw [← faceHom_eq]
  simp only [doubleFaces, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [faceHom_double]
    exact zero_mem _
  · rw [faceHom_two_double]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, by decide, rfl⟩)
  · rw [faceHom_single_double h]
    exact zero_mem _
  · rw [faceHom_two_single_double h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, by decide, rfl⟩)
  · rw [faceHom_three_single_double h]
    exact add_mem (Submodule.subset_span ⟨_, rfl, by decide, rfl⟩)
      (Submodule.subset_span ⟨_, rfl, by decide, rfl⟩)
  · rw [faceHom_single_two_double h]
    exact zero_mem _

/-- An elliptic picture is a loop and a scalar or a combination of smaller webs. -/
theorem Elliptic.mem_smaller (h : Inverses v a b k) {s t : List signature.Colour}
    {w : signature.Web s t} (hw : Elliptic w) :
    (∃ (c : signature.Colour) (r : K), s = [] ∧ t = [] ∧
      w.1 = [([], .cup c, []), ([], .cap c, [])] ∧
        layerProd K w.1 - r • layerProd K [] ∈ relSpan (faceRelations v) s t) ∨
      layerProd K w.1 ∈ smaller v s t (size w.1) := by
  have rel_mem : ∀ {s t : List signature.Colour} {m : signature.Diagram K},
      m ∈ relations v s t → m ∈ webSpan K s t → m ∈ relSpan (faceRelations v) s t :=
    fun hm hw => mem_ideal_of_mem (.inr (FaceRelation.relation hm)) hw
  have hnil : (layerProd K [] : signature.Diagram K) ∈ webSpan K [] [] := one_mem_cells () _
  cases hw with
  | @single s t w hw =>
    have e : layerProd K (embedMap.web w).1 = embedSingle (layerProd K w.1) := by
      rw [embedSingle_layerProd, ← layers_eq_map]
      rfl
    rcases exists_fewer v hw with ⟨rfl, rfl, ew⟩ | ⟨x, hx, hr⟩
    · refine .inl ⟨Strand.single, power v 10 + power v 8 + power v 2 + 1 + power v (-2) +
        power v (-8) + power v (-10), rfl, rfl, ?_, rel_mem ?_ (sub_mem (prod_mem_cells
          (embedMap.web w).2) (Submodule.smul_mem _ _ hnil))⟩
      · show embedMap.layers w.1 = _
        rw [ew]
        rfl
      · have hl := Relation.loop (v := v)
        rw [map_sub, map_smul, map_one, ← ew, ← e] at hl
        exact hl
    · right
      rw [e, show size (embedMap.web w).1 = numVertices w.1 from size_embedMap w.1,
        ← sub_add_cancel (layerProd K w.1) x, map_add]
      exact add_mem (mem_smaller_of_mem_relSpan (rel_mem hr
        (embedSingle_mem (sub_mem (prod_mem_cells w.2) (fewer_le hx)))))
          (embedSingle_mem_smaller hx)
  | doubleEdge =>
    have few : ∀ {x : List singleSignature.Layer}, singleSignature.IsWeb (strands 2) (strands 2) x →
        numVertices x < 4 → layerProd K x ∈ fewer K (strands 2) (strands 2) 4 :=
      fun hx hn => Submodule.subset_span ⟨⟨_, hx⟩, hn, rfl⟩
    have hx : doubleEdgeExpansion a b ∈ fewer K (strands 2) (strands 2) 4 :=
      sub_mem (sub_mem (sub_mem (few (x := []) rfl (by decide))
        (few (by repeat' constructor) (by decide)))
        (Submodule.smul_mem _ a (few (by repeat' constructor) (by decide))))
        (Submodule.smul_mem _ b (few (by repeat' constructor) (by decide)))
    refine .inr ?_
    rw [← sub_add_cancel (layerProd K doubleEdgeLayers) (embedSingle (doubleEdgeExpansion a b))]
    exact add_mem (mem_smaller_of_mem_relSpan (rel_mem (Relation.doubleEdge a b h.left h.right)
      (sub_mem (prod_mem_cells doubleEdgeLayers_isWeb) (embedSingle_mem (fewer_le hx)))))
      (embedSingle_mem_smaller hx)
  | doubleLoop =>
    exact .inl ⟨Strand.double, _, rfl, rfl, rfl, rel_mem Relation.doubleLoop
      (sub_mem (prod_mem_cells doubleLoopLayers_isWeb) (Submodule.smul_mem _ _ hnil))⟩
  | face w hw => exact .inr (faceLayers_mem_smaller h hw)

/-- The legs of an elliptic face with a double leg are turned ones of the list. -/
theorem exists_rotate_mem : ∀ (n : Fin 6) (w : Fin n → Strand), Strand.double ∈ List.ofFn w →
    exteriorAngle (List.ofFn w) < 6 → ∃ i : Fin 6, (List.ofFn w).rotate i ∈ doubleFaces := by
  decide +kernel

/-- A web without elliptic pictures is non-elliptic. -/
theorem isNonElliptic_of_forall {s t : List signature.Colour} {x : signature.Web s t}
    (hx : ∀ (x' : signature.Web s t) (s' t' : List signature.Colour) (w : signature.Web s' t'),
      Isotopic x' x → Elliptic w → ¬ Contains x' w) : IsNonElliptic (Quot.mk _ x) := by
  refine (isNonElliptic_iff_isNonEllipticWeb _).2 fun d hd => ?_
  have hi : Isotopic d x := Quot.eqvGen_exact hd
  have face : ∀ w : List Strand, Strand.double ∈ w → exteriorAngle w < 6 →
      ¬ Contains d (⟨_, G2.faceLayers_isWeb w⟩ : signature.Web [] w) := by
    intro w hw ha hc
    have hl := BoundaryWebs.length_le_exteriorAngle w
    obtain ⟨i, hi'⟩ := exists_rotate_mem ⟨w.length, by omega⟩ w.get (by rwa [List.ofFn_get])
      (by rwa [List.ofFn_get])
    rw [List.ofFn_get] at hi'
    exact hx d _ _ _ hi (.face _ hi') (contains_trans hc (contains_rotate w i))
  exact ⟨hx d _ _ _ hi .doubleEdge, hx d _ _ _ hi .doubleLoop, hx d _ _ _ hi (.single .loop),
    hx d _ _ _ hi (.single .monogon), hx d _ _ _ hi (.single .bigon),
    fun m => hx d _ _ _ hi (.single (.polygon m)),
    fun hc => face [Strand.double] (by decide) (by decide)
      (contains_trans hc (contains_of_slices (monogon_sliceIso Strand.double))),
    fun first mids last hm ha hc => face _ hm ha
      (contains_trans hc (contains_of_slices (faceLayers_sliceIso first mids last).symm))⟩

/-- Where the denominators of the expansion of a double edge and `q + 2 + q⁻¹` are units, the
non-elliptic webs of both kinds of strands span all webs modulo the relations of the G2 spider. -/
theorem span_nonElliptic_eq_top (h : Inverses v a b k) (s t : List signature.Colour) :
    Submodule.span K (Set.range fun c : {c : signature.WebClass s t // IsNonElliptic c} =>
      (ofWebClass c.1 : (⟨s⟩ : G2.Spider v) ⟶ ⟨t⟩)) = ⊤ := by
  let good : Set (signature.Web s t) := {x | IsNonElliptic (Quot.mk _ x)}
  have e := span_eq_top_of_layerProd_mem (rel := faceRelations v) (s := s) (t := t)
    (fun x : good => layerProd K x.1.1) (fun x => prod_mem_cells x.1.2) fun d => by
    refine SetLike.le_def.1 (sup_le_sup_right (α := Submodule K (signature.Diagram K))
        (Submodule.span_mono ?_) (relSpan (faceRelations v) s t))
      (mem_span_irreducible_sup_of_size size (fun x y => by simp [weight])
      (fun l r x => by simp [weight, whiskLayers, Function.comp_def])
      (Isotopic.weight_eq fun x => by cases x <;> rfl)
      (layerProd K) (fun l r => (whisk K l r).toLinearMap) (relSpan (faceRelations v))
      (fun x y => by simp [layerProd]) (fun l r x => by simp [layerProd, whiskLayers, whisk_prod])
      (fun hx ha => mul_mem_ideal_of_mem_cells' (prod_mem_cells hx) ha)
      (fun ha hx => mul_mem_ideal_of_mem_cells ha (prod_mem_cells hx))
      (fun l r ha => whisk_mem_ideal l r ha)
      (fun hstep => Hom₂.mk_eq_mk_iff.1 (homMk_eq_of_isotopyStep
        (rel := faceRelations v) (s := ⟨_⟩) (t := ⟨_⟩) hstep))
      Elliptic (fun w hw => hw.mem_smaller h) d)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, isNonElliptic_of_forall hx⟩, rfl⟩
  refine eq_top_iff.2 (e.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨⟨_, x.2⟩, rfl⟩

end FurtherNotions.G2Spider
