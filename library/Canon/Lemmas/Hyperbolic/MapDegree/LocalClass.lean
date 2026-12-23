/-
The class over a point of a map that is given on a glued space without its vertices.
-/
import Canon.Lemmas.Hyperbolic.MapDegree.OffVertices
import Canon.Lemmas.SingularHomology.DetectionTransport
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.Triangulation.OrderedGluingLocalClass

/-!
# The class over a point of a map given off the vertices

Let `f` be a continuous map to `Y` from an oriented glued space without its vertices, such that the
points that go to `y` form a compact set `C`. The signed sum of the tetrahedra has a class in the
homology of the glued space along `C`, hence by excision one in the homology along `C` of the glued
space without its vertices, and `f` carries it to a class in `H₃(Y, Y ∖ {y})`. If `Y` is an oriented
manifold, this is a multiple of its local orientation at `y`, and the multiple is the degree of `f`
over `y`.

## Main definitions

* `OrderedGluing.HasClassOver`: the class over a point.

## Main results

* `OrderedGluing.HasClassOver.eq`: there is at most one class.
* `OrderedGluing.hasClassOver_iff_of_homotopy`: homotopy invariance.
* `OrderedGluing.hasClassOver_sum_of_homotopy`: the sum of the classes of the tetrahedra.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Set SingularSubdivision Topology

namespace SingularSubdivision

variable {Y : Type} [TopologicalSpace Y]

/-- The class of a sum of simplices whose faces lie in `B`. -/
theorem relativeClass_sum_single {ι : Type*} [Fintype ι] {n : ℕ} {B : Set Y}
    {σ : ι → C(Splx (n + 1), Y)} (hσ : ∀ t i, range ((σ t).comp (face n i)) ⊆ B) (ε : ι → ℤ) :
    relativeClass B (∑ t, Finsupp.single (σ t) (ε t)) =
      ∑ t, ε t • relativeHomology.ofSimplex ℤ univ B (subset_univ B) (n + 1) (σ t) := by
  classical
  have hz : ∀ ε : ι → ℤ, ∀ τ ∈ (sbdry Y n (∑ t, Finsupp.single (σ t) (ε t))).support,
      range τ ⊆ B := fun ε => by
    suffices h : sbdry Y n (∑ t, Finsupp.single (σ t) (ε t)) ∈
        Finsupp.supported ℤ ℤ {τ : C(Splx n, Y) | range τ ⊆ B} from fun τ hτ => h hτ
    rw [map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, sbdry_single]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℤ 1 (hσ t i)))
  let φ : (ι → ℤ) →+ relativeHomology ℤ (univ : Set Y) B (subset_univ B) (n + 1) :=
    AddMonoidHom.mk' (fun ε => relativeClass B (∑ t, Finsupp.single (σ t) (ε t))) fun ε ε' => by
      rw [← relativeClass_add _ _ (hz ε) (hz ε')]
      simp [Finsupp.single_add, Finset.sum_add_distrib]
  have h1 : ∀ t, φ (Pi.single t 1) =
      relativeHomology.ofSimplex ℤ univ B (subset_univ B) (n + 1) (σ t) := fun t => by
    rw [← relativeClass_single]
    refine congrArg (relativeClass B) ?_
    rw [Finset.sum_eq_single t (fun s _ hs => by rw [Pi.single_eq_of_ne hs, Finsupp.single_zero])
      (fun h => (h (Finset.mem_univ t)).elim), Pi.single_eq_same]
  refine (congrArg φ (Finset.univ_sum_single ε)).symm.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← h1, ← map_zsmul, ← Pi.single_smul', zsmul_one, Int.cast_id]

/-- The class of a simplex along a closed set `F` off its boundary comes from every open set `P`
that contains `F`. -/
theorem exists_class_near {n : ℕ} {F P : Set (stdSimplex ℝ (Fin (n + 2)))} (hF : IsClosed F)
    (hbd : ∀ u i, u i = 0 → u ∉ F) (hP : IsOpen P) (hFP : F ⊆ P) :
    ∃ δ : homologyAlong ℤ (Subtype.val ⁻¹' F : Set P) (n + 1),
      ∀ {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z] (j : C(P, W)) (k : C(W, Z))
        (φ : C(stdSimplex ℝ (Fin (n + 2)), Z)) {A : Set W} {B : Set Z}
        (hj : MapsTo j (Subtype.val ⁻¹' F)ᶜ A) (hk : MapsTo k A B), MapsTo φ Fᶜ B →
        (∀ u, k (j u) = φ u) →
        (relativeHomology.map ℤ k (subset_univ A) (subset_univ B) (mapsTo_univ _ _) hk (n + 1)).hom
            ((relativeHomology.map ℤ j (subset_univ _) (subset_univ A) (mapsTo_univ _ _) hj
              (n + 1)).hom δ) =
          relativeHomology.ofSimplex ℤ univ B (subset_univ B) (n + 1) φ := by
  let i : C(P, stdSimplex ℝ (Fin (n + 2))) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : MapsTo i (Subtype.val ⁻¹' F)ᶜ Fᶜ := fun u hu => hu
  have := relativeHomology.isIso_map_of_isOpenEmbedding ℤ i hP.isOpenEmbedding_subtypeVal hF
    (fun u hu => ⟨⟨u, hFP hu⟩, rfl⟩) rfl hi (n + 1)
  obtain ⟨δ, hδ⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map ℤ i
    (subset_univ (Subtype.val ⁻¹' F)ᶜ) (subset_univ Fᶜ) (mapsTo_univ _ _) hi (n + 1))).2
      (relativeHomology.ofSimplex ℤ univ Fᶜ (subset_univ _) (n + 1) (ContinuousMap.id _))
  refine ⟨δ, fun j k φ A B hj hk hφ h => ?_⟩
  rw [relativeHomology.map_map_eq_map_map ℤ j k i φ (ContinuousMap.ext h) (subset_univ _)
    (subset_univ A) (subset_univ Fᶜ) (subset_univ B) (mapsTo_univ _ _) hj (mapsTo_univ _ _) hk
    (mapsTo_univ _ _) hi (mapsTo_univ _ _) hφ (n + 1) δ]
  refine (congrArg _ hδ).trans ?_
  rw [relativeHomology.map_ofSimplex ℤ _ _ φ _ _ _ _ (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ n _ (fun _ => mem_univ _)
      fun i x => hbd _ i (stdFace_apply_self i x))]
  rfl

end SingularSubdivision

namespace OrderedGluing

variable (K : OrderedGluing) (ε : Fin K.numTet → ℤ) {Y : Type} [TopologicalSpace Y]

/-- The inclusion of the glued space without its vertices. -/
def inclOffVertices : C(K.offVertices, K.Space) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The map `f` from the glued space without its vertices to `Y` has the class `c` over the point
`y`: it is continuous, the points that it sends to `y` form a compact set `C`, and it carries the
class along `C` of the tetrahedra with the signs `ε` to `c`. -/
def HasClassOver (f : K.Space → Y) (y : Y)
    (c : relativeHomology ℤ (univ : Set Y) {y}ᶜ (subset_univ _) 3) : Prop :=
  ∃ (g : C(K.offVertices, Y)) (α : homologyAlong ℤ (g ⁻¹' {y}) 3),
    (∀ x, g x = f x) ∧ IsCompact (g ⁻¹' {y}) ∧
      (relativeHomology.map ℤ K.inclOffVertices (subset_univ (g ⁻¹' {y})ᶜ)
        (subset_univ (Subtype.val '' (g ⁻¹' {y}))ᶜ) (mapsTo_univ _ _)
        (fun _ hx h => hx (Subtype.val_injective.mem_set_image.1 h)) 3).hom α =
          relativeClass _ (K.imageChain ε (ContinuousMap.id K.Space)) ∧
      (relativeHomology.map ℤ g (subset_univ (g ⁻¹' {y})ᶜ) (subset_univ {y}ᶜ) (mapsTo_univ _ _)
        (fun _ hx => hx) 3).hom α = c

variable {K ε}

/-- A compact set off the vertices is compact in the glued space without its vertices. -/
theorem isCompact_preimage_val {A : Set K.Space} (hA : IsCompact A) (h : A ⊆ K.offVertices) :
    IsCompact (Subtype.val ⁻¹' A : Set K.offVertices) :=
  IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hA (Subtype.range_val ▸ h)

/-- The homology along a compact set does not change when the vertices are added. -/
theorem bijective_map_inclOffVertices {C : Set K.offVertices} (hC : IsCompact C)
    (hm : MapsTo K.inclOffVertices Cᶜ (Subtype.val '' C)ᶜ) (n : ℕ) :
    Function.Bijective (relativeHomology.map ℤ K.inclOffVertices (subset_univ Cᶜ)
      (subset_univ (Subtype.val '' C)ᶜ) (mapsTo_univ _ _) hm n).hom := by
  have := relativeHomology.isIso_map_of_isOpenEmbedding ℤ K.inclOffVertices
    (isOpen_offVertices.isOpenEmbedding_subtypeVal) (A := Subtype.val '' C)
    (hC.image continuous_subtype_val).isClosed (image_subset_range _ _) (B := Cᶜ)
    (congrArg compl (preimage_image_eq C Subtype.val_injective).symm) hm n
  exact ConcreteCategory.bijective_of_isIso _

/-- **There is at most one class over a point.** -/
theorem HasClassOver.eq {f : K.Space → Y} {y : Y}
    {c c' : relativeHomology ℤ (univ : Set Y) {y}ᶜ (subset_univ _) 3} (h : K.HasClassOver ε f y c)
    (h' : K.HasClassOver ε f y c') : c = c' := by
  obtain ⟨g, α, hg, hC, hα, rfl⟩ := h
  obtain ⟨g', α', hg', -, hα', rfl⟩ := h'
  obtain rfl : g = g' := ContinuousMap.ext fun x => (hg x).trans (hg' x).symm
  rw [(bijective_map_inclOffVertices hC _ 3).1 (hα.trans hα'.symm)]

/-- The class over a point can be computed along a larger set. -/
theorem hasClassOver_map (hε : K.IsOrientation ε) {f : K.Space → Y} {y : Y}
    (g : C(K.offVertices, Y)) (hg : ∀ x, g x = f x) (hC : IsCompact (g ⁻¹' {y}))
    {D : Set K.offVertices} (hD : MapsTo g Dᶜ {y}ᶜ)
    (hm : MapsTo K.inclOffVertices Dᶜ (Subtype.val '' D)ᶜ) {δ : homologyAlong ℤ D 3}
    (hδ : (relativeHomology.map ℤ K.inclOffVertices (subset_univ Dᶜ)
      (subset_univ (Subtype.val '' D)ᶜ) (mapsTo_univ _ _) hm 3).hom δ =
        relativeClass _ (K.imageChain ε (ContinuousMap.id K.Space))) :
    K.HasClassOver ε f y ((relativeHomology.map ℤ g (subset_univ Dᶜ) (subset_univ {y}ᶜ)
      (mapsTo_univ _ _) hD 3).hom δ) := by
  have hCD : g ⁻¹' {y} ⊆ D := fun x hx => by_contra fun h => hD h hx
  refine ⟨g, (homologyAlong.restrict ℤ hCD 3).hom δ, hg, hC, ?_, ?_⟩
  · refine (relativeHomology.map_map_eq_map_map ℤ (ContinuousMap.id K.offVertices)
      K.inclOffVertices K.inclOffVertices (ContinuousMap.id K.Space) rfl _ _
      (subset_univ (Subtype.val '' D)ᶜ) _ _ _ _ _ (mapsTo_univ _ _) hm (mapsTo_univ _ _)
      (fun x hx => compl_subset_compl.2 (image_mono hCD) hx) 3 δ).trans ?_
    rw [hδ]
    refine (map_relativeClass _ _ _ fun τ hτ => ?_).trans (by rw [push_id])
    simp [sbdry_imageChain hε] at hτ
  · refine (relativeHomology.map_map_eq_map_map ℤ (ContinuousMap.id K.offVertices) g g
      (ContinuousMap.id Y) rfl _ _ (subset_univ {y}ᶜ) _ _ _ _ _ (mapsTo_univ _ _) hD
      (mapsTo_univ _ _) (mapsTo_id _) 3 δ).trans ?_
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (relativeHomology.map_id ℤ
      (subset_univ ({y}ᶜ : Set Y)) (mapsTo_univ _ _) (mapsTo_id _) 3)) _

/-- **Homotopic maps have the same class over a point**, as long as the points that come to it
during the homotopy stay away from the vertices. -/
theorem hasClassOver_iff_of_homotopy (hε : K.IsOrientation ε) {H : unitInterval → K.Space → Y}
    {y : Y}
    (hH : ContinuousOn (fun q : unitInterval × K.Space => H q.1 q.2) (univ ×ˢ K.offVertices))
    (hy : IsCompact {q : unitInterval × K.Space | q.2 ∈ K.offVertices ∧ H q.1 q.2 = y})
    {c : relativeHomology ℤ (univ : Set Y) {y}ᶜ (subset_univ _) 3} :
    K.HasClassOver ε (H 0) y c ↔ K.HasClassOver ε (H 1) y c := by
  let G : C(K.offVertices × unitInterval, Y) := ⟨fun p => H p.2 p.1, hH.comp_continuous
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)) fun p => ⟨trivial, p.1.2⟩⟩
  let g : unitInterval → C(K.offVertices, Y) := fun s =>
    G.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ s))
  let D : Set K.offVertices := {x | ∃ s, H s x = y}
  have hD : IsCompact D := by
    convert isCompact_preimage_val (hy.image continuous_snd)
      (by rintro _ ⟨q, hq, rfl⟩; exact hq.1) using 1
    ext x
    simp [D]
  have hC : ∀ s, IsCompact (g s ⁻¹' {y}) := fun s => by
    have h1 : IsClosed (Prod.fst ⁻¹' {s} : Set (unitInterval × K.Space)) :=
      isClosed_singleton.preimage continuous_fst
    convert isCompact_preimage_val ((hy.inter_left h1).image continuous_snd)
      (by rintro _ ⟨q, hq, rfl⟩; exact hq.2.1) using 1
    ext x
    simp [g, G]
  have hgD : ∀ s, MapsTo (g s) Dᶜ {y}ᶜ := fun s x hx hs => hx ⟨s, hs⟩
  have hm : MapsTo K.inclOffVertices Dᶜ (Subtype.val '' D)ᶜ :=
    fun _ hx h => hx (Subtype.val_injective.mem_set_image.1 h)
  obtain ⟨δ, hδ⟩ := (bijective_map_inclOffVertices hD hm 3).2
    (relativeClass _ (K.imageChain ε (ContinuousMap.id K.Space)))
  have h0 := hasClassOver_map hε (f := H 0) (g 0) (fun _ => rfl) (hC 0) (hgD 0) hm hδ
  have h1 := hasClassOver_map hε (f := H 1) (g 1) (fun _ => rfl) (hC 1) (hgD 1) hm hδ
  have e := relativeHomology.map_eq_of_homotopy ℤ (hgD 0) (hgD 1) G (fun _ => rfl) (fun _ => rfl)
    (fun x hx t ht => hx ⟨t, ht⟩) 3
  exact ⟨fun h => by rw [h.eq h0, e]; exact h1, fun h => by rw [h.eq h1, ← e]; exact h0⟩

/-- **The class over a point as the sum of the classes of the tetrahedra.** Let the map be deformed
on each tetrahedron to a simplex `ψ t`, not necessarily in the same way on triangles that are glued,
and let the points that come to `y` stay away from the triangles and the corners. -/
theorem hasClassOver_sum_of_homotopy (hε : K.IsOrientation ε) {f : K.Space → Y} {y : Y}
    (hf : ContinuousOn f K.offVertices) {ψ : Fin K.numTet → C(stdSimplex ℝ (Fin 4), Y)}
    {h : Fin K.numTet → unitInterval × stdSimplex ℝ (Fin 4) → Y}
    (hh : ∀ t, ContinuousOn (h t) {q | ∀ i, q.2 ≠ stdSimplex.vertex i})
    (h0 : ∀ t u, (∀ i, u ≠ stdSimplex.vertex i) → h t (0, u) = f (K.toSpace t u))
    (h1 : ∀ t u, (∀ i, u ≠ stdSimplex.vertex i) → h t (1, u) = ψ t u)
    (hy : ∀ t, IsCompact {q | (∀ i, q.2 ≠ stdSimplex.vertex i) ∧ h t q = y})
    (hb : ∀ t q, (∀ i, q.2 ≠ stdSimplex.vertex i) → h t q = y → ∀ i, q.2 i ≠ 0)
    (hψ : ∀ t i, ψ t (stdSimplex.vertex i) ≠ y) :
    K.HasClassOver ε f y
      (∑ t, ε t • relativeHomology.ofSimplex ℤ univ {y}ᶜ (subset_univ _) 3 (ψ t)) := by
  let g : C(K.offVertices, Y) := ⟨fun x => f x, hf.domRestrict⟩
  let F : Fin K.numTet → Set (stdSimplex ℝ (Fin 4)) := fun t =>
    Prod.snd '' {q | (∀ i, q.2 ≠ stdSimplex.vertex i) ∧ h t q = y}
  have hFc : ∀ t, IsCompact (F t) := fun t => (hy t).image continuous_snd
  have hFv : ∀ t, ∀ u ∈ F t, ∀ i, u ≠ stdSimplex.vertex i := by
    rintro t _ ⟨q, hq, rfl⟩
    exact hq.1
  have hFb : ∀ t, ∀ u ∈ F t, ∀ i, u i ≠ 0 := by
    rintro t _ ⟨q, hq, rfl⟩
    exact hb t q hq.1 hq.2
  have hinj : ∀ {t t' u u'}, u ∈ F t → K.toSpace t u = K.toSpace t' u' → t = t' ∧ u = u' := by
    intro t t' u u' hu e
    rcases (toSpace_eq_toSpace_iff.1 e).cases_head with e' | ⟨b, ⟨i, hi, -, -⟩, -⟩
    · exact Prod.mk.inj e'
    · exact (hFb t u hu i hi).elim
  let D : Set K.offVertices := {x | ∃ t, ∃ u ∈ F t, K.toSpace t u = x}
  have hF : ∀ t u, K.toSpace t u ∈ Subtype.val '' D → u ∈ F t := by
    rintro t u ⟨x, ⟨t', u', hu', e⟩, hx⟩
    obtain ⟨rfl, rfl⟩ := hinj hu' (e.trans hx)
    exact hu'
  have hC : IsCompact (g ⁻¹' {y}) := by
    have hc : IsClosed (Prod.fst ⁻¹' {0} : Set (unitInterval × stdSimplex ℝ (Fin 4))) :=
      isClosed_singleton.preimage continuous_fst
    convert isCompact_preimage_val (isCompact_iUnion fun t =>
      (((hy t).inter_left hc).image continuous_snd).image (K.simplexMap t).continuous) ?_ using 1
    · ext ⟨x, hx⟩
      obtain ⟨⟨t, u⟩, rfl⟩ := Quot.exists_rep x
      have hu := toSpace_mem_offVertices_iff.1 hx
      refine ⟨fun e => mem_iUnion.2 ⟨t, u, ⟨(0, u), ⟨rfl, hu, (h0 t u hu).trans e⟩, rfl⟩, rfl⟩,
        fun e => ?_⟩
      obtain ⟨t', _, ⟨⟨s, u'⟩, ⟨rfl, hu', e'⟩, rfl⟩, ex⟩ := mem_iUnion.1 e
      exact (congrArg f ex).symm.trans ((h0 t' u' hu').symm.trans e')
    · refine iUnion_subset fun t => ?_
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact toSpace_mem_offVertices_iff.2 hq.2.1
  have hgD : MapsTo g Dᶜ {y}ᶜ := by
    rintro ⟨x, hx⟩ hxD e
    obtain ⟨⟨t, u⟩, rfl⟩ := Quot.exists_rep x
    have hu := toSpace_mem_offVertices_iff.1 hx
    exact hxD ⟨t, u, ⟨(0, u), ⟨hu, (h0 t u hu).trans e⟩, rfl⟩, rfl⟩
  have hm : MapsTo K.inclOffVertices Dᶜ (Subtype.val '' D)ᶜ :=
    fun _ hx h => hx (Subtype.val_injective.mem_set_image.1 h)
  let P : Set (stdSimplex ℝ (Fin 4)) := {u | ∀ i, u ≠ stdSimplex.vertex i}
  let j : Fin K.numTet → C(P, K.offVertices) := fun t =>
    ⟨fun u => ⟨K.simplexMap t u, toSpace_mem_offVertices_iff.2 u.2⟩,
      ((K.simplexMap t).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hj : ∀ t, MapsTo (j t) (Subtype.val ⁻¹' F t)ᶜ Dᶜ := fun t u hu e =>
    hu (hF t u ⟨_, e, rfl⟩)
  choose δ hδ using fun t => exists_class_near (hFc t).isClosed
    (fun u i hi hu => hFb t u hu i hi) stdSimplex.isOpen_ne_vertex (hFv t)
  have key := hasClassOver_map hε g (fun _ => rfl) hC hgD hm (δ := ∑ t, ε t •
    (relativeHomology.map ℤ (j t) (subset_univ _) (subset_univ Dᶜ) (mapsTo_univ _ _) (hj t) 3).hom
      (δ t)) ?_
  · convert key using 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_zsmul]
    refine congrArg (ε t • ·) ?_
    let H : C(P × unitInterval, Y) := ⟨fun p => h t (p.2, p.1), (hh t).comp_continuous
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)) fun p => p.1.2⟩
    have hH : ∀ s, MapsTo (fun u => H (u, s)) (Subtype.val ⁻¹' F t)ᶜ {y}ᶜ := fun s u hu e =>
      hu ⟨(s, u), ⟨u.2, e⟩, rfl⟩
    have h0' : ∀ u, H (u, 0) = g.comp (j t) u := fun u => h0 t u u.2
    let k : C(P, Y) := (ψ t).comp ⟨Subtype.val, continuous_subtype_val⟩
    have h1' : ∀ u, H (u, 1) = k u := fun u => h1 t u u.2
    have e := relativeHomology.map_eq_of_homotopy ℤ (f := g.comp (j t)) (g := k)
      (fun u hu => h0' u ▸ hH 0 hu) (fun u hu => h1' u ▸ hH 1 hu) H h0' h1'
      (fun u hu s => hH s hu) 3
    have hψF : MapsTo (ψ t) (F t)ᶜ {y}ᶜ := fun u hu e => by
      by_cases hu' : ∀ i, u ≠ stdSimplex.vertex i
      · exact hu ⟨(1, u), ⟨hu', (h1 t u hu').trans e⟩, rfl⟩
      · obtain ⟨i, rfl⟩ := not_forall_not.1 hu'
        exact hψ t i e
    refine (hδ t k (ContinuousMap.id Y) (ψ t) (fun u hu => h1' u ▸ hH 1 hu) (mapsTo_id {y}ᶜ) hψF
      fun _ => rfl).symm.trans ?_
    rw [← e]
    exact relativeHomology.map_map_eq_map_map ℤ (g.comp (j t)) (ContinuousMap.id Y) (j t) g rfl
      (subset_univ _) (subset_univ {y}ᶜ) (subset_univ Dᶜ) (subset_univ {y}ᶜ) (mapsTo_univ _ _) _
      (mapsTo_univ _ _) _ (mapsTo_univ _ _) _ (mapsTo_univ _ _) _ 3 (δ t)
  · rw [imageChain, relativeClass_sum_single, map_sum]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_zsmul]
      exact congrArg (ε t • ·) (hδ t (j t) K.inclOffVertices _ (hj t) hm
        (fun u hu e => hu (hF t u e)) fun _ => rfl)
    · rintro t i _ ⟨x, rfl⟩ e
      exact hFb t _ (hF t _ e) i (stdFace_apply_self i x)

end OrderedGluing

end
