/-
Curves on a closed surface whose complement is planar.
-/
import Canon.Lemmas.FurtherTheory.CutSystem.CurveSurgery
import Canon.Lemmas.FurtherTheory.CutSystem.DualMap
import Canon.Lemmas.FurtherTheory.CutSystem.SphereFilling
import Canon.Lemmas.FloerAnalysis.CLS.ConnectedSubfamily
import Canon.Lemmas.MarkedSurface.Moves.EdgeArms
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.EulerPositive
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeEuler
import Canon.Surface.CurveClass

/-!
# Curves that cut a closed surface into planar pieces

Let disjoint simple closed curves lie on a closed surface of genus `g`.  If there are `g` of them
and their complement is connected, it is planar.  If their complement has planar pieces only, then
`g` of them have connected complement.  Both follow by surgery along the curves, which gives closed
surfaces, and a count of Euler characteristics.

## Main results

* `FurtherTheory.CurveSurgery.exists_isEmbedding_compl_iUnion`: the first statement.
* `FurtherTheory.CurveSurgery.exists_isConnected_compl_of_planar`: the second.
* `FurtherTheory.CurveSurgery.exists_collars_interior`: disjoint curves in the interior of an
  oriented surface lie in disjoint annuli.
* `FurtherTheory.CurveSurgery.curveClass_injective`: curves with connected complement are pairwise
  not isotopic.
* `FurtherTheory.CurveSurgery.geometricIntersection_eq_one_of_crossOnce`: curves that cross once
  have intersection number one, and are not isotopic.
-/

open Set Metric Topology Function AlgebraicTopology Surface
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CurveSurgery

/-- A surface with a chart in the plane at every point, as a charted space. -/
theorem exists_chartedSpace {T : Type*} [TopologicalSpace T] (hT : ∀ t : T, IsPlanarAt t) :
    Nonempty (ChartedSpace ℂ T) := by
  choose e he using hT
  let φ : T → OpenPartialHomeomorph T ℂ := fun t =>
    (e t).trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph
  exact ⟨{ atlas := range φ
           chartAt := φ
           mem_chart_source := fun t => by simpa [φ] using he t
           chart_mem_atlas := fun t => mem_range_self t }⟩

/-- A cofinite subset of a surface is dense. -/
theorem dense_of_compl_finite {T : Type*} [TopologicalSpace T] [T1Space T]
    (hT : ∀ t : T, IsPlanarAt t) {R : Set T} (hR : Rᶜ.Finite) : Dense R := by
  intro t
  rw [mem_closure_iff_nhds]
  intro O hO
  have h : O ∩ (Rᶜ \ {t})ᶜ ∈ 𝓝 t := Filter.inter_mem hO
    ((hR.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  by_cases ht : t ∈ R
  · exact ⟨t, mem_of_mem_nhds hO, ht⟩
  · obtain ⟨y, hy, hne⟩ := (hT t).exists_mem_ne h
    exact ⟨y, hy.1, by_contra fun hyR => hy.2 ⟨hyR, hne⟩⟩

/-- A closed surface of Euler characteristic two is a sphere. -/
theorem nonempty_homeomorph_sphere_of_eulerCharacteristic {T : Type} [TopologicalSpace T]
    [T2Space T] [CompactSpace T] [ConnectedSpace T] (hT : ∀ t : T, IsPlanarAt t)
    (h : eulerCharacteristic T = 2) :
    Nonempty (T ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨_⟩ := exists_chartedSpace hT
  obtain ⟨b, k, hk⟩ := exists_closedType T
  cases b
  · have hN : IsNonorientableOfGenus T k := by simpa using hk
    have := hN.eulerCharacteristic_eq
    have := hN.1
    omega
  · have hO : IsOfType T k 0 0 := by simpa using hk
    have := hO.eulerCharacteristic_eq_of_compact.2
    obtain rfl : k = 0 := by push_cast at this; omega
    exact hO.nonempty_homeomorph_sphere

/-- **Curves that cut a surface to a planar one.**  The closed surface of genus `g` is planar off
`g` disjoint collared curves with connected complement. -/
theorem exists_isEmbedding_compl {S : Type} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {ι : Type} [Finite ι] (hι : Nat.card ι = g) {A : ι → Circle × ℝ → S}
    (hA : ∀ i, IsOpenEmbedding (A i))
    (hd : Pairwise fun i k => Disjoint (range (A i)) (range (A k))) {C : Set S}
    (hC : C = ⋃ i, A i '' (univ ×ˢ {0})) (hconn : IsConnected Cᶜ) :
    ∃ f : ↥Cᶜ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨⟨N, hN⟩, hχ⟩ := hS.eulerCharacteristic_eq_of_compact
  obtain ⟨T, _, j, _, _, hT, hj, hfin, hTχ⟩ :=
    exists_surgery hS.isPlanarAt_of_closed hN hA hd hC
  have : ConnectedSpace ↥Cᶜ := isConnected_iff_connectedSpace.1 hconn
  have : ConnectedSpace T := by
    have h := (isConnected_range hj.continuous).closure
    rw [(dense_of_compl_finite hT hfin).closure_eq] at h
    exact (connectedSpace_iff_univ).2 h
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_eulerCharacteristic hT (by
    rw [hTχ, hχ, hι]; push_cast; ring)
  exact ⟨_, e.isEmbedding.comp hj.isEmbedding⟩

/-- The pieces of a closed surface cut along collared curves, counted by points: if all pieces are
planar, then `n` curves leave at most `n + 1 - g` of them. -/
theorem exists_finset_of_planar {S : Type} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {ι : Type} [Finite ι] {A : ι → Circle × ℝ → S} (hA : ∀ i, IsOpenEmbedding (A i))
    (hd : Pairwise fun i k => Disjoint (range (A i)) (range (A k))) {C : Set S}
    (hC : C = ⋃ i, A i '' (univ ×ˢ {0}))
    (hpl : ∀ x ∈ Cᶜ, ∃ f : connectedComponentIn Cᶜ x →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) :
    ∃ W : Finset S, (∀ x ∉ C, ∃ w ∈ W, w ∈ connectedComponentIn Cᶜ x) ∧
      g + W.card ≤ Nat.card ι + 1 := by
  classical
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨⟨N, hN⟩, hχ⟩ := hS.eulerCharacteristic_eq_of_compact
  obtain ⟨T, _, j, _, _, hT, hj, hfin, hTχ⟩ :=
    exists_surgery hS.isPlanarAt_of_closed hN hA hd hC
  obtain ⟨_⟩ := exists_chartedSpace hT
  have := ChartedSpace.locallyConnectedSpace ℂ T
  have : Finite (ConnectedComponents T) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents T)
  let K : ConnectedComponents T → Set T := fun c => ConnectedComponents.mk ⁻¹' {c}
  have hKcl : ∀ c, IsClopen (K c) := fun c =>
    (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  have hKconn : ∀ c, IsConnected (K c) := fun c => by
    obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe c
    have h : K t = connectedComponent t := connectedComponents_preimage_singleton
    rw [h]
    exact isConnected_connectedComponent
  -- the part of a component that lies in the surface is connected
  have hQ : ∀ c, {y : K c | (y : T) ∉ range j}.Finite := fun c =>
    hfin.preimage Subtype.val_injective.injOn
  have hKpl : ∀ c (y : K c), IsPlanarAt y := fun c y =>
    (isPlanarAt_subtype_iff (hKcl c).isOpen).1 (hT y)
  have hpre : ∀ c, IsPreconnected ((fun x : ↥Cᶜ => (x : S)) '' (j ⁻¹' K c)) := by
    intro c
    have : ConnectedSpace (K c) := isConnected_iff_connectedSpace.1 (hKconn c)
    have h := (isPreconnected_compl_of_finite (hKpl c) (hQ c)).image _
      continuous_subtype_val.continuousOn
    have h' := h.preimage_of_isOpenMap hj.injective hj.isOpenMap (by
      rintro _ ⟨y, hy, rfl⟩
      exact not_not.1 hy)
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    convert h' using 1
    ext y
    exact ⟨fun hy => ⟨⟨j y, hy⟩, fun h => h ⟨y, rfl⟩, rfl⟩, fun ⟨z, _, hz⟩ => by
      rw [mem_preimage, ← hz]; exact z.2⟩
  have hrep : ∀ c, ∃ x : ↥Cᶜ, j x ∈ K c := fun c => by
    obtain ⟨t, ht, x, rfl⟩ := (dense_of_compl_finite hT hfin).inter_open_nonempty _
      (hKcl c).isOpen (hKconn c).nonempty
    exact ⟨x, ht⟩
  choose x hx using hrep
  -- the components are spheres
  have hsph : ∀ c, Nonempty (K c ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    intro c
    have : ConnectedSpace (K c) := isConnected_iff_connectedSpace.1 (hKconn c)
    have : CompactSpace (K c) := isCompact_iff_compactSpace.1 (hKcl c).isClosed.isCompact
    obtain ⟨f, hf⟩ := hpl (x c) (x c).2
    let r : ↥{y : K c | (y : T) ∉ range j}ᶜ → ↥Cᶜ := fun y =>
      hj.isEmbedding.toHomeomorph.symm ⟨y, not_not.1 y.2⟩
    have hr : ∀ y, j (r y) = y := fun y =>
      congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply ⟨y, not_not.1 y.2⟩)
    have hre : IsEmbedding r := hj.isEmbedding.toHomeomorph.symm.isEmbedding.comp
      ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ fun y => not_not.1 y.2)
    refine nonempty_homeomorph_sphere_of_compl_finite (hKpl c) (hQ c) ⟨_, hf.comp
      ((IsEmbedding.subtypeVal.comp hre).codRestrict _ fun y => ?_)⟩
    refine (hpre c).subset_connectedComponentIn ⟨_, hx c, rfl⟩ (by rintro _ ⟨z, -, rfl⟩; exact z.2)
      ⟨_, ?_, rfl⟩
    rw [mem_preimage, hr]
    exact y.1.2
  have hsum : eulerCharacteristic T = 2 * Fintype.card (ConnectedComponents T) := by
    obtain ⟨⟨M, hM⟩, hM2⟩ := (isOfType_of_homeomorph_standard
      (Homeomorph.setCongr standard_zero_eq_sphere.symm)).eulerCharacteristic_eq_of_compact
    rw [eulerCharacteristic_eq_sum_components fun c => hM.of_homeomorph (hsph c).some.symm,
      Finset.sum_congr rfl fun c _ => eulerCharacteristic_eq_of_homeomorph (hsph c).some, hM2]
    simp [mul_comm]
  refine ⟨Finset.univ.image fun c => (x c : S), fun y hy => ?_, ?_⟩
  · let c := ConnectedComponents.mk (j ⟨y, hy⟩)
    refine ⟨x c, Finset.mem_image_of_mem (fun c => (x c : S)) (Finset.mem_univ c), ?_⟩
    exact (hpre c).subset_connectedComponentIn ⟨⟨y, hy⟩, rfl, rfl⟩
      (by rintro _ ⟨z, -, rfl⟩; exact z.2) ⟨_, hx c, rfl⟩
  · have h1 := Finset.card_image_le (s := Finset.univ) (f := fun c => (x c : S))
    rw [Finset.card_univ] at h1
    rw [hTχ, hχ] at hsum
    push_cast at hsum
    omega

/-- Disjoint simple closed curves in the interior of an oriented surface are the middle curves of
disjoint open annuli. -/
theorem exists_collars_interior {S : Type*} [TopologicalSpace S] [T2Space S] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} [ChartedSpace H S]
    [IsManifold I ∞ S] (o : Manifold.Orientation I S) {ι : Type*} [Finite ι] {c : ι → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hci : ∀ i, c i ⊆ I.interior S)
    (hd : Pairwise (Disjoint on c)) :
    ∃ A : ι → Circle × ℝ → S, (∀ i, IsOpenEmbedding (A i)) ∧
      (Pairwise fun i k => Disjoint (range (A i)) (range (A k))) ∧
      ∀ i, A i '' (univ ×ˢ {0}) = c i := by
  obtain ⟨O, hO, hcO, hOO⟩ := MarkedSurface.exists_isOpen_pairwise_disjoint_of_isCompact
    (fun i => (hc i).isCompact) fun i k hik => hd hik
  have h : ∀ i, ∃ b : Circle × ℝ → S, IsOpenEmbedding b ∧ range b ⊆ O i ∧
      b '' (univ ×ˢ {0}) = c i := fun i => by
    let U : TopologicalSpace.Opens S := ⟨O i ∩ I.interior S,
      (hO i).inter (I.isOpen_interior (M := S) (n := ∞) (by simp))⟩
    have : BoundarylessManifold I U :=
      ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2.2⟩
    obtain ⟨γ, hγ, hγc⟩ := hc i
    have hγU : ∀ z, γ z ∈ U := fun z =>
      ⟨hcO i (hγc ▸ mem_range_self z), hci i (hγc ▸ mem_range_self z)⟩
    obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar (o.restrictOpens U)
      (γ₀ := ⟨fun z => ⟨γ z, hγU z⟩, hγ.continuous.subtype_mk _⟩) (hγ.codRestrict _ hγU)
    refine ⟨fun p => b p, U.isOpen.isOpenEmbedding_subtypeVal.comp hb, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact (b p).2.1
    · rw [← hγc, prod_singleton, image_image, image_univ]
      exact congrArg range (funext fun z => congrArg Subtype.val (hb0 z))
  choose A hA hAO hA0 using h
  exact ⟨A, hA, fun i k hik => (hOO i k hik).mono (hAO i) (hAO k), hA0⟩

/-- Disjoint simple closed curves of a closed surface are the middle curves of disjoint open
annuli. -/
theorem exists_collars {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {ι : Type*} [Finite ι] {c : ι → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) :
    ∃ A : ι → Circle × ℝ → S, (∀ i, IsOpenEmbedding (A i)) ∧
      (Pairwise fun i k => Disjoint (range (A i)) (range (A k))) ∧
      ∀ i, A i '' (univ ×ˢ {0}) = c i := by
  obtain ⟨e⟩ := (hS.homeomorph_standard_of_isPlanarAt hS.isPlanarAt_of_closed).2
  obtain ⟨A, hA, hAd, hAc⟩ := exists_collars_interior (standardOrientation g)
    (fun i => (hc i).image e.isEmbedding) (fun i x _ => BoundarylessManifold.isInteriorPoint)
    fun i k hik => (disjoint_image_iff e.injective).2 (hd hik)
  refine ⟨fun i => e.symm ∘ A i, fun i => e.symm.isOpenEmbedding.comp (hA i), fun i k hik => ?_,
    fun i => ?_⟩
  · simp only [range_comp]
    exact (disjoint_image_iff e.symm.injective).2 (hAd hik)
  · exact (image_comp _ _ _).trans ((congrArg _ (hAc i)).trans (e.toEquiv.symm_image_image _))

/-- The closed surface `S` as the standard surface, with annuli round given disjoint curves. -/
theorem exists_homeomorph_collars {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {ι : Type*} [Finite ι] {c : ι → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) :
    ∃ (e : S ≃ₜ standard g) (A : ι → Circle × ℝ → standard g), (∀ i, IsOpenEmbedding (A i)) ∧
      (Pairwise fun i k => Disjoint (range (A i)) (range (A k))) ∧
      e '' (⋃ i, c i)ᶜ = (⋃ i, A i '' (univ ×ˢ {0}))ᶜ := by
  obtain ⟨e⟩ := (hS.homeomorph_standard_of_isPlanarAt hS.isPlanarAt_of_closed).2
  obtain ⟨A, hA, hAd, hAc⟩ := exists_collars hS hc hd
  refine ⟨e, fun i => e ∘ A i, fun i => e.isOpenEmbedding.comp (hA i), fun i k hik => ?_, ?_⟩
  · simp only [range_comp]
    exact (disjoint_image_iff e.injective).2 (hAd hik)
  · rw [e.image_compl, image_iUnion]
    simp only [image_comp, hAc]

/-- **A cut system leaves a planar surface.**  The closed surface of genus `g` embeds in the
sphere off `g` disjoint simple closed curves with connected complement. -/
theorem exists_isEmbedding_compl_iUnion {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) {c : Fin g → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) (hconn : IsConnected (⋃ i, c i)ᶜ) :
    ∃ f : ↥(⋃ i, c i)ᶜ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  obtain ⟨e, A, hA, hAd, hU⟩ := exists_homeomorph_collars hS hc hd
  obtain ⟨f, hf⟩ := exists_isEmbedding_compl (isOfType_of_homeomorph_standard (Homeomorph.refl _))
    (Nat.card_fin g) hA hAd rfl (hU ▸ hconn.image e e.continuous.continuousOn)
  exact ⟨_, hf.comp ((e.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ fun x =>
    hU ▸ mem_image_of_mem e x.2)⟩

/-- **Curves with planar pieces contain a cut system.**  If disjoint simple closed curves cut the
closed surface of genus `g` into pieces that embed in the sphere, then some `g` of them have
connected complement. -/
theorem exists_isConnected_compl_of_planar {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) {ι : Type} [Fintype ι] {c : ι → Set S}
    (hc : ∀ i, IsSimpleClosedCurve (c i)) (hd : Pairwise (Disjoint on c))
    (hpl : ∀ x ∈ (⋃ i, c i)ᶜ, ∃ f : connectedComponentIn (⋃ i, c i)ᶜ x →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) :
    ∃ T : Finset ι, T.card = g ∧ IsConnected (⋃ i ∈ T, c i)ᶜ := by
  classical
  obtain ⟨e, A, hA, hAd, hU⟩ := exists_homeomorph_collars hS hc hd
  obtain ⟨W, hW, hcard⟩ := exists_finset_of_planar
    (isOfType_of_homeomorph_standard (Homeomorph.refl _)) hA hAd rfl fun y hy => by
      rw [← hU] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨f, hf⟩ := hpl x hx
      rw [← hU, ← e.image_connectedComponentIn hx]
      exact ⟨_, hf.comp (e.image _).symm.isEmbedding⟩
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  have hpt := hS.isPlanarAt_of_closed
  obtain ⟨_⟩ := exists_chartedSpace hpt
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have hcl : ∀ i, IsClosed (c i) := fun i => by
    obtain ⟨γ, hγ, h⟩ := hc i
    exact h ▸ (isCompact_range hγ.continuous).isClosed
  have hdense : ∀ i, Dense (c i)ᶜ := fun i => by
    obtain ⟨γ, hγ, h⟩ := hc i
    rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
    intro x hx
    exact (hpt x).not_subset_range (isOpen_interior.mem_nhds hx) hγ (h ▸ interior_subset)
  obtain ⟨T, hT, hTc⟩ := FloerAnalysis.exists_subfamily_isPreconnected_compl hcl hdense hd
    (W := W.image e.symm) (m := g) (fun x hx => by
      obtain ⟨w, hw, hwx⟩ := hW (e x) (by
        rw [← mem_compl_iff, ← hU]
        exact mem_image_of_mem e hx)
      rw [← hU, ← e.image_connectedComponentIn hx] at hwx
      obtain ⟨y, hy, rfl⟩ := hwx
      exact ⟨y, Finset.mem_image.2 ⟨_, hw, e.symm_apply_apply y⟩, hy⟩)
    (by
      have := Finset.card_image_le (s := W) (f := e.symm)
      rw [Nat.card_eq_fintype_card] at hcard
      omega)
  exact ⟨T, hT, (FloerAnalysis.dense_biUnion_compl hcl hdense T).nonempty, hTc⟩

/-- Simple closed curves in disjoint annuli whose complement is connected lie in different isotopy
classes. -/
theorem curveClass_injective_of_collars {S : Type*} [TopologicalSpace S] [T2Space S] {ι : Type*}
    {c : ι → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i)) (hconn : IsPreconnected (⋃ i, c i)ᶜ)
    {A : ι → Circle × ℝ → S} (hA : ∀ i, IsOpenEmbedding (A i))
    (hAd : Pairwise fun i k => Disjoint (range (A i)) (range (A k)))
    (hAc : ∀ i, A i '' (univ ×ˢ {0}) = c i) : Injective fun i => CurveClass.mk (c i) (hc i) := by
  intro i k h
  by_contra hik
  refine not_isotopic_of_isPreconnected_compl (hA i) (fun p => ?_) (subset_iUnion c k) ?_ hconn
    (hAc i ▸ CurveClass.mk_eq_mk_iff.1 h)
  · rw [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rw [← hAc j] at hj
      obtain ⟨q, ⟨-, hq⟩, hqp⟩ := hj
      obtain rfl : j = i := by_contra fun hji =>
        disjoint_left.1 (hAd hji) (mem_range_self q) ⟨p, hqp.symm⟩
      exact (hA j).injective hqp ▸ hq
    · exact fun hp => ⟨i, hAc i ▸ ⟨p, ⟨mem_univ _, hp⟩, rfl⟩⟩
  · rw [← hAc k]
    exact (hAd hik).mono (image_subset_range _ _) (image_subset_range _ _)

/-- Disjoint simple closed curves of a closed surface whose complement is connected lie in
different isotopy classes. -/
theorem curveClass_injective {S : Type*} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0)
    {ι : Type*} [Finite ι] {c : ι → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) (hconn : IsPreconnected (⋃ i, c i)ᶜ) :
    Injective fun i => CurveClass.mk (c i) (hc i) := by
  have := hS.t2Space
  obtain ⟨A, hA, hAd, hAc⟩ := exists_collars hS hc hd
  exact curveClass_injective_of_collars hc hconn hA hAd hAc

/-- Two simple closed curves of a closed surface that cross once have intersection number one, and
lie in different isotopy classes. -/
theorem geometricIntersection_eq_one_of_crossOnce {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) {a b : Set S} (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b)
    (h : CrossOnce a b) :
    geometricIntersection a b = 1 ∧ CurveClass.mk a ha ≠ CurveClass.mk b hb := by
  have := hS.t2Space
  obtain ⟨A, hA, -, hAc⟩ := exists_collars hS (ι := Unit) (fun _ => hb) fun _ _ h => (h rfl).elim
  have hAb := hAc ()
  refine ⟨le_antisymm (geometricIntersection_le_one_of_crossOnce h) ?_, fun e => ?_⟩
  · rw [← hAb]
    exact one_le_geometricIntersection_of_crossOnce (hA ()) ha (hAb ▸ h)
  · exact not_isotopic_of_crossOnce (hA ()) (hAb ▸ h) (hAb ▸ (CurveClass.mk_eq_mk_iff.1 e).symm)

end FurtherTheory.CurveSurgery
