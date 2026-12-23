/-
Curve systems of a surface with boundary that are homotopic curve by curve are isotopic.
-/
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.Multicurve
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.NullCurve
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.OpenModel
import Canon.Surface.SmoothMulticurve

/-!
# Curve systems of a surface with boundary

Curve systems of an oriented surface, possibly with boundary and not compact, are smoothly isotopic
when their curves are homotopic one by one and none is null-homotopic.  The components of a smooth
multicurve are not null-homotopic.

## Main results

* `FurtherProofs.CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic`
* `FurtherProofs.CurveIsotopy.not_nullHomotopic`
-/

noncomputable section

open Set Function Metric Topology Surface Canon
open scoped Manifold ContDiff

namespace FurtherProofs.CurveIsotopy

/-- A connected set that meets one of finitely many disjoint closed sets covering it lies in it. -/
theorem subset_of_subset_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι] {A : Set X}
    (hA : IsPreconnected A) {B : ι → Set X} (hB : ∀ j, IsClosed (B j))
    (hd : Pairwise (Disjoint on B)) (hAB : A ⊆ ⋃ j, B j) {x : X} (hx : x ∈ A) {j : ι}
    (hj : x ∈ B j) : A ⊆ B j := by
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hA (B j) (⋃ k ∈ ({j}ᶜ : Set ι), B k)
    (hB j) ((toFinite _).isClosed_biUnion fun k _ => hB k) (fun y hy => ?_) ?_).resolve_right
    fun h => ?_
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hAB hy)
    rcases eq_or_ne k j with rfl | hkj
    exacts [.inl hk, .inr (mem_iUnion₂.2 ⟨k, hkj, hk⟩)]
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨k, hkj, hk⟩ := mem_iUnion₂.1 hy.2.2
    exact disjoint_left.1 (hd hkj) hk hy.2.1
  · obtain ⟨k, hkj, hk⟩ := mem_iUnion₂.1 (h hx)
    exact disjoint_left.1 (hd hkj) hk hj

/-- A non-zero linear map from the line is injective. -/
theorem injective_of_ne_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    {L : ℝ →L[ℝ] E} (h : L ≠ 0) : Injective L :=
  (injective_iff_map_eq_zero L).2 fun s hs => by_contra fun h0 =>
    h (ContinuousLinearMap.ext_ring (by
      rw [← inv_mul_cancel₀ h0, ← smul_eq_mul, map_smul, hs, smul_zero]
      rfl))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The curves of a curve system. -/
theorem exists_simpleClosedCurve {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (i : Fin n) :
    ∃ c : SimpleClosedCurve (𝓡∂ 2) S, c.toFun = γ i :=
  ⟨⟨γ i, hγ.contMDiff i, hγ.periodic i, fun s t h => (hγ.eq_imp i i s t h).2, fun t h =>
    hγ.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h)⟩, rfl⟩

variable [T2Space S]

/-- A closed curve on the boundary of a smooth disc is null-homotopic. -/
theorem exists_loopHomotopic_const {C : Set S} (hC : BoundsSmoothDisk C) {γ : ℝ → S}
    (hγ : Continuous γ) (hp : Periodic γ 1) (hm : ∀ t, γ t ∈ C) :
    ∃ x, LoopHomotopic γ fun _ => x := by
  obtain ⟨e, -, -, hb, rfl⟩ := hC
  choose v hv hvγ using hm
  have hve : ∀ t, v t = e (γ t) := fun t => by
    rw [← hvγ, e.right_inv (hb (sphere_subset_closedBall (hv t)))]
  have hvc : Continuous v := by
    rw [funext hve]
    exact e.continuousOn.comp_continuous hγ fun t =>
      hvγ t ▸ e.map_target (hb (sphere_subset_closedBall (hv t)))
  let r : ℝ → ℝ := fun u => max 0 (min 1 (1 - u))
  have hr0 : ∀ u, 0 ≤ r u := fun u => le_max_left _ _
  have hr1 : ∀ u, r u ≤ 1 := fun u => max_le zero_le_one (min_le_left _ _)
  refine ⟨e.symm 0, fun q => e.symm (r q.1 • v q.2), e.continuousOn_symm.comp_continuous
    (by fun_prop) fun q => hb ?_, fun t => by simp [r, hvγ], fun t => by simp [r],
    fun u t => by simp only [hve, hp t]⟩
  rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 (hv _), mul_one,
    Real.norm_of_nonneg (hr0 _)]
  exact hr1 _

/-- The curves of a curve system sweep out smooth simple closed curves. -/
theorem isSmoothSimpleClosedCurve {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (i : Fin n) :
    IsSmoothSimpleClosedCurve (range (γ i)) :=
  ⟨γ i, hγ.contMDiff i, hγ.periodic i,
    fun t => injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 2)) (hγ.mfderiv_ne_zero i t),
    fun t t' h => (hγ.eq_imp i i t t' h).2, hγ.isInteriorPoint i, rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- The curves of a curve system are pairwise disjoint. -/
theorem pairwise_disjoint_range {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) :
    Pairwise (Disjoint on fun i => range (γ i)) := fun i j hij => disjoint_left.2 (by
  rintro x ⟨t, rfl⟩ ⟨t', ht'⟩
  exact hij (hγ.eq_imp i j t t' ht'.symm).1)

/-- A homotopy between curves in the interior can be made to stay in a compact set of interior
points. -/
theorem exists_interior_homotopy {α β : ℝ → S} (h : LoopHomotopic α β) {L : Set S}
    (hL : IsClosed L) (hLi : L ⊆ (𝓡∂ 2).interior S) :
    ∃ (p : S → S) (K : Set S) (η : ℝ × ℝ → S), Continuous p ∧ (∀ x ∈ L, p x = x) ∧ IsCompact K ∧
      K ⊆ (𝓡∂ 2).interior S ∧ Continuous η ∧ (∀ t, η (0, t) = p (α t)) ∧
      (∀ t, η (1, t) = p (β t)) ∧ (∀ u t, η (u, t + 1) = η (u, t)) ∧ ∀ q, η q ∈ K := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  have hI : IsCompact (H '' (Icc 0 1 ×ˢ Icc 0 1)) := (isCompact_Icc.prod isCompact_Icc).image hH
  obtain ⟨φ, hφ, -, hfix, -, -, hK⟩ := Manifold.exists_interiorPush_fixing (I := 𝓡∂ 2) hL hLi hI
  have hφ1 : Continuous fun x => φ (1, x) := hφ.comp (continuous_const.prodMk continuous_id)
  let r : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hr : ∀ u, r u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hrc : Continuous fun q : ℝ × ℝ => (r q.1, q.2) := by fun_prop
  refine ⟨fun x => φ (1, x), (fun x => φ (1, x)) '' (H '' (Icc 0 1 ×ˢ Icc 0 1)),
    fun q => φ (1, H (r q.1, q.2)), hφ1, fun x hx => hfix 1 x hx, hI.image hφ1, ?_,
    hφ1.comp (hH.comp hrc), fun t => by simp [r, h0], fun t => by simp [r, h1],
    fun u t => by simp only [hp], fun q => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hK x hx
  · have hper : Periodic (fun t => H (r q.1, t)) 1 := hp _
    obtain ⟨t, ht, hqt⟩ := hper.exists_mem_Ico₀ one_pos q.2
    exact ⟨_, ⟨(_, t), ⟨hr _, ht.1, ht.2.le⟩, hqt.symm⟩, rfl⟩

/-- An isotopy with compact support carries a set to a smoothly isotopic one. -/
theorem smoothIsotopic_image {h : S → S} {U : Set S} (hh : IsIsotopicToIdIn (𝓡∂ 2) U h)
    (C : Set S) : SmoothIsotopic C (h '' C) := by
  obtain ⟨Φ, hΦ, hΦ', h0, rfl, -⟩ := hh
  exact ⟨{
    toFun := fun q => (q.1, Φ q.1 q.2)
    invFun := fun q => (q.1, (Φ q.1).symm q.2)
    left_inv := fun q => by simp
    right_inv := fun q => by simp
    contMDiff_toFun := contMDiff_fst.prodMk hΦ
    contMDiff_invFun := contMDiff_fst.prodMk hΦ' }, fun q => rfl, fun p => Prod.ext rfl (h0 p), rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- The curves of a curve system are compact. -/
theorem isCompact_range_curve {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (i : Fin n) :
    IsCompact (range (γ i)) :=
  (hγ.periodic i).compact_of_continuous one_ne_zero (hγ.contMDiff i).continuous

/-- **Homotopic curve systems are isotopic.**  Two curve systems with the same number of curves
which are freely homotopic curve by curve, no curve of the first being freely homotopic to a
constant curve: both sweep out smooth multicurves, and the two multicurves are smoothly isotopic. -/
theorem smoothIsotopic_of_forall_not_loopHomotopic (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ}
    {γ γ' : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ')
    (hnull : ∀ i x, ¬ LoopHomotopic (γ i) fun _ => x) (hH : ∀ i, LoopHomotopic (γ i) (γ' i)) :
    IsSmoothMulticurve (⋃ i, range (γ' i)) ∧
      SmoothIsotopic (⋃ i, range (γ i)) (⋃ i, range (γ' i)) := by
  refine ⟨⟨n, fun i => range (γ' i), fun i => ⟨isSmoothSimpleClosedCurve hγ' i, fun hd => ?_⟩,
    pairwise_disjoint_range hγ', rfl⟩, ?_⟩
  · obtain ⟨x, hx⟩ := exists_loopHomotopic_const hd (hγ'.contMDiff i).continuous (hγ'.periodic i)
      fun t => mem_range_self t
    exact hnull i x ((hH i).trans hx)
  -- the homotopies stay in the interior
  have hL : IsClosed (⋃ i, range (γ i) ∪ range (γ' i)) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range_curve hγ i).isClosed.union (isCompact_range_curve hγ' i).isClosed
  have hmem : ∀ i t, γ i t ∈ ⋃ i, range (γ i) ∪ range (γ' i) := fun i t =>
    mem_iUnion.2 ⟨i, .inl ⟨t, rfl⟩⟩
  have hmem' : ∀ i t, γ' i t ∈ ⋃ i, range (γ i) ∪ range (γ' i) := fun i t =>
    mem_iUnion.2 ⟨i, .inr ⟨t, rfl⟩⟩
  choose p K η hp hpL hK hKi hη h0 h1 hper hηK using fun i =>
    exists_interior_homotopy (hH i) hL (iUnion_subset fun i => union_subset
      (range_subset_iff.2 (hγ.isInteriorPoint i)) (range_subset_iff.2 (hγ'.isInteriorPoint i)))
  have h0' : ∀ i t, η i (0, t) = γ i t := fun i t => (h0 i t).trans (hpL i _ (hmem i t))
  have h1' : ∀ i t, η i (1, t) = γ' i t := fun i t => (h1 i t).trans (hpL i _ (hmem' i t))
  -- an open piece with all the homotopies
  obtain ⟨F, _, _, _, _, _, oF, f, hf, hi, hKf⟩ := exists_openModel finrank_euclideanSpace_fin o
    (isCompact_iUnion hK) fun x hx => by
      obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      exact hKi i hx
  have hηf : ∀ i q, η i q ∈ range f := fun i q => hKf (mem_iUnion.2 ⟨i, hηK i q⟩)
  have hlift : ∀ {δ : Fin n → ℝ → S}, IsCurveSystem δ → (∀ i t, δ i t ∈ range f) →
      ∀ i, ∃ x : SimpleClosedCurve (𝓡 2) F, ∀ t, f (x t) = δ i t := fun hδ hr i => by
    obtain ⟨c, hc⟩ := exists_simpleClosedCurve hδ i
    obtain ⟨x, hx⟩ := exists_lift_curve hf hi c (range_subset_iff.2 fun t => hc ▸ hr i t)
    exact ⟨x, fun t => (hx t).trans (congrFun hc t)⟩
  choose x hx using hlift hγ fun i t => h0' i t ▸ hηf i _
  choose y hy using hlift hγ' fun i t => h1' i t ▸ hηf i _
  have hdis : ∀ {δ : Fin n → ℝ → S} {z : Fin n → SimpleClosedCurve (𝓡 2) F}, IsCurveSystem δ →
      (∀ i t, f (z i t) = δ i t) → Pairwise fun i j => Disjoint (z i).range (z j).range :=
    fun hδ hz i j hij => disjoint_left.2 (by
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact hij (hδ.eq_imp i j s t (by rw [← hz, ← hz]; exact congrArg f ht.symm)).1)
  obtain ⟨h, hh, him⟩ := exists_isotopy_iUnion oF (hdis hγ hx) (hdis hγ' hy)
    (fun i => ⟨1, .inl rfl, loopHomotopic_lift hf hi (hη i) (fun t => (h0' i t).trans (hx i t).symm)
      (fun t => (h1' i t).trans (by rw [one_mul]; exact (hy i t).symm)) (hper i) (hηf i)⟩)
    fun i z hz => hnull i (f z) (by
      rw [show γ i = f ∘ (x i).toFun from funext fun t => (hx i t).symm]
      exact hz.comp hf.contMDiff.continuous)
  obtain ⟨k, hk, hkf⟩ := exists_isotopy_of_injective hf hi hh
  have hr : ∀ {δ : Fin n → ℝ → S} {z : Fin n → SimpleClosedCurve (𝓡 2) F},
      (∀ i t, f (z i t) = δ i t) → f '' (⋃ i, (z i).range) = ⋃ i, range (δ i) := fun hz => by
    rw [image_iUnion]
    exact iUnion_congr fun i => (range_comp f _).symm.trans (congrArg range (funext (hz i)))
  have hkγ : k '' (⋃ i, range (γ i)) = ⋃ i, range (γ' i) := by
    rw [← hr hx, ← hr hy, ← him, ← image_comp, ← image_comp]
    exact image_congr fun z _ => hkf z
  exact hkγ ▸ smoothIsotopic_image hk _

/-- **A component of a smooth multicurve is not null-homotopic.** -/
theorem not_nullHomotopic (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) (hC : IsSmoothMulticurve (⋃ i, range (γ i))) (i : Fin n) (x : S) :
    ¬ LoopHomotopic (γ i) fun _ => x := by
  intro h
  have hint : range (γ i) ⊆ (𝓡∂ 2).interior S := range_subset_iff.2 (hγ.isInteriorPoint i)
  obtain ⟨p, K, η, hp, hpL, hK, hKi, hη, h0, h1, hper, hηK⟩ :=
    exists_interior_homotopy h (isCompact_range_curve hγ i).isClosed hint
  have h0' : ∀ t, η (0, t) = γ i t := fun t => (h0 t).trans (hpL _ ⟨t, rfl⟩)
  obtain ⟨F, _, _, _, _, _, -, f, hf, hi, hKf⟩ := exists_openModel finrank_euclideanSpace_fin o hK
    hKi
  obtain ⟨c, hc⟩ := exists_simpleClosedCurve hγ i
  obtain ⟨a, ha⟩ := exists_lift_curve hf hi c (range_subset_iff.2 fun t => hKf (by
    rw [hc, ← h0']
    exact hηK _))
  obtain ⟨z, hz⟩ := hKf (h1 0 ▸ hηK (1, 0))
  obtain ⟨Ψ, hb, hΨ, hΨ', hs⟩ := exists_planeChart_of_null (loopHomotopic_lift hf hi hη
    (fun t => (h0' t).trans (by rw [ha, hc])) (β := fun _ => z) (fun t => (h1 t).trans hz.symm)
    hper fun q => hKf (hηK q))
  -- the curve bounds a smooth disc, so it is not a component
  obtain ⟨m, C, hC, hCd, hCe⟩ := hC
  have hcc : ∀ j, IsClosed (C j) ∧ IsPreconnected (C j) := fun j => by
    obtain ⟨δ, hδ, hδp, -, -, -, hδC⟩ := (hC j).1
    exact hδC ▸ ⟨(Periodic.compact_of_continuous hδp one_ne_zero hδ.continuous).isClosed,
      isPreconnected_range hδ.continuous⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hCe.subset (mem_iUnion.2 ⟨i, mem_range_self 0⟩))
  have hij : C j = range (γ i) := Subset.antisymm
    (subset_of_subset_iUnion (hcc j).2 (fun i => (isCompact_range_curve hγ i).isClosed)
      (pairwise_disjoint_range hγ) ((subset_iUnion C j).trans hCe.ge) hj (mem_range_self 0))
    (subset_of_subset_iUnion (isPreconnected_range (hγ.contMDiff i).continuous)
      (fun j => (hcc j).1) hCd ((subset_iUnion _ i).trans hCe.le) (mem_range_self 0) hj)
  refine (hC j).2 (hij ▸ ?_)
  have : Nonempty F := ⟨z⟩
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let Ψ' : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ F ∞ :=
    ⟨Ψ.toPartialEquiv, Ψ.open_source, Ψ.open_target, hΨ, hΨ'⟩
  let E := L.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph.trans
    (Ψ'.trans (IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (I := 𝓡 2) (J := 𝓡∂ 2) (n := ∞)
      (f := f) (U := univ) (fun x => hf x) hi.injOn isOpen_univ))
  refine ⟨E.symm.toOpenPartialHomeomorph, E.symm.contMDiffOn, E.contMDiffOn, fun v hv => ?_, ?_⟩
  · have hLv : L v ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, L.norm_map]
      exact mem_closedBall_zero_iff.1 hv
    exact ⟨trivial, hb hLv, trivial⟩
  · show range (γ i) = (fun v => f (Ψ (L v))) '' sphere 0 1
    rw [show (fun v => f (Ψ (L v))) = f ∘ Ψ ∘ L from rfl, image_comp, image_comp, L.image_sphere,
      map_zero, hs, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext fun t => by rw [comp_apply, ha, hc])

end FurtherProofs.CurveIsotopy
