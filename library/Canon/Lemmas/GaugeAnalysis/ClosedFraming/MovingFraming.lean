/-
Operators with a moving Hessian on the sections of the orientations.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingSectionTransfer
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameOrders
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingScale
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrientationFredholm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SymmetricWindow

/-!
# Moving equations on the sections of the orientations

An operator which the fields carry to a moving equation, along frames that rest early and late,
with exponential limits of its term, has finite kernel and cokernel on the sections of the
orientations where the ends have gaps of weights beside zero.  Where they have gaps around zero,
every bounded right hand side has a bounded solution and no decaying section is in the kernel, it
is bijective there.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_finite_orientation`: finiteness.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.mem_sections_of_eq_zero`,
  `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.exists_eq_orientation`: the kernel decays
  and the operator is onto.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.bijective_orientation`: bijectivity.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open Real (exp)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {a : ℝ} (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {D : PairPath M → PairPath M} (hD : IsMovingOperator e F K D)
  (hK : IsZeroOrderPath isConnection_trivial K B)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C : ℝ} (hκ : 0 < κ)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))

include hF hFl hFr in
omit [ConnectedSpace M] in
/-- The orders of a moving Hessian whose frames rest early and late. -/
theorem exists_movingOrders : ∃ As : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion
    (PairFields e), (∀ k t u, As k t ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).embed (k + 1) u) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed k
        (-frameHessian e (F t) u)) ∧ ∀ k j, IsBddSmooth j (As k) := by
  have hl : ∀ t, t ≤ -|a| → F t = F (-|a|) := fun t ht => by
    rw [hFl t (by linarith [le_abs_self a]), hFl (-|a|) (by linarith [le_abs_self a])]
  have hr : ∀ t, |a| ≤ t → F t = F |a| := fun t ht => by
    rw [hFr t ((le_abs_self a).trans ht), hFr |a| (le_abs_self a)]
  obtain ⟨As, h1, h2, -⟩ := exists_orderPaths (e := e) F hF (a := |a|) fun t => by
    rcases le_total t (-|a|) with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h), hl t h]
    rcases le_total |a| t with h' | h'
    · rw [min_eq_left h', max_eq_right (neg_le_self (abs_nonneg a)), hr t h']
    · rw [min_eq_right h', max_eq_right h]
  exact ⟨As, h1, h2⟩

include hF hFl hFr hD hK hκ hKp hKm

omit hκ in
/-- The kernel on the sections of the orientations has finite dimension. -/
theorem IsMovingOperator.exists_kernel_orientation {γ : ℝ} (hγκ : γ ≤ κ)
    (hp : IsEndGap toCompletion (movingHessian e F a)
      (Bp - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)
    (hm : IsEndGap toCompletion (movingHessian e F (-a))
      (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)
    : ∃ N : Submodule ℝ (PairPath M), FiniteDimensional ℝ N ∧
      ∀ u ∈ orientationSubmodule e, D u = 0 → u ∈ N := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
  have hγ : 0 < γ := hp.pos
  have hAp : ∀ t, a ≤ t → movingHessian e F t = movingHessian e F a := fun t ht => by
    rw [movingHessian, movingHessian, hFr t ht]
  have hAm : ∀ t, t ≤ -a → movingHessian e F t = movingHessian e F (-a) := fun t ht => by
    rw [movingHessian, movingHessian, hFl t ht]
  have hwin : ∀ t₀ ∈ Icc (-a) a, ∃ η > 0, ∃ (A' : ℝ → PairFields e →ₗ[ℝ] Completion (PairFields e))
      (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (G : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))),
      IsPathOperator toCompletion A' B' G ∧ ∀ t, |t - t₀| < η → movingHessian e F t = A' t :=
    fun t₀ _ => exists_window_movingHessian F hF t₀
  have hsm := orientationSubmodule_le_smoothPaths (e := e)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : orientationSubmodule e →ₗ[ℝ] ℝ → Completion (PairFields e),
      ∀ u, Φ u = fun t => (pathPairFields e F ⟨u, hsm u.2⟩ t : Completion (PairFields e)) :=
    ⟨(toCompletion : PairFields e →ₗ[ℝ] _).compLeft ℝ ∘ₗ pathPairFields e F ∘ₗ
      Submodule.inclusion hsm, fun _ => rfl⟩
  have hΦinj : Function.Injective Φ := fun u v h => Submodule.inclusion_injective hsm
    (injective_pathPairFields (e := e) (F := F) (funext fun t => Completion.coe_injective _
      (congrFun (((hΦ u).symm.trans h).trans (hΦ v)) t)))
  have hmem : ∀ u : orientationSubmodule e, ∃ r > 0, ∀ η > 0,
      IsBddPairPath e fun t => exp (weightExponent η r t) • (u : PairPath M) t := fun u => by
    rw [← mem_orientationSections_iff, ← coe_orientationSubmodule]
    exact u.2
  have hΦw : ∀ u : orientationSubmodule e, ∃ r > 0, ∀ η > 0,
      Φ u ∈ weightedBounded (weightExponent η r) := fun u => by
    obtain ⟨r, hr, h⟩ := hmem u
    refine ⟨r, hr, fun η hη => ?_⟩
    rw [hΦ]
    exact coe_pathPairFields_mem_weightedBounded hF hFl hFr (u := ⟨u, hsm u.2⟩) (h η hη)
  have hΦP : ∀ u, Φ u ∈ slowBounded (weightExponent γ γ) γ := fun u => by
    obtain ⟨r, hr, h⟩ := hΦw u
    exact mem_slowBounded_weightExponent hγ (by linarith) (by linarith) (h γ hγ)
  obtain ⟨W, hW, hWmem⟩ := exists_finiteDimensional_slow_path hAp hAm B.continuous hKp hKm hp hm
    hγκ (hwin := hwin)
  have : FiniteDimensional ℝ (W.comap Φ) :=
    FiniteDimensional.of_injective ((Φ ∘ₗ (W.comap Φ).subtype).codRestrict W fun u => u.2)
      fun u v h => Subtype.ext (hΦinj (congrArg Subtype.val h))
  refine ⟨(W.comap Φ).map (orientationSubmodule e).subtype, inferInstance,
    fun u hu h0 => ⟨⟨u, hu⟩, hWmem _ (hΦP ⟨u, hu⟩) ?_, rfl⟩⟩
  obtain ⟨r, -, h⟩ := hmem ⟨u, hu⟩
  obtain ⟨w, hw, -, hweak⟩ :=
    hD.exists_value hF hFl hFr hAs hAj hK (u := ⟨u, hsm hu⟩) (h 1 one_pos)
  rw [show w = 0 from Subtype.ext (hw.symm.trans h0)] at hweak
  simp only [map_zero, Pi.zero_apply, Completion.coe_zero] at hweak
  rw [hΦ]
  exact hweak

omit hκ in
/-- The range on the sections of the orientations has a complement of finite dimension. -/
theorem IsMovingOperator.exists_complement_orientation {γ : ℝ} (hγκ : γ ≤ κ)
    (hp : IsEndGap toCompletion (movingHessian e F a)
      (Bp - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)
    (hm : IsEndGap toCompletion (movingHessian e F (-a))
      (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)
    : ∃ V : Submodule ℝ (PairPath M), FiniteDimensional ℝ V ∧ V ≤ orientationSubmodule e ∧
      ∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e, f - D u ∈ V := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
  have heig := fun s => exists_eigenScale_movingHessian (e := e) F s
  have hγ : 0 < γ := hp.pos
  have hAp : ∀ t, a ≤ t → movingHessian e F t = movingHessian e F a := fun t ht => by
    rw [movingHessian, movingHessian, hFr t ht]
  have hAm : ∀ t, t ≤ -a → movingHessian e F t = movingHessian e F (-a) := fun t ht => by
    rw [movingHessian, movingHessian, hFl t ht]
  have hwin : ∀ t₀ ∈ Icc (-a) a, ∃ η > 0, ∃ (A' : ℝ → PairFields e →ₗ[ℝ] Completion (PairFields e))
      (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (G : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))),
      IsPathOperator toCompletion A' B' G ∧ ∀ t, |t - t₀| < η → movingHessian e F t = A' t :=
    fun t₀ _ => exists_window_movingHessian F hF t₀
  have hsm := orientationSubmodule_le_smoothPaths (e := e)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : orientationSubmodule e →ₗ[ℝ] ℝ → Completion (PairFields e),
      ∀ u, Φ u = fun t => (pathPairFields e F ⟨u, hsm u.2⟩ t : Completion (PairFields e)) :=
    ⟨(toCompletion : PairFields e →ₗ[ℝ] _).compLeft ℝ ∘ₗ pathPairFields e F ∘ₗ
      Submodule.inclusion hsm, fun _ => rfl⟩
  have hΦinj : Function.Injective Φ := fun u v h => Submodule.inclusion_injective hsm
    (injective_pathPairFields (e := e) (F := F) (funext fun t => Completion.coe_injective _
      (congrFun (((hΦ u).symm.trans h).trans (hΦ v)) t)))
  have hmem : ∀ u : orientationSubmodule e, ∃ r > 0, ∀ η > 0,
      IsBddPairPath e fun t => exp (weightExponent η r t) • (u : PairPath M) t := fun u => by
    rw [← mem_orientationSections_iff, ← coe_orientationSubmodule]
    exact u.2
  have hΦw : ∀ u : orientationSubmodule e, ∃ r > 0, ∀ η > 0,
      Φ u ∈ weightedBounded (weightExponent η r) := fun u => by
    obtain ⟨r, hr, h⟩ := hmem u
    refine ⟨r, hr, fun η hη => ?_⟩
    rw [hΦ]
    exact coe_pathPairFields_mem_weightedBounded hF hFl hFr (u := ⟨u, hsm u.2⟩) (h η hη)
  have hΦP : ∀ u, Φ u ∈ slowBounded (weightExponent γ γ) γ := fun u => by
    obtain ⟨r, hr, h⟩ := hΦw u
    exact mem_slowBounded_weightExponent hγ (by linarith) (by linarith) (h γ hγ)
  obtain ⟨n, z, hz, hsolve⟩ := exists_slowComplement_path hAp hAm B.continuous hKp hKm hp hm
    hγκ (hwin := hwin) (T₀ := LinearMap.range Φ)
    (by rintro _ ⟨u, rfl⟩; exact hΦP u)
  choose w hw using hz
  refine ⟨Submodule.span ℝ (range fun k => (w k : PairPath M)),
    FiniteDimensional.span_of_finite ℝ (finite_range _),
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact (w k).2), fun f hf => ?_⟩
  obtain ⟨c, x, hxs, hxw⟩ := hsolve (Φ ⟨f, hf⟩) (LinearMap.mem_range_self Φ ⟨f, hf⟩)
  set g : orientationSubmodule e := ⟨f, hf⟩ - ∑ k, c k • w k with hg
  rw [show Φ ⟨f, hf⟩ - ∑ k, c k • z k = Φ g by
    rw [hg, map_sub, map_sum]; simp only [map_smul, hw]] at hxw
  obtain ⟨ρ, hρ, hgw⟩ := hΦw g
  obtain ⟨r, hr, hxr⟩ := exists_decay_slow_path hAp hAm B.continuous hKp hKm hp hm
    hγκ hxw hxs hρ hgw
  rw [hΦ g] at hxw
  obtain ⟨u, hDu, -⟩ := hD.exists_orientation_eq hF hFl hFr hAs hAj heig hK g hr hxr hxw
  refine ⟨u, u.2, ?_⟩
  rw [hDu, hg, Submodule.coe_sub, sub_sub_cancel, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **Finite kernel and cokernel on the sections of the orientations.** -/
theorem IsMovingOperator.exists_finite_orientation {γp γm : ℝ}
    (hp : IsEndGap toCompletion (movingHessian e F a)
      (Bp - γp • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γp)
    (hm : IsEndGap toCompletion (movingHessian e F (-a))
      (Bm - γm • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γm) :
    (∀ u ∈ orientationSubmodule e, D u ∈ orientationSubmodule e) ∧
      (∃ N : Submodule ℝ (PairPath M), FiniteDimensional ℝ N ∧
        ∀ u ∈ orientationSubmodule e, D u = 0 → u ∈ N) ∧
      ∃ V : Submodule ℝ (PairPath M), FiniteDimensional ℝ V ∧ V ≤ orientationSubmodule e ∧
        ∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e, f - D u ∈ V := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
  have hppos : 0 < γp := hp.pos
  have hmpos : 0 < γm := hm.pos
  set γ := min (min γp γm) κ
  have hγ : 0 < γ := lt_min (lt_min hppos hmpos) hκ
  replace hp := hp.shrink hγ ((min_le_left _ _).trans (min_le_left _ _))
  replace hm := hm.shrink hγ ((min_le_left _ _).trans (min_le_right _ _))
  exact ⟨hD.maps_orientation hF hFl hFr hAs hAj hK,
    hD.exists_kernel_orientation hF hFl hFr hK hKp hKm (min_le_right _ _) hp hm,
    hD.exists_complement_orientation hF hFl hFr hK hKp hKm (min_le_right _ _) hp hm⟩

omit hKp in
/-- The kernel on the sections of the orientations consists of decaying sections, where the early
end has a gap around zero. -/
theorem IsMovingOperator.mem_sections_of_eq_zero {μm : ℝ}
    (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm) {u : PairPath M}
    (hu : u ∈ orientationSubmodule e) (h0 : D u = 0) : u ∈ sections e := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
  have heig := fun s => exists_eigenScale_movingHessian (e := e) F s
  have hAm : ∀ t, t ≤ -a → movingHessian e F t = movingHessian e F (-a) := fun t ht => by
    rw [movingHessian, movingHessian, hFl t ht]
  have hsm := orientationSubmodule_le_smoothPaths (e := e)
  obtain ⟨r, hr, h⟩ := mem_orientationSections_iff.1
    (coe_orientationSubmodule (e := e) ▸ (show u ∈ (orientationSubmodule e : Set _) from hu))
  obtain ⟨w, hw, -, hweak⟩ :=
    hD.exists_value hF hFl hFr hAs hAj hK (u := ⟨u, hsm hu⟩) (h 1 one_pos)
  rw [show w = 0 from Subtype.ext (hw.symm.trans h0)] at hweak
  simp only [map_zero, Pi.zero_apply, Completion.coe_zero] at hweak
  obtain ⟨δ, hδ, hxδ⟩ := exists_sections_decay_path hAm B.continuous hKm hκ hm hweak hr
    fun η hη => coe_pathPairFields_mem_weightedBounded hF hFl hFr (h η hη)
  have h0b : IsBddPairPath e fun t =>
      exp (weightExponent (-δ) δ t) • ((0 : smoothPaths M) : PairPath M) t :=
    (isBddPairPath_exp_smul_iff _ _).2 ⟨(0 : smoothPaths M).2.1, (0 : smoothPaths M).2.2,
      isBoundedBy_zero⟩
  obtain ⟨v, hv, -, hvx⟩ :=
    hD.exists_weightedSolution hF hFl hFr hAs hAj heig hK h0b hxδ (by
      convert hweak using 1
      funext t
      simp)
  have hvu : v = ⟨u, hsm hu⟩ := injective_pathPairFields (e := e) (F := F)
    (funext fun t => Completion.coe_injective _ (hvx t))
  exact mem_sections_iff.2 ⟨δ, hδ, by rwa [hvu] at hv⟩

/-- **Onto on the sections of the orientations**, where the ends have gaps around zero and the
equation reaches every bounded right hand side. -/
theorem IsMovingOperator.exists_eq_orientation {μp μm : ℝ}
    (hp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
    (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm)
    (htop : pathRightHandSides toCompletion (movingHessian e F) B = ⊤) {f : PairPath M}
    (hf : f ∈ orientationSubmodule e) : ∃ u ∈ orientationSubmodule e, D u = f := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
  have heig := fun s => exists_eigenScale_movingHessian (e := e) F s
  have hAp : ∀ t, a ≤ t → movingHessian e F t = movingHessian e F a := fun t ht => by
    rw [movingHessian, movingHessian, hFr t ht]
  have hAm : ∀ t, t ≤ -a → movingHessian e F t = movingHessian e F (-a) := fun t ht => by
    rw [movingHessian, movingHessian, hFl t ht]
  have hsm := orientationSubmodule_le_smoothPaths (e := e)
  obtain ⟨ρ, hρ, hb⟩ := mem_orientationSections_iff.1
    (coe_orientationSubmodule (e := e) ▸ (show f ∈ (orientationSubmodule e : Set _) from hf))
  obtain ⟨x, hw, r, hr, hx⟩ := exists_orientation_solution_path hAp hAm B.continuous hKp hKm hκ hp
    hm (fun G => by
      obtain ⟨⟨G', v⟩, hv, rfl⟩ :
          G ∈ pathRightHandSides toCompletion (movingHessian e F) B := htop ▸ Submodule.mem_top
      exact ⟨v, hv⟩) hρ
    (fun η hη => coe_pathPairFields_mem_weightedBounded hF hFl hFr (u := ⟨f, hsm hf⟩) (hb η hη))
  obtain ⟨u, hDu, -⟩ := hD.exists_orientation_eq hF hFl hFr hAs hAj heig hK ⟨f, hf⟩ hr hx hw
  exact ⟨u, u.2, hDu⟩

/-- **Bijective on the sections of the orientations**, where the equation reaches every bounded
right hand side and no decaying section solves it. -/
theorem IsMovingOperator.bijective_orientation {μp μm : ℝ}
    (hp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
    (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm)
    (htop : pathRightHandSides toCompletion (movingHessian e F) B = ⊤)
    (hlin : IsLinearMap ℝ fun u : orientationSubmodule e => D u)
    (hker : ∀ u ∈ sections e, D u = 0 → u = 0) :
    (∀ u ∈ orientationSubmodule e, D u ∈ orientationSubmodule e) ∧
      ∀ f ∈ orientationSubmodule e, ∃! u, u ∈ orientationSubmodule e ∧ D u = f := by
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hFl hFr
  refine ⟨hD.maps_orientation hF hFl hFr hAs hAj hK, fun f hf => ?_⟩
  obtain ⟨u, hu, hDu⟩ := hD.exists_eq_orientation hF hFl hFr hK hκ hKp hKm hp hm htop hf
  refine ⟨u, ⟨hu, hDu⟩, fun v ⟨hv, hDv⟩ => sub_eq_zero.1 ?_⟩
  have h0 : D (v - u) = 0 := by
    have h := hlin.map_sub ⟨v, hv⟩ ⟨u, hu⟩
    simp only [Submodule.coe_sub] at h
    rw [h, hDv, hDu, sub_self]
  exact hker _ (hD.mem_sections_of_eq_zero hF hFl hFr hK hκ hKm hm
    (Submodule.sub_mem _ hv hu) h0) h0

end FarTopology.InstantonClosed.Cylinder

end
