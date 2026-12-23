/-
Classes whose height rises along the lines of a mapping torus.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Change
import Canon.Lemmas.FurtherTheorems.FibredClass.FlowTorus
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.HeightGrowth
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NearDiffeomorphism
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.Suspend
import Canon.Manifold3.Fibration.Proofs.SmoothBundle

/-!
# Fibred classes from rising heights

A real class is fibred when a compact 3-manifold is the mapping torus of a homeomorphism of a
compact surface such that a height of the class on the universal cover rises, after a fixed number
of turns, along all lines.

Route: the homeomorphism is replaced by a diffeomorphism so near that the heights still rise; the
smooth mapping torus is diffeomorphic to the manifold by a map homotopic to the given one, which
alters the rise along a line by a bounded amount; so the class is positive along the suspension
field.

## Main results

* `FurtherTheorems.FibredClass.IsHeight.isFibred_of_isPresentation`
* `FurtherTheorems.FibredClass.IsHeight.isFibred_of_isotopicThrough`: the homeomorphism is given by an
  isotopy upstairs from the lifted return map of a flow.
-/

open Set Filter Function Topology MappingTorusB Manifold3
open Homeomorph (IsotopicThrough)
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.FibredClass

section Rise

variable {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y] {π : C(Y, N)} {h : Y → ℝ}

/-- A height that rises in `n` turns along the orbits from the fibre rises linearly along all
orbits. -/
theorem exists_forall_le_rise {S : Type*} [TopologicalSpace S] [CompactSpace S] {φ : S ≃ₜ S}
    {q : S × ℝ → N} (hq : IsPresentation φ q) (hπ : IsCoveringMap π)
    (hπs : Surjective π) {r : C(C(I, N), ℝ)}
    (hr : ∀ c : C(I, Y), r (π.comp c) = h (c 1) - h (c 0)) {n : ℕ}
    (hup : ∀ (x : S) (c : C(ℝ, Y)), (∀ t, π (c t) = q (x, t)) → h (c 0) < h (c n)) :
    ∃ δ > 0, ∃ B, ∀ (x : S) (t₀ : ℝ) (c : C(ℝ, Y)), (∀ t, π (c t) = q (x, t₀ + t)) → ∀ m : ℕ,
      m * δ - B ≤ h (c (m * n)) - h (c 0) := by
  let ρ : C(S × ℝ, ℝ) := r.comp (ContinuousMap.curry ⟨fun p : (S × ℝ) × I => q (p.1.1, p.2 * p.1.2),
    hq.continuous.comp (by fun_prop)⟩)
  have hρ : ∀ x (c : C(ℝ, Y)), (∀ t, π (c t) = q (x, t)) → ∀ t, h (c t) - h (c 0) = ρ (x, t) := by
    intro x c hc t
    have h1 := hr ⟨fun u : I => c (u * t), by fun_prop⟩
    simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul, Icc.coe_zero, zero_mul] at h1
    rw [← h1]
    exact congrArg r (ContinuousMap.ext fun u => hc _)
  obtain ⟨δ, hδ, hδρ⟩ := isCompact_univ.exists_forall_le' (a := 0)
    (ρ.continuous.comp (Continuous.prodMk_left (n : ℝ))).continuousOn fun x _ => by
      obtain ⟨y, hy⟩ := hπs (q (x, 0))
      obtain ⟨c, ⟨-, hc⟩, -⟩ := hπ.existsUnique_continuousMap_lifts
        ⟨fun t => q (x, t), hq.continuous.comp (by fun_prop)⟩ 0 y hy
      rw [comp_apply, ← hρ x c (congrFun hc)]
      exact sub_pos.2 (hup x c (congrFun hc))
  obtain ⟨B, hB⟩ := (isCompact_univ.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn ρ.continuous.continuousOn
  -- orbits from the fibre
  have hshift : ∀ x (c : C(ℝ, Y)), (∀ t, π (c t) = q (x, t)) → ∀ (k : ℕ) t,
      h (c (t + k)) - h (c k) = ρ (φ.symm^[k] x, t) := fun x c hc k t => by
    have := hρ (φ.symm^[k] x) (c.comp ⟨fun t => t + k, by fun_prop⟩) (fun t => by
      rw [← IsPresentation.apply_add_natCast hq, ← hc]
      rfl) t
    simpa using this
  refine ⟨δ, hδ, 2 * B, fun x t₀ c hc m => ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x', ∀ s, q (x, t₀ + s) = q (x', Int.fract t₀ + s) :=
    ⟨(φ ^ (-⌊t₀⌋)) x, fun s => by
      rw [← hq.apply_shift (-⌊t₀⌋) (x, t₀ + s), shift_apply]
      congr 2
      rw [Int.fract]
      push_cast
      ring⟩
  let c' : C(ℝ, Y) := c.comp ⟨fun t => t - Int.fract t₀, by fun_prop⟩
  have hc' : ∀ t, π (c' t) = q (x', t) := fun t => by
    refine (hc _).trans ((hx' _).trans ?_)
    show q (x', Int.fract t₀ + (t - Int.fract t₀)) = _
    rw [add_sub_cancel]
  have hrise : m * δ ≤ h (c' (m * n)) - h (c' 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hshift x' c' hc' (m * n) n
      have h2 := hδρ (φ.symm^[m * n] x') (mem_univ _)
      rw [comp_apply, ← h1] at h2
      push_cast at h2 ⊢
      rw [add_mul, add_mul, one_mul, one_mul, add_comm (m * n : ℝ)]
      linarith
  have hfr : Int.fract t₀ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h1 := hB (x', Int.fract t₀) ⟨mem_univ _, hfr⟩
  have h2 := hB (φ.symm^[m * n] x', Int.fract t₀) ⟨mem_univ _, hfr⟩
  rw [← hρ x' c' hc', Real.norm_eq_abs, abs_le] at h1
  rw [← hshift x' c' hc', Real.norm_eq_abs, abs_le] at h2
  have h3 : c' (Int.fract t₀) = c 0 := congrArg c (sub_self _)
  have h4 : c' (Int.fract t₀ + (m * n : ℕ)) = c (m * n) := congrArg c (by
    push_cast
    exact add_sub_cancel_left _ _)
  rw [h3] at h1
  rw [h4] at h2
  push_cast at h2
  linarith [h1.2, h2.1]


end Rise

section Metric

variable {N : Type} [MetricSpace N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
  {v : RealFirstCohomology N x₀} {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
  [LocallyPathConnectedSpace Y] {π : C(Y, N)} {h : Y → ℝ}
  {S : Type} [MetricSpace S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Rising lines of a mapping torus.**  A class is fibred when its height rises in `n` turns along
all lines of a mapping torus. -/
theorem IsHeight.isFibred_of_isPresentation (hπ : IsCoveringMap π) (hπs : Surjective π)
    (hh : IsHeight π v h) {φ : S ≃ₜ S} {q : S × ℝ → N} (hq : IsPresentation φ q) {n : ℕ}
    (hup : ∀ (x : S) (c : C(ℝ, Y)), (∀ t, π (c t) = q (x, t)) → h (c 0) < h (c n)) :
    IsFibred v := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨r, hr⟩ := hh.exists_change hπ hπs
  have hlift : ∀ γ : C(ℝ, N), ∃ c : C(ℝ, Y), ∀ t, π (c t) = γ t := fun γ => by
    obtain ⟨y, hy⟩ := hπs (γ 0)
    obtain ⟨c, ⟨-, hc⟩, -⟩ := hπ.existsUnique_continuousMap_lifts γ 0 y hy
    exact ⟨c, congrFun hc⟩
  -- a diffeomorphism so near that the height still rises
  let α : C(S, C(I, N)) := ContinuousMap.curry ⟨fun p => q (p.1, p.2 * n),
    hq.continuous.comp (by fun_prop)⟩
  obtain ⟨ε, hε, hαε⟩ := (isCompact_range α.continuous).exists_thickening_subset_open
    (isOpen_lt continuous_const r.continuous : IsOpen {a | 0 < r a}) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := hlift ⟨fun t => q (x, t), hq.continuous.comp (by fun_prop)⟩
      have h1 := hr ⟨fun s : I => c (s * n), by fun_prop⟩
      have h2 : π.comp ⟨fun s : I => c (s * n), by fun_prop⟩ = α x :=
        ContinuousMap.ext fun s => hc _
      rw [h2] at h1
      simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul, Icc.coe_zero, zero_mul] at h1
      show 0 < r (α x)
      rw [h1]
      exact sub_pos.2 (hup x c hc))
  obtain ⟨δ, hδ, hnear⟩ := exists_forall_isPresentation_near hq n (half_pos hε)
  obtain ⟨Φ, F, hF, hF0, hF1, hFδ⟩ := exists_diffeomorph_isotopy_dist_lt φ hδ
  obtain ⟨e, he⟩ := hnear Φ.toHomeomorph F hF hF0 hF1 hFδ (isPresentation_mk Φ.toHomeomorph)
  have hq₁ := (isPresentation_mk Φ.toHomeomorph).homeomorph_comp e.symm
  obtain ⟨δ₁, hδ₁, B, hB⟩ := exists_forall_le_rise hq₁ hπ hπs hr (n := n) fun x c hc => by
    have h1 := hr ⟨fun s : I => c (s * n), by fun_prop⟩
    simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul, Icc.coe_zero, zero_mul] at h1
    refine sub_pos.1 (h1 ▸ hαε (Metric.mem_thickening_iff.2 ⟨α x, mem_range_self x, ?_⟩))
    refine ((ContinuousMap.dist_le (half_pos hε).le).2 fun s => ?_).trans_lt (half_lt_self hε)
    have h2 := he x (s * n)
      ⟨mul_nonneg s.2.1 n.cast_nonneg, mul_le_of_le_one_left n.cast_nonneg s.2.2⟩
    exact (congrArg (dist · _) (hc _)).trans_le h2.le
  -- the smooth mapping torus
  let P := Manifold.HalfSpaceProdRealOverHalfSpace (k := 2) (n := 3) finSumFinEquiv rfl
    (MappingTorusB Φ.toHomeomorph)
  let D : MappingTorusB Φ.toHomeomorph ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), 𝓡∂ 3⟯ P :=
    Manifold.HalfSpaceProdRealOverHalfSpace.diffeomorph finSumFinEquiv rfl _ ∞
  have : IsManifold ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (MappingTorusB Φ.toHomeomorph) :=
    MappingTorusB.instIsManifold Φ
  have : IsManifold (𝓡∂ 3) ∞ P :=
    Manifold.HalfSpaceProdRealOverHalfSpace.instIsManifold finSumFinEquiv rfl _
  have : T2Space P := D.toHomeomorph.t2Space
  have : CompactSpace P := D.toHomeomorph.compactSpace
  obtain ⟨δ₂, hδ₂⟩ := exists_diffeomorph_homotopic (e.trans D.toHomeomorph)
  have hq₂ := ((isPresentation_mk Φ.toHomeomorph).homeomorph_comp D.toHomeomorph).homeomorph_comp
    δ₂.symm.toHomeomorph
  obtain ⟨X, hX, htan, hXq⟩ := exists_field_of_isPresentation (J := 𝓡∂ 2) (n := 3) hq₂ fun a =>
    ((MappingTorusB.isLocalDiffeomorph_mk Φ a).comp (K := 𝓡∂ 3) (P := P)
      (D.isLocalDiffeomorph _)).comp (K := 𝓡∂ 3) (P := N) (δ₂.symm.isLocalDiffeomorph _)
  let J : C(N, N) := (δ₂.symm.toHomeomorph : C(P, N)).comp (e.trans D.toHomeomorph : C(N, P))
  obtain ⟨B', hB'⟩ := exists_forall_abs_change_sub_le hπ hr (J := J) <| by
    have h1 := (ContinuousMap.Homotopic.refl (δ₂.symm.toHomeomorph : C(P, N))).comp hδ₂.symm
    convert h1
    exact ContinuousMap.ext fun x => (δ₂.symm_apply_apply x).symm
  have hn : (0 : ℝ) < n := by
    obtain ⟨⟨x, t⟩, -⟩ := hq.surjective x₀
    obtain ⟨c, hc⟩ := hlift ⟨fun t => q (x, t), hq.continuous.comp (by fun_prop)⟩
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => ?_)
    have := hup x c hc
    simp [h0] at this
  obtain ⟨m, hm⟩ := exists_nat_gt ((B + B') / δ₁)
  rw [div_lt_iff₀ hδ₁] at hm
  set T : ℝ := (m + 1 : ℕ) * n with hT
  refine isFibred_iff_exists_field.2 ⟨X, hX, htan, hh.isPositiveAlong hπ hπs hX htan (T := T)
    (by positivity) fun c hc => ?_⟩
  obtain ⟨⟨x, t₀⟩, hx⟩ := hq₂.surjective (π (c 0))
  have hcx : ∀ t, π (c t) = δ₂.symm (D (MappingTorusB.mk Φ.toHomeomorph (x, t₀ + t))) := fun t =>
    Manifold.eqOn_Ioo_of_isMIntegralCurveOn (hX.of_le (by simp))
    (a := -(|t| + 1)) (b := |t| + 1) (t₀ := 0)
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
    (hc.isMIntegralCurveOn _) ((hXq x t₀).isMIntegralCurveOn _) (by rw [add_zero]; exact hx.symm)
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  obtain ⟨c₁, hc₁⟩ := hlift ⟨fun t => e.symm (MappingTorusB.mk Φ.toHomeomorph (x, t₀ + t)),
    hq₁.continuous.comp (by fun_prop)⟩
  have h1 := hB x t₀ c₁ hc₁ (m + 1)
  have h2 := hB' ⟨fun s : I => c₁ (s * T), by fun_prop⟩
  have h3 := hr ⟨fun s : I => c (s * T), by fun_prop⟩
  have h4 : π.comp ⟨fun s : I => c (s * T), by fun_prop⟩ =
      J.comp (π.comp ⟨fun s : I => c₁ (s * T), by fun_prop⟩) := ContinuousMap.ext fun s => by
    refine (hcx _).trans (Eq.trans ?_ (congrArg J (hc₁ _)).symm)
    exact congrArg (fun z => δ₂.symm (D z)) (e.apply_symm_apply _).symm
  rw [← h4, h3] at h2
  simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul, Icc.coe_zero, zero_mul, abs_le] at h2
  rw [← hT] at h1
  push_cast at h1
  linarith [h2.1]

end Metric

open scoped Real in
/-- **Rising orbits upstairs.**  Let a map to the circle turn at unit speed along a flow, and let
`P` be a map of the integer levels of the universal cover that is isotopic, through equivariant
maps, to the lifted return map.  A class is fibred when its height rises along the orbits of an
iterate of `P`. -/
theorem IsHeight.isFibred_of_isotopicThrough {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} {v : RealFirstCohomology N x₀} {S : Type} [TopologicalSpace S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {Y E Γ : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    [TopologicalSpace E] [Group Γ] [MulAction Γ E] {p : C(Y, N)} {h : Y → ℝ} (hh : IsHeight p v h)
    (hp : IsCoveringMap p) (hps : Surjective p) {f : N → Circle} {Θ : ℝ → N → N}
    (hΘ : Continuous fun p : ℝ × N => Θ p.1 p.2) (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hΘf : ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t)) {ι : S → N} (hι : IsEmbedding ι)
    (hιf : range ι = f ⁻¹' {1}) {Φ : Flow ℝ Y} (hΦ : ∀ t y, p (Φ t y) = Θ t (p y)) {L : Y → ℝ}
    (hL : ∀ y, Circle.exp (2 * π * L y) = f (p y)) {q : E → S} (hq : IsQuotientCoveringMap q Γ)
    {i : E → Y} (hi : Continuous i) (hiL : range i = L ⁻¹' range ((↑) : ℤ → ℝ))
    (hqi : ∀ e, ι (q e) = p (i e)) {P₀ P : E ≃ₜ E} (hP₀ : ∀ e, i (P₀ e) = Φ 1 (i e))
    (hP : IsotopicThrough (equivariantHomeo Γ E) P₀ P) {n : ℕ}
    (hn : ∀ e, h (i e) < h (i (P^[n] e))) : IsFibred v := by
  have := Manifold.metrizableSpace (𝓡∂ 3) N
  let : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
  have := hι.metrizableSpace
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  obtain ⟨ψ, r, hr, hr0, hrP⟩ := exists_isPresentation_of_isotopicThrough hΘ hΘ0 hΘadd hΘf hι hιf hp
    hΦ hq hi hqi hP₀ hP
  refine hh.isFibred_of_isPresentation hp hps hr (n := n) fun x c hc => ?_
  obtain ⟨e, he⟩ : c 0 ∈ range i := by
    have h1 : f (p (c 0)) = 1 := by
      rw [hc, hr0]
      exact (hιf ▸ mem_range_self x : ι x ∈ f ⁻¹' {1})
    rw [← hL, Circle.exp_eq_one] at h1
    obtain ⟨m, hm⟩ := h1
    rw [mul_comm (m : ℝ), mul_right_inj' Real.two_pi_pos.ne'] at hm
    exact hiL ▸ ⟨m, hm.symm⟩
  have hx : q e = x := hι.injective (by rw [hqi, he, hc, hr0])
  rw [hrP e c he.symm (by rwa [hx]) n, ← he]
  exact hn e

end FurtherTheorems.FibredClass
