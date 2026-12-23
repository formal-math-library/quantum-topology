/-
Cylinder functions which vanish near the critical connections.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationCompatible
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CokernelDetection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Combination
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.SmallTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FormSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PerturbationTerm

/-!
# Cylinder functions which do not change the critical connections

Let a cylinder function vanish near one critical connection of each class.  Isomorphisms of the
marked bundle do not change its values or the sizes of one-forms, so it vanishes near all critical
connections, with its gradient.  So its slice term is a direction in which the perturbation can move
while the critical connections stay.

## Main result

* `FurtherProofs.InstantonKnot.Official.isDirection_of_vanishesNear`: the slice term.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {w : Set M} {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {g : BifoldMetric A} (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {L : SpinLift P (univ \ (∅ ∪ w))} {π : InstantonWeb.Perturbation A univ w}
  {D : CylinderDatum A univ w} {B : FrameOneForm A}

/-- A cylinder function that vanishes near a compact set of connections vanishes near all
connections in their classes, with one radius. -/
private theorem exists_eval_eq_zero {Γ : Set (FrameOneForm A)} (hΓ : IsCompactUpToIso g L Γ)
    (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ) (hD : VanishesNear g L Γ D) :
    ∃ r > 0, ∀ γ, P.IsConnection γ →
      (∃ γ' ∈ Γ, ∃ τ, P.IsBundleIso P τ ∧ L.IsCompatible L (univ \ (∅ ∪ w)) τ ∧ Carries τ γ γ') →
        ∀ B', P.IsConnection B' → (∀ p, ‖toForm (I := 𝓡 3) g ho hA (B' - γ) p‖ ≤ r) →
          D.eval L B' = 0 := by
  obtain ⟨ε, hε, h⟩ := hΓ.exists_eval_eq_zero (l := pure ()) (D := fun _ => D) fun γ hγ =>
    (hD γ hγ).imp fun ε h => ⟨h.1, eventually_pure.2 h.2⟩
  have hC : 0 < 3 * ‖skewOf‖ + 1 := by positivity
  refine ⟨ε / (3 * ‖skewOf‖ + 1), by positivity, fun γ hγ ⟨γ', hγ', τ, hτ, hL, hc⟩ B' hB' hr => ?_⟩
  rw [← eval_carriedForm hB' ⟨hτ, hL⟩]
  refine h γ' hγ' _ (isConnection_carriedForm hτ hB') ?_
  have h1 : IsWithin g 0 (carriedForm τ γ - γ') := by
    rw [← eq_carriedForm_of_carries hτ.2.1 (hΓ' γ' hγ').2.1 hc, sub_self]
    exact fun i x _ c _ => by simp
  have h2 : IsWithin g ε (B' - γ) := fun i x hx c hc =>
    (norm_sum_smul_le (I := 𝓡 3) g ho hA hγ (isOneForm_sub hB' hγ) hx hc).trans
      ((mul_le_mul_of_nonneg_left (hr _) (by positivity)).trans ?_)
  · simpa using h1.carried hτ.2.1 h2
  · rw [mul_div_assoc', div_le_iff₀ hC]
    push_cast
    nlinarith

variable [T2Space M]

/-- The gradient of a cylinder function is zero where the function vanishes nearby. -/
private theorem gradient_eq_zero (hB : P.IsConnection B) {r : ℝ} (hr : 0 < r)
    (h : ∀ B', P.IsConnection B' → (∀ p, ‖toForm (I := 𝓡 3) g ho hA (B' - B) p‖ ≤ r) →
      D.eval L B' = 0) : InstantonWeb.Perturbation.gradient [(1, D)] g L B = 0 := by
  refine gradient_eq_of_isGradient ⟨isOneForm_zero, fun i K hK hreg hinj b hb hb0 => ?_⟩
  have h1 : ∫ x in K, InstantonWeb.Perturbation.innerDensity g i 0 b x = 0 := by
    simp [InstantonWeb.Perturbation.innerDensity, innerEnd]
  rw [h1]
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  obtain ⟨C, hC⟩ : ∃ C, ∀ p, ‖toForm (I := 𝓡 3) g ho hA b p‖ ≤ C := by
    have h2 := ((isSmooth_toForm (I := 𝓡 3) g ho hA hB hb).contMDiff_inner
      (isSmooth_toForm (I := 𝓡 3) g ho hA hB hb)).continuous
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h2.continuousOn
    refine ⟨√C, fun p => Real.le_sqrt_of_sq_le ?_⟩
    rw [← real_inner_self_eq_norm_sq]
    exact (le_abs_self _).trans (hC p trivial)
  have hC1 : 0 < |C| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < r / (|C| + 1) by positivity)] with s hs
  rw [eval_singleton]
  refine h _ (isConnection_add hB (isOneForm_smul s hb)) fun p => ?_
  rw [add_sub_cancel_left, toForm_smul, Pi.smul_apply, norm_smul]
  rw [mem_ball_zero_iff, lt_div_iff₀ hC1] at hs
  nlinarith [norm_nonneg s, hC p, le_abs_self C, norm_nonneg (toForm (I := 𝓡 3) g ho hA b p)]

variable [MeasurableSpace M] [BorelSpace M]

/-- **A cylinder function which vanishes near a compact set of connections** has gradient zero near
all connections in their classes, with one radius. -/
theorem exists_toFun_eq_zero_of_vanishesNear (hB : P.IsConnection B) {Γ : Set (FrameOneForm A)}
    (hΓ : IsCompactUpToIso g L Γ) (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ) (hD : VanishesNear g L Γ D)
    {R : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)}
    (hRD : IsTermOf g ho hA [(1, D)] L hB R) : ∃ r > 0, ∀ γ, P.IsConnection γ →
      (∃ γ' ∈ Γ, ∃ τ, P.IsBundleIso P τ ∧ L.IsCompatible L (univ \ (∅ ∪ w)) τ ∧ Carries τ γ γ') →
        ∀ X, (quaternionBundle (I := 𝓡 3) g ho hA hB).IsConnection X →
          (∀ p, ‖X p - toForm (I := 𝓡 3) g ho hA (γ - B) p‖ ≤ r) → R.toFun X = 0 := by
  obtain ⟨r, hr, h⟩ := exists_eval_eq_zero ho hA hΓ hΓ' hD
  refine ⟨r / 2, half_pos hr, fun γ hγ hγΓ X hX hle => ?_⟩
  have hY : P.IsConnection (B + ofForm (I := 𝓡 3) g ho hA P X) :=
    isConnection_add hB (isOneForm_ofForm g ho hA hB hX.1)
  have hYX : toForm (I := 𝓡 3) g ho hA (B + ofForm (I := 𝓡 3) g ho hA P X - B) = X := by
    rw [add_sub_cancel_left, toForm_ofForm g ho hA P hX.2]
  rw [← hYX, hRD _ hY, gradient_eq_zero ho hA hY (half_pos hr) fun B' hB' h' => ?_]
  · simpa using toForm_sub (I := 𝓡 3) g ho hA 0 0
  refine h γ hγ hγΓ B' hB' fun p => ?_
  have h1 : B' - γ = (B' - (B + ofForm (I := 𝓡 3) g ho hA P X)) +
      ((B + ofForm (I := 𝓡 3) g ho hA P X - B) - (γ - B)) := by abel
  rw [h1, toForm_add, toForm_sub (I := 𝓡 3) g ho hA _ (γ - B), hYX]
  exact (norm_add_le _ _).trans ((add_le_add (h' p) (hle p)).trans_eq (add_halves r))

/-- **Cylinder functions which vanish near the critical connections** do not change them. -/
theorem isDirection_of_vanishesNear (hB : P.IsConnection B)
    {S : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    {Γ : Set (FrameOneForm A)} (hΓ : IsCompactUpToIso g L Γ) (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ)
    (hK : ∀ γ ∈ criticalForms g π L, ∃ γ' ∈ Γ, ∃ τ, P.IsBundleIso P τ ∧
      L.IsCompatible L (univ \ (∅ ∪ w)) τ ∧ Carries τ γ γ') (hD : VanishesNear g L Γ D)
    {R : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)} (hR : R.IsSmoothTerm)
    (hRD : IsTermOf g ho hA [(1, D)] L hB R) : S.IsDirection R := by
  let Y (X : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : FrameOneForm A :=
    B + ofForm (I := 𝓡 3) g ho hA P X
  have hY {X} (hX : (quaternionBundle (I := 𝓡 3) g ho hA hB).IsConnection X) :
      P.IsConnection (Y X) := isConnection_add hB (isOneForm_ofForm g ho hA hB hX.1)
  have hYX {X} (hX : (quaternionBundle (I := 𝓡 3) g ho hA hB).IsConnection X) :
      toForm (I := 𝓡 3) g ho hA (Y X - B) = X := by
    rw [add_sub_cancel_left, toForm_ofForm g ho hA P hX.2]
  have hc {X} (hX : S.IsCritical X) : Y X ∈ criticalForms g π L := by
    rwa [← isCritical_toForm_iff g ho hA hB hS (hY hX.1), hYX hX.1]
  refine ⟨hR, ?_, fun X X' hX hX' => ?_⟩
  · obtain ⟨r, hr, h⟩ := exists_toFun_eq_zero_of_vanishesNear ho hA hB hΓ hΓ' hD hRD
    exact ⟨r, hr, fun X X' hX hX' hle => h _ (hY hX.1) (hK _ (hc hX)) X' hX' <| by rwa [hYX hX.1]⟩
  · obtain ⟨r, hr, h⟩ := exists_eval_eq_zero ho hA hΓ hΓ' hD
    obtain ⟨T, -, hT⟩ := exists_sliceTerm_eval (I := 𝓡 3) g ho hA hB L [(1, D)]
    have h1 := isTermOf_smul g ho hA [(1, D)] L hB hT
    have h2 {X} (hX : S.IsCritical X) : T.function X = 0 := by
      rw [hT X hX.1, eval_singleton]
      refine h _ (hY hX.1) (hK _ (hc hX)) _ (hY hX.1) fun p => ?_
      rw [toForm_sub, sub_self, Pi.zero_apply, norm_zero]
      exact hr.le
    have h3 := SliceTerm.function_sub_eq (S := R) (R := (1 / 4 : ℝ) • T) (fun X hX => by
      rw [← hYX hX, hRD _ (hY hX), h1 _ (hY hX)]) hX'.1 hX.1
    simpa [SliceTerm.smul_function, h2 hX, h2 hX', sub_eq_zero] using h3

end FurtherProofs.InstantonKnot.Official
