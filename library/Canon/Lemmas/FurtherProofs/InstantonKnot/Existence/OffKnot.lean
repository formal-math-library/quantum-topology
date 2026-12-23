/-
Cylinder functions whose loops avoid a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CokernelDetection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.SmallerLift

/-!
# Perturbations off a knot

A knot does not separate a 3-manifold, and loops can be pushed off it.  So the cylinder functions
whose loops avoid a knot `K` off the curve `w` detect one-forms and the cokernel along trajectories,
and tell connections apart, as all cylinder functions do.

## Main results

* `FurtherProofs.InstantonKnot.eq_zero_of_deriv_eval_of_avoids`: one-forms.
* `FurtherProofs.InstantonKnot.exists_avoids_integral_deriv_eval_ne_zero`: the cokernel.
* `FurtherProofs.InstantonKnot.exists_avoids_separating`: connections.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter TopologicalSpace MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Closed (OrientedFrame)
open InstantonFloer.Admissible (IsTransverseCurve)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {θ : M → ℂ} {w K : Set M} {o : Manifold.Orientation (𝓡 3) M}
  (e : OrientedFrame o) {A : BifoldAtlas 3 (𝓡 3) M ∅} {P : BifoldBundle A} (g : BifoldMetric A)
  {L : SpinLift P (univ \ (∅ ∪ w))}

section Critical

variable {U : Set M} {L : SpinLift P (U \ (∅ ∪ w))} (hR : IsOpen (U \ (∅ ∪ (w ∪ K))))
  {B : FrameOneForm A}

/-- The vector field of a perturbation off a larger set. -/
theorem vectorField_forgetCurves (π : Perturbation A U (w ∪ K)) (hB : P.IsConnection B) :
    vectorField g (forgetCurves π) L B = vectorField g π (smallerLift L hR) B := by
  rw [vectorField, vectorField, gradient_forgetCurves hR g π hB]

/-- The critical connections of a perturbation off a larger set. -/
theorem criticalSet_forgetCurves (π : Perturbation A U (w ∪ K)) :
    criticalForms g (forgetCurves π) L = criticalForms g π (smallerLift L hR) :=
  Set.ext fun B => and_congr_right fun hB => by rw [vectorField_forgetCurves g hR π hB]

/-- The trajectories of a perturbation off a larger set. -/
theorem isFlowLine_forgetCurves {π : Perturbation A U (w ∪ K)} {α β : FrameOneForm A}
    {B : ℝ → FrameOneForm A} :
    IsFlowLine g (forgetCurves π) L α β B ↔ IsFlowLine g π (smallerLift L hR) α β B :=
  and_congr_right fun hB => and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun t => by rw [vectorField_forgetCurves g hR π (hB t)]

end Critical

omit [IsManifold (𝓡 3) ∞ M] in
/-- An isomorphism of the marked bundle is one off a larger set. -/
private theorem isCompatible_smallerLift (ho : IsOpen (univ \ (∅ ∪ (w ∪ K)))) {τ : FrameZeroForm A}
    (hL : L.IsCompatible L (univ \ (∅ ∪ w)) τ) : (smallerLift L ho).IsCompatible (smallerLift L ho)
      (univ \ (∅ ∪ (w ∪ K))) τ := by
  set R := univ \ (∅ ∪ (w ∪ K))
  have hT : R ⊆ univ \ (∅ ∪ w) :=
    sdiff_subset_sdiff_right (union_subset_union_right ∅ subset_union_left)
  obtain ⟨u, h1, h2, h3⟩ := hL
  refine ⟨fun p q => u (originalPiece R L p) (originalPiece R L q),
    fun p hp q hq x hx y hy e hxT => ?_, fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy'
      e e₁ e₂ hxT => ?_, fun p hp q hq U ψ hψ => ?_⟩
  · obtain ⟨V, hpV, hV, hpV'⟩ := originalPiece_spec hp
    obtain ⟨W, hqW, hW, hqW'⟩ := originalPiece_spec hq
    beta_reduce
    rw [hpV, hqW]
    exact h1 _ hV _ hW x (hpV' ▸ hx).1 y (hqW' ▸ hy).1 e (hT hxT)
  · obtain ⟨V, hpV, hV, hpV'⟩ := originalPiece_spec hp
    obtain ⟨V', hpW, hW, hpW'⟩ := originalPiece_spec hp'
    obtain ⟨W, hqV, hV₁, hqV'⟩ := originalPiece_spec hq
    obtain ⟨W', hqW, hW₁, hqW'⟩ := originalPiece_spec hq'
    change u _ _ x' y' * L.lift (originalPiece R L p) (originalPiece R L p') x x' =
      L.lift (originalPiece R L q) (originalPiece R L q') y y' * u _ _ x y
    rw [hpV, hpW, hqV, hqW]
    exact h2 _ hV _ hW _ hV₁ _ hW₁ x (hpV' ▸ hx).1 x' (hpW' ▸ hx').1 y (hqV' ▸ hy).1 y'
      (hqW' ▸ hy').1 e e₁ e₂ (hT hxT)
  · obtain ⟨V, hpV, hV, hpV'⟩ := originalPiece_spec hp
    obtain ⟨W, hqW, hW, hqW'⟩ := originalPiece_spec hq
    beta_reduce
    rw [hpV, hqW]
    exact (h3 _ hV _ hW U ψ hψ).mono fun r hr =>
      ⟨⟨hr.1.1, (hpV' ▸ hr.1.2).1⟩, (hqW' ▸ hr.2.1).1, hT hr.2.2⟩

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

include e in
/-- **A form orthogonal to the gauge orbit on which the derivatives of all cylinder functions off a
knot vanish is zero.** -/
theorem eq_zero_of_deriv_eval_of_avoids (hA : A.IsOriented)
    (hK : IsTransverseCurve (𝓡 3) θ (w ∪ K)) {B b : FrameOneForm A} (hB : P.IsConnection B)
    (hirr : HasNoParallel P B) (hb : P.IsOneForm b)
    (hslice : ∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0)
    (h0 : ∀ D : CylinderDatum A univ w, Avoids D K →
      deriv (fun s : ℝ => D.eval L (B + s • b)) 0 = 0) : b = 0 := by
  have hw := (isClosed_and_isLocallyStraight hK).1
  have ho : IsOpen (univ \ (∅ ∪ (w ∪ K))) := (offCurve hw).2
  obtain ⟨σ⟩ := nonempty_liftFrame (U := offCurve hw) (smallerLift L ho)
  exact eq_zero_of_deriv_eval_of_frame e hw σ g hA hK hB hirr hb hslice fun D hD =>
    (congrArg (deriv · 0) (funext fun s =>
      (eval_forgetCurve ho D (isConnection_line hB hb s)).symm)).trans
        (h0 (forgetCurve D) (avoids_forgetCurve hD))

include e in
/-- **A solution of the adjoint equation along a trajectory is seen by a cylinder function off a
knot that vanishes near a compact set of connections** in other classes. -/
theorem exists_avoids_integral_deriv_eval_ne_zero (hA : A.IsOriented)
    (hAc : ∀ i, Convex ℝ (A.domain i))
    (hK : IsTransverseCurve (𝓡 3) θ (w ∪ K)) {π : Perturbation A univ w} (hπ : AllAvoid π K)
    {α β : FrameOneForm A} {B v : ℝ → FrameOneForm A} (h : IsFlowLine g π L α β B)
    (hα : α ∈ criticalForms g π L) (hβ : β ∈ criticalForms g π L)
    (hne : ∀ t, B t ∉ criticalForms g π L) (hirr : ∀ t, HasNoParallel P (B t))
    (hv : (fun t => ((0 : FrameZeroForm A), v t)) ∈ cylinderSections P)
    (hslice : ∀ t i, ∀ x ∈ A.domain i, covAdjoint g (B t) (v t) i x = 0)
    (heq : ∀ t i μ, ∀ x ∈ A.domain i, deriv (fun s => v s i x μ) t =
      starTwo g (covCurl (B t) (v t)) i x μ + π.gradientDeriv g L (B t) (v t) i x μ)
    (hv0 : v ≠ 0) {Γ : Set (FrameOneForm A)} (hΓ : IsCompactUpToIso g L Γ)
    (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ) (hneΓ : ∀ t, ∀ γ ∈ Γ, ∀ τ, P.IsBundleIso P τ →
      L.IsCompatible L (univ \ (∅ ∪ w)) τ → ¬ Carries τ (B t) γ) :
    ∃ D : CylinderDatum A univ w, Avoids D K ∧
      ∫ t, deriv (fun s : ℝ => D.eval L (B t + s • v t)) 0 ≠ 0 ∧ VanishesNear g L Γ D := by
  obtain ⟨hw, hs⟩ := isClosed_and_isLocallyStraight hK
  have ho : IsOpen (univ \ (∅ ∪ (w ∪ K))) := (offCurve hw).2
  obtain ⟨π, rfl⟩ := exists_forgetCurves_eq hπ
  obtain ⟨σ⟩ := nonempty_liftFrame (U := offCurve hw) (smallerLift L ho)
  rw [criticalSet_forgetCurves g ho] at hα hβ hne
  obtain ⟨D, hDm, hD, hDC⟩ := exists_integral_deriv_eval_ne_zero_of_frame e hw σ g hA hK
    ((isFlowLine_forgetCurves g ho).1 h) hα hβ hne hirr hv hslice (fun t i μ x hx => by
      rw [heq t i μ x hx, gradientDeriv_forgetCurves ho g π (h.1 t) (hv.1 t).2]) hv0
    (fun l hl => (hΓ l hl).imp fun γ hγ => ⟨hγ.1, fun ε hε => (hγ.2 ε hε).mono fun B' =>
      Exists.imp fun τ hτ => ⟨hτ.1, isCompatible_smallerLift ho hτ.2.1, hτ.2.2⟩⟩) hΓ'
    fun t γ hγ τ hτ hL => by
      obtain ⟨u, hu, hul⟩ := Official.exists_isSmooth_of_isCompatible (I := 𝓡 3) g hA hAc (h.1 t) hs
        hw (by rw [empty_union, compl_eq_univ_sdiff]) (smallerLift L ho) hτ hL
      exact hneΓ t γ hγ τ hτ (Official.isCompatible_of_isSmooth g hA hAc (h.1 t) L _ hτ hu hul)
  refine ⟨forgetCurve D, avoids_forgetCurve hDm, fun h0 => hD (Eq.trans ?_ h0), fun γ hγ => ?_⟩
  · exact integral_congr_ae (.of_forall fun t => congrArg (deriv · 0) (funext fun s =>
      (eval_forgetCurve ho D (isConnection_line (h.1 t) (hv.1 t).2 s)).symm))
  · obtain ⟨ε, hε, hDε⟩ := hDC γ hγ
    exact ⟨ε, hε, fun B' hB' hB'γ => (eval_forgetCurve ho D hB').trans (hDε B' hB' hB'γ)⟩

include e in
/-- **Cylinder functions off a knot tell connections apart.** -/
theorem exists_avoids_separating (hA : A.IsOriented) (hAc : ∀ i, Convex ℝ (A.domain i))
    (hK : IsTransverseCurve (𝓡 3) θ (w ∪ K)) {ι : Type*} [Finite ι] {B₀ : FrameOneForm A}
    {B : ι → FrameOneForm A} (hB₀ : P.IsConnection B₀) (hirr : HasNoParallel P B₀)
    (hB : ∀ k, P.IsConnection (B k))
    (hne : ∀ k τ, P.IsBundleIso P τ → L.IsCompatible L (univ \ (∅ ∪ w)) τ → ¬ Carries τ B₀ (B k)) :
    ∃ D : CylinderDatum A univ w, Avoids D K ∧ ∃ ε > 0, ∀ B', P.IsConnection B' →
      ((∀ i, ∀ x ∈ A.domain i, ∀ c : EuclideanSpace ℝ (Fin 3),
          ∑ μ, ∑ ν, g.gram i x μ ν * c μ * c ν ≤ 1 → ‖∑ μ, c μ • (B' i x μ - B₀ i x μ)‖ ≤ ε) →
        D.eval L B' = 0) ∧
      ∀ k, (∀ i, ∀ x ∈ A.domain i, ∀ c : EuclideanSpace ℝ (Fin 3),
          ∑ μ, ∑ ν, g.gram i x μ ν * c μ * c ν ≤ 1 → ‖∑ μ, c μ • (B' i x μ - B k i x μ)‖ ≤ ε) →
        D.eval L B' = 1 := by
  obtain ⟨hw, hs⟩ := isClosed_and_isLocallyStraight hK
  have ho : IsOpen (univ \ (∅ ∪ (w ∪ K))) := (offCurve hw).2
  obtain ⟨D, hDm, ε, hε, hD⟩ := exists_markedDatum_separating e g hK (L := smallerLift L ho) hB₀
    hirr hB fun k τ hτ hL => by
      obtain ⟨u, hu, hul⟩ := Official.exists_isSmooth_of_isCompatible (I := 𝓡 3) g hA hAc hB₀ hs hw
        (by rw [empty_union, compl_eq_univ_sdiff]) (smallerLift L ho) hτ hL
      exact hne k τ hτ (Official.isCompatible_of_isSmooth g hA hAc hB₀ L _ hτ hu hul)
  refine ⟨forgetCurve D, avoids_forgetCurve hDm, ε, hε, fun B' hB' => ?_⟩
  rw [eval_forgetCurve ho D hB']
  exact hD B' hB'

end FurtherProofs.InstantonKnot
