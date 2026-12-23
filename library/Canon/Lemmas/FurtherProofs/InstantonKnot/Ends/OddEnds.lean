/-
Regular solutions on four-manifolds with ends over whose tori the bundle is odd.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Isolated
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.ExpDecays
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneWindow

/-!
# Ends with odd tori

Let a four-manifold be locally the product of a surface and a flat plane, and let one of its ends
consist of flat tori over which the bundle is odd.  Then all solutions of the equation of
anti-self-duality without perturbation are regular, because their curvature tends to zero on the
end.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isRegularTo_of_hasOddOrbits`: the solutions
  with given limits.
* `FurtherProofs.InstantonKnot.SliceDatum.isMorse_of_hasOddOrbits`: the trajectories between flat
  connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isRegularUpTo_of_hasOddOrbits`: both.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- A manifold with a parallel frame is locally the product of a flat surface and a flat plane. -/
theorem MetricFrame.IsParallel.hasPlaneFactor (hT : T.IsParallel) : T.HasPlaneFactor 0 where
  turn hk i j _ := by rw [hT.turn hk]
  connection hk i m j _ := by rw [hT.connection hk]; rfl
  riemann hk i j := by
    rw [T.riemann_eq_zero hk fun y hy i j l => by rw [hT.connection hy]; rfl]
    simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {F : QuaternionBundle T}
  {P : Perturbation F}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- **The curvature of a solution tends to zero** on an end without a term. -/
private theorem QuaternionBundle.End.exists_norm_curvature_le (e : F.End J) {A A₀ : M → FormSpace}
    {x : e.term.CriticalClass} {R R₀ : ℝ} (h : e.IsSolutionAfter A R) (hA : F.IsConnection A)
    (hn : F.InClass A₀ A) (hx : e.IsConstantAfter A₀ x R₀)
    (hS : ∀ {ε r D B}, e.term.HasLimit ε r D B → ∃ R, ∃ δ > 0, ∃ C, ∀ t y, R ≤ ε * t →
      ‖e.term.gradient (timeSlice D t) y‖ ≤ C * Real.exp (-δ * (ε * t)))
    (h0 : ∀ B, e.bundle.IsConnection B → e.term.toFun B = 0) {η : ℝ} (hη : 0 < η) :
    ∃ R, ∀ t y, R < e.toEnd.sign * t → ‖F.curvature A 2 3 (e.toEnd.map (t, y))‖ ≤ η := by
  set r := max (max R R₀) 0 + 1
  have hr := le_max_left (max R R₀) 0
  have hr' := le_max_right (max R R₀) 0
  obtain ⟨u, hu, D, B, -, hD, hDA⟩ := h.exists_hasLimit (r := r) hA hn hx
    (by linarith [le_max_left R R₀]) (by linarith [le_max_right R R₀]) (by linarith)
  obtain ⟨s, δ, hδ, C, hC⟩ := hS hD
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.1 ((tendsto_mul_exp hδ C).eventually_le_const hη)
  refine ⟨max c (max s r), fun t y ht => ?_⟩
  obtain ⟨ht1, ht2, ht3⟩ : c < e.toEnd.sign * t ∧ s < e.toEnd.sign * t ∧ r < e.toEnd.sign * t := by
    simpa using ht
  have hp : (t, y) ∈ e.toEnd.map.source := (e.toEnd.mem_source_map _).2 (by linarith)
  have h1 : F.curvature (F.gaugeTransform u A) 2 3 (e.toEnd.map (t, y)) =
      e.bundle.curvature (timeSlice D t) 1 2 y := by
    rw [← QuaternionBundle.curvature_comp (F' := e.bundle.cylinder) e.isIdentification hp
      ((hA.gaugeTransform hu).1.isDiffAt _), ← curvature_congr (hDA (t, y) ht3.le)]
    exact QuaternionBundle.curvature_cylinder_succ (p := (t, y)) (hD.isConnection.1.isDiffAt _) 1 2
  have h2 : e.term.gradient (timeSlice D t) y 0 = e.bundle.curvature (timeSlice D t) 1 2 y := by
    rw [SliceTerm.gradient_apply, h0 _ (hD.isConnection.isConnectionPath_timeSlice.isConnection t)]
    exact add_zero _
  rw [← norm_curvature_gaugeTransform (hA.1.isDiffAt _) (hu.1.isSmoothAt _)
    (ne_zero_of_mem_gaugeGroup hu _), h1, ← h2]
  exact (PiLp.norm_apply_le _ _).trans ((hC t y ht2.le).trans (hc _ ht1.le))

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {κ' : M → ℝ}

/-- **Solutions without perturbation are regular** on a four-manifold with an end over whose tori
the bundle is odd. -/
theorem QuaternionBundle.Ends.isRegularTo_of_hasOddOrbits [Finite κ] [SigmaCompactSpace M]
    [PreconnectedSpace M] (hT : T.HasPlaneFactor κ') (hP : ∀ A, F.IsConnection A → P.toFun A = 0)
    (hW : (P.family Unit).IsAdapted W) {k : κ} [ConnectedSpace (N k).Slice]
    (hN : (N k).term.IsRegular)
    (h0 : ∀ B, (N k).bundle.IsConnection B → (N k).term.toFun B = 0) {ℓ ℓ' : ℝ}
    {θ : ℝ × ℝ → (N k).Slice → (N k).Slice} (hF : (N k).bundle.HasOddOrbits 1 2 ℓ ℓ' θ)
    (x : ∀ k, (N k).CriticalClass) (d : ℤ) :
    P.problem.IsRegularTo {z | z.2 ∈ W.withLimits x} d := by
  rintro ⟨⟨⟩, A⟩ ⟨hs, A₀, R₀, -, hn, hx⟩ L hL hL' -
  have hA := hs.isField.1
  have h1 : F.IsSolution 0 A := ⟨hA, fun i x => by
    have h2 := (Family.isSolution_of_metric_eq_one (P := P.family Unit) (fun _ => rfl)
      (P.family_term ()).symm hs).selfDualCurvature_add i x
    rwa [hP A hA] at h2⟩
  obtain ⟨R, hR⟩ := hW.exists_isSolutionAfter hA hs.equation_eq_zero k
  set δ := 1 / (4 * (ℓ ^ 2 + ℓ' ^ 2) + 1)
  obtain ⟨r, hr⟩ := (W.toEnd k).exists_norm_curvature_le hR hA hn (hx k)
    (SliceDatum.exists_gradient_le_of_hasLimit hN) h0 (η := δ) (by positivity)
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  refine P.surjective_of_forall_inner hP (F.imaginaryForms.isEmbedded hS) hA hs.isField.2
    (fun q hq => ?_) hL hL'
  set t₀ := ε k * (max r 0 + 1)
  have h4 (t : ℝ) (ht : t ∈ Ioo (t₀ - 1) (t₀ + 1)) : max r 0 < ε k * t := by
    have h5 := W.sign_mul_self k
    have h6 : ε k * t₀ = max r 0 + 1 := by rw [← mul_assoc, h5, one_mul]
    have h7 : |ε k * (t - t₀)| < 1 := by
      rw [abs_mul, (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 h5), one_mul, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    rw [mul_sub, h6] at h7
    linarith [(abs_lt.1 h7).1]
  refine hT.eq_zero_of_hasOddOrbits (a := t₀ - 1) (b := t₀ + 1) (δ := δ) W.isEndSystem.isExhaustion
    h1 hs.isField.2 hF (W.toEnd k).isIdentification (by linarith)
    (fun p hp => ((W.endAt k).mem_source_map p).2 ((le_max_right _ _).trans_lt (h4 p.1 hp.1)))
    (fun t ht y => hr t y ((le_max_left _ _).trans_lt (h4 t ht))) ?_ hq
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

namespace SliceDatum

variable {N : SliceDatum J} [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
  (h0 : ∀ B, N.bundle.IsConnection B → N.term.toFun B = 0) {ℓ ℓ' : ℝ}
  {θ : ℝ × ℝ → N.Slice → N.Slice} (hF : N.bundle.HasOddOrbits 1 2 ℓ ℓ' θ)
include hN h0 hF

/-- **Trajectories without perturbation are regular** if the bundle is odd over tori. -/
theorem isRegularTo_of_hasOddOrbits
    (x : ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass) (d : ℤ) :
    N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} d := by
  have : ConnectedSpace (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) (.inr 0)).Slice := by
    assumption
  refine N.cylinder.isRegularTo_of_hasOddOrbits (k := .inr 0) (ℓ := ℓ) (ℓ' := ℓ') (θ := θ)
    hF.isParallel.cylinder.hasPlaneFactor (fun A hA => funext fun p => ?_) (N.isAdapted_family Unit)
    hN h0 hF x d
  refine (N.term.perturbation_toFun _ _ A p).trans ?_
  rw [h0 _ (hA.isConnectionPath_timeSlice.isConnection p.1)]
  simp

/-- **A slice without perturbation is regular** if the bundle is odd over tori. -/
theorem isMorse_of_hasOddOrbits : N.IsMorse where
  connectedSpace := inferInstance
  finite := N.term.finite_criticalClass hN
  isRegular := hN
  isRegularTo _ _ := isRegularTo_of_hasOddOrbits hN h0 hF _ 0

end SliceDatum

/-- **Solutions and trajectories without perturbation are regular** if all ends consist of tori over
which the bundle is odd. -/
theorem QuaternionBundle.Ends.isRegularUpTo_of_hasOddOrbits [Finite κ] [Nonempty κ]
    [SigmaCompactSpace M] [PreconnectedSpace M] (hT : T.HasPlaneFactor κ')
    (hP : ∀ A, F.IsConnection A → P.toFun A = 0) (hW : (P.family Unit).IsCylindrical W)
    [∀ k, ConnectedSpace (N k).Slice] (hN : ∀ k, (N k).term.IsRegular)
    (h0 : ∀ k B, (N k).bundle.IsConnection B → (N k).term.toFun B = 0) {ℓ ℓ' : κ → ℝ}
    {θ : ∀ k, ℝ × ℝ → (N k).Slice → (N k).Slice}
    (hF : ∀ k, (N k).bundle.HasOddOrbits 1 2 (ℓ k) (ℓ' k) (θ k)) (d : ℤ) :
    W.IsRegularUpTo P d where
  isMorse k := SliceDatum.isMorse_of_hasOddOrbits (hN k) (h0 k) (hF k)
  isCylindrical := hW
  isRegularTo x := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    exact isRegularTo_of_hasOddOrbits hT hP hW.isAdapted (hN k) (h0 k) (hF k) x d
  isRegularTo_perturbation k _ _ :=
    SliceDatum.isRegularTo_of_hasOddOrbits (hN k) (h0 k) (hF k) _ d

end FurtherProofs.InstantonKnot
