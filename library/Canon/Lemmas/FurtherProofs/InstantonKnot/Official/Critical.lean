/-
The critical connections of a perturbed Chern-Simons function on a marked bundle.
-/
import Canon.Lemmas.GaugeAnalysis.WebGradientExists
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Automorphism

/-!
# Critical connections

The gradient of the perturbed Chern-Simons function on the connections of a marked bundle is that
of the quaternion bundle.

## Main definition

* `IsTermOf`: a slice term is the gradient of an official perturbation.

## Main results

* `isTwoForm_curvature`: the curvature is a two-form with values in the adjoint bundle.
* `toForm_vectorField`: the gradient of the perturbed Chern-Simons function.
* `isCritical_toForm_iff`: critical connections.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- A skew endomorphism which commutes with all others is zero. -/
theorem eq_zero_of_forall_commute {a : End3} (ha : star a = -a)
    (h : ∀ q : ℍ[ℝ], a * skewOf q = skewOf q * a) : a = 0 := by
  refine spinValue_eq_zero ha (QuaternionBundle.eq_zero_of_forall_lie (spin_re a) fun v => ?_)
  have h1 := spin_bracket ha (star_skewOf v)
  rw [h v, sub_self, spinValue_skewOf] at h1
  have h2 : spinValue (0 : End3) = 0 := map_zero spinCLM
  rw [Ring.lie_def, ← re_add_imQuaternion_vecPart v, mul_add, add_mul, Quaternion.coe_commutes,
    add_sub_add_left_eq_sub, ← h1, h2]

private theorem conj_neg_sub {R : Type*} [Ring R] (h h' S F : R) :
    h' * (-S * h) - -F = -(h' * S * h - F) := by
  noncomm_ring

private theorem commute_conj_sub {R : Type*} [Ring R] {h h' S F γ γ' : R} (hh : h * h' = 1)
    (hh' : h' * h = 1) (h1 : γ' * h = h * γ)
    (h2 : (S * γ' - γ' * S) * h = h * (F * γ - γ * F)) :
    (h' * S * h - F) * γ = γ * (h' * S * h - F) := by
  have h3 : h' * γ' = γ * h' := by
    rw [← mul_one γ', ← hh, ← mul_assoc γ', h1, ← mul_assoc, ← mul_assoc, hh', one_mul]
  have h4 : h' * S * h * γ - γ * (h' * S * h) = F * γ - γ * F :=
    calc _ = h' * ((S * γ' - γ' * S) * h) := by
          rw [sub_mul, mul_assoc S, h1, mul_sub, mul_assoc γ', ← mul_assoc h' γ', h3]
          simp only [mul_assoc]
      _ = F * γ - γ * F := by rw [h2, ← mul_assoc, hh', one_mul]
  rw [sub_mul, mul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.1 h4

/-- **The curvature is a two-form** if the sections of the adjoint bundle take all values. -/
theorem isTwoForm_curvature_of_forall {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {K : Set M} {A : BifoldAtlas n I M K} {P : BifoldBundle A}
    {B : FrameOneForm A} (hB : P.IsConnection B)
    (hP : ∀ i, ∀ r ∈ A.domain i, IsFree (A.axes i) r → ∀ q : ℍ[ℝ],
      ∃ γ, P.IsZeroForm γ ∧ γ i r = skewOf q) :
    P.IsTwoForm fun i => (A.domain i).indicator (curvature B i) := by
  classical
  have hd (i : A.Index) {x : Coord n} (hx : x ∈ A.domain i) (μ : Fin n) :
      DifferentiableAt ℝ (fun y => B i y μ) x :=
    ((hB.1 i μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  have hs (i : A.Index) {x : Coord n} (μ ν : Fin n) :
      star (curvature B i x μ ν) = -curvature B i x μ ν := by
    have h (μ ν : Fin n) := star_pderiv (μ := μ) (fun y => hB.2.2.1 i y ν) x
    rw [curvature, star_add_end3, star_sub_end3, star_sub_end3, h, h, star_mul, star_mul, hB.2.2.1,
      hB.2.2.1, neg_mul_neg_end3, neg_mul_neg_end3]
    abel
  have hval (i : A.Index) {x : Coord n} (hx : x ∈ A.domain i) (μ ν : Fin n) :
      (A.domain i).indicator (curvature B i) x μ ν = curvature B i x μ ν := by
    rw [indicator_of_mem hx]
  refine ⟨fun i μ ν => ?_, fun i x hx => indicator_of_notMem hx _, fun i x μ ν => ?_,
    fun i x μ ν => ?_, fun i j U ψ hl r hr hf μ ν => ?_⟩
  · have hp (μ ν : Fin n) : ContDiffOn ℝ ∞ (pderiv μ fun y => B i y ν) (A.domain i) :=
      ((hB.1 i ν).fderiv_of_isOpen (A.isOpen_domain i) le_rfl).clm_apply contDiffOn_const
    exact (((hp μ ν).sub (hp ν μ)).add (((hB.1 i μ).mul (hB.1 i ν)).sub
      ((hB.1 i ν).mul (hB.1 i μ)))).congr fun x hx => hval i hx μ ν
  · by_cases hx : x ∈ A.domain i
    · simp only [hval i hx, hs]
    · simp [indicator_of_notMem hx, star_zero_end3]
  · by_cases hx : x ∈ A.domain i
    · simp only [hval i hx, curvature]
      abel
    · simp [indicator_of_notMem hx]
  · simp only [hval i (hl.2.1 hr), hval j (hl.2.2.1 hr)]
    set h := P.transition i j r (ψ r)
    set S := ∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • curvature B j (ψ r) α β
    have hh : IsRotation h := isRotation_lift P hl hr hf
    have hh' : h * star h = 1 := FrameHolonomy.mul_star_of_isRotation hh
    have hS : star S = -S := by
      simp only [S, star_sum_end3, star_smul_end3, hs, smul_neg, Finset.sum_neg_distrib]
    have h0 : star h * S * h - curvature B i r μ ν = 0 := by
      refine eq_zero_of_forall_commute ?_ fun q => ?_
      · rw [star_sub_end3, hs, star_mul, star_mul, star_star, hS]
        exact conj_neg_sub _ _ _ _
      · obtain ⟨γ, hγ, hq⟩ := hP i r (hl.2.1 hr) hf q
        have h1 := (isTwoForm_covCurl hB (isOneForm_covDeriv hB hγ)).2.2.2.2 i j U ψ hl r hr hf μ ν
        have h2 (i : A.Index) {x : Coord n} (hx : x ∈ A.domain i) (μ ν : Fin n) :
            (A.domain i).indicator (covCurl B (fun i => (A.domain i).indicator (covDeriv B γ i)) i)
              x μ ν = curvature B i x μ ν * γ i x - γ i x * curvature B i x μ ν := by
          have hn := (A.isOpen_domain i).mem_nhds hx
          have h (μ ν : Fin n) : pderiv μ (fun y => (A.domain i).indicator (covDeriv B γ i) y ν) x =
              pderiv μ (fun y => covDeriv B γ i y ν) x :=
            pderiv_congr (eventually_of_mem hn fun y hy => congrFun (indicator_of_mem hy _) ν)
          rw [← covCurl_covDeriv (hd i hx) ((hγ.1 i).contDiffAt hn), indicator_of_mem hx, covCurl,
            h, h, indicator_of_mem hx]
          rfl
        have h3 := hγ.2.2.2 i j U ψ hl r hr hf
        simp only [h2 i (hl.2.1 hr), h2 j (hl.2.2.1 hr)] at h1
        have h4 : ∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • (curvature B j (ψ r) α β *
            γ j (ψ r) - γ j (ψ r) * curvature B j (ψ r) α β) = S * γ j (ψ r) - γ j (ψ r) * S := by
          simp only [S, Finset.sum_mul, Finset.mul_sum, smul_sub_end3, Finset.sum_sub_distrib,
            smul_mul_end3, mul_smul_end3]
        rw [h4] at h1
        exact hq ▸ commute_conj_sub hh' hh.1 h3 h1
    have h1 := congrArg (h * ·) (sub_eq_zero.1 h0)
    simpa only [← mul_assoc, hh', one_mul] using h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] [T2Space M]

section Curvature

variable {n : ℕ} {A : BifoldAtlas n I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}

include g ho hA in
/-- **The curvature is a two-form.** -/
theorem isTwoForm_curvature (hB : P.IsConnection B) :
    P.IsTwoForm fun i => (A.domain i).indicator (curvature B i) := by
  refine isTwoForm_curvature_of_forall hB fun i r hr _ q => ?_
  set p := A.chart i r
  have hpi : p ∈ A.chart i '' A.domain i := ⟨r, hr, rfl⟩
  set k := (frameCover (I := I) g ho hA).first p
  have hk : p ∈ A.chart k.1 '' A.domain k.1 := mem_baseChart g ho hA p
  obtain ⟨u, hu, h⟩ := (quaternionBundle (I := I) g ho hA hB).exists_read_eventuallyEq
    (k := k) hk ((quaternionTurn (change (I := I) P hA i k.1 p)).symm q)
  refine ⟨_, isZeroForm_ofSection g ho hA hB hu, ?_⟩
  have h1 : chartTurn (I := I) g ho hA P k.1 p (u p) =
      (quaternionTurn (change (I := I) P hA i k.1 p)).symm q :=
    (turn_eq_chartTurn g ho hA hB hk (u p)).symm.trans h.self_of_nhds
  rw [ofSection, if_pos hr, ← quaternionTurn_chartTurn g ho hA hpi hk, h1,
    LinearIsometryEquiv.apply_symm_apply]

omit [T2Space M] in
/-- The sum of two one-forms. -/
theorem toForm_add (a b : FrameOneForm A) : toForm (I := I) g ho hA (a + b) =
    toForm (I := I) g ho hA a + toForm (I := I) g ho hA b := by
  funext p
  ext j : 1
  refine Eq.trans (congrArg spinCLM ?_) (map_add spinCLM _ _)
  simp only [formValue_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => smul_add _ _ _

omit [T2Space M] in
/-- A one-form with values in the adjoint bundle is a form with imaginary values. -/
theorem isConnection_toForm (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b) :
    (quaternionBundle (I := I) g ho hA hB).IsConnection (toForm (I := I) g ho hA b) :=
  ⟨isSmooth_toForm g ho hA hB hb, fun _ _ => spin_re _⟩

end Curvature

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B B' : FrameOneForm A} {U w : Set M}
  (π : Perturbation A U w) (L : SpinLift P (U \ (∅ ∪ w)))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
include ho hA in
/-- The gradient of the perturbed Chern-Simons function is a one-form. -/
theorem isOneForm_vectorField (hB : P.IsConnection B) :
    P.IsOneForm fun i => (A.domain i).indicator (vectorField g π L B i) := by
  have h := isOneForm_gradient π g L hB
  convert isOneForm_add (isOneForm_starTwo g ho (isTwoForm_curvature g ho hA hB)) h using 1
  funext i x μ
  by_cases hx : x ∈ A.domain i
  · simp [indicator_of_mem hx, vectorField, starTwo]
  · simp [indicator_of_notMem hx, h.2.1 i x hx]

/-- The slice term `S` is the gradient of the perturbation `π`. -/
def IsTermOf (hB : P.IsConnection B) (S : SliceTerm (quaternionBundle (I := I) g ho hA hB)) :
    Prop :=
  ∀ B', P.IsConnection B' → S.toFun (toForm (I := I) g ho hA (B' - B)) =
    toForm (I := I) g ho hA (π.gradient g L B')

variable {π L}

omit [T2Space M] in
/-- **The gradient of the perturbed Chern-Simons function.** -/
theorem toForm_vectorField [BoundarylessManifold I M] (hB : P.IsConnection B)
    {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    (hB' : P.IsConnection B') (i : Fin 3) (p : M) :
    toForm (I := I) g ho hA (vectorField g π L B') p i =
      (quaternionBundle (I := I) g ho hA hB).curvature (toForm (I := I) g ho hA (B' - B)) (i + 1)
        (i + 2) p + S.toFun (toForm (I := I) g ho hA (B' - B)) p i := by
  have h (i : A.Index) (x : Coord 3) (μ ν : Fin 3) :
      curvature B' i x ν μ = -curvature B' i x μ ν := by
    simp only [curvature]
    abel
  rw [vectorField, toForm_add, hS B' hB', curvature_toForm g ho hA hB hB', ← toForm_starTwo _ _ _ h]
  rfl

/-- **Critical connections.** -/
theorem isCritical_toForm_iff [BoundarylessManifold I M] (hB : P.IsConnection B)
    {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    (hB' : P.IsConnection B') :
    S.IsCritical (toForm (I := I) g ho hA (B' - B)) ↔ B' ∈ criticalForms g π L := by
  set W : FrameOneForm A := fun i => (A.domain i).indicator (vectorField g π L B' i)
  have h0 : toForm (I := I) g ho hA (0 : FrameOneForm A) = 0 := by
    simpa using toForm_add (I := I) g ho hA (0 : FrameOneForm A) 0
  have h1 : toForm (I := I) g ho hA (vectorField g π L B') = toForm (I := I) g ho hA W :=
    (toForm_indicator g ho hA _).symm
  have h2 : W = 0 ↔ ∀ i, ∀ x ∈ A.domain i, vectorField g π L B' i x = 0 := by
    refine ⟨fun h i x hx => ?_, fun h => funext fun i => funext fun x => ?_⟩
    · exact (indicator_of_mem hx _).symm.trans (congrFun (congrFun h i) x)
    · by_cases hx : x ∈ A.domain i
      · exact (indicator_of_mem hx _).trans (h i x hx)
      · exact indicator_of_notMem hx _
  have h3 : toForm (I := I) g ho hA W = 0 ↔ W = 0 := by
    refine ⟨fun h => ?_, fun h => h ▸ h0⟩
    have h5 : P.IsOneForm W := isOneForm_vectorField g ho hA π L hB'
    rw [← ofForm_toForm g ho hA hB h5, h, ← h0, ofForm_toForm g ho hA hB isOneForm_zero]
  have h4 : S.IsCritical (toForm (I := I) g ho hA (B' - B)) ↔
      toForm (I := I) g ho hA (vectorField g π L B') = 0 := by
    refine ⟨fun h => funext fun p => PiLp.ext fun i => ?_, fun h =>
      ⟨isConnection_toForm g ho hA hB (isOneForm_sub hB' hB), fun i p => ?_⟩⟩
    · exact (toForm_vectorField g ho hA hB hS hB' i p).trans (h.2 i p)
    · rw [← toForm_vectorField g ho hA hB hS hB', h]
      rfl
  rw [h4, h1, h3, h2]
  exact (and_iff_right hB').symm

end FurtherProofs.InstantonKnot.Official
