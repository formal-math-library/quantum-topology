/-
Isomorphisms of bifold bundles after gauge transformations of class `C¹`.
-/
import Canon.Lemmas.FurtherProofs.Excision.SobolevGauge

/-!
# Isomorphisms after gauge transformations

Let gauge transformations `q` and `q'` of determinant one and of class `C¹` be given on two bifold
bundles.  An isomorphism `τ` between the bundles becomes the isomorphism `q' τ q⁻¹`.  It extends to
the lifts if `τ` does, and it carries the transforms of two connections to each other if `τ` carries
these connections to each other.

## Main results

* `FarTopology.Excision.IsGaugeTransformation.isCompatible`: the lifts.
* `FarTopology.Excision.carries_conj`: the connections.
-/

open scoped Quaternion Topology
open Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (conjTurn eq_of_lifts exists_lifts liftsRotation_conjTurn
  lifts_mul unit_mul_star)
open GaugeAnalysis.BifoldConnection (contDiff_star liftsRotation_star)
open FurtherProofs.InstantonKnot.Official (isRotation_of_lifts liftsRotation_quaternionTurn
  quaternionTurn_of_lifts)

noncomputable section

namespace FarTopology.Excision

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {R R' T : Set M}
  {q q' : A.Index → Coord n → ℍ[ℝ]}

/-- The trivial gauge transformation. -/
theorem isGaugeTransformation_one (P : BifoldBundle A) :
    IsGaugeTransformation P fun _ _ => 1 where
  contDiffOn _ := contDiffOn_const
  norm_eq _ := norm_one
  turn_eq hx hy e := by
    have h := P.isRotation _ _ _ _ hx hy e
    obtain ⟨u, hu⟩ := exists_lifts h
    rw [quaternionTurn_of_lifts h hu, mul_one, (unit_mul_star hu.1).1]

/-- The rotations under a gauge transformation are an automorphism. -/
theorem IsGaugeTransformation.transition_mul (h : IsGaugeTransformation P q) {i j : A.Index}
    {x y : Coord n} (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
    (e : A.chart i x = A.chart j y) :
    P.transition i j x y * conjTurn (q i x) = conjTurn (q j y) * P.transition i j x y := by
  have h1 := P.isRotation i j x y hx hy e
  have h2 := liftsRotation_quaternionTurn h1 (liftsRotation_conjTurn (h.norm_eq hx.1))
  rw [h.turn_eq hx hy e] at h2
  rw [eq_of_lifts (liftsRotation_conjTurn (h.norm_eq hy.1)) h2, mul_assoc, h1.1, mul_one]

/-- **Isomorphisms which extend to the lifts** still do after gauge transformations. -/
theorem IsGaugeTransformation.isCompatible (hq : IsGaugeTransformation P q)
    (hq' : IsGaugeTransformation Q q') {L : SpinLift P R} {L' : SpinLift Q R'} {τ : FrameZeroForm A}
    (h : L.IsCompatible L' T τ) :
    L.IsCompatible L' T fun i x => conjTurn (q' i x) * τ i x * star (conjTurn (q i x)) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  have hL {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) {x : Coord n} (hx : x ∈ p.2) :=
    ((L.isOpen_piece p hp).2 x hx).1
  have hL' {o : A.Index × Set (Coord n)} (ho : o ∈ L'.pieces) {y : Coord n} (hy : y ∈ o.2) :=
    ((L'.isOpen_piece o ho).2 y hy).1
  refine ⟨fun p o x y => q' o.1 y * u p o x y * star (q p.1 x), fun p hp o ho x hx y hy e hT => ?_,
    fun p hp p' hp' o ho o' ho' x hx x' hx' y hy y' hy' e e₁ e₂ hT => ?_,
    fun p hp o ho V ψ hψ => ?_⟩
  · have h4 := liftsRotation_conjTurn (hq.norm_eq (hL hp hx).1)
    have h5 := lifts_mul (lifts_mul (liftsRotation_conjTurn (hq'.norm_eq (hL' ho hy).1))
      (h1 p hp o ho x hx y hy e hT)) (liftsRotation_star (isRotation_of_lifts h4) h4)
    rwa [← mul_assoc, ← hq'.transition_mul (hL hp hx) (hL' ho hy) e, mul_assoc _ _ (τ p.1 x),
      mul_assoc (Q.transition _ _ _ _)] at h5
  · have h4 := L.liftsRotation p hp p' hp' x hx x' hx' e
    have h5 := hq.turn_eq (hL hp hx) (hL hp' hx') e
    have e' := e₁.symm.trans (e.trans (e.symm.trans e₂))
    have h6 := L'.liftsRotation o ho o' ho' y hy y' hy' e'
    have h7 := hq'.turn_eq (hL' ho hy) (hL' ho' hy') e'
    rw [quaternionTurn_of_lifts (P.isRotation _ _ _ _ (hL hp hx) (hL hp' hx') e) h4] at h5
    rw [quaternionTurn_of_lifts (Q.isRotation _ _ _ _ (hL' ho hy) (hL' ho' hy') e') h6] at h7
    have h8 := h2 p hp p' hp' o ho o' ho' x hx x' hx' y hy y' hy' e e₁ e₂ hT
    beta_reduce
    rw [← h5, ← h7, star_mul, star_mul, star_star]
    set l := L.lift p p' x x'
    set l' := L'.lift o o' y y'
    calc _ = l' * q' o.1 y * star l' * (u p' o' x' y' * l) * star (q p.1 x) * (star l * l) := by
          simp only [mul_assoc]
      _ = l' * q' o.1 y * (star l' * l') * u p o x y * star (q p.1 x) := by
          rw [(unit_mul_star h4.1).2, mul_one, h8]
          simp only [mul_assoc]
      _ = _ := by
          rw [(unit_mul_star h6.1).2, mul_one]
          simp only [mul_assoc]
  · have h4 : ContinuousOn (fun r => q' o.1 (ψ r)) V :=
      ((hq'.contDiffOn o.1).continuousOn.comp hψ.2.2.2.1.continuousOn hψ.2.2.1)
    exact ((h4.mono fun r hr => hr.1.1).mul (h3 p hp o ho V ψ hψ)).mul
      (((hq.contDiffOn p.1).continuousOn.mono fun r hr => (hL hp hr.1.2).1).star)

/-- **Connections which correspond** under `τ`: their images under rotations `σ` and `σ'` correspond
under `σ' τ σ⁻¹`. -/
theorem carries_conj {τ σ σ' : FrameZeroForm A} {B B' C C' : FrameOneForm A}
    (hτ : ∀ i, ContDiffOn ℝ 1 (τ i) (A.domain i)) (hσ : ∀ i, ContDiffOn ℝ 1 (σ i) (A.domain i))
    (hσ' : ∀ i, ContDiffOn ℝ 1 (σ' i) (A.domain i))
    (hr : ∀ i, ∀ x ∈ A.domain i, IsRotation (σ i x)) (h : Carries τ B B') (h1 : Carries σ B C)
    (h2 : Carries σ' B' C') : Carries (fun i x => σ' i x * τ i x * star (σ i x)) C C' := by
  intro i x hx μ
  have hO := (A.isOpen_domain i).mem_nhds hx
  have hd {f : FrameZeroForm A} (hf : ∀ i, ContDiffOn ℝ 1 (f i) (A.domain i)) :
      DifferentiableAt ℝ (f i) x := ((hf i).contDiffAt hO).differentiableAt one_ne_zero
  have hs : DifferentiableAt ℝ (fun t => star (σ i t)) x :=
    (contDiff_star.differentiable (by simp)).differentiableAt.comp x (hd hσ)
  have h3 : pderiv μ (fun t => star (σ i t) * σ i t) x = 0 := by
    have h4 : (fun t => star (σ i t) * σ i t) =ᶠ[𝓝 x] fun _ => (1 : End3) :=
      eventually_of_mem hO fun t ht => (hr i t ht).1
    simp [pderiv, h4.fderiv_eq]
  rw [pderiv_mul_end hs (hd hσ), add_eq_zero_iff_eq_neg] at h3
  have h4 := mul_star_of_isRotation (hr i x hx)
  have h5 : star (σ i x) * C i x μ - pderiv μ (fun t => star (σ i t)) x =
      B i x μ * star (σ i x) := by
    rw [← mul_one (star _ * _), ← mul_one (pderiv μ _ x), ← h4, ← mul_assoc, ← mul_assoc, h3,
      mul_assoc (star _) (C i x μ), h1 i x hx μ, mul_sub, ← mul_assoc, (hr i x hx).1]
    noncomm_ring
  have h6 := pderiv_mul_end (f := fun t => σ' i t * τ i t) ((hd hσ').mul (hd hτ)) hs μ
  rw [pderiv_mul_end (hd hσ') (hd hτ)] at h6
  beta_reduce
  rw [h6, ← mul_assoc, ← mul_assoc, h2 i x hx μ, sub_mul, mul_assoc (σ' i x), h i x hx μ]
  have h7 := congrArg (σ' i x * τ i x * ·) h5
  simp only [mul_sub, sub_mul, add_mul, mul_assoc] at h7 ⊢
  rw [← h7]
  abel

end FarTopology.Excision
