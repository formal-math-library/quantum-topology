/-
Spinor modules of orthogonal representations of simply connected matrix groups.
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.Spinors.Gamma
import Canon.Lemmas.Lie.MatrixGroup.ConnectedGenerated
import Canon.Lemmas.Lie.MatrixGroup.Integration
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spinors of orthogonal representations

An orthogonal representation of even dimension of a simply connected compact group of matrices
lifts to spinors: the quadratic elements of the Clifford algebra give a representation of the
Lie algebra by skew-Hermitian even matrices, which integrates to the group.

## Main definitions and results

* `KTheory.Spinors.quadratic c A`: the quadratic element of a skew matrix `A`.
* `KTheory.Spinors.quadratic_mul_sub`, `KTheory.Spinors.quadratic_bracket`.
* `KTheory.Spinors.coveringSpinors`: spinors from a representation that covers the action.
* `KTheory.Spinors.nonempty_spinorModule`: the lift.
-/

noncomputable section

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.Spinors

variable {p : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
  (c : (Fin p → ℝ) →ₗ[ℝ] Matrix K K ℂ)

/-- The quadratic element `¼ ∑ A j k c(e j) c(e k)`. -/
def quadratic : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] Matrix K K ℂ where
  toFun A := (1 / 4 : ℝ) • ∑ j, ∑ k, A j k • (c (Pi.single j 1) * c (Pi.single k 1))
  map_add' A B := by
    simp only [← smul_add, ← Finset.sum_add_distrib, Matrix.add_apply, add_smul]
  map_smul' r A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_smul, ← Finset.smul_sum,
      smul_comm r (1 / 4 : ℝ)]

omit [DecidableEq K] in
/-- The value of the quadratic element. -/
theorem quadratic_apply (A : Matrix (Fin p) (Fin p) ℝ) :
    quadratic c A = (1 / 4 : ℝ) • ∑ j, ∑ k, A j k • (c (Pi.single j 1) * c (Pi.single k 1)) :=
  rfl

omit [Fintype K] [DecidableEq K] in
/-- A value of `c` in the standard basis. -/
theorem map_eq_sum (v : Fin p → ℝ) : c v = ∑ j, v j • c (Pi.single j 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [map_sum, map_smul]

variable {c} (hc : ∀ v, c v * c v = (v ⬝ᵥ v) • 1)
include hc

/-- The Clifford relation of two vectors. -/
theorem anticomm (u v : Fin p → ℝ) : c u * c v + c v * c u = (2 * (u ⬝ᵥ v)) • 1 := by
  have h := hc (u + v)
  rw [map_add, mul_add, add_mul, add_mul, hc, hc, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm v u] at h
  linear_combination (norm := module) h

/-- A product of two vectors acts on vectors by commutation. -/
theorem mul_commutator (a b v : Fin p → ℝ) :
    c a * c b * c v - c v * (c a * c b) =
      (2 * (b ⬝ᵥ v)) • c a - (2 * (a ⬝ᵥ v)) • c b := by
  calc c a * c b * c v - c v * (c a * c b)
      = c a * (c b * c v + c v * c b) - (c a * c v + c v * c a) * c b := by noncomm_ring
    _ = _ := by
      rw [anticomm hc, anticomm hc, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]

/-- The quadratic element of a skew matrix acts on vectors as the matrix. -/
theorem quadratic_mul_sub {A : Matrix (Fin p) (Fin p) ℝ} (hA : Aᵀ = -A) (v : Fin p → ℝ) :
    quadratic c A * c v - c v * quadratic c A = c (A *ᵥ v) := by
  have hs : ∀ j k, A k j = -A j k := fun j k => congrFun (congrFun hA j) k
  have e1 : ∀ j, ∑ k, A j k * (2 * v k) = 2 * (A *ᵥ v) j := fun j => by
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∀ k, ∑ j, A j k * (2 * v j) = -(2 * (A *ᵥ v) k) := fun k => by
    rw [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hs k j]; ring
  have h : quadratic c A * c v - c v * quadratic c A = (1 / 4 : ℝ) •
      ∑ j, ∑ k, ((A j k * (2 * v k)) • c (Pi.single j 1) -
        (A j k * (2 * v j)) • c (Pi.single k 1)) := by
    rw [quadratic_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_commutator hc, single_one_dotProduct,
      single_one_dotProduct, smul_sub, smul_smul, smul_smul]
  rw [h, map_eq_sum c (A *ᵥ v)]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j k => (A j k * (2 * v j)) • c (Pi.single k 1))]
  simp_rw [← Finset.sum_smul, e1, e2, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add,
    mul_smul, ← Finset.smul_sum]
  module

/-- **The quadratic elements respect brackets.** -/
theorem quadratic_bracket {A B : Matrix (Fin p) (Fin p) ℝ} (hA : Aᵀ = -A) :
    quadratic c A * quadratic c B - quadratic c B * quadratic c A =
      quadratic c (A * B - B * A) := by
  set g : Fin p → Fin p → Matrix K K ℂ := fun j k => c (Pi.single j 1) * c (Pi.single k 1)
  have hs : ∀ j k, A k j = -A j k := fun j k => congrFun (congrFun hA j) k
  have hcol : ∀ j, c (A *ᵥ Pi.single j 1) = ∑ i, A i j • c (Pi.single i 1) := fun j => by
    rw [map_eq_sum c]
    simp
  have h1 : ∀ j k, quadratic c A * g j k - g j k * quadratic c A =
      (∑ i, A i j • g i k) + ∑ i, A i k • g j i := fun j k => by
    calc quadratic c A * g j k - g j k * quadratic c A
        = (quadratic c A * c (Pi.single j 1) - c (Pi.single j 1) * quadratic c A) *
            c (Pi.single k 1) + c (Pi.single j 1) *
            (quadratic c A * c (Pi.single k 1) - c (Pi.single k 1) * quadratic c A) := by
          simp only [g]
          noncomm_ring
      _ = _ := by
        rw [quadratic_mul_sub hc hA, quadratic_mul_sub hc hA, hcol, hcol, Finset.sum_mul,
          Finset.mul_sum]
        simp only [smul_mul_assoc, mul_smul_comm, g]
  have h2 : quadratic c A * quadratic c B - quadratic c B * quadratic c A =
      (1 / 4 : ℝ) • ∑ j, ∑ k, B j k • ((∑ i, A i j • g i k) + ∑ i, A i k • g j i) := by
    rw [quadratic_apply c B, mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm,
      smul_mul_assoc, ← smul_sub, ← h1]
    rfl
  rw [h2, quadratic_apply]
  congr 1
  simp only [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  have e1 : ∑ j, ∑ k, ∑ i, (B j k * A i j) • g i k = ∑ i, ∑ k, (A * B) i k • g i k := by
    simp_rw [Matrix.mul_apply, Finset.sum_smul]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
    simp only [mul_comm (A i _)]
  have e2 : ∑ j, ∑ k, ∑ i, (B j k * A i k) • g j i = -∑ j, ∑ i, (B * A) j i • g j i := by
    simp_rw [Matrix.mul_apply, Finset.sum_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs k i, mul_neg, neg_smul]
  rw [e1, e2]
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  exact (sub_eq_add_neg _ _).symm

omit hc [DecidableEq K] in
/-- The quadratic element of a skew matrix is skew-Hermitian. -/
theorem conjTranspose_quadratic (hh : ∀ v, (c v)ᴴ = c v) {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : Aᵀ = -A) : (quadratic c A)ᴴ = -quadratic c A := by
  have hs : ∀ j k, A k j = -A j k := fun j k => congrFun (congrFun hA j) k
  rw [quadratic_apply, conjTranspose_smul, star_trivial, conjTranspose_sum, ← smul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  simp_rw [conjTranspose_sum, conjTranspose_smul, star_trivial, conjTranspose_mul, hh,
    ← Finset.sum_neg_distrib, ← neg_smul]
  rw [Finset.sum_comm]
  simp only [← hs]

omit hc [DecidableEq K] in
/-- A matrix anticommuting with the vectors commutes with the quadratic elements. -/
theorem commute_quadratic {E : Matrix K K ℂ} (hE : ∀ v, E * c v = -(c v * E))
    (A : Matrix (Fin p) (Fin p) ℝ) : Commute (quadratic c A) E := by
  have h : ∀ u v, c u * c v * E = E * (c u * c v) := fun u v => by
    rw [← mul_assoc E, hE, neg_mul, mul_assoc (c u) E, hE, mul_neg, neg_neg, mul_assoc]
  rw [quadratic_apply, Commute, SemiconjBy]
  simp [Finset.sum_mul, Finset.mul_sum, h]

/-- A curve of vectors turned by `A` is turned by the exponentials of the quadratic element. -/
theorem exp_quadratic_mul {A : Matrix (Fin p) (Fin p) ℝ} (hA : Aᵀ = -A) {w : ℝ → Fin p → ℝ}
    (hw : ∀ t, HasDerivAt w (A *ᵥ w t) t) (t : ℝ) :
    exp (t • quadratic c A) * c (w 0) = c (w t) * exp (t • quadratic c A) := by
  let +nondep : NormedAlgebra ℚ (Matrix K K ℂ) := .restrictScalars ℚ ℝ _
  set S := quadratic c A
  have hcd : ∀ u, HasDerivAt (fun u => c (w u)) (c (A *ᵥ w u)) u := fun u =>
    (LinearMap.toContinuousLinearMap c).hasFDerivAt.comp_hasDerivAt u (hw u)
  set f : ℝ → Matrix K K ℂ := fun u => exp ((-u) • S) * c (w u) * exp (u • S) with hf
  have hfd : ∀ u, HasDerivAt f 0 u := fun u => by
    have d1 : HasDerivAt (fun u : ℝ => exp ((-u) • S)) (exp (u • -S) * -S) u := by
      simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-S) u
    refine ((d1.mul (hcd u)).mul (hasDerivAt_exp_smul_const' S u)).congr_deriv ?_
    simp only [Pi.mul_apply, smul_neg, neg_smul, ← quadratic_mul_sub hc hA (w u), S]
    noncomm_ring
  have h := is_const_of_deriv_eq_zero (fun u => (hfd u).differentiableAt)
    (fun u => (hfd u).deriv) t 0
  simp only [hf, zero_smul, neg_zero, exp_zero, one_mul, mul_one] at h
  rw [← h, neg_smul, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul]

omit hc

/-- The module of spinors of a unitary representation on the standard spinors that covers the
action of the group on `V`, where `q` is the squared length for the coordinates `e`. -/
def coveringSpinors {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [MulAction G V]
    {q : V → ℝ} {m : ℕ} (e : V ≃ₗ[ℝ] (Fin (2 * m) → ℝ)) (hq : ∀ v, q v = e v ⬝ᵥ e v)
    (π : G →* Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (hπ : Continuous π)
    (hU : ∀ g, π g ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (hE : ∀ g, Commute (π g) (spinorGrading m))
    (hc : ∀ g v, π g * complexGamma m (e v) = complexGamma m (e (g • v)) * π g) :
    SpinorModule G V q :=
  have : FiniteDimensional ℝ V := e.symm.finiteDimensional
  let E : V ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    (e.trans (WithLp.linearEquiv 2 ℝ (Fin (2 * m) → ℝ)).symm).toContinuousLinearEquiv
  have hqE : ∀ v, q v = ‖E v‖ ^ 2 := fun v => by
    rw [hq, EuclideanSpace.real_norm_sq_eq]
    simp [E, dotProduct, sq]
  { finiteDimensional := this
    form_pos := fun v hv => by
      rw [hqE]
      exact pow_pos (norm_pos_iff.2 fun h => hv (E.map_eq_zero_iff.1 h)) 2
    m := m
    finrank_eq := by simpa using e.finrank_eq
    rep := π
    continuous_rep := hπ
    rep_mem_unitary := hU
    even := spinorParity m
    rep_even := fun g => commute_spinorGrading_iff.1 (hE g)
    clifford := complexGammaₗ m ∘ₗ e.toLinearMap
    continuous_clifford := LinearMap.continuous_of_finiteDimensional _
    clifford_odd := fun v => complexGamma_odd (e v)
    clifford_conjTranspose := fun v => conjTranspose_complexGamma m (e v)
    clifford_mul_self := fun v => by
      rw [hq]
      exact complexGamma_mul_self m (e v)
    rep_clifford := hc
    continuous_form := by
      simp only [funext hqE]
      exact E.continuous.norm.pow 2
    tendsto_form := by
      simp only [funext hqE]
      exact (tendsto_pow_atTop two_ne_zero).comp
        ((tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin (2 * m)))).comp
          E.toHomeomorph.isClosedEmbedding.tendsto_cocompact) }

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] [SimplyConnectedSpace (matrixSubmonoid G)]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [MulAction G V] {q : V → ℝ}

/-- **Spinors of an orthogonal representation.**  Let a simply connected compact group of unitary
matrices act on `V`, in which `q` is the squared length for the coordinates `e` and is invariant,
let `D X` be the derivative of the action at `X`, and let `D` respect brackets on the Lie
algebra.  If the dimension is even there is a module of spinors. -/
theorem nonempty_spinorModule {m : ℕ} (e : V ≃ₗ[ℝ] (Fin (2 * m) → ℝ))
    (hq : ∀ v, q v = e v ⬝ᵥ e v) (hinv : ∀ (g : G) v, q (g • v) = q v)
    (D : Matrix n n ℂ →ₗ[ℝ] V →ₗ[ℝ] V)
    (hder : ∀ X, ∀ γ : ℝ → G, (∀ t : ℝ, toMatrix G (γ t) = exp (t • X)) →
      ∀ v, HasDerivAt (fun t => e (γ t • v)) (e (D X v)) 0)
    (hbr : ∀ X ∈ Gauge.lieAlgebra (matrixSubmonoid G),
      ∀ Y ∈ Gauge.lieAlgebra (matrixSubmonoid G), ∀ v,
        D (X * Y - Y * X) v = D X (D Y v) - D Y (D X v)) :
    Nonempty (SpinorModule G V q) := by
  classical
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) := .restrictScalars ℚ ℝ _
  set c := complexGammaₗ m
  have hc : ∀ v, c v * c v = (v ⬝ᵥ v) • 1 := fun v =>
    (complexGamma_mul_self m v).trans (Complex.coe_smul _ _)
  -- the group
  let ε : G ≃* matrixSubmonoid G :=
    G.toSubmonoid.equivMapOfInjective _ Subtype.val_injective
  have hε : ∀ g, (ε g : Matrix n n ℂ) = toMatrix G g := fun g => rfl
  have hcε : Continuous fun g : G => ε g :=
    Topology.IsInducing.subtypeVal.continuous_iff.2
      ((continuous_subtype_val.comp continuous_subtype_val) : Continuous fun g : G => toMatrix G g)
  have hcl : IsClosed (matrixSubmonoid G : Set (Matrix n n ℂ)) := by
    have h : IsCompact (Set.range fun g : G => toMatrix G g) :=
      isCompact_range (continuous_subtype_val.comp continuous_subtype_val)
    convert h.isClosed using 1
    ext A
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.2, rfl⟩
  have hginv : ∀ g ∈ matrixSubmonoid G, ∃ h ∈ matrixSubmonoid G, g * h = 1 := fun g hg => by
    obtain ⟨a, ha⟩ := ε.surjective ⟨g, hg⟩
    have h : (⟨g, hg⟩ : matrixSubmonoid G) * ε a⁻¹ = 1 := by
      rw [← ha, ← map_mul, mul_inv_cancel, map_one]
    exact ⟨_, (ε a⁻¹).2, congrArg Subtype.val h⟩
  -- the curves of the action
  let M : Matrix n n ℂ →ₗ[ℝ] Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    LinearMap.toMatrix'.toLinearMap ∘ₗ e.conj.toLinearMap ∘ₗ D
  have hM : ∀ X u, M X *ᵥ u = e (D X (e.symm u)) := fun X u => by
    simp [M, LinearMap.toMatrix'_mulVec, LinearEquiv.conj_apply]
  let γ : ∀ X ∈ Gauge.lieAlgebra (matrixSubmonoid G), ℝ → G := fun X hX t => ε.symm ⟨_, hX t⟩
  have hγ : ∀ X hX t, toMatrix G (γ X hX t) = exp (t • X) := fun X hX t => by
    rw [← hε]; simp [γ]
  have hcurve : ∀ X hX v t, HasDerivAt (fun s => e (γ X hX s • v))
      (M X *ᵥ e (γ X hX t • v)) t := fun X hX v t => by
    have h0 := hder X (γ X hX) (hγ X hX) (γ X hX t • v)
    have hadd : ∀ s, γ X hX s • γ X hX t • v = γ X hX (s + t) • v := fun s => by
      rw [← mul_smul]
      congr 1
      refine ε.injective (Subtype.ext ?_)
      rw [map_mul, Submonoid.coe_mul, hε, hε, hε, hγ, hγ, hγ, add_smul,
        exp_add_of_commute ((Commute.refl X).smul_left s |>.smul_right t)]
    simp only [hadd] at h0
    rw [hM, LinearEquiv.symm_apply_apply]
    have h0' : HasDerivAt (fun s => e (γ X hX (s + t) • v)) (e (D X (γ X hX t • v))) (t + -t) :=
      (add_neg_cancel t).symm ▸ h0
    simpa using HasDerivAt.comp_add_const t (-t) h0'
  have hγ0 : ∀ X hX, γ X hX 0 = 1 := fun X hX =>
    ε.injective (Subtype.ext (by rw [hε, hγ, map_one, zero_smul, exp_zero]; rfl))
  have hskew : ∀ X ∈ Gauge.lieAlgebra (matrixSubmonoid G), (M X)ᵀ = -M X := fun X hX => by
    have hz : ∀ u, u ⬝ᵥ M X *ᵥ u = 0 := fun u => by
      have h := hcurve X hX (e.symm u) 0
      rw [hγ0, one_smul, LinearEquiv.apply_symm_apply] at h
      have h2 : HasDerivAt (fun s => e (γ X hX s • e.symm u) ⬝ᵥ e (γ X hX s • e.symm u))
          (∑ i, ((M X *ᵥ u) i * u i + u i * (M X *ᵥ u) i)) 0 := by
        have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (hasDerivAt_pi.1 h i).mul (hasDerivAt_pi.1 h i)
        simpa [dotProduct, hγ0] using h3
      have h4 := h2.unique ((hasDerivAt_const (0 : ℝ) (q (e.symm u))).congr_of_eventuallyEq
        (Eventually.of_forall fun s => (hq _).symm.trans (hinv _ _)))
      simp only [mul_comm (u _), ← two_mul, ← Finset.mul_sum] at h4
      rw [dotProduct_comm, dotProduct]
      simpa using h4
    refine Matrix.ext fun i j => ?_
    have h := hz (Pi.single i 1 + Pi.single j 1)
    have hi := hz (Pi.single i 1)
    have hj := hz (Pi.single j 1)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_one_dotProduct,
      mulVec_single_one, Matrix.col_apply] at h hi hj
    simp only [transpose_apply, Matrix.neg_apply]
    linarith
  -- integration
  let ψ : Matrix n n ℂ →L[ℝ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
    LinearMap.toContinuousLinearMap (quadratic c ∘ₗ M)
  have hψ : ∀ X, ψ X = quadratic c (M X) := fun _ => rfl
  obtain ⟨π, hπ, hexp⟩ := Gauge.exists_monoidHom_forall_exp hcl hginv ψ fun X hX Y hY => by
    rw [hψ, hψ, hψ, quadratic_bracket hc (hskew X hX)]
    congr 1
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hM, hM, hM, hM, hM,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hbr X hX Y hY, map_sub]
  have hprop : ∀ g : G, π (ε g) ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ ∧
      Commute (π (ε g)) (spinorGrading m) ∧
      ∀ v, π (ε g) * c (e v) = c (e (g • v)) * π (ε g) := by
    suffices h : ∀ A (hA : A ∈ matrixSubmonoid G),
        π ⟨A, hA⟩ ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ ∧
          Commute (π ⟨A, hA⟩) (spinorGrading m) ∧
          ∀ v, π ⟨A, hA⟩ * c (e v) = c (e (ε.symm ⟨A, hA⟩ • v)) * π ⟨A, hA⟩ by
      intro g
      simpa using h _ (ε g).2
    intro A hA
    have hgen := hA
    rw [← Gauge.closure_exp_lieAlgebra_eq hcl hginv] at hgen
    induction hgen using Submonoid.closure_induction with
    | mem B hB =>
      obtain ⟨X, hX, rfl⟩ := hB
      have h1 : (⟨exp X, hA⟩ : matrixSubmonoid G) = ⟨exp ((1 : ℝ) • X), hX 1⟩ :=
        Subtype.ext (by simp)
      rw [h1, hexp X hX, one_smul, hψ]
      have hSk := conjTranspose_quadratic (c := c) (conjTranspose_complexGamma m) (hskew X hX)
      refine ⟨?_, ?_, fun v => ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hSk,
          exp_mul_exp_neg]
      · exact (commute_quadratic (c := c) (spinorGrading_mul_complexGamma m) _).exp_left
      · have h2 := exp_quadratic_mul hc (hskew X hX) (hcurve X hX v) 1
        simpa [hγ0, γ] using h2
    | one =>
      rw [show (⟨1, hA⟩ : matrixSubmonoid G) = 1 from rfl, map_one, map_one]
      exact ⟨one_mem _, Commute.one_left _, fun v => by simp⟩
    | mul B B' hB hB' ihB ihB' =>
      rw [Gauge.closure_exp_lieAlgebra_eq hcl hginv] at hB hB'
      obtain ⟨u1, g1, e1⟩ := ihB hB
      obtain ⟨u2, g2, e2⟩ := ihB' hB'
      rw [show (⟨B * B', hA⟩ : matrixSubmonoid G) = ⟨B, hB⟩ * ⟨B', hB'⟩ from rfl, map_mul,
        map_mul]
      refine ⟨mul_mem u1 u2, g1.mul_left g2, fun v => ?_⟩
      rw [mul_assoc, e2, ← mul_assoc, e1, mul_assoc, ← mul_smul]
  exact ⟨coveringSpinors e hq (π.comp ε.toMonoidHom) (hπ.comp hcε) (fun g => (hprop g).1)
    (fun g => (hprop g).2.1) fun g => (hprop g).2.2⟩

end KTheory.Spinors

end
