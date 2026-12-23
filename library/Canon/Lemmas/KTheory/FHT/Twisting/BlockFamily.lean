/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Twisting.ComponentLift
import Canon.Lemmas.Lie.CompactStrata.Faces
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Projective representations with common phases

For a form `F` on the coordinates that is a multiple of each root on its coroot, each point `w`
has a projective unitary representation of the component of its centraliser with periodic lifts
on the torus and determinant given by `F w` at the coroots.  For a point `a` and the points `w`
of its closed face the conjugates of the lifts by elements of the component of `a` then depend,
up to one common phase, only on the conjugate of the torus point, and multiply up to one common
phase: for two points the product of one representation with the conjugate of the other is
linear.

## Main definitions

* `LieStrata.StarRep`: the representation at one point.
* `LieStrata.StarRep.value`: the conjugates of the lifts.

## Main results

* `LieStrata.IsCompactFrame.nonempty_starRep`: existence.
* `LieStrata.IsCompactFrame.exists_phase`, `LieStrata.IsCompactFrame.exists_phase_mul`: the
  common phases.
-/

open Module LieAlgebra
open scoped Matrix.Norms.L2Operator Matrix Kronecker ComplexConjugate

noncomputable section

namespace LieStrata

/-- Equal products of unitary matrices with conjugate unitary matrices differ by one phase. -/
theorem exists_smul_eq_of_kronecker {δ δ' : Type*} [Fintype δ] [DecidableEq δ] [Fintype δ']
    [DecidableEq δ'] [Nonempty δ] [Nonempty δ'] {A A' : Matrix δ δ ℂ} {B B' : Matrix δ' δ' ℂ}
    (hA : A ∈ Matrix.unitaryGroup δ ℂ) (hA' : A' ∈ Matrix.unitaryGroup δ ℂ)
    (hB : B ∈ Matrix.unitaryGroup δ' ℂ)
    (h : A ⊗ₖ B.map (starRingEnd ℂ) = A' ⊗ₖ B'.map (starRingEnd ℂ)) :
    ∃ c : ℂ, A' = c • A ∧ B' = c • B := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h1
    have h2 := Matrix.mem_unitaryGroup_iff'.1 hA
    rw [show A = 0 from Matrix.ext h1, mul_zero] at h2
    exact zero_ne_one h2
  have happ : ∀ i j a b, A i j * conj (B a b) = A' i j * conj (B' a b) := fun i j a b =>
    congrFun (congrFun h (i, a)) (j, b)
  obtain ⟨a₀, b₀, hab⟩ : ∃ a b, conj (B a b) ≠ 0 := by
    by_contra! h0
    have h1 := Matrix.mem_unitaryGroup_iff'.1 hB
    rw [show B = 0 from Matrix.ext fun a b => by simpa using h0 a b, mul_zero] at h1
    exact zero_ne_one h1
  have hB' : conj (B' a₀ b₀) ≠ 0 := fun h0 => by
    have h1 := happ i j a₀ b₀
    rw [h0, mul_zero] at h1
    exact mul_ne_zero hij hab h1
  set c := conj (B a₀ b₀) / conj (B' a₀ b₀)
  have hAc : A' = c • A := Matrix.ext fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hB', mul_comm (conj _),
      ← happ]
  have hcc : conj c * c = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff'.1 hA'
    rw [hAc, star_smul, smul_mul_smul_comm, Matrix.mem_unitaryGroup_iff'.1 hA] at h1
    have h2 := congrFun (congrFun h1 (Classical.arbitrary δ)) (Classical.arbitrary δ)
    simpa using h2
  refine ⟨c, hAc, Matrix.ext fun a b => ?_⟩
  have h1 := happ i j a b
  rw [hAc, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm] at h1
  have h2 : conj (B a b) = c * conj (B' a b) := mul_left_cancel₀ hij (by rw [h1])
  have h3 := congrArg conj h2
  rw [map_mul, Complex.conj_conj, Complex.conj_conj] at h3
  rw [Matrix.smul_apply, smul_eq_mul, h3, ← mul_assoc, mul_comm c, hcc, one_mul]

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}

variable (b φ τ) in
/-- A projective unitary representation of the component at `w` with periodic lifts on the torus
whose determinant is given by `F w` at the coroots of the roots integral at `w`. -/
structure StarRep (F : LinearMap.BilinForm ℝ (ι → ℝ)) (w : ι → ℝ) where
  /-- The dimension. -/
  dim : ℕ
  /-- It is positive. -/
  dim_pos : 0 < dim
  /-- The representing matrices. -/
  rep : Matrix n n ℂ → Matrix (Fin dim) (Fin dim) ℂ
  /-- The lifts on the torus. -/
  lift : (ι → ℝ) → Matrix (Fin dim) (Fin dim) ℂ
  /-- The form of the determinant of the lifts. -/
  degree : Dual ℝ (ι → ℝ)
  /-- The representing matrices are unitary. -/
  rep_mem : ∀ g ∈ centralizerComponent φ τ (torusPoint b φ w),
    rep g ∈ Matrix.unitaryGroup (Fin dim) ℂ
  /-- They multiply up to scalars. -/
  rep_mul : ∀ g ∈ centralizerComponent φ τ (torusPoint b φ w),
    ∀ h ∈ centralizerComponent φ τ (torusPoint b φ w), ∃ z : ℂ, rep (g * h) = z • (rep g * rep h)
  /-- Their conjugations are continuous. -/
  rep_continuous : ∀ M, ContinuousOn (fun g => rep g * M * star (rep g))
    (centralizerComponent φ τ (torusPoint b φ w) : Set (Matrix n n ℂ))
  /-- The lifts are continuous. -/
  lift_continuous : Continuous lift
  /-- The lifts are unitary. -/
  lift_mem : ∀ x, lift x ∈ Matrix.unitaryGroup (Fin dim) ℂ
  /-- The lifts are a representation. -/
  lift_add : ∀ x y, lift (x + y) = lift x * lift y
  /-- The lifts are periodic. -/
  lift_int : ∀ z, IsIntegral z → lift z = 1
  /-- The lifts lift. -/
  rep_torus : ∀ x, ∃ z : ℂ, rep (torusPoint b φ x) = z • lift x
  /-- The determinant of the lifts. -/
  lift_det : ∀ x, (lift x).det = Complex.exp (2 * Real.pi * Complex.I * degree x)
  /-- Its values at the coroots. -/
  degree_coroot : ∀ β ∈ integralRoots b w, degree (corootOf b τ (rootForm b β)) =
    dim * F w (corootOf b τ (rootForm b β))

namespace StarRep

variable {F : LinearMap.BilinForm ℝ (ι → ℝ)} {w : ι → ℝ} (R : StarRep b φ τ F w)

/-- The conjugate of a lift. -/
def value (g : Matrix n n ℂ) (z : ι → ℝ) : Matrix (Fin R.dim) (Fin R.dim) ℂ :=
  R.rep g * R.lift z * star (R.rep g)

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The conjugates are unitary. -/
theorem value_mem {g : Matrix n n ℂ} (hg : g ∈ centralizerComponent φ τ (torusPoint b φ w))
    (z : ι → ℝ) : R.value g z ∈ Matrix.unitaryGroup (Fin R.dim) ℂ :=
  mul_mem (mul_mem (R.rep_mem g hg) (R.lift_mem z)) (Unitary.star_mem (R.rep_mem g hg))

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The values of the degree on the unit vectors are integers. -/
theorem exists_degree_eq [DecidableEq ι] (j : ι) : ∃ k : ℤ, R.degree (Pi.single j 1) = k := by
  have hint : IsIntegral (Pi.single j 1 : ι → ℝ) := fun i =>
    ⟨if i = j then 1 else 0, by simp [Pi.single_apply]⟩
  have h := R.lift_det (Pi.single j 1)
  rw [R.lift_int _ hint, Matrix.det_one] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h.symm
  have h1 : (R.degree (Pi.single j 1) : ℂ) = k :=
    mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hk]; ring)
  exact ⟨k, by exact_mod_cast h1⟩

end StarRep

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ) {F : LinearMap.BilinForm ℝ (ι → ℝ)}
  (hFr : ∀ α ∈ rootForms b, ∃ q : ℤ, ∀ x, F x (corootOf b τ α) = q * α x)
include hF hFr

/-- **Every point has a representation.** -/
theorem nonempty_starRep (w : ι → ℝ) : Nonempty (StarRep b φ τ F w) := by
  obtain ⟨k, s, U, μ, hk, hu, hm, hc, hUc, hUu, hUa, hUi, ht, hd, hμ⟩ :=
    hF.exists_projective_unitary w (F w) fun β hβ => by
      obtain ⟨q, hq⟩ := hFr _ (rootForm_mem_rootForms_of_mem hβ)
      obtain ⟨l, hl⟩ := hβ.2.2
      exact ⟨q * l, by
        show F w (corootOf b τ (rootForm b β)) = _
        rw [hq, hl, Int.cast_mul]⟩
  exact ⟨⟨k, hk, s, U, μ, hu, hm, hc, hUc, hUu, hUa, hUi, ht, hd, hμ⟩⟩

variable {a w w' : ι → ℝ} (hw : w ∈ hF.closedFace a) (hw' : w' ∈ hF.closedFace a)
include hw hw'

/-- The product of a representation with a conjugate one is linear on the centraliser of `a`. -/
theorem exists_pairLift (R : StarRep b φ τ F w) (R' : StarRep b φ τ F w') :
    ∃ f : Matrix n n ℂ → Matrix (Fin R.dim × Fin R'.dim) (Fin R.dim × Fin R'.dim) ℂ,
      (∀ g ∈ centralizerComponent φ τ (torusPoint b φ a),
        ∀ h ∈ centralizerComponent φ τ (torusPoint b φ a), f (g * h) = f g * f h) ∧
      ∀ k ∈ centralizerComponent φ τ (torusPoint b φ a), ∀ z,
        f (k * torusPoint b φ z * k.adjugate) =
          R.value k z ⊗ₖ (R'.value k z).map (starRingEnd ℂ) := by
  have hK := hF.centralizerComponent_le_of_mem_closedFace hw
  have hK' := hF.centralizerComponent_le_of_mem_closedFace hw'
  have : Nonempty (Fin R.dim) := ⟨⟨0, R.dim_pos⟩⟩
  have : Nonempty (Fin R'.dim) := ⟨⟨0, R'.dim_pos⟩⟩
  choose d hd using R.exists_degree_eq
  choose d' hd' using R'.exists_degree_eq
  set y : ι → ℤ := fun j => R'.dim * d j - R.dim * d' j
  have hy : ∀ z, weightForm y z = R'.dim * R.degree z - R.dim * R'.degree z := fun z => by
    conv_rhs => rw [pi_eq_sum_univ' z]
    simp only [map_sum, map_smul, smul_eq_mul, weightForm_apply, hd, hd', y, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hcu : ∀ {δ : ℕ} {A : Matrix (Fin δ) (Fin δ) ℂ}, A ∈ Matrix.unitaryGroup (Fin δ) ℂ →
      A.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (Fin δ) ℂ := fun {δ A} hA => by
    have h1 := congrArg (fun M => M.map (starRingEnd ℂ)) (Matrix.mem_unitaryGroup_iff'.1 hA)
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [Matrix.map_mul] at h1
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h1
    refine Eq.trans ?_ h1
    congr 1
  have hku : ∀ {A : Matrix (Fin R.dim) (Fin R.dim) ℂ} {B : Matrix (Fin R'.dim) (Fin R'.dim) ℂ},
      A ∈ Matrix.unitaryGroup (Fin R.dim) ℂ → B ∈ Matrix.unitaryGroup (Fin R'.dim) ℂ →
      A ⊗ₖ B.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (Fin R.dim × Fin R'.dim) ℂ :=
    fun hA hB => Matrix.kronecker_mem_unitary hA (hcu hB)
  have hmap : ∀ (c : ℂ) (A : Matrix (Fin R'.dim) (Fin R'.dim) ℂ),
      (c • A).map (starRingEnd ℂ) = conj c • A.map (starRingEnd ℂ) :=
    fun c A => Matrix.map_smul' _ c A (map_mul _)
  let r : Matrix n n ℂ → Matrix (Fin R.dim × Fin R'.dim) (Fin R.dim × Fin R'.dim) ℂ :=
    fun g => R.rep g ⊗ₖ (R'.rep g).map (starRingEnd ℂ)
  let U : (ι → ℝ) → Matrix (Fin R.dim × Fin R'.dim) (Fin R.dim × Fin R'.dim) ℂ :=
    fun z => R.lift z ⊗ₖ (R'.lift z).map (starRingEnd ℂ)
  refine Exists.elim (hF.exists_componentLift a r U y
    (fun g hg => hku (R.rep_mem g (hK hg)) (R'.rep_mem g (hK' hg)))
    (fun g hg h hh => ?_) (fun M => ?_) ?_ (fun z => hku (R.lift_mem z) (R'.lift_mem z))
    (fun z z' => ?_) (fun z hz => ?_) (fun z => ?_) (fun z => ?_) (fun β hβ => ?_)) ?_
  · obtain ⟨c, hc⟩ := R.rep_mul g (hK hg) h (hK hh)
    obtain ⟨c', hc'⟩ := R'.rep_mul g (hK' hg) h (hK' hh)
    refine ⟨conj c' * c, ?_⟩
    simp only [r, hc, hc', ← Matrix.mul_kronecker_mul, hmap, Matrix.map_mul, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul]
  · -- the conjugation of a product of matrix units is a product of conjugations
    have hexp : ∀ g, r g * M * star (r g) = ∑ i, ∑ j, M i j •
        ((R.rep g * Matrix.single i.1 j.1 1 * star (R.rep g)) ⊗ₖ
          (R'.rep g * Matrix.single i.2 j.2 1 * star (R'.rep g)).map (starRingEnd ℂ)) := fun g => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hs : (Matrix.single i j (M i j) : Matrix (Fin R.dim × Fin R'.dim) _ ℂ) =
          M i j • (Matrix.single i.1 j.1 (1 : ℂ) ⊗ₖ
            (Matrix.single i.2 j.2 (1 : ℂ)).map (starRingEnd ℂ)) := by
        rw [Matrix.map_single _ _ _ (starRingEnd ℂ), map_one, Matrix.single_kronecker_single,
          one_mul, Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hs, mul_smul_comm, smul_mul_assoc]
      simp only [r, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, Matrix.map_mul]
      congr 1
    simp only [hexp]
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ContinuousOn.fun_const_smul ?_ (M i j)
    refine continuousOn_pi.2 fun p => continuousOn_pi.2 fun q => ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.map_apply]
    refine ContinuousOn.mul ?_ (Complex.continuous_conj.comp_continuousOn ?_)
    · exact (continuous_apply q.1).comp_continuousOn ((continuous_apply p.1).comp_continuousOn
        ((R.rep_continuous _).mono hK))
    · exact (continuous_apply q.2).comp_continuousOn ((continuous_apply p.2).comp_continuousOn
        ((R'.rep_continuous _).mono hK'))
  · refine continuous_matrix fun p q => ?_
    exact ((continuous_apply q.1).comp ((continuous_apply p.1).comp R.lift_continuous)).mul
      (Complex.continuous_conj.comp ((continuous_apply q.2).comp ((continuous_apply p.2).comp
        R'.lift_continuous)))
  · simp only [U, R.lift_add, R'.lift_add, ← Matrix.mul_kronecker_mul, Matrix.map_mul]
  · simp only [U, R.lift_int z hz, R'.lift_int z hz]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_kronecker_one]
  · obtain ⟨c, hc⟩ := R.rep_torus z
    obtain ⟨c', hc'⟩ := R'.rep_torus z
    refine ⟨conj c' * c, ?_⟩
    simp only [r, U, hc, hc', hmap, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul]
  · show (R.lift z ⊗ₖ (R'.lift z).map (starRingEnd ℂ)).det = _
    rw [Matrix.det_kronecker, ← RingHom.mapMatrix_apply, ← RingHom.map_det, R.lift_det,
      R'.lift_det, Fintype.card_fin,
      Fintype.card_fin, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, weightCharacter, hy]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  · obtain ⟨l, hl⟩ := hβ.2.2
    have hmem : rootForm b β ∈ rootForms b := rootForm_mem_rootForms_of_mem hβ
    obtain ⟨q, hq⟩ := hFr _ hmem
    have hβw : β ∈ integralRoots b w := ⟨hβ.1, hβ.2.1, l, hw.2 _ hmem l hl⟩
    have hβw' : β ∈ integralRoots b w' := ⟨hβ.1, hβ.2.1, l, hw'.2 _ hmem l hl⟩
    show weightForm y (corootOf b τ (rootForm b β)) = 0
    rw [hy, R.degree_coroot β hβw, R'.degree_coroot β hβw', hq, hq, hw.2 _ hmem l hl,
      hw'.2 _ hmem l hl]
    ring
  · rintro f ⟨-, hfm, hf⟩
    refine ⟨f, hfm, fun k hk z => ?_⟩
    rw [hf k hk z]
    simp only [r, U, StarRep.value, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.map_mul]
    congr 1

omit hw hw' in
/-- **The conjugates of the lifts depend only on the element, up to one phase.** -/
theorem exists_phase {a : ι → ℝ} {P : Type*} (w : P → ι → ℝ) (R : ∀ p, StarRep b φ τ F (w p))
    {k k' : Matrix n n ℂ} (hk : k ∈ centralizerComponent φ τ (torusPoint b φ a))
    (hk' : k' ∈ centralizerComponent φ τ (torusPoint b φ a)) {z z' : ι → ℝ}
    (h : k * torusPoint b φ z * k.adjugate = k' * torusPoint b φ z' * k'.adjugate) :
    ∃ c : ℂ, ∀ p, w p ∈ hF.closedFace a → (R p).value k' z' = c • (R p).value k z := by
  by_cases hP : ∃ p, w p ∈ hF.closedFace a
  swap
  · push Not at hP
    exact ⟨1, fun p hp => absurd hp (hP p)⟩
  obtain ⟨p₀, hp₀⟩ := hP
  have key : ∀ p, w p ∈ hF.closedFace a → ∃ c : ℂ, (R p₀).value k' z' = c • (R p₀).value k z ∧
      (R p).value k' z' = c • (R p).value k z := by
    intro p hp
    have : Nonempty (Fin (R p₀).dim) := ⟨⟨0, (R p₀).dim_pos⟩⟩
    have : Nonempty (Fin (R p).dim) := ⟨⟨0, (R p).dim_pos⟩⟩
    obtain ⟨f, -, hf⟩ := hF.exists_pairLift hFr hp₀ hp (R p₀) (R p)
    have h1 := congrArg f h
    rw [hf k hk, hf k' hk'] at h1
    have hK₀ := hF.centralizerComponent_le_of_mem_closedFace hp₀
    have hK := hF.centralizerComponent_le_of_mem_closedFace hp
    exact exists_smul_eq_of_kronecker ((R p₀).value_mem (hK₀ hk) z)
      ((R p₀).value_mem (hK₀ hk') z') ((R p).value_mem (hK hk) z) h1
  obtain ⟨c₀, hc₀, -⟩ := key p₀ hp₀
  refine ⟨c₀, fun p hp => ?_⟩
  obtain ⟨c, hc, hc'⟩ := key p hp
  have hu := (R p₀).value_mem (hF.centralizerComponent_le_of_mem_closedFace hp₀ hk) z
  have hcc : c = c₀ := by
    have h2 := congrArg (fun M => star ((R p₀).value k z) * M) (hc.symm.trans hc₀)
    simp only [mul_smul_comm, Matrix.mem_unitaryGroup_iff'.1 hu] at h2
    simpa using congrFun (congrFun h2 ⟨0, (R p₀).dim_pos⟩) ⟨0, (R p₀).dim_pos⟩
  rw [← hcc]
  exact hc'

omit hw hw' in
/-- **The conjugates of the lifts multiply up to one phase.** -/
theorem exists_phase_mul {a : ι → ℝ} {P : Type*} (w : P → ι → ℝ)
    (R : ∀ p, StarRep b φ τ F (w p)) {k₁ k₂ k₃ : Matrix n n ℂ}
    (hk₁ : k₁ ∈ centralizerComponent φ τ (torusPoint b φ a))
    (hk₂ : k₂ ∈ centralizerComponent φ τ (torusPoint b φ a))
    (hk₃ : k₃ ∈ centralizerComponent φ τ (torusPoint b φ a)) {z₁ z₂ z₃ : ι → ℝ}
    (h : k₁ * torusPoint b φ z₁ * k₁.adjugate * (k₂ * torusPoint b φ z₂ * k₂.adjugate) =
      k₃ * torusPoint b φ z₃ * k₃.adjugate) :
    ∃ c : ℂ, ∀ p, w p ∈ hF.closedFace a →
      (R p).value k₃ z₃ = c • ((R p).value k₁ z₁ * (R p).value k₂ z₂) := by
  by_cases hP : ∃ p, w p ∈ hF.closedFace a
  swap
  · push Not at hP
    exact ⟨1, fun p hp => absurd hp (hP p)⟩
  obtain ⟨p₀, hp₀⟩ := hP
  have htK := hF.torusPoint_mem_centralizerComponent a
  have key : ∀ p, w p ∈ hF.closedFace a → ∃ c : ℂ,
      (R p₀).value k₃ z₃ = c • ((R p₀).value k₁ z₁ * (R p₀).value k₂ z₂) ∧
      (R p).value k₃ z₃ = c • ((R p).value k₁ z₁ * (R p).value k₂ z₂) := by
    intro p hp
    have : Nonempty (Fin (R p₀).dim) := ⟨⟨0, (R p₀).dim_pos⟩⟩
    have : Nonempty (Fin (R p).dim) := ⟨⟨0, (R p).dim_pos⟩⟩
    obtain ⟨f, hfm, hf⟩ := hF.exists_pairLift hFr hp₀ hp (R p₀) (R p)
    have h1 := congrArg f h
    rw [hfm _ (mul_mem (mul_mem hk₁ (htK z₁)) (hF.adjugate_mem_centralizerComponent hk₁))
      _ (mul_mem (mul_mem hk₂ (htK z₂)) (hF.adjugate_mem_centralizerComponent hk₂)),
      hf k₁ hk₁, hf k₂ hk₂, hf k₃ hk₃, ← Matrix.mul_kronecker_mul, ← Matrix.map_mul] at h1
    have hK₀ := hF.centralizerComponent_le_of_mem_closedFace hp₀
    have hK := hF.centralizerComponent_le_of_mem_closedFace hp
    exact exists_smul_eq_of_kronecker
      (mul_mem ((R p₀).value_mem (hK₀ hk₁) z₁) ((R p₀).value_mem (hK₀ hk₂) z₂))
      ((R p₀).value_mem (hK₀ hk₃) z₃)
      (mul_mem ((R p).value_mem (hK hk₁) z₁) ((R p).value_mem (hK hk₂) z₂)) h1
  obtain ⟨c₀, hc₀, -⟩ := key p₀ hp₀
  refine ⟨c₀, fun p hp => ?_⟩
  obtain ⟨c, hc, hc'⟩ := key p hp
  have hK₀ := hF.centralizerComponent_le_of_mem_closedFace hp₀
  have hu := mul_mem ((R p₀).value_mem (hK₀ hk₁) z₁) ((R p₀).value_mem (hK₀ hk₂) z₂)
  have hcc : c = c₀ := by
    have h2 := congrArg
      (fun M => star ((R p₀).value k₁ z₁ * (R p₀).value k₂ z₂) * M) (hc.symm.trans hc₀)
    simp only [mul_smul_comm, Matrix.mem_unitaryGroup_iff'.1 hu] at h2
    simpa using congrFun (congrFun h2 ⟨0, (R p₀).dim_pos⟩) ⟨0, (R p₀).dim_pos⟩
  rw [← hcc]
  exact hc'

end IsCompactFrame

end LieStrata
