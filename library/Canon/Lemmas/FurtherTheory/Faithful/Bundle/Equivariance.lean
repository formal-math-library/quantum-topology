/-
The action of the special unitary group on the determinant line over the representations.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.UnitaryEquation
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Determinant
import Canon.Lemmas.QuantumRep.SUnVelocity

/-!
# The action on the determinant line

The special unitary group acts on the exterior power that contains the determinant lines of
`FurtherTheory.Faithful.RelatorIdempotent`, by unitary matrices that carry the line over a
representation to that over its conjugate.  The connection in the lines is invariant and the orbits
are horizontal, and the stabilisers of the representations act trivially.

## Main results

* `RelatorIdempotent.basic_lineForm`: the connection comes from the quotient by the group.
* `RelatorIdempotent.act_mul_lineIdem_of_smul_eq`: the stabilisers act trivially.
* `RelatorIdempotent.nonempty_relatorLine`: the lines form a `FurtherTheory.Faithful.RelatorLine`.
-/

open FlatConnection QuantumRep.SUn Matrix SUnitEquation
open scoped ContDiff Topology Real Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

theorem hasDerivAt_matrix_iff {ι : Type*} [Fintype ι] {f : ℝ → Matrix ι ι ℂ}
    {f' : Matrix ι ι ℂ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t :=
  (hasDerivAt_pi (φ := f) (φ' := f')).trans (forall_congr' fun _ => hasDerivAt_pi)

theorem hasDerivAt_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ℝ → Matrix ι ι ℂ}
    {f' : Matrix ι ι ℂ} {v : ℝ → ι → ℂ} {v' : ι → ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => f s *ᵥ v s) (f' *ᵥ v t + f t *ᵥ v') t := by
  refine hasDerivAt_pi.2 fun i => (HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_matrix_iff.1 hf i j).mul (hasDerivAt_pi.1 hv j)).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  rfl

/-- The logarithmic velocity of a curve of special unitary matrices is skew-Hermitian and
traceless. -/
theorem exists_hasDerivAt_mul {n : ℕ} {k : ℝ → specialUnitaryGroup (Fin n) ℂ} {t : ℝ}
    (hk : ∀ i j, DifferentiableAt ℝ (fun s => (k s).1 i j) t) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, star X = -X ∧ Matrix.trace X = 0 ∧
      HasDerivAt (fun s => (k s).1) ((k t).1 * X) t := by
  have hK : HasDerivAt (fun s => (k s).1) (Matrix.of fun i j => deriv (fun s => (k s).1 i j) t) t :=
    hasDerivAt_matrix_iff.2 fun i j => (hk i j).hasDerivAt
  generalize Matrix.of (fun i j => deriv (fun s => (k s).1 i j) t) = K' at hK
  have hu : ∀ s, (k s).1 * star (k s).1 = 1 := fun s => (mem_unitaryGroup_iff.1 (k s).2.1)
  have h1 : HasDerivAt (fun s => star (k t).1 * (k (t + s)).1) (star (k t).1 * K') 0 := by
    have h2 : HasDerivAt (fun s => (k s).1) K' (t + 0) := by rwa [add_zero]
    exact (h2.comp_const_add t 0).const_mul _
  obtain ⟨hs, ht⟩ := Velocity.velocity_mem (hasDerivAt_matrix_iff.1 h1)
    (fun s => mem_unitaryGroup_iff.1 ((k t)⁻¹ * k (t + s)).2.1)
    fun s => ((k t)⁻¹ * k (t + s)).2.2
  rw [add_zero, mem_unitaryGroup_iff'.1 (k t).2.1, star_one, mul_one] at hs ht
  exact ⟨_, hs, ht, by rwa [← mul_assoc, hu, one_mul]⟩

/-- A unitary matrix that commutes with some unitary matrices is the exponential of a
skew-Hermitian matrix that commutes with them. -/
theorem exists_exp_eq_of_commute {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ unitaryGroup (Fin n) ℂ)
    (hS : S ⊆ unitaryGroup (Fin n) ℂ) (h : ∀ x ∈ S, Commute k x) :
    ∃ X, star X = -X ∧ (∀ x ∈ S, Commute X x) ∧ NormedSpace.exp X = k := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  let C := StarSubalgebra.centralizer ℂ S
  have hC : IsClosed (C : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    Submodule.closed_of_finiteDimensional C.toSubalgebra.toSubmodule
  have hf : FiniteDimensional ℝ C := inferInstanceAs (FiniteDimensional ℝ
    (C.toSubalgebra.toSubmodule.restrictScalars ℝ))
  have hkC : k ∈ C := (StarSubalgebra.mem_centralizer_iff ℂ).2 fun x hx => by
    refine ⟨(h x hx).eq.symm, ?_⟩
    have hx1 := mem_unitaryGroup_iff'.1 (hS hx)
    have hx2 := mem_unitaryGroup_iff.1 (hS hx)
    calc star x * k = star x * (k * x) * star x := by rw [mul_assoc, mul_assoc, hx2, mul_one]
      _ = k * star x := by rw [(h x hx).eq, ← mul_assoc, hx1, one_mul]
  obtain ⟨X, hX, -, hX'⟩ := UnitaryEquation.exists_exp_eq (A := C) (u := ⟨k, hkC⟩)
    (Unitary.mem_iff.2 ⟨Subtype.ext (mem_unitaryGroup_iff'.1 hk),
      Subtype.ext (mem_unitaryGroup_iff.1 hk)⟩)
  let +nondep : NormedAlgebra ℚ C := .restrictScalars ℚ ℂ _
  refine ⟨X.1, congrArg Subtype.val hX, fun x hx =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 X.2 x hx).1.symm, ?_⟩
  exact (NormedSpace.map_exp C.subtype continuous_subtype_val X).symm.trans
    (congrArg Subtype.val hX')

/-- The exponential of a matrix of trace zero has determinant one. -/
theorem det_exp_eq_one {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Matrix.trace Y = 0) :
    (NormedSpace.exp Y).det = 1 := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  have h0 : HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • Y)).det) 0 0 := by
    rw [← hY]
    refine Velocity.hasDerivAt_det (hasDerivAt_matrix_iff.1 ?_) (by simp)
    simpa using hasDerivAt_exp_smul_const Y (0 : ℝ)
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • Y)).det) 0 t := fun t => by
    have h2 (s : ℝ) : (NormedSpace.exp (s • Y)).det =
        (NormedSpace.exp (t • Y)).det * (NormedSpace.exp ((s - t) • Y)).det := by
      rw [← det_mul, ← NormedSpace.exp_add_of_commute
        (((Commute.refl Y).smul_left _).smul_right _), ← add_smul, add_sub_cancel]
    rw [← sub_self t] at h0
    rw [funext h2]
    exact ((h0.comp_sub_const t t).const_mul _).congr_deriv (mul_zero _)
  simpa using is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) 1 0

variable {g n : ℕ} {d : ZMod n}

/-- The commutators of a matrix with the matrices with given entries. -/
def bracketEntries (X : Matrix (Fin n) (Fin n) ℂ) (e : Fin g × Fin 2 → Fin n → Fin n → ℂ) :
    Fin g × Fin 2 → Fin n → Fin n → ℂ :=
  fun x => X * Matrix.of (e x) - Matrix.of (e x) * X

theorem hasDerivAt_entries_smul {k : ℝ → ConjAct (specialUnitaryGroup (Fin n) ℂ)}
    {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)} {t : ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X)
    (hk : HasDerivAt (fun s => (ConjAct.ofConjAct (k s)).1) ((ConjAct.ofConjAct (k t)).1 * X) t)
    (hγ : DifferentiableAt ℝ (fun s => entries (γ s)) t) :
    HasDerivAt (fun s => entries (k s • γ s)) (conjEntries (ConjAct.ofConjAct (k t)).1
      (deriv (fun s => entries (γ s)) t + bracketEntries X (entries (γ t)))) t := by
  refine hasDerivAt_pi.2 fun x => ?_
  have h1 : HasDerivAt (fun s => ((γ s).1 (some x)).1)
      (Matrix.of (deriv (fun s => entries (γ s)) t x)) t :=
    hasDerivAt_pi.1 hγ.hasDerivAt x
  refine ((hk.mul h1).mul hk.star).congr_deriv ?_
  change (_ * X * Matrix.of (entries (γ t) x) +
    _ * Matrix.of (deriv (fun s => entries (γ s)) t x)) * star _ +
      _ * Matrix.of (entries (γ t) x) * star (_ * X) = _ *
      (Matrix.of (deriv (fun s => entries (γ s)) t x) + (X * Matrix.of (entries (γ t) x) -
        Matrix.of (entries (γ t) x) * X)) * star _
  rw [StarMul.star_mul, hX]
  noncomm_ring

namespace RelatorIdempotent

variable (D : RelatorIdempotent g n d)

/-- The action of a matrix on the exterior power that contains the line. -/
def act (X : Matrix (Fin n) (Fin n) ℂ) : Matrix D.LineIndex D.LineIndex ℂ :=
  D.extPower (D.ext X)

theorem act_one : D.act 1 = 1 := by
  rw [act, map_one, extPower_one]

theorem act_mul (X Y : Matrix (Fin n) (Fin n) ℂ) : D.act (X * Y) = D.act X * D.act Y := by
  rw [act, map_mul, extPower_mul]
  rfl

theorem act_star (X : Matrix (Fin n) (Fin n) ℂ) : D.act (star X) = star (D.act X) := by
  rw [act, map_star, extPower_star]
  rfl

theorem act_mul_star (k : specialUnitaryGroup (Fin n) ℂ) : D.act k.1 * star (D.act k.1) = 1 := by
  rw [← act_star, ← act_mul, mem_unitaryGroup_iff.1 k.2.1, act_one]

theorem star_act_mul (k : specialUnitaryGroup (Fin n) ℂ) : star (D.act k.1) * D.act k.1 = 1 := by
  rw [← act_star, ← act_mul, mem_unitaryGroup_iff'.1 k.2.1, act_one]

theorem act_mul_lineIdem (k : ConjAct (specialUnitaryGroup (Fin n) ℂ))
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    D.act (ConjAct.ofConjAct k).1 * D.lineIdem (entries ρ) =
      D.lineIdem (entries (k • ρ)) * D.act (ConjAct.ofConjAct k).1 := by
  rw [act, lineIdem, ← extPower_mul, D.ext_mul_idem, extPower_mul]
  rfl

theorem lineIdem_smul (k : ConjAct (specialUnitaryGroup (Fin n) ℂ))
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    D.lineIdem (entries (k • ρ)) = D.act (ConjAct.ofConjAct k).1 * D.lineIdem (entries ρ) *
      star (D.act (ConjAct.ofConjAct k).1) := by
  rw [act_mul_lineIdem, mul_assoc, act_mul_star, mul_one]

theorem rangeProj_smul (k : ConjAct (specialUnitaryGroup (Fin n) ℂ))
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    rangeProj (D.lineIdem (entries (k • ρ))) = D.act (ConjAct.ofConjAct k).1 *
      rangeProj (D.lineIdem (entries ρ)) * star (D.act (ConjAct.ofConjAct k).1) := by
  have h := D.star_act_mul (ConjAct.ofConjAct k)
  have h1 : D.lineIdem (entries (k • ρ)) * star (D.lineIdem (entries (k • ρ))) =
      D.act (ConjAct.ofConjAct k).1 * (D.lineIdem (entries ρ) * star (D.lineIdem (entries ρ))) *
        star (D.act (ConjAct.ofConjAct k).1) := by
    rw [lineIdem_smul, StarMul.star_mul, StarMul.star_mul, star_star]
    simp only [mul_assoc]
    rw [← mul_assoc (star (D.act _)), h, one_mul]
  rw [rangeProj, rangeProj, h1, trace_mul_comm, ← mul_assoc, h, one_mul, mul_smul_comm,
    smul_mul_assoc]

theorem hasDerivAt_act {k : ℝ → Matrix (Fin n) (Fin n) ℂ} {X : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hk : HasDerivAt k (k t * X) t) :
    HasDerivAt (fun s => D.act (k s)) (D.act (k t) * fderiv ℝ D.extPower 1 (D.ext X)) t := by
  have hd : Differentiable ℝ D.extPower := D.contDiff_extPower.differentiable (by simp)
  have h1 : HasDerivAt (fun s => D.ext (k s)) (D.ext (k t * X)) t :=
    (LinearMap.toContinuousLinearMap
      (D.ext.toAlgHom.toLinearMap.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt t hk
  have h2 := (hd (D.ext (k t))).hasFDerivAt.comp_hasDerivAt t h1
  rwa [map_mul, fderiv_mul_right hd D.extPower_mul] at h2

/-- The connection in the lines is invariant, and the orbits are horizontal. -/
theorem basic_lineForm (k : ℝ → ConjAct (specialUnitaryGroup (Fin n) ℂ))
    (γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)) (v : ℝ → D.LineIndex → ℂ)
    (t : ℝ)
    (hk : ∀ i j, DifferentiableAt ℝ (fun s => (ConjAct.ofConjAct (k s)).1 i j) t)
    (hγ : DifferentiableAt ℝ (fun s => entries (γ s)) t) (hv : DifferentiableAt ℝ v t)
    (h : ∀ᶠ s in 𝓝 t, star (v s) ⬝ᵥ v s = 1 ∧
      rangeProj (D.lineIdem (entries (γ s))) *ᵥ v s = v s) :
    connectionForm D.lineForm (entries (k t • γ t)) (deriv (fun s => entries (k s • γ s)) t)
        (D.act (ConjAct.ofConjAct (k t)).1 *ᵥ v t)
        (deriv (fun s => D.act (ConjAct.ofConjAct (k s)).1 *ᵥ v s) t) =
      connectionForm D.lineForm (entries (γ t)) (deriv (fun s => entries (γ s)) t) (v t)
        (deriv v t) := by
  obtain ⟨X, hX, hX0, hX'⟩ := exists_hasDerivAt_mul (k := fun s => ConjAct.ofConjAct (k s)) hk
  have hU := D.hasDerivAt_act hX'
  have hγ' := hasDerivAt_entries_smul hX hX' hγ
  have hv' : HasDerivAt (fun s => D.act (ConjAct.ofConjAct (k s)).1 *ᵥ v s)
      (D.act (ConjAct.ofConjAct (k t)).1 *ᵥ (fderiv ℝ D.extPower 1 (D.ext X) *ᵥ v t + deriv v t))
      t := by
    refine (hasDerivAt_mulVec hU hv.hasDerivAt).congr_deriv ?_
    rw [mulVec_add, mulVec_mulVec]
  have h' : ∀ᶠ s in 𝓝 t, star (D.act (ConjAct.ofConjAct (k s)).1 *ᵥ v s) ⬝ᵥ
      (D.act (ConjAct.ofConjAct (k s)).1 *ᵥ v s) = 1 ∧
      rangeProj (D.lineIdem (entries (k s • γ s))) *ᵥ (D.act (ConjAct.ofConjAct (k s)).1 *ᵥ v s) =
        D.act (ConjAct.ofConjAct (k s)).1 *ᵥ v s := by
    filter_upwards [h] with s hs
    have hu := D.star_act_mul (ConjAct.ofConjAct (k s))
    constructor
    · rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hu, vecMul_one,
        hs.1]
    · rw [rangeProj_smul, mulVec_mulVec, mul_assoc, hu, mul_one, ← mulVec_mulVec, hs.2]
  have e1 := connectionForm_lineForm hγ hv h 1
  have e2 := connectionForm_lineForm hγ'.differentiableAt hv'.differentiableAt h' 1
  simp only [fderiv_apply_one_eq_deriv] at e1 e2
  rw [e1, e2, hγ'.deriv, hv'.deriv]
  have h1 := lineIdem_eq_vecMulVec h.self_of_nhds.1 h.self_of_nhds.2
  have h2 : D.form (entries (k t • γ t)) (conjEntries (ConjAct.ofConjAct (k t)).1
      (deriv (fun s => entries (γ s)) t + bracketEntries X (entries (γ t)))) =
      D.form (entries (γ t)) (deriv (fun s => entries (γ s)) t) +
        D.form (entries (γ t)) (bracketEntries X (entries (γ t))) :=
    (D.form_conj _ _ _).trans ((D.isLinearMap_form _).map_add _ _)
  have h3 : _ + D.form (entries (γ t)) (bracketEntries X (entries (γ t))) = 0 :=
    D.form_orbit (γ t) X hX hX0
  have h4 := congrArg Complex.im
    (trace_extPower_mul_fderiv (D.mul_self (γ t)) (D.trace_idem (γ t)) (D.ext X))
  rw [show D.extPower (D.idem (entries (γ t))) = _ from h1.1.symm, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm, ← dotProduct_mulVec, ← Complex.ofReal_natCast, Complex.im_ofReal_mul,
    trace_mul_comm] at h4
  have hu := D.star_act_mul (ConjAct.ofConjAct (k t))
  rw [h2, lineIdem_smul, star_mulVec, vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul,
    ← star_eq_conjTranspose, mul_assoc, mul_assoc, mul_assoc, hu, mul_one, ← mul_assoc, hu, one_mul,
    dotProduct_add, Complex.add_im, h4]
  linear_combination ampleMultiple n d * h3

theorem act_smul (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    D.act (c • X) = c ^ D.order • D.act X := by
  rw [act, extPower, map_smul, map_smul]
  ext s t
  refine (det_smul ((copies D.κ (ampleMultiple n d) (D.ext X)).submatrix _ _) c).trans ?_
  rw [Fintype.card_fin]
  rfl

theorem act_mul_lineIdem_of_smul_eq (k : ConjAct (specialUnitaryGroup (Fin n) ℂ))
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (h : k • ρ = ρ) :
    D.act (ConjAct.ofConjAct k).1 * D.lineIdem (entries ρ) = D.lineIdem (entries ρ) := by
  have hc : ∀ x, Commute (ConjAct.ofConjAct k).1 (ρ.1 (some x)).1 := fun x => by
    have h1 : (ConjAct.ofConjAct k) * ρ.1 (some x) * (ConjAct.ofConjAct k)⁻¹ = ρ.1 (some x) :=
      congrFun (congrArg Subtype.val h) (some x)
    exact congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 h1)
  obtain ⟨X, hX, hXc, hXk⟩ := exists_exp_eq_of_commute (ConjAct.ofConjAct k).2.1
    (S := Set.range fun x => (ρ.1 (some x)).1) (by rintro _ ⟨x, rfl⟩; exact (ρ.1 (some x)).2.1)
    (by rintro _ ⟨x, rfl⟩; exact hc x)
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  set c : ℂ := Matrix.trace X / n with hcn
  set Y : Matrix (Fin n) (Fin n) ℂ := X - c • 1 with hY
  have hcs : star c = -c := by
    rw [hcn, star_div₀, star_natCast, ← trace_conjTranspose, ← star_eq_conjTranspose, hX,
      trace_neg, neg_div]
  have hYs : star Y = -Y := by
    rw [hY, star_sub, hX, star_smul, hcs, star_one, neg_smul]
    abel
  have hYt : Matrix.trace Y = 0 := by
    rw [hY, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, hcn]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [Matrix.trace]
    · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), sub_self]
  have hYc : ∀ x, Commute Y (ρ.1 (some x)).1 := fun x =>
    (hXc _ ⟨x, rfl⟩).sub_left ((Commute.one_left _).smul_left c)
  let K : ℝ → ConjAct (specialUnitaryGroup (Fin n) ℂ) := fun t => ConjAct.toConjAct
    ⟨NormedSpace.exp (t • Y), mem_specialUnitaryGroup_iff.2
      ⟨NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hYs),
      det_exp_eq_one (by rw [trace_smul, hYt, smul_zero])⟩⟩
  have hK : ∀ t, K t • ρ = ρ := fun t => by
    refine Subtype.ext (funext fun x => ?_)
    rcases x with _ | x
    · exact (K t • ρ).2.2.trans ρ.2.2.symm
    · exact mul_inv_eq_iff_eq_mul.2 (Subtype.ext ((hYc x).smul_left t).exp_left.eq)
  have hd : ∀ t, HasDerivAt (fun s => D.act (NormedSpace.exp (s • Y)))
      (D.act (NormedSpace.exp (t • Y)) * fderiv ℝ D.extPower 1 (D.ext Y)) t := fun t =>
    D.hasDerivAt_act (hasDerivAt_exp_smul_const Y t)
  set L := fderiv ℝ D.extPower 1 (D.ext Y)
  set q := D.lineIdem (entries ρ) with hq
  have hcomm : ∀ t : ℝ, D.act (NormedSpace.exp (t • Y)) * q = q * D.act (NormedSpace.exp (t • Y)) :=
    fun t => by
      have := D.act_mul_lineIdem (K t) ρ
      rwa [hK t] at this
  have hLq : L * q = q * L := by
    have h1 := (hd 0).mul_const q
    have h2 := (hd 0).const_mul q
    rw [← funext hcomm] at h2
    have h3 := h1.unique h2
    rwa [zero_smul, NormedSpace.exp_zero, act_one, one_mul] at h3
  obtain ⟨N, hN⟩ := D.exists_trace_ext_mul
  have hqq : q * q = q := by
    rw [hq, lineIdem, ← extPower_mul, D.mul_self]
  have hL0 : L * q = 0 := by
    obtain ⟨v, h, hv, hh, he⟩ := D.exists_lineIdem_eq ρ
    have h1 : Matrix.trace (q * L) = 0 := by
      rw [hq, lineIdem, trace_extPower_mul_fderiv (D.mul_self ρ) (D.trace_idem ρ), trace_mul_comm,
        hN ρ Y hYc, hYt, mul_zero]
    rw [← hqq, ← mul_assoc, hLq, hq, he, vecMulVec_mul, vecMulVec_mul_vecMulVec]
    rw [hq, he, vecMulVec_mul, trace_vecMulVec, dotProduct_comm] at h1
    rw [h1, zero_smul, vecMulVec_zero]
  have hconst : D.act (NormedSpace.exp Y) * q = q := by
    have h1 : ∀ t, HasDerivAt (fun s : ℝ => D.act (NormedSpace.exp (s • Y)) * q) 0 t := fun t => by
      have := (hd t).mul_const q
      rwa [mul_assoc, hL0, mul_zero] at this
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv)
      1 0
    simpa [act_one] using h2
  have hk : (ConjAct.ofConjAct k).1 = Complex.exp c • NormedSpace.exp Y := by
    rw [← hXk, ← sub_add_cancel X (c • 1), add_comm, ← hY, NormedSpace.exp_add_of_commute
      ((Commute.one_left Y).smul_left c), ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  have hcn1 : Complex.exp c ^ n = 1 := by
    have h1 : (ConjAct.ofConjAct k).1.det = 1 := (ConjAct.ofConjAct k).2.2
    rw [hk, det_smul, Fintype.card_fin, det_exp_eq_one hYt, mul_one] at h1
    exact h1
  have hcN : Complex.exp c ^ D.order = 1 := by
    have h1 := hN ρ 1 fun x => Commute.one_left _
    rw [map_one, one_mul, D.trace_idem, trace_one, Fintype.card_fin] at h1
    have h2 : (D.order : ℤ) = n * N := by
      rw [mul_comm]
      exact_mod_cast h1
    rw [← zpow_natCast, h2, _root_.zpow_mul, zpow_natCast, hcn1, _root_.one_zpow]
  rw [hk, act_smul, hcN, one_smul, hconst]

theorem contDiffAt_rangeProj_lineIdem
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    ContDiffAt ℝ ∞ (fun e => rangeProj (D.lineIdem e)) (entries ρ) := by
  have hq := D.contDiffAt_lineIdem ρ
  have h1 : ContDiffAt ℝ ∞ (fun e => D.lineIdem e * star (D.lineIdem e)) (entries ρ) :=
    hq.mul ((starL' ℝ : Matrix D.LineIndex D.LineIndex ℂ ≃L[ℝ] _).contDiff.contDiffAt.comp _ hq)
  obtain ⟨v, h, hv, hh, he⟩ := D.exists_lineIdem_eq ρ
  have h2 : ContDiffAt ℝ ∞ (fun e => Matrix.trace (D.lineIdem e * star (D.lineIdem e)))
      (entries ρ) :=
    ContDiffAt.sum fun i _ => contDiffAt_matrix_iff.1 h1 i i
  refine (h2.inv ?_).smul h1
  rw [he]
  exact trace_vecMulVec_mul_star_ne_zero hv hh

include D in
/-- The powers of the determinant of the images of the idempotents are lines with the curvature of
the prequantum bundle. -/
theorem nonempty_relatorLine : Nonempty (RelatorLine g n d) :=
  ⟨{  ι := D.LineIndex
      proj := fun e => rangeProj (D.lineIdem e)
      contDiffAt_proj := fun ρ => contDiffAt_matrix_iff.1 (D.contDiffAt_rangeProj_lineIdem ρ)
      exists_unit := fun ρ => by
        obtain ⟨v, h, hv, hh, he⟩ := D.exists_lineIdem_eq ρ
        exact ⟨v, hv, by rw [he, rangeProj_vecMulVec hv hh]⟩
      act := D.act
      contDiff_act := fun i j => contDiff_iff_contDiffAt.2 fun e => contDiffAt_matrix_iff.1
        (D.contDiff_extPower.comp ((LinearMap.toContinuousLinearMap
          (D.ext.toAlgHom.toLinearMap.restrictScalars ℝ)).contDiff.comp
            (matrixCLE (Fin n)).contDiff)).contDiffAt i j
      act_one := D.act_one
      act_mul := fun k k' => D.act_mul k.1 k'.1
      act_mul_star := D.act_mul_star
      act_proj := fun k ρ => by
        rw [rangeProj_smul, mul_assoc, star_act_mul, mul_one]
      act_of_smul_eq := fun k ρ h => by
        rw [rangeProj, mul_smul_comm, ← mul_assoc, D.act_mul_lineIdem_of_smul_eq k ρ h]
      form := D.lineForm
      isLinearMap_form := fun ρ =>
        { map_add := fun e e' => by
            rw [lineForm, lineForm, lineForm, (D.isLinearMap_form ρ).map_add, map_add, mul_add,
              mul_add, trace_add, Complex.add_im]
            ring
          map_smul := fun r e => by
            rw [lineForm, lineForm, (D.isLinearMap_form ρ).map_smul, map_smul, mul_smul_comm,
              mul_smul_comm, trace_smul, Complex.smul_im, smul_sub] }
      contDiffAt_form := fun ρ e => by
        have h1 : ContDiffAt ℝ ∞ (fun p : (Fin g × Fin 2 → Fin n → Fin n → ℂ) ×
            (Fin g × Fin 2 → Fin n → Fin n → ℂ) => rangeProj (D.lineIdem p.1) *
              fderiv ℝ D.lineIdem p.1 p.2) (entries ρ, e) :=
          ((D.contDiffAt_rangeProj_lineIdem ρ).comp (entries ρ, e) contDiffAt_fst).mul
            ((((D.contDiffAt_lineIdem ρ).fderiv_right (m := ∞) le_rfl).comp (entries ρ, e)
              contDiffAt_fst).clm_apply contDiffAt_snd)
        have h2 := ContDiffAt.sum fun i (_ : i ∈ Finset.univ) => contDiffAt_matrix_iff.1 h1 i i
        exact (contDiffAt_const.mul (D.contDiffAt_form ρ e)).sub
          (Complex.imCLM.contDiff.contDiffAt.comp _ h2)
      basic := D.basic_lineForm
      curvature := curvature_lineForm }⟩

end RelatorIdempotent

end FurtherTheory.Faithful
