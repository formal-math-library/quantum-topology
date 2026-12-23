/-
Twisted holomorphic forms at the representation of the quaternion group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.FrameForms
import Canon.Lemmas.QuantumRep.SUnBlock

/-!
# Twisted forms at the class of the quaternion group

The surface group of genus two has a representation onto the quaternion group.  Its adjoint
representation is the sum of three real characters, one for each quaternion unit.  So a twisted
holomorphic form is the sum of three components, and each component is unique up to a factor.

## Main definitions and results

* `FurtherNotions.HitchinOperator.quaternionUnit`: the units.
* `FurtherNotions.HitchinOperator.exists_quaternionRep`: the representation.
* `FurtherNotions.HitchinOperator.isAdjointDifferential_component`: the components of a form.
* `FurtherNotions.HitchinOperator.exists_eq_mul_of_component`: they are unique up to a factor.
-/

open Complex FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge Matrix QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped commutatorElement ComplexConjugate MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherNotions.HitchinOperator

/-! ### The quaternion units -/

/-- The quaternion units as matrices. -/
def quaternionUnit (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![I, 0; 0, -I], !![0, 1; -1, 0], !![0, I; I, 0]] a

/-- The units are skew-Hermitian. -/
theorem star_quaternionUnit (a : Fin 3) : star (quaternionUnit a) = -quaternionUnit a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [quaternionUnit]

/-- The squares of the units. -/
theorem quaternionUnit_mul_self (a : Fin 3) : quaternionUnit a * quaternionUnit a = -1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [quaternionUnit]

/-- The units have trace zero. -/
theorem trace_quaternionUnit (a : Fin 3) : (quaternionUnit a).trace = 0 := by
  fin_cases a <;> simp [quaternionUnit, Matrix.trace_fin_two]

/-- The units lie in `SU(2)`. -/
theorem quaternionUnit_mem (a : Fin 3) : quaternionUnit a ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_quaternionUnit, mul_neg,
    quaternionUnit_mul_self, neg_neg]
  refine ⟨rfl, ?_⟩
  fin_cases a <;> simp [quaternionUnit, det_fin_two]

/-- The component of a matrix along a unit. -/
def component (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  (-2⁻¹ : ℂ) • Matrix.traceLinearMap (Fin 2) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (quaternionUnit a)

/-- The component as a trace. -/
theorem component_apply (a : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    component a M = -2⁻¹ * (M * quaternionUnit a).trace :=
  rfl

/-- The component of a multiple of the unit. -/
theorem component_smul_quaternionUnit (a : Fin 3) (c : ℂ) :
    component a (c • quaternionUnit a) = c := by
  rw [map_smul, component_apply, quaternionUnit_mul_self]
  simp

/-- A matrix of trace zero is the sum of its components. -/
theorem sum_component {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.trace = 0) :
    ∑ a, component a M • quaternionUnit a = M := by
  rw [Matrix.trace_fin_two] at hM
  have h := eq_neg_of_add_eq_zero_right hM
  ext i j
  simp only [component_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [quaternionUnit, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h] <;>
    ring_nf <;> simp <;> ring

/-- The components of a skew-Hermitian matrix are real. -/
theorem ofReal_re_component (a : Fin 3) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : star M = -M) :
    ((component a M).re : ℂ) = component a M := by
  have h : conj (M * quaternionUnit a).trace = (M * quaternionUnit a).trace := by
    refine (Matrix.trace_conjTranspose _).symm.trans ?_
    rw [← Matrix.star_eq_conjTranspose, star_mul, hM, star_quaternionUnit, neg_mul_neg,
      Matrix.trace_mul_comm]
  refine conj_eq_iff_re.1 ?_
  rw [component_apply, map_mul, h]
  simp [Complex.conj_ofNat]

/-- The sign of the adjoint action of a generator on a unit: the first generators of the two handles
act as the first two units, the others trivially. -/
def generatorSign (a : Fin 3) (x : Fin 2 × Fin 2) : ℝ :=
  if x.2 = 0 ∧ a ≠ x.1.castSucc then -1 else 1

/-- The conjugation of a unit by another one. -/
theorem conj_quaternionUnit (a : Fin 3) (i : Fin 2) :
    quaternionUnit i.castSucc * quaternionUnit a * star (quaternionUnit i.castSucc) =
      (generatorSign a (i, 0) : ℂ) • quaternionUnit a := by
  ext k l
  fin_cases a <;> fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [quaternionUnit, generatorSign, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### The representation -/

/-- **The representation onto the quaternion group**: one generator of each handle goes to a unit,
the other one to `1`. -/
theorem exists_quaternionRep (J : Fin 2 → Fin 2) : ∃ ρ : IrreducibleRep 2 2 0,
    (∀ i : Fin 2, ρ.holonomy (FreeGroup.of (i, J i)) = quaternionUnit i.castSucc) ∧
      ∀ x : Fin 2 × Fin 2, x.2 ≠ J x.1 → ρ.holonomy (FreeGroup.of x) = 1 := by
  let t : Tuple 2 2 := fun x => if x.2 = J x.1 then ⟨_, quaternionUnit_mem x.1.castSucc⟩ else 1
  have hJ : ∀ i, t (i, J i) = ⟨_, quaternionUnit_mem i.castSucc⟩ := fun i => if_pos rfl
  have h1 : ∀ x : Fin 2 × Fin 2, x.2 ≠ J x.1 → t x = 1 := fun x hx => if_neg hx
  have ht : IsIrreducible t := by
    refine ⟨two_pos, eq_bot_or_eq_top_of_centraliser two_pos t fun k hk => ?_⟩
    have hJk : ∀ i : Fin 2, quaternionUnit i.castSucc * k.1 = k.1 * quaternionUnit i.castSucc :=
      fun i => by
        have h := hk (i, J i)
        rw [hJ] at h
        exact congrArg Subtype.val h.symm
    have ha : quaternionUnit 0 * k.1 = k.1 * quaternionUnit 0 := hJk 0
    have hb : quaternionUnit 1 * k.1 = k.1 * quaternionUnit 1 := hJk 1
    have hc : k.1 = k.1 0 0 • 1 := by
      have h1 := congrFun₂ ha 0 1
      have h2 := congrFun₂ ha 1 0
      have h3 := congrFun₂ hb 0 1
      simp only [quaternionUnit, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val] at h1 h2 h3
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination (-2⁻¹ * I) * h1 + k.1 0 1 * I_mul_I
      · linear_combination (2⁻¹ * I) * h2 + k.1 1 0 * I_mul_I
      · linear_combination h3
    refine Subgroup.mem_center_iff.2 fun x => Subtype.ext ?_
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hc, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      one_mul]
  have hr : FreeGroup.lift t (FreeGroup.mk (surfaceWord 2)) = (specialUnitaryCentre 2 0).1 := by
    have hc : ∀ i, ⁅t (i, 0), t (i, 1)⁆ = 1 := fun i => by
      obtain h | h : J i = 0 ∨ J i = 1 := by omega
      · rw [h1 (i, 1) (by simp [h]), commutatorElement_one_right]
      · rw [h1 (i, 0) (by simp [h]), commutatorElement_one_left]
    rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod]
    simp [hc, QuantumRep.SUn.Deformation.centre_zero]
  obtain ⟨ρ, hρ⟩ := exists_tuple_eq ht hr
  refine ⟨ρ, fun i => ?_, fun x hx => ?_⟩ <;> rw [← values_tuple, hρ]
  exacts [congrArg Subtype.val (hJ i), congrArg Subtype.val (h1 x hx)]

section Cocycle

variable {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d} {v w : FreeGroup (Fin g × Fin 2)}
  (hw : ρ.holonomy w = 1)

include hw

/-- The value of a representation at a commutator with an element of its kernel. -/
theorem holonomy_commutator : ρ.holonomy ⁅v, w⁆ = 1 := by
  have h : FreeGroup.lift (fun x => ρ.1.1 (some x)) w = 1 := Subtype.ext hw
  rw [IrreducibleRep.holonomy, map_commutatorElement, h, commutatorElement_one_right]
  rfl

/-- The value of a cocycle at a commutator with an element of the kernel. -/
theorem tangentCocycle_commutator (c : ρ.tangentCocycles) :
    c.1 ⁅v, w⁆ = ρ.holonomy v * c.1 w * star (ρ.holonomy v) - c.1 w := by
  have h1 := c.2.2.1 ⁅v, w⁆ (w * v)
  have h2 : ⁅v, w⁆ * (w * v) = v * w := by
    rw [commutatorElement_def]
    group
  rw [h2, holonomy_commutator hw, c.2.2.1, c.2.2.1, hw, one_mul, star_one, mul_one, one_mul,
    mul_one] at h1
  rw [eq_sub_iff_add_eq, ← add_right_cancel_iff (a := c.1 v), add_assoc, ← h1, add_comm]

end Cocycle

/-- Three solutions of one linear equation are linearly dependent up to the multiples of a further
one. -/
theorem exists_relation {a : Fin 3} {t : Fin 3 → Fin 2 × Fin 2 → ℝ}
    (ht : ∀ k, ∑ i, (generatorSign a (i, 0) - 1) * t k (i, 1) = 0) :
    ∃ (r : Fin 3 → ℝ) (s : ℝ), r ≠ 0 ∧ ∀ x, ∑ k, r k * t k x = s * (generatorSign a x - 1) := by
  obtain ⟨α, hα⟩ : ∃ α : Fin 2 → ℝ, ∀ i, generatorSign a (i, 0) - 1 = α i := ⟨_, fun i => rfl⟩
  have hD : α 0 ^ 2 + α 1 ^ 2 ≠ 0 := by
    rw [← hα, ← hα]
    fin_cases a <;> norm_num [generatorSign]
  have h : ¬LinearIndependent ℝ fun k : Fin 3 => (α 1 * t k (0, 0) - α 0 * t k (1, 0),
      α 1 * t k (0, 1) - α 0 * t k (1, 1)) := fun hn => by
    simpa using hn.fintype_card_le_finrank
  obtain ⟨r, hr, k, hk⟩ := Fintype.not_linearIndependent_iff.1 h
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  have h3 : ∑ k, r k * ∑ i, α i * t k (i, 1) = 0 := by simp [← hα, ht]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Prod.smul_mk, Prod.mk_add_mk, Prod.fst_zero,
    Prod.snd_zero, smul_eq_mul] at h1 h2 h3
  refine ⟨r, (α 0 * ∑ k, r k * t k (0, 0) + α 1 * ∑ k, r k * t k (1, 0)) / (α 0 ^ 2 + α 1 ^ 2),
    fun hn => hk (congrFun hn k), fun ⟨i, j⟩ => ?_⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [hα, div_mul_eq_mul_div, eq_div_iff hD, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · linear_combination α 1 * h1
    · linear_combination -α 0 * h1
  · rw [show generatorSign a (i, 1) = 1 from if_neg (by simp), sub_self, mul_zero]
    refine (mul_eq_zero.1 (?_ : (α 0 ^ 2 + α 1 ^ 2) * _ = 0)).resolve_left hD
    rw [Fin.sum_univ_three]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · linear_combination α 1 * h2 + α 0 * h3
    · linear_combination -α 0 * h2 + α 1 * h3

section Forms

variable {ρ : IrreducibleRep 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} {a : Fin 3}
  {φ ψ : ℂ → ℂ} {f : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  (h0 : ∀ i : Fin 2, ρ.holonomy (FreeGroup.of (i, 0)) = quaternionUnit i.castSucc)
  (h1 : ∀ i : Fin 2, ρ.holonomy (FreeGroup.of (i, 1)) = 1)

include h0 h1

/-- The generators act on the units by signs. -/
theorem conj_holonomy (a : Fin 3) (x : Fin 2 × Fin 2) :
    ρ.holonomy (FreeGroup.of x) * quaternionUnit a * star (ρ.holonomy (FreeGroup.of x)) =
      (generatorSign a x : ℂ) • quaternionUnit a := by
  obtain ⟨i, j⟩ := x
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [h0, conj_quaternionUnit]
  · simp [h1, generatorSign]

/-- The generators act on the components by signs. -/
theorem component_conj_holonomy (a : Fin 3) (x : Fin 2 × Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    component a (ρ.holonomy (FreeGroup.of x) * M * star (ρ.holonomy (FreeGroup.of x))) =
      generatorSign a x * component a M := by
  obtain ⟨i, j⟩ := x
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have h := conj_quaternionUnit a i
    rw [star_quaternionUnit, mul_neg, ← neg_mul, ← neg_mul, ← star_quaternionUnit] at h
    rw [h0, component_apply, component_apply, mul_assoc, mul_assoc, Matrix.trace_mul_comm,
      mul_assoc, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  · simp [h1, generatorSign]

/-- The components of a twisted form are twisted forms. -/
theorem isAdjointDifferential_component (hf : IsAdjointDifferential h ρ f) (a : Fin 3) :
    IsAdjointDifferential h ρ fun z => component a (f z) • quaternionUnit a := by
  refine ⟨fun i j => ?_, fun z => ?_, fun x z => ?_⟩
  · let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((component a).smulRight (quaternionUnit a i j))
    exact L.differentiable.comp_differentiableOn (differentiableOn_of_isAdjointDifferential hf)
  · rw [Matrix.trace_smul, trace_quaternionUnit, smul_zero]
  · rw [smul_smul, ← smul_eq_mul, ← map_smul, hf.2.2, component_conj_holonomy h0 h1,
      Matrix.mul_smul, Matrix.smul_mul, conj_holonomy h0 h1, smul_smul, mul_comm]

/-- A form along one unit is the derivative of a section along this unit. -/
theorem exists_componentSection (hh : IsTeichmullerPoint h)
    (hφ : IsAdjointDifferential h ρ fun z => φ z • quaternionUnit a) :
    ∃ (t : Fin 2 × Fin 2 → ℝ) (P : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsAffineSection h ρ (fun x => (t x : ℂ) • quaternionUnit a) P ∧
      (∀ z ∈ upperHalfPlaneSet, dz P z = φ z • quaternionUnit a) ∧
      ∑ i : Fin 2, (generatorSign a (i, 0) - 1) * t (i, 1) = 0 := by
  obtain ⟨c, hc⟩ := exists_periodCocycle le_rfl hh hφ
  obtain ⟨P, hP, hPd, hPe⟩ := exists_cocyclePrimitive hh hφ (X := 0)
    (c := fun x => c.1 (FreeGroup.of x)) fun x => by
      rw [hc, FreeGroup.map.of]
      simp
      rfl
  let T : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap ((component a).smulRight (quaternionUnit a))
  have hT : ∀ M, T M = component a M • quaternionUnit a := fun M => rfl
  have ht : ∀ x, ((component a (c.1 x)).re : ℂ) = component a (c.1 x) := fun x =>
    ofReal_re_component a (c.2.1 x).1
  refine ⟨fun x => (component a (c.1 (FreeGroup.of x))).re, fun z => T (P z),
    ⟨(T.restrictScalars ℝ).contDiff.comp_contDiffOn hP, fun x z hz => ?_⟩, fun z hz => ?_, ?_⟩
  · rw [hPe x z hz, hT, hT, map_add, component_conj_holonomy h0 h1, ht, Matrix.mul_smul,
      Matrix.smul_mul, conj_holonomy h0 h1, add_smul, smul_smul, mul_comm (component a (P z))]
  · refine (dz_clm T ((hP.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz))).1.trans ?_
    rw [hPd z hz, hT, component_smul_quaternionUnit]
  · have h := c.2.2.2
    rw [mk_surfaceWord, Goldman.commutatorPrefix_self] at h
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.succ_zero_eq_one] at h
    rw [c.2.2.1, holonomy_commutator (h1 _), star_one, mul_one, one_mul,
      tangentCocycle_commutator (h1 _), tangentCocycle_commutator (h1 _)] at h
    have h2 := congrArg (component a) h
    rw [map_add, map_sub, map_sub, component_conj_holonomy h0 h1, component_conj_holonomy h0 h1,
      map_zero] at h2
    refine ofReal_injective ?_
    rw [Fin.sum_univ_two]
    push_cast
    rw [ht, ht]
    linear_combination h2

/-- **One form for each unit**: two forms along one unit are proportional. -/
theorem exists_eq_mul_of_component (hh : IsTeichmullerPoint h)
    (hφ : IsAdjointDifferential h ρ fun z => φ z • quaternionUnit a)
    (hψ : IsAdjointDifferential h ρ fun z => ψ z • quaternionUnit a) {z₀ : ℂ}
    (hz₀ : z₀ ∈ upperHalfPlaneSet) (hne : φ z₀ ≠ 0) :
    ∃ k : ℂ, ∀ z ∈ upperHalfPlaneSet, ψ z = k * φ z := by
  let f : Fin 3 → ℂ → ℂ := ![φ, fun z => I * φ z, ψ]
  have hf : ∀ k, IsAdjointDifferential h ρ fun z => f k z • quaternionUnit a := fun k => by
    fin_cases k
    · exact hφ
    · have h2 := IsAdjointDifferential.const_smul hφ I
      simp only [smul_smul] at h2
      exact h2
    · exact hψ
  choose t P hP hPd ht using fun k => exists_componentSection h0 h1 hh (hf k)
  obtain ⟨r, s, hr, hs⟩ := exists_relation ht
  have hsec : IsAffineSection h ρ 0 fun z =>
      ∑ k, (r k : ℂ) • P k z + (s : ℂ) • quaternionUnit a := by
    refine ⟨(ContDiffOn.sum fun k _ => (hP k).contDiffOn.const_smul _).add contDiffOn_const,
      fun x z hz => ?_⟩
    have h2 : ∑ k, (r k : ℂ) * t k x = s * (generatorSign a x - 1) := by exact_mod_cast hs x
    simp only [(hP _).apply_moebius x z hz, smul_add, Finset.sum_add_distrib, smul_smul,
      ← Finset.sum_smul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, conj_holonomy h0 h1, h2, Pi.zero_apply]
    module
  have hd : ∀ z ∈ upperHalfPlaneSet,
      dz (fun z => ∑ k, (r k : ℂ) • P k z + (s : ℂ) • quaternionUnit a) z =
        (∑ k, r k * f k z) • quaternionUnit a := fun z hz => by
    have h2 := dz_sum_smul (fun k => (r k : ℂ)) (f := P) fun k => (hP k).differentiableAt hz
    simp only [hPd _ z hz, smul_smul, ← Finset.sum_smul] at h2
    rw [← h2, dz, dz, fderiv_add_const]
  have key : ∀ z ∈ upperHalfPlaneSet, r 0 * φ z + r 1 * (I * φ z) + r 2 * ψ z = 0 := fun z hz => by
    have h2 := (hsec.dz_eq_zero_of_differentiableOn le_rfl hh ?_ hz).1
    · rw [hd z hz] at h2
      have h3 := congrArg (component a) h2
      rw [component_smul_quaternionUnit, map_zero, Fin.sum_univ_three] at h3
      exact h3
    · refine (DifferentiableOn.fun_sum (u := Finset.univ) fun k _ =>
        (differentiableOn_of_isAdjointDifferential (hf k)).const_smul (r k : ℂ)).congr
          fun w hw => ?_
      simp only [hd w hw, Finset.sum_smul, smul_smul, Pi.smul_apply]
  have hr2 : (r 2 : ℂ) ≠ 0 := fun hn => by
    have h2 := key z₀ hz₀
    have h3 : (r 0 + r 1 * I : ℂ) = 0 := by
      refine (mul_eq_zero.1 (?_ : _ * φ z₀ = 0)).resolve_right hne
      rw [hn] at h2
      linear_combination h2
    have h4 : r 0 = 0 := by simpa using congrArg re h3
    have h5 : r 1 = 0 := by simpa using congrArg im h3
    have h6 : r 2 = 0 := ofReal_eq_zero.1 hn
    exact hr (funext fun k => by fin_cases k <;> assumption)
  refine ⟨-(r 0 + r 1 * I) / r 2, fun z hz => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hr2]
  linear_combination key z hz

end Forms

end FurtherNotions.HitchinOperator
