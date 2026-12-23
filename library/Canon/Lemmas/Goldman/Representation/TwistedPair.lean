/-
A representation near which the representations form a manifold with fewer tangent vectors than
cocycles.
-/
import Canon.Lemmas.Goldman.LieGroup.QuaternionSwitch
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Algebra.DualNumber
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.GroupTheory.PresentedGroup

/-!
# A twisted pair of commuting quaternions

The group `Twist` has two generators `a` and `t`, and `a` commutes with `t a t⁻¹`.  Where the
value of `t` is a quaternion with non-zero real part, this forces the values of `a` and `t` to
commute, so near `a ↦ 1`, `t ↦ 1 + k` the representations in `ℍˣ` are a manifold with six
coordinates, while every velocity of `a` solves the linearised relation.

## Main definitions

* `Goldman.TwistedPair.Twist`: the group.
* `Goldman.TwistedPair.param`, `Goldman.TwistedPair.domain`: the six coordinates.
* `Goldman.TwistedPair.base`, `Goldman.TwistedPair.cocycle`: the representation and a cocycle that
  is not tangent to the manifold.

## Main results

* `Goldman.TwistedPair.isEmbedding_param`, `Goldman.TwistedPair.isOpen_range_param`,
  `Goldman.TwistedPair.contMDiff_param`, `Goldman.TwistedPair.immersion_param`
* `Goldman.TwistedPair.commute_of_twisted`: the algebra.
-/

open TopologicalSpace
open scoped Manifold ContDiff Topology Quaternion commutatorElement

noncomputable section

namespace Goldman.TwistedPair

open QuaternionSwitch (genI genJ turn turn_ne_zero)

/-- The relation: `a` commutes with `t a t⁻¹`. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {⁅(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹⁆}

/-- The group with generators `a`, `t` in which `a` commutes with `t a t⁻¹`. -/
abbrev Twist : Type := PresentedGroup rels

/-- The generator `a`. -/
abbrev genA : Twist := PresentedGroup.of 0

/-- The generator `t`. -/
abbrev genT : Twist := PresentedGroup.of 1

/-- A quaternion that commutes with its conjugate by a quaternion with non-zero real part commutes
with that quaternion. -/
theorem commute_of_twisted {a t : ℍ[ℝ]} (ht : t.re ≠ 0) (h : Commute a (t * a * t⁻¹)) :
    Commute a t := by
  have ht0 : t ≠ 0 := fun h0 => ht (by simp [h0])
  set p : ℍ[ℝ] := a - (a.re : ℍ[ℝ]) with hp
  set q : ℍ[ℝ] := t * p * t⁻¹ with hq
  have hr : p.re = 0 := by simp [hp]
  have hpp : p * p = ((-(p.imI * p.imI + p.imJ * p.imJ + p.imK * p.imK) : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [hr] <;> ring
  have hconj : ∀ r : ℝ, t * (r : ℍ[ℝ]) * t⁻¹ = (r : ℍ[ℝ]) := fun r => by
    rw [← Quaternion.coe_commutes, mul_inv_cancel_right₀ ht0]
  have hqq : q * q = p * p := by
    rw [hq, show t * p * t⁻¹ * (t * p * t⁻¹) = t * (p * p) * t⁻¹ by
      simp [mul_assoc, inv_mul_cancel_left₀ ht0], hpp, hconj]
  have hq' : q = t * a * t⁻¹ - (a.re : ℍ[ℝ]) := by
    rw [hq, hp, mul_sub, sub_mul, hconj]
  have hpq : Commute p q := by
    rw [hq', hp]
    exact (h.sub_left (Quaternion.coe_commute _ _)).sub_right
      ((Quaternion.coe_commute _ _).symm.sub_left (Quaternion.coe_commute _ _))
  have hprod : (q - p) * (q + p) = 0 := by
    rw [sub_mul, mul_add, mul_add, hqq, hpq.eq]
    abel
  have hpt : t * p = p * t := by
    rcases mul_eq_zero.1 hprod with h1 | h1
    · rw [← inv_mul_cancel_right₀ ht0 (t * p), ← hq, sub_eq_zero.1 h1]
    · have h2 : t * p = -(p * t) := by
        rw [← inv_mul_cancel_right₀ ht0 (t * p), ← hq, eq_neg_of_add_eq_zero_left h1, neg_mul]
      have c1 := congrArg QuaternionAlgebra.imI h2
      have c2 := congrArg QuaternionAlgebra.imJ h2
      have c3 := congrArg QuaternionAlgebra.imK h2
      simp [hr] at c1 c2 c3
      have key : ∀ x : ℝ, t.re * x = 0 → x = 0 := fun x hx => (mul_eq_zero.1 hx).resolve_left ht
      have hp0 : p = 0 := Quaternion.ext _ _ hr (key _ (by linarith)) (key _ (by linarith))
        (key _ (by linarith))
      rw [hp0, mul_zero, zero_mul]
  show a * t = t * a
  rw [show a = p + (a.re : ℍ[ℝ]) by rw [hp, sub_add_cancel], add_mul, mul_add, hpt,
    Quaternion.coe_commutes]

/-- The values of a representation at `a` and `t` commute when that at `t` has non-zero real
part. -/
theorem commute_apply {φ : Twist →* ℍ[ℝ]ˣ} (ht : ((φ genT : ℍ[ℝ]ˣ) : ℍ[ℝ]).re ≠ 0) :
    Commute ((φ genA : ℍ[ℝ]ˣ) : ℍ[ℝ]) (φ genT : ℍ[ℝ]ˣ) := by
  refine commute_of_twisted ht ?_
  have h1 : Commute genA (genT * genA * genT⁻¹) := commutatorElement_eq_one_iff_mul_comm.1 <| by
    have h := PresentedGroup.one_of_mem (rels := rels) (Set.mem_singleton _)
    rw [map_commutatorElement, map_mul, map_mul, map_inv] at h
    exact h
  have h2 := ((h1.map φ).map (Units.coeHom ℍ[ℝ]))
  simpa only [Units.coeHom_apply, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    using h2

/-- The representation with commuting values `a` and `t`. -/
def pair (a t : ℍ[ℝ]ˣ) (h : Commute a t) : Twist →* ℍ[ℝ]ˣ :=
  PresentedGroup.toGroup (f := ![a, t]) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr]
    rw [map_commutatorElement, map_mul, map_mul, map_inv]
    refine commutatorElement_eq_one_iff_mul_comm.2 ?_
    simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((h.mul_right (Commute.refl a)).mul_right h.inv_right).eq

/-- The quaternion `k`. -/
def genK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- The coordinates. -/
abbrev E₆ : Type := EuclideanSpace ℝ (Fin 6)

/-- The domain of the coordinates: the first, fourth and fifth do not vanish. -/
def domain : Opens E₆ :=
  ⟨{y | y 0 ≠ 0} ∩ {y | y 3 ≠ 0} ∩ {y | y 4 ≠ 0},
    ((isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).continuous continuous_const).inter
      (isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).continuous continuous_const)).inter
      (isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)).continuous continuous_const)⟩

/-- The vector part of the value at `t`, linear in the coordinates. -/
def vecT : E₆ →L[ℝ] ℍ[ℝ] :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).smulRight genI +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).smulRight genJ +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).smulRight genK

/-- The value at `t`. -/
def valT : E₆ →L[ℝ] ℍ[ℝ] :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).smulRight (1 : ℍ[ℝ]) + vecT

/-- The value at `a`. -/
def valA (y : E₆) : ℍ[ℝ] := y 4 • (1 : ℍ[ℝ]) + y 5 • vecT y

/-- The components of the vector part. -/
theorem vecT_apply (y : E₆) :
    (vecT y).re = 0 ∧ (vecT y).imI = y 1 ∧ (vecT y).imJ = y 2 ∧ (vecT y).imK = y 3 := by
  have h : vecT y = y 1 • genI + y 2 • genJ + y 3 • genK := rfl
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hk : genK.re = 0 ∧ genK.imI = 0 ∧ genK.imJ = 0 ∧ genK.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  simp [h, hi, hj, hk]

/-- The components of the value at `t`. -/
theorem valT_apply (y : E₆) :
    (valT y).re = y 0 ∧ (valT y).imI = y 1 ∧ (valT y).imJ = y 2 ∧ (valT y).imK = y 3 := by
  have h : valT y = y 0 • (1 : ℍ[ℝ]) + vecT y := rfl
  simp [h, vecT_apply]

/-- The components of the value at `a`. -/
theorem valA_apply (y : E₆) : (valA y).re = y 4 ∧ (valA y).imI = y 5 * y 1 ∧
    (valA y).imJ = y 5 * y 2 ∧ (valA y).imK = y 5 * y 3 := by
  simp [valA, vecT_apply]

theorem re_valT (y : E₆) : (valT y).re = y 0 := (valT_apply y).1

theorem re_valA (y : E₆) : (valA y).re = y 4 := (valA_apply y).1

theorem valT_ne_zero (y : domain) : valT y.1 ≠ 0 := fun h =>
  y.2.1.1 (by rw [← re_valT, h]; rfl)

theorem valA_ne_zero (y : domain) : valA y.1 ≠ 0 := fun h =>
  y.2.2 (by rw [← re_valA, h]; rfl)

theorem commute_val (y : domain) :
    Commute (Units.mk0 _ (valA_ne_zero y)) (Units.mk0 _ (valT_ne_zero y)) := by
  refine Commute.units_of_val ?_
  show valA y.1 * valT y.1 = valT y.1 * valA y.1
  ext <;> simp [valA_apply, valT_apply] <;> ring

/-- The six coordinates of the representations near the base one. -/
def param (y : domain) : Twist →* ℍ[ℝ]ˣ := pair _ _ (commute_val y)

theorem param_genA (y : domain) : ((param y genA : ℍ[ℝ]ˣ) : ℍ[ℝ]) = valA y.1 := by
  simp [param, pair]

theorem param_genT (y : domain) : ((param y genT : ℍ[ℝ]ˣ) : ℍ[ℝ]) = valT y.1 := by
  simp [param, pair]

/-- The parametrised representations. -/
def locus : Set (Twist →* ℍ[ℝ]ˣ) :=
  {φ | ((φ genT : ℍ[ℝ]ˣ) : ℍ[ℝ]).re ≠ 0 ∧ ((φ genT : ℍ[ℝ]ˣ) : ℍ[ℝ]).imK ≠ 0 ∧
    ((φ genA : ℍ[ℝ]ˣ) : ℍ[ℝ]).re ≠ 0}

theorem param_mem_locus (y : domain) : param y ∈ locus := by
  refine ⟨?_, ?_, ?_⟩
  · rw [param_genT, re_valT]; exact y.2.1.1
  · rw [param_genT]; simpa [valT_apply] using y.2.1.2
  · rw [param_genA, re_valA]; exact y.2.2

/-- The coordinates of a representation. -/
def coords (φ : Twist →* ℍ[ℝ]ˣ) : E₆ :=
  WithLp.toLp 2 ![((φ genT : ℍ[ℝ]ˣ) : ℍ[ℝ]).re, ((φ genT : ℍ[ℝ]ˣ) : ℍ[ℝ]).imI,
    ((φ genT : ℍ[ℝ]ˣ) : ℍ[ℝ]).imJ, ((φ genT : ℍ[ℝ]ˣ) : ℍ[ℝ]).imK,
    ((φ genA : ℍ[ℝ]ˣ) : ℍ[ℝ]).re,
    ((φ genA : ℍ[ℝ]ˣ) : ℍ[ℝ]).imK / ((φ genT : ℍ[ℝ]ˣ) : ℍ[ℝ]).imK]

theorem coords_mem_domain {φ : Twist →* ℍ[ℝ]ˣ} (h : φ ∈ locus) : coords φ ∈ domain := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [coords] using h.1
  · simpa [coords] using h.2.1
  · simpa [coords] using h.2.2

theorem param_coords {φ : Twist →* ℍ[ℝ]ˣ} (h : φ ∈ locus) :
    param ⟨coords φ, coords_mem_domain h⟩ = φ := by
  obtain ⟨a, ha⟩ : ∃ a, ((φ genA : ℍ[ℝ]ˣ) : ℍ[ℝ]) = a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, ((φ genT : ℍ[ℝ]ˣ) : ℍ[ℝ]) = t := ⟨_, rfl⟩
  have hc : a * t = t * a := ha ▸ ht ▸ (commute_apply h.1).eq
  have c1 := congrArg QuaternionAlgebra.imI hc
  have c2 := congrArg QuaternionAlgebra.imJ hc
  have hk : t.imK ≠ 0 := ht ▸ h.2.1
  simp at c1 c2
  refine PresentedGroup.ext fun i => Units.ext ?_
  fin_cases i
  · refine (param_genA _).trans (Eq.trans ?_ ha.symm)
    ext <;> simp [valA_apply, coords, ha, ht] <;> field_simp <;> linarith
  · refine (param_genT _).trans (Eq.trans ?_ ht.symm)
    ext <;> simp [valT_apply, coords, ha, ht]

theorem coords_param (y : domain) : coords (param y) = y.1 := by
  have h3 : (y.1 : E₆) 3 ≠ 0 := y.2.1.2
  ext i
  fin_cases i <;> simp [coords, param_genA, param_genT, valA_apply, valT_apply, h3]

theorem range_param : Set.range param = locus :=
  Set.Subset.antisymm (Set.range_subset_iff.2 param_mem_locus)
    fun _ h => ⟨_, param_coords h⟩

theorem contDiff_valA : ContDiff ℝ ∞ valA :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)).contDiff.smul contDiff_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).contDiff.smul vecT.contDiff)

/-- The values of the parametrisation are smooth. -/
theorem contMDiff_param (γ : Twist) :
    ContMDiff 𝓘(ℝ, E₆) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : domain => param y γ := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels γ
  have hA : ContMDiff 𝓘(ℝ, E₆) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : domain => param y genA :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      ((contDiff_valA.contMDiff.comp contMDiff_subtype_val).congr fun y => param_genA y)
  have hT : ContMDiff 𝓘(ℝ, E₆) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : domain => param y genT :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      ((valT.contDiff.contMDiff.comp contMDiff_subtype_val).congr fun y => param_genT y)
  induction w using FreeGroup.induction_on with
  | C1 => simpa using contMDiff_const
  | of i =>
    fin_cases i
    · exact hA
    · exact hT
  | inv_of i hi => simp only [map_inv]; exact hi.inv
  | mul v w hv hw => simp only [map_mul]; exact hv.mul hw

/-- The topology of pointwise convergence. -/
@[reducible]
def pointwise : TopologicalSpace (Twist →* ℍ[ℝ]ˣ) :=
  TopologicalSpace.induced (fun φ : Twist →* ℍ[ℝ]ˣ => (φ : Twist → ℍ[ℝ]ˣ)) inferInstance

theorem continuous_val_apply (γ : Twist) :
    Continuous[pointwise, inferInstance] fun φ => ((φ γ : ℍ[ℝ]ˣ) : ℍ[ℝ]) :=
  letI := pointwise
  Units.continuous_val.comp ((continuous_apply γ).comp continuous_induced_dom)

theorem isOpen_range_param : IsOpen[pointwise] (Set.range param) := by
  let _ := pointwise
  rw [range_param]
  exact (isOpen_ne_fun (Quaternion.continuous_re.comp (continuous_val_apply genT))
    continuous_const).inter ((isOpen_ne_fun
      (Quaternion.continuous_imK.comp (continuous_val_apply genT)) continuous_const).inter
      (isOpen_ne_fun (Quaternion.continuous_re.comp (continuous_val_apply genA)) continuous_const))

theorem isEmbedding_param : @Topology.IsEmbedding _ _ _ pointwise param := by
  let _ := pointwise
  have hcont : Continuous param :=
    continuous_induced_rng.2 (continuous_pi fun γ => (contMDiff_param γ).continuous)
  have hinv : Continuous fun φ : locus => (⟨coords φ.1, coords_mem_domain φ.2⟩ : domain) := by
    have hA := (continuous_val_apply genA).comp (continuous_subtype_val (p := (· ∈ locus)))
    have hT := (continuous_val_apply genT).comp (continuous_subtype_val (p := (· ∈ locus)))
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Quaternion.continuous_re.comp hT
    · exact Quaternion.continuous_imI.comp hT
    · exact Quaternion.continuous_imJ.comp hT
    · exact Quaternion.continuous_imK.comp hT
    · exact Quaternion.continuous_re.comp hA
    · exact (Quaternion.continuous_imK.comp hA).div (Quaternion.continuous_imK.comp hT)
        fun φ => φ.2.2.1
  let e : domain ≃ₜ locus :=
    { toFun := fun y => ⟨param y, param_mem_locus y⟩
      invFun := fun φ => ⟨coords φ.1, coords_mem_domain φ.2⟩
      left_inv := fun y => Subtype.ext (coords_param y)
      right_inv := fun φ => Subtype.ext (param_coords φ.2)
      continuous_toFun := hcont.subtype_mk _
      continuous_invFun := hinv }
  exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding

/-- The parametrisation is an immersion. -/
theorem immersion_param (x : domain) (v : TangentSpace 𝓘(ℝ, E₆) x)
    (h : ∀ γ, mfderiv 𝓘(ℝ, E₆) 𝓘(ℝ, ℍ[ℝ]) (fun y : domain => param y γ) x v = 0) : v = 0 := by
  have key : ∀ (γ : Twist) (f : E₆ → ℍ[ℝ]), ContDiff ℝ ∞ f →
      (∀ y : domain, ((param y γ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = f y.1) →
      fderiv ℝ f x.1 (@id E₆ v) = 0 := fun γ f hf hγ => by
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℍ[ℝ])) x (g := (Units.val : ℍ[ℝ]ˣ → ℍ[ℝ]))
      (f := fun y : domain => param y γ) (Units.contMDiff_val.mdifferentiable one_ne_zero _)
      ((contMDiff_param γ).mdifferentiable (by simp) x) v
    have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, E₆)) (I'' := 𝓘(ℝ, ℍ[ℝ])) x (g := f)
      (f := (Subtype.val : domain → E₆)) (hf.contMDiff.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv,
      show f ∘ (Subtype.val : domain → E₆) = Units.val ∘ fun y : domain => param y γ from
        funext fun y => (hγ y).symm, h1] at h2
    exact h2.symm.trans ((congrArg _ (h γ)).trans (map_zero _))
  have hT : valT (@id E₆ v) = 0 := by
    have := key genT valT valT.contDiff param_genT
    rwa [valT.fderiv] at this
  have hA := key genA valA contDiff_valA param_genA
  have hd : fderiv ℝ valA x.1 (@id E₆ v) =
      (@id E₆ v) 4 • (1 : ℍ[ℝ]) + (x.1 5 • vecT (@id E₆ v) + (@id E₆ v) 5 • vecT x.1) := by
    have h4 := ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 6)).hasFDerivAt (x := x.1)).smul_const
      (1 : ℍ[ℝ])
    have h5 := ((EuclideanSpace.proj (𝕜 := ℝ) (5 : Fin 6)).hasFDerivAt (x := x.1)).smul
      (vecT.hasFDerivAt (x := x.1))
    exact DFunLike.congr_fun (h4.add h5).fderiv (@id E₆ v)
  rw [hd] at hA
  have h3 : (x.1 : E₆) 3 ≠ 0 := x.2.1.2
  have t0 := congrArg QuaternionAlgebra.re hT
  have t1 := congrArg QuaternionAlgebra.imI hT
  have t2 := congrArg QuaternionAlgebra.imJ hT
  have t3 := congrArg QuaternionAlgebra.imK hT
  have a0 := congrArg QuaternionAlgebra.re hA
  have a3 := congrArg QuaternionAlgebra.imK hA
  simp [valT_apply, vecT_apply] at t0 t1 t2 t3 a0 a3
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact a0
  · exact (show (@id E₆ v) 5 = 0 by simpa [t3, h3] using a3)

/-- The representation with `a ↦ 1` and `t ↦ 1 + k`. -/
def base : Twist →* ℍ[ℝ]ˣ := pair 1 (Units.mk0 turn turn_ne_zero) (Commute.one_left _)

theorem base_mem_range_param : base ∈ Set.range param := by
  rw [range_param]
  have hr : turn.re = 1 ∧ turn.imK = 1 := ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [base, pair, hr]

/-- The dual number `1 + ε i` as a unit. -/
def dualA : (DualNumber ℍ[ℝ])ˣ where
  val := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr genI
  inv := TrivSqZeroExt.inl 1 - TrivSqZeroExt.inr genI
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- The value `1 + k` as a unit of the dual numbers. -/
def dualT : (DualNumber ℍ[ℝ])ˣ :=
  Units.map (TrivSqZeroExt.inlHom ℍ[ℝ] ℍ[ℝ] : ℍ[ℝ] →* DualNumber ℍ[ℝ]) (Units.mk0 turn turn_ne_zero)

/-- The deformation of the base representation to first order. -/
def dualRep : Twist →* (DualNumber ℍ[ℝ])ˣ :=
  PresentedGroup.toGroup (f := ![dualA, dualT]) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, map_commutatorElement]
    refine commutatorElement_eq_one_iff_commute.2 (Units.ext ?_)
    have hval : ∀ z w : ℍ[ℝ], (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr z : DualNumber ℍ[ℝ]) *
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr w) =
          (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr w) *
            (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr z) := fun z w => by
      ext : 1 <;> simp [add_comm]
    have hconj : ((dualT * dualA * dualT⁻¹ : (DualNumber ℍ[ℝ])ˣ) : DualNumber ℍ[ℝ]) =
        TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (turn * genI * turn⁻¹) := by
      rw [dualT, ← map_inv, Units.val_mul, Units.val_mul, Units.coe_map, Units.coe_map]
      ext : 1
      · simp [dualA, turn_ne_zero]
      · simp [dualA]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    show (dualA : DualNumber ℍ[ℝ]) * ((dualT * dualA * dualT⁻¹ : (DualNumber ℍ[ℝ])ˣ) :
        DualNumber ℍ[ℝ]) = ((dualT * dualA * dualT⁻¹ : (DualNumber ℍ[ℝ])ˣ) : DualNumber ℍ[ℝ]) *
          (dualA : DualNumber ℍ[ℝ])
    rw [hconj]
    exact hval genI _

theorem fst_dualRep (γ : Twist) :
    TrivSqZeroExt.fst ((dualRep γ : (DualNumber ℍ[ℝ])ˣ) : DualNumber ℍ[ℝ]) =
      ((base γ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := by
  have h : (Units.map (TrivSqZeroExt.fstHom ℝ ℍ[ℝ] ℍ[ℝ]).toMonoidHom).comp dualRep = base :=
    PresentedGroup.ext fun i => Units.ext <| by
      fin_cases i <;> simp [dualRep, base, pair, dualA, dualT]
  exact congrArg Units.val (DFunLike.congr_fun h γ)

/-- The cocycle of the deformation: `i` at `a` and `0` at `t`. -/
def cocycle (γ : Twist) : ℍ[ℝ] :=
  TrivSqZeroExt.snd ((dualRep γ : (DualNumber ℍ[ℝ])ˣ) : DualNumber ℍ[ℝ]) *
    ((base γ : ℍ[ℝ]ˣ) : ℍ[ℝ])⁻¹

theorem cocycle_mul (x y : Twist) :
    cocycle (x * y) = cocycle x +
      ((base x : ℍ[ℝ]ˣ) : ℍ[ℝ]) * cocycle y * ((base x : ℍ[ℝ]ˣ) : ℍ[ℝ])⁻¹ := by
  simp only [cocycle, map_mul, Units.val_mul, DualNumber.snd_mul, fst_dualRep, mul_inv_rev]
  rw [add_mul, add_comm]
  congr 1
  · simp only [mul_assoc, mul_inv_cancel_left₀ (Units.ne_zero (base y))]
  · simp only [mul_assoc]

theorem cocycle_genA : cocycle genA = genI := by
  simp [cocycle, dualRep, base, pair, dualA]

end Goldman.TwistedPair

end
