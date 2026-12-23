/-
Fields of unit vectors that turn the tangent planes of a surface in `ℝ × S³`.
-/
import Canon.Lemmas.InstantonFloer.FieldStructure
import Canon.Lemmas.InstantonFloer.SurfaceTangent

/-!
# Fields that turn the tangent planes of a surface

In the frame `(∂/∂t, e₁, e₂, e₃)` of `ℝ × S³` a unit vector `n` of `ℝ³` gives the complex structure
`turnMatrix n` on the tangent spaces.  It carries a plane into itself for two vectors only, the unit
vectors on the axis of the plane.  So a continuous field of unit vectors that turns the tangent
planes of a surface is given by the axis of an equation of the surface, and it extends smoothly.

## Main definitions

* `SingularInstanton.turnAxis`: the axis of the plane of two vectors.
* `SingularInstanton.TurnsTangentPlanes`: fields that turn the tangent planes of a surface.

## Main results

* `SingularInstanton.turnAxis_smul_eq`: the axis is unique.
* `SingularInstanton.TurnsTangentPlanes.exists_contDiffOn`: **the extension.**
-/

open scoped Quaternion ContDiff Topology
open Set Filter Matrix
open FurtherProofs.SingularCube

noncomputable section

namespace SingularInstanton

/-- The axis of the plane of two vectors `a` and `b` of `ℝ⁴`: its turn carries `a` and `b` to
vectors of the plane. -/
def turnAxis (a b : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![a 0 * b 1 - b 0 * a 1 + (a 2 * b 3 - a 3 * b 2),
    a 0 * b 2 - b 0 * a 2 + (a 3 * b 1 - a 1 * b 3),
    a 0 * b 3 - b 0 * a 3 + (a 1 * b 2 - a 2 * b 1)]

variable {a b c : Fin 4 → ℝ} {n : Fin 3 → ℝ}

theorem turnMatrix_turnAxis_left (a b : Fin 4 → ℝ) :
    turnMatrix (turnAxis a b) *ᵥ a = (a ⬝ᵥ a) • b - (a ⬝ᵥ b) • a := by
  ext μ
  fin_cases μ <;>
    simp [turnMatrix, turnAxis, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem smul_eq_smul_of_turnAxis_eq_zero (h : turnAxis a b = 0) : (a ⬝ᵥ a) • b = (a ⬝ᵥ b) • a := by
  have h1 := turnMatrix_turnAxis_left a b
  rw [h, show turnMatrix 0 = 0 by ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [turnMatrix],
    zero_mulVec] at h1
  exact sub_eq_zero.1 h1.symm

theorem turnMatrix_turnAxis_right (a b : Fin 4 → ℝ) :
    turnMatrix (turnAxis a b) *ᵥ b = (a ⬝ᵥ b) • b - (b ⬝ᵥ b) • a := by
  ext μ
  fin_cases μ <;>
    simp [turnMatrix, turnAxis, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem turnAxis_turnMatrix (a : Fin 4 → ℝ) (n : Fin 3 → ℝ) :
    turnAxis a (turnMatrix n *ᵥ a) = (a ⬝ᵥ a) • n := by
  ext k
  fin_cases k <;>
    simp [turnMatrix, turnAxis, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem turnAxis_add_add (a b : Fin 4 → ℝ) (x y z w : ℝ) :
    turnAxis (x • a + y • b) (z • a + w • b) = (x * w - y * z) • turnAxis a b := by
  ext k
  fin_cases k <;> simp [turnAxis] <;> ring

theorem turnMatrix_mulVec_dotProduct (n : Fin 3 → ℝ) (a b : Fin 4 → ℝ) :
    turnMatrix n *ᵥ a ⬝ᵥ b = -(a ⬝ᵥ turnMatrix n *ᵥ b) := by
  simp [turnMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem turnAxis_dotProduct_self (a b : Fin 4 → ℝ) :
    turnAxis a b ⬝ᵥ turnAxis a b = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  simp [turnAxis, dotProduct, Fin.sum_univ_succ]
  ring

theorem turnAxis_dotProduct (a b : Fin 4 → ℝ) (n : Fin 3 → ℝ) :
    turnAxis a b ⬝ᵥ n = turnMatrix n *ᵥ a ⬝ᵥ b := by
  simp [turnMatrix, turnAxis, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- **The axis is unique:** a vector whose turn keeps the vectors orthogonal to `a` and `b` is a
multiple of the axis of `a` and `b`. -/
theorem turnAxis_smul_eq (h0 : turnAxis a b ≠ 0) (h : ∀ c, a ⬝ᵥ c = 0 → b ⬝ᵥ c = 0 →
    a ⬝ᵥ turnMatrix n *ᵥ c = 0) :
    (turnAxis a b ⬝ᵥ turnAxis a b) • n = (turnAxis a b ⬝ᵥ n) • turnAxis a b := by
  set T := turnMatrix n *ᵥ a
  have hTa : a ⬝ᵥ T = 0 := by
    have h1 := turnMatrix_mulVec_dotProduct n a a
    rw [dotProduct_comm] at h1
    linarith
  have hG := turnAxis_dotProduct_self a b
  set G := turnAxis a b ⬝ᵥ turnAxis a b
  have hb : turnAxis a b ⬝ᵥ n = b ⬝ᵥ T := by rw [turnAxis_dotProduct, dotProduct_comm]
  set y := b ⬝ᵥ T
  let w : Fin 4 → ℝ := G • T - (-(y * (a ⬝ᵥ b)) • a + (y * (a ⬝ᵥ a)) • b)
  have hwa : a ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_add, dotProduct_smul, hTa, smul_eq_mul]
    ring
  have hwb : b ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hG,
      dotProduct_comm b a]
    ring
  have hw : w = 0 := by
    have h1 : T ⬝ᵥ w = 0 := by
      rw [turnMatrix_mulVec_dotProduct, h w hwa hwb, neg_zero]
    refine dotProduct_self_eq_zero.1 ?_
    calc w ⬝ᵥ w = (G • T - (-(y * (a ⬝ᵥ b)) • a + (y * (a ⬝ᵥ a)) • b)) ⬝ᵥ w := rfl
      _ = 0 := by simp [sub_dotProduct, hwa, hwb, h1]
  have ha : a ⬝ᵥ a ≠ 0 := fun h1 => h0 (by
    rw [dotProduct_self_eq_zero.1 h1]
    ext k
    fin_cases k <;> simp [turnAxis])
  have h3 := turnAxis_add_add a b 1 0 (-(y * (a ⬝ᵥ b))) (y * (a ⬝ᵥ a))
  have h4 := turnAxis_add_add a T 1 0 0 G
  simp only [one_smul, zero_smul, add_zero, zero_add, one_mul, zero_mul, sub_zero] at h3 h4
  rw [sub_eq_zero.1 hw, h3, turnAxis_turnMatrix, smul_smul, mul_comm G, mul_comm y, mul_smul,
    mul_smul] at h4
  rw [hb]
  exact (smul_right_injective _ ha h4).symm

/-! ### The axis of an equation -/

variable {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {p : ℝ × ℍ[ℝ]}

/-- The axis of the two parts of the differential of an equation. -/
def equationAxis (ζ : ℝ → ℍ[ℝ] → ℂ) (p : ℝ × ℍ[ℝ]) : Fin 3 → ℝ :=
  turnAxis (fun μ => (surfaceDeriv ζ p (Pi.single μ 1)).re)
    fun μ => (surfaceDeriv ζ p (Pi.single μ 1)).im

/-- The differential of an equation. -/
theorem surfaceDeriv_eq_dotProduct (ζ : ℝ → ℍ[ℝ] → ℂ) (p : ℝ × ℍ[ℝ]) (c : Fin 4 → ℝ) :
    surfaceDeriv ζ p c = ⟨(fun μ => (surfaceDeriv ζ p (Pi.single μ 1)).re) ⬝ᵥ c,
      (fun μ => (surfaceDeriv ζ p (Pi.single μ 1)).im) ⬝ᵥ c⟩ := by
  refine Complex.ext ?_ ?_ <;>
    simp [surfaceDeriv, dotProduct, Fin.sum_univ_succ, Pi.single_apply] <;> ring

/-- The axis of an equation is not zero on the surface. -/
theorem IsSurfaceFunctionOn.equationAxis_ne_zero (hζ : IsSurfaceFunctionOn S U ζ)
    (hp : p ∈ S ∩ U) : equationAxis ζ p ≠ 0 := by
  intro h
  obtain ⟨c₁, h1⟩ := hζ.2.2.2 p hp 1
  obtain ⟨c₂, h2⟩ := hζ.2.2.2 p hp Complex.I
  rw [surfaceDeriv_eq_dotProduct] at h1 h2
  set a := fun μ => (surfaceDeriv ζ p (Pi.single μ 1)).re
  set b := fun μ => (surfaceDeriv ζ p (Pi.single μ 1)).im
  have h3 := congrArg (· ⬝ᵥ c₂) (smul_eq_smul_of_turnAxis_eq_zero (a := a) (b := b) h)
  simp only [smul_dotProduct, show a ⬝ᵥ c₂ = 0 from congrArg Complex.re h2,
    show b ⬝ᵥ c₂ = 1 from congrArg Complex.im h2, smul_eq_mul, mul_one, mul_zero,
    dotProduct_self_eq_zero] at h3
  have h4 : a ⬝ᵥ c₁ = 1 := congrArg Complex.re h1
  simp [h3] at h4

/-- The axis of an equation is smooth. -/
theorem IsSurfaceFunctionOn.contDiffOn_equationAxis (hζ : IsSurfaceFunctionOn S U ζ) :
    ContDiffOn ℝ ∞ (fun p => equationAxis ζ (toCylinder p)) (overCylinder U) := by
  have h (μ : Fin 4) : ContDiffOn ℝ ∞ (fun p => surfaceDeriv ζ (toCylinder p) (Pi.single μ 1))
      (overCylinder U) := contDiffOn_surfaceDeriv hζ.1 hζ.2.1 contDiffOn_const
  have hr (μ : Fin 4) : ContDiffOn ℝ ∞
      (fun p => (surfaceDeriv ζ (toCylinder p) (Pi.single μ 1)).re) (overCylinder U) :=
    Complex.reCLM.contDiff.comp_contDiffOn (h μ)
  have hi (μ : Fin 4) : ContDiffOn ℝ ∞
      (fun p => (surfaceDeriv ζ (toCylinder p) (Pi.single μ 1)).im) (overCylinder U) :=
    Complex.imCLM.contDiff.comp_contDiffOn (h μ)
  refine contDiffOn_pi.2 fun k => ?_
  fin_cases k <;> simp only [equationAxis, turnAxis] <;>
    exact (((hr _).mul (hi _)).sub ((hi _).mul (hr _))).add
      (((hr _).mul (hi _)).sub ((hr _).mul (hi _)))

/-! ### Fields on a surface -/

/-- The continuous field `n` of unit vectors turns the tangent planes of the surface `S`. -/
def TurnsTangentPlanes (S : Set (ℝ × ℍ[ℝ])) (n : ℝ × ℍ[ℝ] → Fin 3 → ℝ) : Prop :=
  ContinuousOn n S ∧ ∀ p ∈ S, n p ⬝ᵥ n p = 1 ∧
    MapsTo (turnMatrix (n p)).mulVec (tangentVectors S p) (tangentVectors S p)

/-- The field is given by the axis of an equation, up to a factor. -/
theorem TurnsTangentPlanes.smul_eq {n : ℝ × ℍ[ℝ] → Fin 3 → ℝ} (hn : TurnsTangentPlanes S n)
    (hS : IsSurface S) (hζ : IsSurfaceFunctionOn S U ζ) (hp : p ∈ S ∩ U) :
    (equationAxis ζ p ⬝ᵥ equationAxis ζ p) • n p =
      (equationAxis ζ p ⬝ᵥ n p) • equationAxis ζ p := by
  refine turnAxis_smul_eq (hζ.equationAxis_ne_zero hp) fun c ha hb => ?_
  have h1 : c ∈ tangentVectors S p := by
    rw [hζ.mem_tangentVectors_iff hS hp.1 hp.2, surfaceDeriv_eq_dotProduct, ha, hb]
    rfl
  have h2 := (hn.2 p hp.1).2 h1
  rw [hζ.mem_tangentVectors_iff hS hp.1 hp.2, surfaceDeriv_eq_dotProduct] at h2
  exact congrArg Complex.re h2

/-- **A field that turns the tangent planes extends smoothly**, near each point of the surface. -/
theorem TurnsTangentPlanes.exists_contDiffOn {n : ℝ × ℍ[ℝ] → Fin 3 → ℝ}
    (hn : TurnsTangentPlanes S n) (hS : IsSurface S) (hp : p ∈ S) :
    ∃ (N : ℝ × ℍ[ℝ] → Fin 3 → ℝ) (O : Set (ℝ × ℍ[ℝ])), IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ N O ∧
      ∀ q ∈ S ∩ O, N q = n q := by
  obtain ⟨U, ζ, hU, hζ⟩ := hS.2 p.1 p.2 (hS.1 p hp)
  have hT {q : ℝ × ℍ[ℝ]} (hq : q ∈ S ∩ U) : q ∈ overCylinder U := by
    have h1 := hS.1 q hq.1
    exact ⟨fun h0 => by simp [h0] at h1, (toCylinder_of_norm_eq_one h1).symm ▸ hq.2⟩
  have hO := isOpen_overCylinder hζ.1
  have hA := hζ.contDiffOn_equationAxis
  set A : ℝ × ℍ[ℝ] → Fin 3 → ℝ := fun q => equationAxis ζ (toCylinder q)
  have hAS {q : ℝ × ℍ[ℝ]} (hq : q ∈ S) : A q = equationAxis ζ q := by
    simp only [A, toCylinder_of_norm_eq_one (hS.1 q hq)]
  have hsq {q : ℝ × ℍ[ℝ]} (hq : q ∈ S ∩ U) : A q ⬝ᵥ A q = (A q ⬝ᵥ n q) ^ 2 := by
    have h1 := congrArg (· ⬝ᵥ n q) (hn.smul_eq hS hζ hq)
    simpa [(hn.2 q hq.1).1, hAS hq.1, sq] using h1
  have h0 {q : ℝ × ℍ[ℝ]} (hq : q ∈ S ∩ U) : A q ⬝ᵥ n q ≠ 0 := fun h1 => by
    have h2 := hsq hq
    rw [h1, zero_pow two_ne_zero, dotProduct_self_eq_zero, hAS hq.1] at h2
    exact hζ.equationAxis_ne_zero hq h2
  set σ := A p ⬝ᵥ n p
  have hσ : σ ≠ 0 := h0 ⟨hp, hU⟩
  have hAA : ContDiffOn ℝ ∞ (fun q => A q ⬝ᵥ A q) (overCylinder U) :=
    ContDiffOn.sum fun k _ => (contDiffOn_pi.1 hA k).mul (contDiffOn_pi.1 hA k)
  -- the product of the field and the axis keeps its sign near the point
  have hc : ContinuousWithinAt (fun q => σ * (A q ⬝ᵥ n q)) S p :=
    continuousWithinAt_const.mul (tendsto_finsetSum _ fun k _ =>
      ((continuousAt_pi.1 (hA.continuousOn.continuousAt (hO.mem_nhds (hT ⟨hp, hU⟩)))
        k).continuousWithinAt.mul (continuousWithinAt_pi.1 (hn.1 p hp) k)))
  obtain ⟨V, hV, hpV, hVS⟩ := mem_nhdsWithin.1 (hc.eventually_const_lt (mul_self_pos.2 hσ))
  refine ⟨fun q => (σ / |σ| * (Real.sqrt (A q ⬝ᵥ A q))⁻¹) • A q,
    (overCylinder U ∩ {q | A q ⬝ᵥ A q ≠ 0}) ∩ (V ∩ U), ?_,
    ⟨⟨hT ⟨hp, hU⟩, ?_⟩, hpV, hU⟩, ?_, fun q ⟨hqS, _, hqV, hqU⟩ => ?_⟩
  · exact (hAA.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton).inter (hV.inter hζ.1)
  · exact fun h1 => pow_ne_zero 2 hσ ((hsq ⟨hp, hU⟩).symm.trans h1)
  · have h1 : ContDiffOn ℝ ∞ (fun q => Real.sqrt (A q ⬝ᵥ A q))
        ((overCylinder U ∩ {q | A q ⬝ᵥ A q ≠ 0}) ∩ (V ∩ U)) :=
      (hAA.mono fun q hq => hq.1.1).sqrt fun q hq => hq.1.2
    refine (contDiffOn_const.mul (h1.inv fun q hq => ?_)).smul (hA.mono fun q hq => hq.1.1)
    exact (Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
      (Ne.symm hq.1.2))).ne'
  have h2 := hn.smul_eq hS hζ ⟨hqS, hqU⟩
  have hx := h0 ⟨hqS, hqU⟩
  rw [← hAS hqS, hsq ⟨hqS, hqU⟩, sq, mul_smul] at h2
  have h3 := smul_right_injective _ hx h2
  have h4 : σ / |σ| * |A q ⬝ᵥ n q| = A q ⬝ᵥ n q := by
    have h5 : 0 < σ * (A q ⬝ᵥ n q) := hVS ⟨hqV, hqS⟩
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h5 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [abs_of_pos h4, abs_of_pos h5, div_self hσ, one_mul]
    · rw [abs_of_neg h4, abs_of_neg h5, div_neg, div_self hσ, neg_mul_neg, one_mul]
  simp only [hsq ⟨hqS, hqU⟩, Real.sqrt_sq_eq_abs]
  rw [eq_div_of_mul_eq (abs_ne_zero.2 hx) h4, ← div_eq_mul_inv, div_div, abs_mul_abs_self,
    div_mul_cancel_left₀ hx, inv_smul_eq_iff₀ hx]
  exact h3.symm

end SingularInstanton
