/-
The product of direction forms at configurations on a line.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Lemmas.Jacobi.Invariance.Closed
import Canon.Lemmas.Jacobi.Convergence.Integrable
import Canon.Lemmas.Jacobi.Invariance.PairForm
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Mathlib.LinearAlgebra.Determinant

/-!
# The form of a diagram on a moving line

The vertices of a diagram are placed on and off a line through the origin, the slots move the
trivalent vertices, the inner legs move along the line, and the first and the last leg stand for
two turns of the line.  The value of the product of the direction forms ignores the parts of the
turns along the line, scales with the direction and with the configuration, and is carried along
by rotations.  So it is the area swept by the turns times a function of the configuration in a
fixed frame.

## Main definitions

* `Jacobi.Invariance.lineValue`: the value.
* `Jacobi.Invariance.standardLineValue`: the value on the first axis at the standard turns.

## Main results

* `Jacobi.Invariance.lineValue_eq_mul_standardLineValue`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace Jacobi.Invariance

open Convergence (pairForm pairForm_apply edgeVelocity tripleDet)

open Convergence renaming Space → Vec

variable {t m : ℕ}

/-- The places of the vertices: the legs on the line through `n`. -/
def linePlace {s : ℕ} (n : Vec) (σ : Fin s → ℝ) (z : Fin t → Vec) : Fin t ⊕ Fin s → Vec :=
  Sum.elim z fun l => σ l • n

/-- The motions: the slots move the trivalent vertices, the inner legs move along the line, and
the first and the last leg stand for the turns by `a` and by `b`. -/
def lineMotion (n : Vec) (σ : Fin (m + 2) → ℝ) (a b : Vec) :
    HalfEdge (Fin t) (Fin (m + 2)) → Fin t ⊕ Fin (m + 2) → Vec :=
  Sum.elim (fun q => Pi.single (Sum.inl q.1) (EuclideanSpace.single q.2 1)) fun l =>
    if l = 0 then Sum.elim 0 fun u => σ u • a
    else if l = Fin.last (m + 1) then Sum.elim 0 fun u => σ u • b
    else Pi.single (Sum.inr l) n

/-- The value of the product of direction forms at places on a line on their motions. -/
def lineValue (D : Diagram (Fin t) (Fin (m + 2))) (T : Finset (HalfEdge (Fin t) (Fin (m + 2))))
    (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) (a b : Vec) : ℝ :=
  D.directionFormValue T (linePlace n σ z) (lineMotion n σ a b)

theorem anomalyDensity_eq_lineValue (D : Diagram (Fin t) (Fin (m + 2)))
    (c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Vec)) :
    D.anomalyDensity c = lineValue D D.edgeTails (Diagram.lineDirection c.1)
      (Diagram.lineParameter c.2.1) c.2.2 (Diagram.lineDirectionTheta c.1)
      (Diagram.lineDirectionPhi c.1) :=
  rfl

section Radial

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M] [Module ℝ M]
  {p : H → H} {T : Finset H}

/-- The solid angle form vanishes on a multiple of its point, and is blind to a common factor. -/
theorem solidAngleForm_radial (y X : Vec) (r : ℝ) :
    Manifold.solidAngleForm y ![r • y, X] = 0 ∧ Manifold.solidAngleForm y ![X, r • y] = 0 := by
  constructor <;> rw [Convergence.solidAngleForm_eq] <;>
    refine div_eq_zero_iff.2 (Or.inl ?_) <;>
    simp [tripleDet] <;> ring

/-- The product vanishes when all maps send one of the vectors to multiples of the points. -/
theorem pairForm_update_radial (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (y : H → Vec) (L : H → M →ₗ[ℝ] Vec) (w : H → M) (a : H) {x : M}
    (hx : ∀ h, ∃ r : ℝ, L h x = r • y h) : pairForm hp hT y L (Function.update w a x) = 0 := by
  rw [pairForm_apply]
  refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
  have hv : ∀ b, σ b = a → Function.update w a x (σ b) = x := fun b e => by
    rw [e, Function.update_self]
  by_cases hmem : σ⁻¹ a ∈ T
  · refine Finset.prod_eq_zero hmem ?_
    obtain ⟨r, hr⟩ := hx (σ⁻¹ a)
    rw [hv _ (show σ (σ⁻¹ a) = a from σ.apply_symm_apply a), hr]
    exact (solidAngleForm_radial _ _ r).1
  · have hmem' : p (σ⁻¹ a) ∈ T := (hT _).2 (by rwa [hp])
    refine Finset.prod_eq_zero hmem' ?_
    obtain ⟨r, hr⟩ := hx (p (σ⁻¹ a))
    rw [hp, hv _ (show σ (σ⁻¹ a) = a from σ.apply_symm_apply a), hr]
    exact (solidAngleForm_radial _ _ r).2

end Radial

variable {D : Diagram (Fin t) (Fin (m + 2))} {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))}
  (hT : D.IsEdgeDirection T)

/-- The differences of the ends of the edges. -/
def lineDiff (D : Diagram (Fin t) (Fin (m + 2))) (n : Vec) (σ : Fin (m + 2) → ℝ)
    (z : Fin t → Vec) (h : HalfEdge (Fin t) (Fin (m + 2))) : Vec :=
  linePlace n σ z (Diagram.vertexOf (D.pair h)) - linePlace n σ z (Diagram.vertexOf h)

/-- The product of the forms at places on a line, as an alternating form of motions. -/
def lineForm (hT : D.IsEdgeDirection T) (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) :
    (Fin t ⊕ Fin (m + 2) → Vec) [⋀^HalfEdge (Fin t) (Fin (m + 2))]→ₗ[ℝ] ℝ :=
  ((2 : ℝ) ^ T.card)⁻¹ • pairForm (Convergence.pair_involutive D)
    (Convergence.mem_iff_pair_notMem hT) (lineDiff D n σ z) (edgeVelocity D)

theorem lineValue_eq (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) (a b : Vec) :
    lineValue D T n σ z a b = lineForm hT n σ z (lineMotion n σ a b) :=
  Convergence.directionFormValue_eq_pairForm D hT _ _

theorem lineMotion_inr_zero (n : Vec) (σ : Fin (m + 2) → ℝ) (a a' b : Vec) :
    lineMotion (t := t) n σ a b =
      Function.update (lineMotion n σ a' b) (Sum.inr 0) (Sum.elim 0 fun u => σ u • a) := by
  funext h
  rcases h with q | l
  · simp [lineMotion]
  · rcases eq_or_ne l 0 with rfl | hl
    · simp [lineMotion]
    · simp [lineMotion, hl]

theorem lineMotion_inr_last (n : Vec) (σ : Fin (m + 2) → ℝ) (a b b' : Vec) :
    lineMotion (t := t) n σ a b = Function.update (lineMotion n σ a b')
      (Sum.inr (Fin.last (m + 1))) (Sum.elim 0 fun u => σ u • b) := by
  have h0 : Fin.last (m + 1) ≠ 0 := Fin.last_pos.ne'
  funext h
  rcases h with q | l
  · simp [lineMotion]
  · rcases eq_or_ne l (Fin.last (m + 1)) with rfl | hl
    · simp [lineMotion, h0]
    · simp [lineMotion, hl]

/-- Vectors of the trivalent vertices are sums of the slots. -/
theorem sum_slots (n : Vec) (σ : Fin (m + 2) → ℝ) (a b : Vec) (z : Fin t → Vec) :
    ∑ q : Fin t × Fin 3, z q.1 q.2 • lineMotion n σ a b (Sum.inl q) = Sum.elim z 0 := by
  funext v
  rw [Finset.sum_apply]
  rcases v with v | l
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · ext i
      simp [lineMotion, Pi.single_apply, Finset.sum_apply]
    · intro u _ hu
      simp [lineMotion, Ne.symm hu]
    · exact fun h => absurd (Finset.mem_univ v) h
  · simp [lineMotion]

/-- A leg vector on the line is the sum of those of the legs. -/
theorem sum_legs (σ : Fin (m + 2) → ℝ) (n : Vec) :
    ∑ l, σ l • Pi.single (Sum.inr l) n = (Sum.elim 0 fun u => σ u • n : Fin t ⊕ Fin (m + 2) → Vec) := by
  funext v
  rw [Finset.sum_apply]
  rcases v with v | l
  · simp
  · simp [Pi.single_apply]

include hT

/-- The value does not depend on the tails. -/
theorem lineValue_tails {T' : Finset (HalfEdge (Fin t) (Fin (m + 2)))}
    (hT' : D.IsEdgeDirection T') (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec)
    (a b : Vec) : lineValue D T n σ z a b = lineValue D T' n σ z a b :=
  directionFormValue_tails D hT hT' _ _

/-- The trivalent part of a turn does not count. -/
theorem lineForm_update_trivalent (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec)
    (a b : Vec) (l : Fin (m + 2)) (x : Fin t → Vec) :
    lineForm hT n σ z (Function.update (lineMotion n σ a b) (Sum.inr l) (Sum.elim x 0)) = 0 := by
  rw [← sum_slots n σ a b x, AlternatingMap.map_update_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ (by simp), smul_zero]

/-- A turn along the line does not count. -/
theorem lineForm_update_along (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec)
    (a b : Vec) (l : Fin (m + 2)) :
    lineForm hT n σ z (Function.update (lineMotion n σ a b) (Sum.inr l)
      (Sum.elim 0 fun u => σ u • n)) = 0 := by
  have e : (Sum.elim 0 fun u => σ u • n : Fin t ⊕ Fin (m + 2) → Vec) =
      linePlace n σ z - Sum.elim z 0 := by
    funext v; rcases v with v | u <;> simp [linePlace]
  rw [e, AlternatingMap.map_update_sub, lineForm_update_trivalent, sub_zero, lineForm,
    AlternatingMap.smul_apply, pairForm_update_radial _ _ _ _ _ _ fun h => ⟨1, ?_⟩, smul_zero]
  simp [edgeVelocity, lineDiff]

/-- Only the part of the last leg along the turn counts. -/
theorem lineForm_update_last_single (n : Vec) (σ : Fin (m + 2) → ℝ) (hσ : σ 0 = 0)
    (hL : σ (Fin.last (m + 1)) ≠ 0) (z : Fin t → Vec) (a b : Vec) :
    lineForm hT n σ z (Function.update (lineMotion n σ a b) (Sum.inr (Fin.last (m + 1)))
      (Pi.single (Sum.inr (Fin.last (m + 1))) n)) = 0 := by
  have h := lineForm_update_along hT n σ z a b (Fin.last (m + 1))
  rw [← sum_legs σ n, AlternatingMap.map_update_sum,
    Finset.sum_eq_single (Fin.last (m + 1)), AlternatingMap.map_update_smul, smul_eq_mul] at h
  · exact (mul_eq_zero.1 h).resolve_left hL
  · intro l _ hl
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [hσ, AlternatingMap.map_update_smul, zero_smul]
    · rw [AlternatingMap.map_update_smul,
        show Pi.single (Sum.inr l) n = lineMotion n σ a b (Sum.inr l) by simp [lineMotion, hl0, hl],
        AlternatingMap.map_update_self _ _ (fun e => hl (Sum.inr_injective e).symm), smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The value is linear in the first turn. -/
theorem lineValue_linear_left (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec)
    (r : ℝ) (a a' b : Vec) : lineValue D T n σ z (r • a + a') b =
      r * lineValue D T n σ z a b + lineValue D T n σ z a' b := by
  simp only [lineValue_eq hT]
  rw [lineMotion_inr_zero n σ (r • a + a') 0 b, lineMotion_inr_zero n σ a 0 b,
    lineMotion_inr_zero n σ a' 0 b, ← smul_eq_mul, ← AlternatingMap.map_update_smul,
    ← AlternatingMap.map_update_add]
  congr 2
  funext v; rcases v with v | u <;> simp [smul_smul, mul_comm]

/-- The value is linear in the second turn. -/
theorem lineValue_linear_right (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec)
    (r : ℝ) (a b b' : Vec) : lineValue D T n σ z a (r • b + b') =
      r * lineValue D T n σ z a b + lineValue D T n σ z a b' := by
  simp only [lineValue_eq hT]
  rw [lineMotion_inr_last n σ a (r • b + b') 0, lineMotion_inr_last n σ a b 0,
    lineMotion_inr_last n σ a b' 0, ← smul_eq_mul, ← AlternatingMap.map_update_smul,
    ← AlternatingMap.map_update_add]
  congr 2
  funext v; rcases v with v | u <;> simp [smul_smul, mul_comm]

theorem lineValue_along_left (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) (b : Vec) :
    lineValue D T n σ z n b = 0 := by
  rw [lineValue_eq hT, lineMotion_inr_zero n σ n 0 b]
  exact lineForm_update_along hT n σ z 0 b 0

theorem lineValue_self (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) (a : Vec) :
    lineValue D T n σ z a a = 0 := by
  have h0 : Fin.last (m + 1) ≠ 0 := Fin.last_pos.ne'
  rw [lineValue_eq hT]
  exact AlternatingMap.map_eq_zero_of_eq _ _ (i := Sum.inr 0) (j := Sum.inr (Fin.last (m + 1)))
    (by simp [lineMotion, h0]) (fun e => h0 (Sum.inr_injective e).symm)

/-- The value changes sign with the order of the turns. -/
theorem lineValue_swap (n : Vec) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) (a b : Vec) :
    lineValue D T n σ z b a = -lineValue D T n σ z a b := by
  have h := lineValue_self hT n σ z ((1 : ℝ) • a + b)
  rw [lineValue_linear_left hT, lineValue_linear_right hT, lineValue_linear_right hT,
    lineValue_self hT, lineValue_self hT] at h
  linarith

omit hT in
/-- The number of inner legs. -/
theorem prod_inner (r : ℝ) :
    ∏ l : Fin (m + 2), (if l = 0 ∨ l = Fin.last (m + 1) then 1 else r) = r ^ m := by
  have h : ∀ x : Fin m, x.castSucc.succ ≠ Fin.last (m + 1) := fun x e =>
    Fin.castSucc_ne_last x (Fin.succ_injective _ (e.trans (Fin.succ_last m).symm))
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp [h]

/-- A factor of the direction of the line. -/
theorem lineValue_smul_line {κ : ℝ} (hκ : κ ≠ 0) (n : Vec) (σ : Fin (m + 2) → ℝ)
    (z : Fin t → Vec) (a b : Vec) : lineValue D T (κ • n) σ z a b =
      κ ^ m * lineValue D T n (κ • σ) z (κ⁻¹ • a) (κ⁻¹ • b) := by
  set c : HalfEdge (Fin t) (Fin (m + 2)) → ℝ :=
    Sum.elim (fun _ => 1) fun l => if l = 0 ∨ l = Fin.last (m + 1) then 1 else κ
  have hw : lineMotion (t := t) (κ • n) σ a b =
      fun h => c h • lineMotion n (κ • σ) (κ⁻¹ • a) (κ⁻¹ • b) h := by
    have hs : ∀ (r : ℝ) (x : Vec), (κ * r) • κ⁻¹ • x = r • x := fun r x => by
      rw [smul_smul, mul_comm κ r, mul_inv_cancel_right₀ hκ]
    funext h v
    rcases h with q | l
    · simp [lineMotion, c]
    · rcases eq_or_ne l 0 with rfl | h0
      · rcases v with v | u <;> simp [lineMotion, c, hs]
      · rcases eq_or_ne l (Fin.last (m + 1)) with rfl | hl
        · rcases v with v | u <;> simp [lineMotion, c, h0, hs]
        · simp [lineMotion, c, h0, hl, Pi.single_apply]
  have hp : linePlace (κ • n) σ z = linePlace n (κ • σ) z := by
    funext v; rcases v with v | u <;> simp [linePlace, smul_smul, mul_comm]
  rw [lineValue_eq hT, lineValue_eq hT, hw, AlternatingMap.map_smul_univ, smul_eq_mul]
  have hd : lineDiff D (κ • n) σ z = lineDiff D n (κ • σ) z :=
    funext fun h => by simp only [lineDiff, hp]
  simp only [lineForm, hd]
  congr 1
  simp [c, Fintype.prod_sum_type, prod_inner]

/-- The value at a multiple of a configuration. -/
theorem lineValue_homogeneous {μ : ℝ} (hμ : 0 < μ) (n : Vec) (σ : Fin (m + 2) → ℝ)
    (z : Fin t → Vec) (a b : Vec) :
    μ ^ (3 * t + m) * lineValue D T n (μ • σ) (μ • z) a b = lineValue D T n σ z a b := by
  set c : HalfEdge (Fin t) (Fin (m + 2)) → ℝ :=
    Sum.elim (fun _ => μ⁻¹) fun l => if l = 0 ∨ l = Fin.last (m + 1) then 1 else μ⁻¹
  have hw : lineMotion (t := t) n (μ • σ) a b =
      fun h => c h • μ • lineMotion n σ a b h := by
    funext h v
    rcases h with q | l
    · simp [lineMotion, c, smul_smul, hμ.ne']
    · rcases eq_or_ne l 0 with rfl | h0
      · rcases v with v | u <;> simp [lineMotion, c, smul_smul]
      · rcases eq_or_ne l (Fin.last (m + 1)) with rfl | hl
        · rcases v with v | u <;> simp [lineMotion, c, h0, smul_smul]
        · simp [lineMotion, c, h0, hl, smul_smul, hμ.ne']
  have hy : ∀ h, lineDiff D n (μ • σ) (μ • z) h = μ • lineDiff D n σ z h := fun h => by
    have hp : linePlace n (μ • σ) (μ • z) = μ • linePlace n σ z := by
      funext v; rcases v with v | u <;> simp [linePlace, smul_smul]
    simp [lineDiff, hp, smul_sub]
  have hinv : lineForm hT n (μ • σ) (μ • z) (fun h => μ • lineMotion n σ a b h) =
      lineForm hT n σ z (lineMotion n σ a b) := by
    simp only [lineForm, AlternatingMap.smul_apply, pairForm_apply]
    congr 1
    refine Finset.sum_congr rfl fun π _ => congrArg _ (Finset.prod_congr rfl fun h _ => ?_)
    have e := Convergence.solidAngleForm_rescale hμ 0 0 (lineDiff D n σ z h)
    simp only [zero_smul, add_zero] at e
    rw [hy, map_smul, map_smul, e]
  rw [lineValue_eq hT, lineValue_eq hT, hw, AlternatingMap.map_smul_univ, smul_eq_mul, hinv,
    ← mul_assoc]
  have hc : ∏ h, c h = μ⁻¹ ^ (3 * t + m) := by
    simp [c, Fintype.prod_sum_type, prod_inner, pow_add, mul_comm t 3]
  rw [hc, ← mul_pow, mul_inv_cancel₀ hμ.ne', one_pow, one_mul]

/-- A linear motion of the configurations with the motions as the images of the basis. -/
def lineFlow (n : Vec) (σ : Fin (m + 2) → ℝ) (a b : Vec) :
    Convergence.Config t (m + 2) →ₗ[ℝ] Fin t ⊕ Fin (m + 2) → Vec :=
  LinearMap.pi (Sum.elim
    (fun v => (LinearMap.proj v).comp (LinearMap.snd ℝ _ _))
    fun l => (if l = 0 ∨ l = Fin.last (m + 1) then 0 else
        (LinearMap.toSpanSingleton ℝ Vec n).comp
          ((LinearMap.proj l).comp (LinearMap.fst ℝ _ _))) +
      σ l • ((LinearMap.toSpanSingleton ℝ Vec a).comp
          ((LinearMap.proj (0 : Fin (m + 2))).comp (LinearMap.fst ℝ _ _)) +
        (LinearMap.toSpanSingleton ℝ Vec b).comp
          ((LinearMap.proj (Fin.last (m + 1))).comp (LinearMap.fst ℝ _ _))))

omit hT in
theorem lineFlow_configBasis (n : Vec) (σ : Fin (m + 2) → ℝ) (a b : Vec)
    (h : HalfEdge (Fin t) (Fin (m + 2))) :
    lineFlow n σ a b (Convergence.configBasis h) = lineMotion n σ a b h := by
  have h0 : Fin.last (m + 1) ≠ 0 := Fin.last_pos.ne'
  funext v
  rcases h with ⟨u, i⟩ | l <;> rcases v with v | k
  · rcases eq_or_ne v u with rfl | hv <;>
      simp [lineFlow, lineMotion, Convergence.configBasis, *]
  · by_cases hk : k = 0 ∨ k = Fin.last (m + 1) <;>
      simp [lineFlow, lineMotion, Convergence.configBasis, hk]
  · rcases eq_or_ne l 0 with rfl | hl0
    · simp [lineFlow, lineMotion, Convergence.configBasis]
    · rcases eq_or_ne l (Fin.last (m + 1)) with rfl | hlL <;>
        simp [lineFlow, lineMotion, Convergence.configBasis, *]
  · rcases eq_or_ne l 0 with rfl | hl0
    · by_cases hk : k = 0 ∨ k = Fin.last (m + 1)
      · rcases hk with rfl | rfl <;> simp [lineFlow, lineMotion, Convergence.configBasis, h0, h0.symm]
      · obtain ⟨hk0, hkL⟩ := not_or.1 hk
        simp [lineFlow, lineMotion, Convergence.configBasis, hk0, hkL, h0]
    · rcases eq_or_ne l (Fin.last (m + 1)) with rfl | hlL
      · by_cases hk : k = 0 ∨ k = Fin.last (m + 1)
        · rcases hk with rfl | rfl <;>
            simp [lineFlow, lineMotion, Convergence.configBasis, h0, h0.symm]
        · obtain ⟨hk0, hkL⟩ := not_or.1 hk
          simp [lineFlow, lineMotion, Convergence.configBasis, hk0, hkL, h0, h0.symm]
      · rcases eq_or_ne k l with rfl | hkl
        · simp [lineFlow, lineMotion, Convergence.configBasis, hl0, hlL, Ne.symm hl0, Ne.symm hlL]
        · by_cases hk : k = 0 ∨ k = Fin.last (m + 1) <;>
            simp [lineFlow, lineMotion, Convergence.configBasis, hl0, hlL, Ne.symm hl0,
              Ne.symm hlL, hkl, hk]

omit hT in
/-- A linear map multiplies the determinant of three vectors by its determinant. -/
theorem tripleDet_map (f : Vec →ₗ[ℝ] Vec) (x y z : Vec) :
    tripleDet (f x) (f y) (f z) = LinearMap.det f * tripleDet x y z := by
  have e : ∀ x y z : Vec,
      tripleDet x y z = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, y, z] := fun x y z => by
    rw [Module.Basis.det_apply,
      show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix ![x, y, z] =
        !![x 0, y 0, z 0; x 1, y 1, z 1; x 2, y 2, z 2] by
          ext i j; fin_cases i <;> fin_cases j <;> rfl]
    simp [Matrix.det_fin_three, tripleDet]
    ring
  rw [e, e, show ![f x, f y, f z] = f ∘ ![x, y, z] by ext i : 1; fin_cases i <;> rfl,
    Module.Basis.det_comp]

/-- A rotation carries the value along. -/
theorem lineValue_map (R : Vec ≃ₗᵢ[ℝ] Vec) (hR : LinearMap.det R.toLinearMap = 1) (n : Vec)
    (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) (a b : Vec) :
    lineValue D T (R n) σ (fun i => R (z i)) (R a) (R b) = lineValue D T n σ z a b := by
  set f : Convergence.Config t (m + 2) →ₗ[ℝ] Convergence.Config t (m + 2) :=
    (LinearMap.id).prodMap (LinearMap.pi fun i => R.toLinearMap.comp (LinearMap.proj i)) with hf
  have hdet : LinearMap.det f = 1 := by
    rw [hf, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_pi]
    simp [hR]
  have hp : linePlace (R n) σ (fun i => R (z i)) = R ∘ linePlace n σ z := by
    funext v; rcases v with v | u <;> simp [linePlace]
  have hflow : ∀ c v, lineFlow (R n) σ (R a) (R b) (f c) v = R (lineFlow n σ a b c v) := fun c v => by
    rcases v with v | k
    · simp [lineFlow, f]
    · by_cases hk : k = 0 ∨ k = Fin.last (m + 1) <;> simp [lineFlow, f, hk]
  have hS : ∀ X A B : Vec, Manifold.solidAngleForm (R X) ![R A, R B] =
      Manifold.solidAngleForm X ![A, B] := fun X A B => by
    rw [Convergence.solidAngleForm_eq, Convergence.solidAngleForm_eq, R.norm_map]
    congr 1
    exact (tripleDet_map R.toLinearMap X A B).trans (by rw [hR, one_mul])
  have key := Convergence.pairForm_comp (Convergence.pair_involutive D)
    (Convergence.mem_iff_pair_notMem hT) (lineDiff D (R n) σ fun i => R (z i))
    (fun h => (edgeVelocity D h).comp (lineFlow (R n) σ (R a) (R b))) Convergence.configBasis f
  rw [hdet, one_mul] at key
  rw [lineValue_eq hT, lineValue_eq hT]
  simp only [lineForm, AlternatingMap.smul_apply, pairForm_apply, LinearMap.comp_apply,
    lineFlow_configBasis] at key ⊢
  rw [← key]
  congr 1
  refine Finset.sum_congr rfl fun π _ => congrArg _ (Finset.prod_congr rfl fun h _ => ?_)
  rw [show lineDiff D (R n) σ (fun i => R (z i)) h = R (lineDiff D n σ z h) by
    simp [lineDiff, hp]]
  refine Eq.trans ?_ (hS _ _ _)
  simp [edgeVelocity, hflow, lineFlow_configBasis]

omit hT in
/-- A unit vector begins a positive orthonormal frame. -/
theorem exists_frame {n : Vec} (hn : ‖n‖ = 1) : ∃ R : Vec ≃ₗᵢ[ℝ] Vec,
    R (EuclideanSpace.single 0 1) = n ∧ LinearMap.det R.toLinearMap = 1 := by
  obtain ⟨e₀, he₀, hne₀⟩ : ∃ e : Vec, ⟪n, e⟫ = 0 ∧ e ≠ 0 := by
    by_cases h : n 0 = 0 ∧ n 1 = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp [PiLp.inner_apply, h],
        by simp⟩
    · refine ⟨!₂[-n 1, n 0, 0], ?_, fun e => h ?_⟩
      · simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
      · exact ⟨by simpa using congrArg (· 1) e, by simpa using congrArg (· 0) e⟩
  set e : Vec := ‖e₀‖⁻¹ • e₀
  have he : ⟪n, e⟫ = 0 := by simp [e, real_inner_smul_right, he₀]
  have he1 : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne₀), one_pow]
  have hn1 : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  set f : Vec := !₂[n 1 * e 2 - n 2 * e 1, n 2 * e 0 - n 0 * e 2, n 0 * e 1 - n 1 * e 0]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at he he1 hn1
  have hb : Orthonormal ℝ ![n, e, f] := by
    have hnf : ⟪n, f⟫ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_three, f]; ring
    have hef : ⟪e, f⟫ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_three, f]; ring
    have hne : ⟪n, e⟫ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      linear_combination he
    have hff : ‖f‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg f) zero_le_one, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three, f]
      linear_combination hn1 * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) + he1 -
        (e 0 * n 0 + e 1 * n 1 + e 2 * n 2) * he
    have he2 : ‖e‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_three]
      linear_combination he1
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [hn, he2, hff]
    · fin_cases i <;> fin_cases j <;>
        simp [hne, hnf, hef, real_inner_comm n, real_inner_comm e] at hij ⊢
  let b := (basisOfOrthonormalOfCardEqFinrank hb (by simp)).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hbi : ∀ i, b.repr.symm (EuclideanSpace.single i 1) = ![n, e, f] i := fun i => by
    simp [b]
  refine ⟨b.repr.symm, hbi 0, ?_⟩
  have h := tripleDet_map b.repr.symm.toLinearMap (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hbi] at h
  have h1 : tripleDet (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) = 1 := by simp [tripleDet]
  have h2 : tripleDet n e f = 1 := by
    simp [tripleDet, f]
    linear_combination hn1 * (e 0 * e 0 + e 1 * e 1 + e 2 * e 2) + he1 -
      (e 0 * n 0 + e 1 * n 1 + e 2 * n 2) * he
  rw [h1, mul_one] at h
  exact h.symm.trans h2

/-- The value on the first axis at the standard turns. -/
def standardLineValue (D : Diagram (Fin t) (Fin (m + 2)))
    (T : Finset (HalfEdge (Fin t) (Fin (m + 2)))) (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) : ℝ :=
  lineValue D T (EuclideanSpace.single 0 1) σ z (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 2 1)

/-- **The value is the area swept by the turns times a function of the configuration in a frame.** -/
theorem lineValue_eq_mul_standardLineValue {n : Vec} (R : Vec ≃ₗᵢ[ℝ] Vec)
    (hRn : R (EuclideanSpace.single 0 1) = n) (hR : LinearMap.det R.toLinearMap = 1)
    (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) (a b : Vec) :
    lineValue D T n σ z a b =
      tripleDet n a b * standardLineValue D T σ (fun i => R.symm (z i)) := by
  have hd := tripleDet_map R.toLinearMap (EuclideanSpace.single 0 1) (R.symm a) (R.symm b)
  have h := lineValue_map hT R hR (EuclideanSpace.single 0 1) σ (fun i => R.symm (z i)) (R.symm a)
    (R.symm b)
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, hRn, hR, one_mul] at h hd
  rw [h, hd]
  generalize R.symm a = a'
  generalize R.symm b = b'
  generalize (fun i => R.symm (z i)) = z'
  set e : Fin 3 → Vec := fun i => EuclideanSpace.single i 1
  have hx : ∀ x : Vec, x = x 0 • e 0 + (x 1 • e 1 + x 2 • e 2) := fun x => by
    ext i; fin_cases i <;> simp [e]
  have hsum : ∀ x b, lineValue D T (e 0) σ z' x b = x 1 * lineValue D T (e 0) σ z' (e 1) b +
      x 2 * lineValue D T (e 0) σ z' (e 2) b := fun x b => by
    have h0 : lineValue D T (e 0) σ z' (0 : Vec) b = 0 := by
      have := lineValue_linear_left hT (e 0) σ z' (-1) (0 : Vec) 0 b
      simp at this
      linarith
    conv_lhs => rw [hx x, ← add_zero (x 2 • e 2)]
    rw [lineValue_linear_left hT, lineValue_linear_left hT, lineValue_linear_left hT,
      lineValue_along_left hT, h0]
    ring
  have hswap : ∀ i, lineValue D T (e 0) σ z' (e i) b' =
      -(b' 1 * lineValue D T (e 0) σ z' (e 1) (e i) +
        b' 2 * lineValue D T (e 0) σ z' (e 2) (e i)) := fun i => by
    rw [lineValue_swap hT, hsum]
  rw [show (EuclideanSpace.single 0 1 : Vec) = e 0 from rfl, hsum, hswap, hswap,
    lineValue_self hT, lineValue_self hT, lineValue_swap hT (e 0) σ z' (e 1) (e 2)]
  simp [tripleDet, standardLineValue, e]
  ring

end Jacobi.Invariance
