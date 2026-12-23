/-
Loops of matrices of positive determinant in three dimensions, from one turn.
-/
import Canon.Lemmas.Matrix.DetPosFundamentalGroup
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Induction over the loops of matrices of positive determinant

A property of the loops at the identity of the real `3 × 3` matrices of positive determinant that
holds for the constant loop and for one turn of the first coordinate plane, is closed under
pointwise products and passes along homotopies holds for every loop.  The classes of the turns
generate, every turn of a coordinate plane is homotopic to that of the first one through
conjugation by a path of matrices, and the inverse of a turn is the turn in the other sense.

## Main results

* `HigherFusion.detPosLoop_induction`: the induction.
-/

open Matrix Matrix.DetPos unitInterval

noncomputable section

namespace HigherFusion

/-- Exchanging the two indices of a plane conjugates the complex number. -/
theorem planeRotation_swap {n : Type*} [Fintype n] [DecidableEq n] {i j : n} (h : i ≠ j) (z : ℂ) :
    planeRotation j i z = planeRotation i j ((starRingEnd ℂ) z) := by
  ext a b
  simp only [planeRotation_apply, Complex.conj_re, Complex.conj_im]
  by_cases ha : a = i
  · subst ha
    simp [h]
    split_ifs <;> ring
  · by_cases ha' : a = j
    · subst ha'
      simp [ha]
      split_ifs <;> ring
    · simp [ha, ha']

/-- The loop of one turn of a coordinate plane. -/
def planeTurn (i j : Fin 3) (h : i ≠ j) : Path (1 : ↥(DetPos (Fin 3))) 1 :=
  (FundamentalGroup.circleLoop (rotationLoop i j h)).cast (rotationLoop_one i j h).symm
    (rotationLoop_one i j h).symm

/-- The turns in the two senses are reversed to each other. -/
theorem planeTurn_symm (i j : Fin 3) (h : i ≠ j) :
    (planeTurn i j h).symm = planeTurn j i h.symm := by
  refine Path.ext (funext fun t => Subtype.ext ?_)
  change planeRotation i j (Circle.exp (2 * Real.pi * (σ t : I)) : ℂ) =
    planeRotation j i (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)
  rw [planeRotation_swap h, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  congr 2
  rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div,
    Circle.exp_neg]

/-- Some matrix of positive determinant carries the first coordinate plane to any other. -/
theorem exists_mul_planeRotation (i j : Fin 3) (h : i ≠ j) :
    ∃ A : ↥(DetPos (Fin 3)), ∀ z : ℂ,
      planeRotation i j z * A.1 = A.1 * planeRotation 0 1 z := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    (Matrix.of ![Pi.single i 1, Pi.single j 1, crossProduct (Pi.single i 1) (Pi.single j 1)])ᵀ
  refine ⟨⟨A, ?_⟩, fun z => ?_⟩
  · change 0 < A.det
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | simp [A, Matrix.det_fin_three, cross_apply]
  · change planeRotation i j z * A = A * planeRotation 0 1 z
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | (ext a b; fin_cases a <;> fin_cases b <;>
          simp [A, Matrix.mul_apply, Fin.sum_univ_three, planeRotation_apply, cross_apply])

/-- Every turn of a coordinate plane is homotopic to that of the first one. -/
theorem planeTurn_homotopic (i j : Fin 3) (h : i ≠ j) :
    (planeTurn 0 1 (by decide)).Homotopic (planeTurn i j h) := by
  obtain ⟨A, hA⟩ := exists_mul_planeRotation i j h
  let γ := (isPathConnected_detPos.joinedIn _ one_mem_detPos _ A.2).somePath
  have hγ : ∀ s, 0 < (γ s).det := fun s =>
    (isPathConnected_detPos.joinedIn _ one_mem_detPos _ A.2).somePath_mem s
  have hu : ∀ s, IsUnit (γ s).det := fun s => isUnit_iff_ne_zero.2 (hγ s).ne'
  let R : I → Matrix (Fin 3) (Fin 3) ℝ := fun t => (planeTurn 0 1 (by decide) t).1
  have hc : Continuous fun q : I × I => γ q.1 * R q.2 * (γ q.1)⁻¹ := by
    refine ((γ.continuous.comp continuous_fst).matrix_mul
      ((continuous_subtype_val.comp (planeTurn 0 1 _).continuous).comp
        continuous_snd)).matrix_mul ?_
    have hi : Continuous fun s => (γ s)⁻¹ := continuous_iff_continuousAt.2 fun s =>
      (continuousAt_matrix_inv (γ s) (by
        simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hγ s).ne')).comp
          γ.continuous.continuousAt
    exact hi.comp continuous_fst
  have hpos : ∀ q : I × I, 0 < (γ q.1 * R q.2 * (γ q.1)⁻¹).det := fun q => by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ (hu _), Matrix.det_one, one_mul]
    exact (planeTurn 0 1 (by decide) q.2).2
  refine ⟨{
    toFun := fun q => ⟨_, hpos q⟩
    continuous_toFun := hc.subtype_mk _
    map_zero_left := fun t => Subtype.ext ?_
    map_one_left := fun t => Subtype.ext ?_
    prop' := fun s t ht => Subtype.ext ?_ }⟩
  · change γ 0 * R t * (γ 0)⁻¹ = R t
    rw [γ.source, inv_one, one_mul, mul_one]
  · change γ 1 * R t * (γ 1)⁻¹ = (planeTurn i j h t).1
    have hu₁ := hu 1
    rw [γ.target] at hu₁ ⊢
    change A.1 * planeRotation 0 1 _ * A.1⁻¹ = planeRotation i j _
    rw [← hA, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu₁, Matrix.mul_one]
  · change γ s * R t * (γ s)⁻¹ = R t
    have hR : R t = 1 := by
      rcases ht with rfl | rfl
      · exact congrArg Subtype.val (planeTurn 0 1 _).source
      · exact congrArg Subtype.val (planeTurn 0 1 _).target
    rw [hR, mul_one, Matrix.mul_nonsing_inv _ (hu s)]

/-- **Loops of matrices of positive determinant come from one turn**: by products and homotopies. -/
theorem detPosLoop_induction {Q : Path (1 : ↥(DetPos (Fin 3))) 1 → Prop} (refl : Q (Path.refl 1))
    (turn : Q (planeTurn 0 1 (by decide)))
    (mul : ∀ p q r : Path (1 : ↥(DetPos (Fin 3))) 1,
      (∀ t, (r t).1 = (p t).1 * (q t).1) → Q p → Q q → Q r)
    (homotopic : ∀ p q : Path (1 : ↥(DetPos (Fin 3))) 1, p.Homotopic q → Q p → Q q)
    (p : Path (1 : ↥(DetPos (Fin 3))) 1) : Q p := by
  let G : FundamentalGroup ↥(DetPos (Fin 3)) 1 → Prop := fun x =>
    ∀ q, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = x → Q q
  have of_rep : ∀ {q}, Q q → G (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) :=
    fun {q} hq q' e => homotopic q q' (Path.Homotopic.Quotient.eq.1 e.symm) hq
  have htrans : ∀ a b, Q a → Q b → Q (a.trans b) := fun a b ha hb => by
    refine mul (a.trans (Path.refl 1)) ((Path.refl 1).trans b) _ (fun t => ?_)
      (homotopic a _ ⟨(Path.Homotopy.transRefl a).symm⟩ ha)
      (homotopic b _ ⟨(Path.Homotopy.reflTrans b).symm⟩ hb)
    simp only [Path.trans_apply]
    split_ifs <;> simp [DetPos.coe_one]
  have hturn : ∀ i j h, Q (planeTurn i j h) := fun i j h =>
    homotopic _ _ (planeTurn_homotopic i j h) turn
  have key : ∀ x, G x ∧ G x⁻¹ := fun x => by
    have hx : x ∈ Subgroup.closure (Set.range fun q : {q : Fin 3 × Fin 3 // q.1 ≠ q.2} =>
        rotationClass q.1.1 q.1.2 q.2) := closure_rotationClass 3 ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction (p := fun x _ => G x ∧ G x⁻¹) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨⟨i, j⟩, h⟩, rfl⟩
      refine ⟨of_rep (hturn i j h), ?_⟩
      have e : (rotationClass i j h)⁻¹ =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (planeTurn j i h.symm)) := by
        rw [← planeTurn_symm i j h]
        rfl
      rw [e]
      exact of_rep (hturn j i h.symm)
    · rw [inv_one]
      exact ⟨of_rep refl, of_rep refl⟩
    · have hmul : ∀ x y, G x → G y → G (x * y) := fun x y hx hy q e => by
        obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
        exact homotopic (b.trans a) q (Path.Homotopic.Quotient.eq.1
          (((Path.Homotopic.Quotient.mk_trans _ _)).trans e.symm))
          (htrans b a (hy b rfl) (hx a rfl))
      intro x y _ _ hx hy
      exact ⟨hmul x y hx.1 hy.1, (_root_.mul_inv_rev x y) ▸ hmul _ _ hy.2 hx.2⟩
    · intro x _ hx
      exact ⟨hx.2, (inv_inv x).symm ▸ hx.1⟩
  exact (key _).1 p rfl

end HigherFusion

end
