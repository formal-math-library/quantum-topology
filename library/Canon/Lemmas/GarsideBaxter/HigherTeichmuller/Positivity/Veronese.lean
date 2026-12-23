/-
The Veronese map from the projective line to flags and the positivity of principal images.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.CircleOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.FlagTopology
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Pascal
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.PositiveMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.TupleSymmetry
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.UnipotentMinors

/-!
# The Veronese curve of flags

The principal homomorphism sends a positive shear to a totally positive unitriangular matrix.
Hence the equivariant map from the projective line to flags sends positively ordered points to
positive tuples, and the principal image of a hyperbolic structure is positive, as is every
conjugate of it.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.veroneseFlag`: the equivariant map to flags.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isTotallyPositiveUnipotent_principalHom_shear`: shears.
* `GarsideBaxter.HigherTeichmuller.isPositiveTuple_veroneseFlag`: positivity of the curve.
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_fuchsianLift`: principal images.
* `GarsideBaxter.HigherTeichmuller.IsPositiveRep.conj`: conjugates.
-/

open scoped MatrixGroups LinearAlgebra.Projectivization
open Matrix FockGoncharov Topology GarsideBaxter.Anosov

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- The shear by `t` of the plane. -/
def shear (t : ℝ) : GL (Fin 2) ℝ where
  val := !![1, t; 0, 1]
  inv := !![1, -t; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- Shears add. -/
theorem shear_mul (a b : ℝ) : shear a * shear b = shear (a + b) :=
  Units.ext (by simp [shear, add_comm])

/-- The shear by zero. -/
theorem shear_zero : shear 0 = 1 :=
  Units.ext (by simp [shear, Matrix.one_fin_two])

/-- The principal image of a positive shear is totally positive unitriangular. -/
theorem isTotallyPositiveUnipotent_principalHom_shear {t : ℝ} (ht : 0 < t) :
    IsTotallyPositiveUnipotent (principalHom m (shear t)) := by
  have hentry : ∀ i j, (principalHom m (shear 1)).val i j = ((j : ℕ).choose i : ℝ) := fun i j => by
    rw [principalHom_apply_of_upper _ (by simp [shear])]
    simp [shear]
  have h1 : IsTotallyPositiveUnipotent (principalHom m (shear 1)) := by
    refine ⟨fun i => by simp [hentry], isTotallyPositiveUpperTriangular_of_solid
      (isUpperTriangular_principalHom _ (by simp [shear])) fun k a b ha hb hab => ?_⟩
    have h := det_choose_pos a (c := fun x : Fin k => b + x)
      (fun x y hxy => by simpa using hxy) fun x => by omega
    rw [windowMinor, show (principalHom m (shear 1)).val.submatrix (window k a ha) (window k b hb) =
      Matrix.of fun x y : Fin k => ((b + (y : ℕ)).choose (a + x) : ℝ) from
        Matrix.ext fun x y => by simp [window, hentry]]
    exact h
  set d : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![t, 0; 0, 1] (by simp [ht.ne'])
  have hd : d.val = !![t, 0; 0, 1] := rfl
  have hdd : (principalHom m d).val.IsDiag := by
    intro i j hij
    rw [principalHom_apply_of_upper _ (by simp [hd])]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [hd, zero_pow (show (j : ℕ) - i ≠ 0 by have := Fin.lt_def.1 h; omega)]
    · simp [Nat.choose_eq_zero_of_lt (Fin.lt_def.1 h)]
  have hpos : ∀ i, 0 < (principalHom m d).val i i := fun i => by
    rw [principalHom_apply_of_upper _ (by simp [hd])]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    simp [hd, ht]
  have he : shear t = d * shear 1 * d⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    exact Units.ext (by simp [hd, shear])
  rw [he, map_mul, map_mul, map_inv]
  exact isTotallyPositiveUnipotent_conj hdd (fun i j => mul_pos (hpos i) (hpos j)) h1

/-- Matrices of the plane with proportional first columns have one flag as principal image. -/
theorem principalHom_flag_eq {g h : GL (Fin 2) ℝ} (c : ℝ)
    (hc : ∀ i, h.val i 0 = c * g.val i 0) :
    ((principalHom m g : GL (Fin m) ℝ) : RealFlag m) = (principalHom m h : GL (Fin m) ℝ) := by
  rw [QuotientGroup.eq, ← map_inv, ← map_mul]
  refine isUpperTriangular_principalHom _ ?_
  have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) g.inv_val
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hc] at h0 ⊢
  rw [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h0
  linear_combination c * h0

/-- A frame of the plane whose first vector is `v`. -/
def planeFrame (v : Fin 2 → ℝ) (hv : v ≠ 0) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![v 0, -v 1; v 1, v 0] (by
    rw [det_fin_two_of]
    intro h
    refine hv (funext fun i => ?_)
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])

/-- The first column of the frame of `v`. -/
theorem planeFrame_col (v : Fin 2 → ℝ) (hv : v ≠ 0) (i : Fin 2) :
    (planeFrame v hv).val i 0 = v i := by
  fin_cases i <;> simp [planeFrame, GeneralLinearGroup.mkOfDetNeZero]

/-- The flag of the line of `v`: the principal image of a matrix with first column `v`. -/
def veroneseFlag : ℙ ℝ (Fin 2 → ℝ) → RealFlag m :=
  Projectivization.lift (fun v => (principalHom m (planeFrame v.1 v.2) : RealFlag m))
    fun a b t h => (principalHom_flag_eq t fun i => by
      rw [planeFrame_col, planeFrame_col, h]
      rfl).symm

/-- The flag of a line through any matrix with first column on it. -/
theorem veroneseFlag_mk {g : GL (Fin 2) ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0) (c : ℝ)
    (h : ∀ i, g.val i 0 = c * v i) :
    veroneseFlag (Projectivization.mk ℝ v hv) = (principalHom m g : RealFlag m) :=
  principalHom_flag_eq c fun i => by rw [planeFrame_col, h]

/-- The Veronese map is equivariant for the principal homomorphism. -/
theorem veroneseFlag_smul (M : SL(2, ℝ)) (x : ℙ ℝ (Fin 2 → ℝ)) :
    veroneseFlag (M • x) =
      principalHom m (SpecialLinearGroup.toGL M) • veroneseFlag (m := m) x := by
  induction x using Projectivization.ind with
  | h v hv =>
    have hMv : M.1 *ᵥ v ≠ 0 := fun h =>
      hv (Matrix.eq_zero_of_mulVec_eq_zero (by rw [M.2]; exact one_ne_zero) h)
    show veroneseFlag (Projectivization.mk ℝ (M.1 *ᵥ v) hMv) = _
    rw [veroneseFlag_mk hMv 1 (g := SpecialLinearGroup.toGL M * planeFrame v hv) fun i => by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, SpecialLinearGroup.toGL,
        planeFrame_col]]
    rw [map_mul]
    rfl

/-- A shear carries the opposite flag to the flag of its translated point. -/
theorem veroneseFlag_shear (z : ℝ) :
    veroneseFlag (Projectivization.mk ℝ ![z, 1] (by simp)) =
      principalHom m (shear z) • minusFlag m := by
  rw [minusFlag_eq, smul_mk, ← principalHom_swap (m := m) (GeneralLinearGroup.mkOfDetNeZero
    !![0, 1; 1, 0] (by simp [det_fin_two_of])) rfl, ← map_mul]
  exact veroneseFlag_mk _ 1 fun i => by
    fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero, shear, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The Veronese map commutes with a change of coordinates of the plane. -/
theorem veroneseFlag_mk_mulVec (g : GL (Fin 2) ℝ) {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (c : ℝ) (h : g.val *ᵥ w = c • v) :
    veroneseFlag (Projectivization.mk ℝ v hv) =
      principalHom m g • veroneseFlag (m := m) (Projectivization.mk ℝ w hw) := by
  rw [veroneseFlag_mk hv c (g := g * planeFrame w hw) fun i => by
    rw [← smul_eq_mul c, ← Pi.smul_apply c v, ← h]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, planeFrame_col]]
  rw [map_mul]
  rfl

/-- **Positively ordered points go to positive tuples.** -/
theorem isPositiveTuple_veroneseFlag {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)} (hn : 2 ≤ n)
    (hx : IsInPositiveOrder x) : IsPositiveTuple (veroneseFlag (m := m) ∘ x) := by
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff x).1 hx
  choose hne hxw using hw
  set a : Fin n := ⟨0, by omega⟩
  set b : Fin n := ⟨1, by omega⟩
  have hab : crossValue (w a) (w b) < 0 := hdet a b (by simp [a, b, Fin.lt_def])
  set B : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![-w a 0, w b 0; -w a 1, w b 1] (by
    rw [det_fin_two_of]
    simp only [crossValue] at hab
    linarith)
  have hB : B.val = !![-w a 0, w b 0; -w a 1, w b 1] := rfl
  set z : Fin n → ℝ := fun k => crossValue (w b) (w k) / crossValue (w a) (w k)
  have hzmono : ∀ i j, a < i → i < j → z i < z j := fun i j hi hij => by
    have h1 := hdet a i hi
    have h2 := hdet a j (hi.trans hij)
    have h3 : crossValue (w b) (w i) * crossValue (w a) (w j) -
        crossValue (w b) (w j) * crossValue (w a) (w i) =
          -(crossValue (w a) (w b) * crossValue (w i) (w j)) := by
      simp only [crossValue]
      ring
    have h4 := mul_pos_of_neg_of_neg hab (hdet i j hij)
    simp only [z]
    rw [← sub_pos, div_sub_div _ _ h2.ne h1.ne]
    exact div_pos (by nlinarith) (mul_pos_of_neg_of_neg h2 h1)
  set s : ℕ → ℝ := fun j => if h : j + 2 < n then z ⟨j + 2, h⟩ - z ⟨j + 1, by omega⟩ else 1
  have hs : ∀ j, 0 < s j := fun j => by
    simp only [s]
    split_ifs with h
    · exact sub_pos.2 (hzmono _ _ (by simp [a, Fin.lt_def]) (by simp [Fin.lt_def]))
    · exact one_pos
  have hsum : ∀ j, ∀ h : j + 1 < n, ∑ i ∈ Finset.range j, s i = z ⟨j + 1, h⟩ := by
    intro j
    induction j with
    | zero =>
      intro h
      show (0 : ℝ) = z b
      simp only [z, crossValue]
      rw [mul_comm, sub_self, zero_div]
    | succ j ih =>
      intro h
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [s, dif_pos (show j + 2 < n by omega)]
      exact add_sub_cancel _ _
  refine isPositiveTuple_of_prefix (principalHom m B)⁻¹
    (fun j => principalHom m (shear (∑ i ∈ Finset.range j, s i)))
    (by simp [shear_zero]) (fun j => ?_) fun k => ?_
  · have e : shear (∑ i ∈ Finset.range (j + 1), s i) =
        shear (∑ i ∈ Finset.range j, s i) * shear (s j) := by
      rw [shear_mul, Finset.sum_range_succ]
    rw [e, map_mul, inv_mul_cancel_left]
    exact isTotallyPositiveUnipotent_principalHom_shear (hs j)
  · rw [Function.comp_apply, inv_smul_eq_iff, hxw k]
    split_ifs with hk
    · obtain rfl : k = a := Fin.ext hk
      rw [plusFlag, smul_mk, mul_one]
      exact veroneseFlag_mk _ (-1) fun i => by fin_cases i <;> simp [hB]
    · rw [hsum _ (show (k : ℕ) - 1 + 1 < n by omega),
        show (⟨(k : ℕ) - 1 + 1, _⟩ : Fin n) = k from Fin.ext (by simp; omega),
        ← veroneseFlag_shear]
      have hak := hdet a k (by simp only [a, Fin.lt_def]; omega)
      refine veroneseFlag_mk_mulVec B _ _ (crossValue (w a) (w b) / crossValue (w a) (w k))
        (funext fun i => ?_)
      simp only [z]
      fin_cases i <;> simp [hB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        field_simp [hak.ne] <;> simp only [crossValue] <;> ring

variable {Γ : Type*} [Group Γ]

/-- A conjugate of a positive representation is positive. -/
theorem IsPositiveRep.conj {ρ₀ : Γ →* PSL(2, ℝ)} {ρ ρ' : Γ →* RealPGL m}
    (hρ : IsPositiveRep ρ₀ ρ) (A : GL (Fin m) ℝ)
    (h : ∀ γ, ρ' γ = (A : RealPGL m) * ρ γ * (A : RealPGL m)⁻¹) : IsPositiveRep ρ₀ ρ' := by
  obtain ⟨Ψ, hΨ, hpos⟩ := isPositiveRep_iff.1 hρ
  refine isPositiveRep_iff.2 ⟨fun x => A • Ψ x, fun γ M B hM hB x hx => ?_, fun n x hn hx ho => ?_⟩
  · show A • Ψ (M • x) = B • A • Ψ x
    rw [hΨ γ M (A⁻¹ * B * A) hM (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hB, h]
      group) x hx, smul_smul, smul_smul]
    congr 1
    group
  · exact IsPositiveTuple.smul (hpos n x hn hx ho) A

/-- **Principal images of hyperbolic structures are positive.** -/
theorem isPositiveRep_fuchsianLift (m : ℕ) (ρ₀ : Γ →* PSL(2, ℝ)) :
    IsPositiveRep ρ₀ (fuchsianLift m (pslToPGL.comp ρ₀)) := by
  refine isPositiveRep_iff.2 ⟨veroneseFlag, fun γ M A hM hA x _ => ?_, fun n x hn _ hx =>
    isPositiveTuple_veroneseFlag (by omega) hx⟩
  have hA' : (A : RealPGL m) = (principalHom m (SpecialLinearGroup.toGL M) : RealPGL m) := by
    rw [hA]
    show principalPGL m (pslToPGL (ρ₀ γ)) = _
    rw [← hM]
    rfl
  obtain ⟨s, hs⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 hA'
  rw [veroneseFlag_smul, ← hs, mul_smul]
  congr 1
  induction veroneseFlag (m := m) x using QuotientGroup.induction_on with
  | H g =>
    rw [smul_mk, QuotientGroup.eq]
    have hc : GeneralLinearGroup.scalar (Fin m) s * g = g * GeneralLinearGroup.scalar (Fin m) s :=
      (Subgroup.mem_center_iff.1
        (GeneralLinearGroup.center_eq_range_scalar (n := Fin m) (R := ℝ) ▸ ⟨s, rfl⟩) g).symm
    rw [hc, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact inv_mem (show GeneralLinearGroup.scalar (Fin m) s ∈
      _root_.HigherTeichmuller.borelUpper m ℝ from blockTriangular_diagonal _)

end GarsideBaxter.HigherTeichmuller
