import Canon.FurtherTheory.StolzTeichner.UnderlyingSpectrum
import Canon.Lemmas.FurtherTheory.StolzTeichner.LoopProduct
import Canon.Lemmas.FurtherTheory.StolzTeichner.NaiveGroups

/-!
# The homotopy groups of the underlying spectrum of a commutative ring spectrum

The structure maps of the underlying spectrum multiply with the unit map `S¹ → A₁` from the left,
and the naive homotopy groups are formed with its right action. The reversal of the coordinates of
`ℝⁿ` exchanges the two.

## Main definitions

* `FurtherTheory.reversalIso`: the resulting isomorphism of spectra.
* `FurtherTheory.homotopyGroupEquiv`: the isomorphism of the groups `π₀`, which sends the class of a
  loop to the class of the same loop.
-/

open CategoryTheory OnePoint FurtherNotions

noncomputable section

namespace FurtherTheory

theorem permMatrix_mem_orthogonalGroup {n : ℕ} (s : Equiv.Perm (Fin n)) :
    s.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul]
  simp

/-- The reversal of the coordinates of `ℝⁿ`. -/
def reversal (n : ℕ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Fin.revPerm.permMatrix ℝ, permMatrix_mem_orthogonalGroup _⟩

theorem reversal_mul_self (n : ℕ) : reversal n * reversal n = 1 := by
  refine Subtype.ext ?_
  refine (Matrix.permMatrix_mul _ _).symm.trans ?_
  rw [show (Fin.revPerm * Fin.revPerm : Equiv.Perm (Fin n)) = 1 from Equiv.ext Fin.rev_rev,
    Matrix.permMatrix_one]
  rfl

variable (A : CommutativeRingSpectrum)

/-- Reversing the coordinates turns the left action of the circle into its right action. -/
theorem act_reversal (n : ℕ) (v : OnePoint (Fin 1 → ℝ)) (x : A.obj.X n) :
    A.obj.act (n + 1) (reversal (n + 1))
        (A.obj.μ 1 n (n + 1) (Nat.add_comm 1 n) (A.obj.σ 0 1 1 rfl A.obj.ι v) x) =
      A.obj.σ n 1 (n + 1) rfl (A.obj.act n (reversal n) x) v := by
  let C : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
    ⟨(finRotate (n + 1)).permMatrix ℝ, permMatrix_mem_orthogonalGroup _⟩
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  let s : Equiv.Perm (Fin (n + 1)) := e.permCongr (Equiv.sumCongr 1 Fin.revPerm)
  let D : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
    ⟨s.permMatrix ℝ, permMatrix_mem_orthogonalGroup _⟩
  have hD : (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      Matrix.reindex e e (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (reversal n).1) := by
    ext i j
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    show s.permMatrix ℝ (e a) (e b) = _
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    have h : s (e a) = e (Equiv.sumCongr 1 Fin.revPerm a) := by simp [s]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h,
      Option.mem_some_iff, e.apply_eq_iff_eq]
    rcases a with a | a <;> rcases b with b | b <;>
      simp [reversal, Matrix.one_apply, PEquiv.toMatrix_apply]
  have hCD : reversal (n + 1) = C * D := by
    refine Subtype.ext ?_
    show Fin.revPerm.permMatrix ℝ = (finRotate (n + 1)).permMatrix ℝ * s.permMatrix ℝ
    rw [← Matrix.permMatrix_mul]
    refine congrArg (fun s : Equiv.Perm (Fin (n + 1)) => s.permMatrix ℝ) (Equiv.ext fun i => ?_)
    have hs (a : Fin 1 ⊕ Fin n) : s (e a) = e (Equiv.sumCongr 1 Fin.revPerm a) := by simp [s]
    have hr (k : Fin n) : e (Sum.inr k) = k.succ := Fin.ext (Nat.add_comm 1 k)
    induction i using Fin.lastCases with
    | last =>
      rw [Equiv.Perm.mul_apply, finRotate_last]
      exact (Fin.rev_last n).trans (hs (Sum.inl 0)).symm
    | cast i =>
      rw [Equiv.Perm.mul_apply, finRotate_apply, Fin.coeSucc_eq_succ, ← hr, hs]
      exact (Fin.rev_castSucc i).trans (hr i.rev).symm
  refine Eq.symm ((A.obj.σ_eq_μ n 1 (n + 1) rfl _ _).trans ?_)
  refine (A.obj.central n C rfl _ _).trans ?_
  rw [hCD, A.obj.act_mul]
  refine congrArg (A.obj.act (n + 1) C) ?_
  have h := A.obj.μ_equivariant 1 n (n + 1) (Nat.add_comm 1 n) 1 (reversal n) D hD
    (A.obj.σ 0 1 1 rfl A.obj.ι v) x
  rwa [A.obj.act_one] at h

theorem act_reversal_self (n : ℕ) (x : A.obj.X n) :
    A.obj.act n (reversal n) (A.obj.act n (reversal n) x) = x := by
  rw [← A.obj.act_mul, reversal_mul_self, A.obj.act_one]

/-- Reversing coordinates is an isomorphism between the underlying spectrum of `A`, formed with the
left action of the circle, and the one formed with the right action. -/
def reversalIso :
    underlyingSpectrum.obj A ≅ NaiveGroups.underlying A.obj.toMatrixGroupSpectrum where
  hom :=
    { app n := ⟨A.obj.act n (reversal n),
        (A.obj.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩
      app_base n := A.obj.act_base n _
      app_structMap n _ x := act_reversal A n _ x }
  inv :=
    { app n := ⟨A.obj.act n (reversal n),
        (A.obj.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩
      app_base n := A.obj.act_base n _
      app_structMap n _ x := by
        refine Eq.trans ?_ (act_reversal_self A (n + 1) _)
        refine congrArg (A.obj.act (n + 1) (reversal (n + 1))) ?_
        refine Eq.trans ?_ (act_reversal A n _ (A.obj.act n (reversal n) x)).symm
        exact congrArg (A.obj.σ n 1 (n + 1) rfl · _) (act_reversal_self A n x).symm }
  hom_inv_id := SequentialSpectrum.hom_ext fun n x => act_reversal_self A n x
  inv_hom_id := SequentialSpectrum.hom_ext fun n x => act_reversal_self A n x

theorem homotopyGroupMap_comp {S T U : SequentialSpectrum.{0}} (f : S ⟶ T) (g : T ⟶ U) (k : ℤ)
    (x : S.homotopyGroup k) : SequentialSpectrum.Hom.homotopyGroupMap g k
      (SequentialSpectrum.Hom.homotopyGroupMap f k x) =
        SequentialSpectrum.Hom.homotopyGroupMap (f ≫ g) k x := by
  obtain ⟨j, y, rfl⟩ := S.homotopyGroupOf_surjective k x
  induction y using Quotient.inductionOn with | _ p => rfl

theorem homotopyGroupMap_id {S : SequentialSpectrum.{0}} (k : ℤ) (x : S.homotopyGroup k) :
    SequentialSpectrum.Hom.homotopyGroupMap (𝟙 S) k x = x := by
  obtain ⟨j, y, rfl⟩ := S.homotopyGroupOf_surjective k x
  induction y using Quotient.inductionOn with | _ p => rfl

/-- An isomorphism of spectra induces isomorphisms of homotopy groups. -/
def homotopyGroupMulEquiv {S T : SequentialSpectrum.{0}} (e : S ≅ T) (k : ℤ) :
    S.homotopyGroup k ≃* T.homotopyGroup k where
  __ := SequentialSpectrum.Hom.homotopyGroupMap e.hom k
  invFun := SequentialSpectrum.Hom.homotopyGroupMap e.inv k
  left_inv x := (homotopyGroupMap_comp e.hom e.inv k x).trans
    ((congrArg (SequentialSpectrum.Hom.homotopyGroupMap · k x) e.hom_inv_id).trans
      (homotopyGroupMap_id k x))
  right_inv x := (homotopyGroupMap_comp e.inv e.hom k x).trans
    ((congrArg (SequentialSpectrum.Hom.homotopyGroupMap · k x) e.inv_hom_id).trans
      (homotopyGroupMap_id k x))

/-- The homotopy groups of the underlying spectrum are the naive homotopy groups. -/
def homotopyGroupEquiv (k : ℤ) : Additive ((underlyingSpectrum.obj A).homotopyGroup k) ≃+
    OrthogonalSpectrum.naiveHomotopyGroup A.obj.toMatrixGroupSpectrum k :=
  (homotopyGroupMulEquiv (reversalIso A) k).toAdditive.trans
    (naiveHomotopyGroupEquiv A.obj.toMatrixGroupSpectrum k).symm

theorem naiveClass_reverse (X : OrthogonalSpectrum.{0}) {a b : ℕ} [Nonempty (Fin a)]
    [Nonempty (Fin b)] (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (p : GenLoop (Fin a) (X.X a) (X.base a)) :
    X.naiveClass 0 (zero_add (b : ℤ)).symm hb (NaiveGroups.reverse X h h ⟦p⟧) =
      loopClass ha (GenLoop.congr (X.base a) Fin.revPerm p) := by
  subst h
  rfl

/-- The isomorphism of the groups `π₀` sends the class of a loop to the class of the same loop. -/
theorem homotopyGroupEquiv_zero (j : ℕ)
    (p : GenLoop (Fin (2 + j)) (A.obj.X (2 + j)) (A.obj.base (2 + j))) :
    homotopyGroupEquiv A 0 (Additive.ofMul ((underlyingSpectrum.obj A).homotopyGroupOf 0 j ⟦p⟧)) =
      loopClass (X := A.obj.toMatrixGroupSpectrum) (Nat.le_add_right 2 j) p := by
  let X := A.obj.toMatrixGroupSpectrum
  let q : GenLoop (Fin (2 + j)) (X.X (2 + j)) (X.base (2 + j)) :=
    SequentialSpectrum.Hom.mapLoop (reversalIso A).hom (2 + j) p
  refine (AddEquiv.symm_apply_eq (naiveHomotopyGroupEquiv X 0)).2 ?_
  refine (NaiveGroups.toHomotopyGroup_ι X 0 j ⟦q⟧).symm.trans ?_
  refine congrArg (naiveHomotopyGroupEquiv X 0) ?_
  refine (naiveClass_eq X 0 j (zero_add _).symm (by omega) _).symm.trans ?_
  refine (naiveClass_reverse X (a := 2 + j) (b := 0 + j + 2) (by omega) (by omega) (by omega)
    q).trans ?_
  exact naiveClass_conjugate X (Nat.le_add_right 2 j) Fin.revPerm (reversal (2 + j)) rfl p _
    fun t => rfl

end FurtherTheory
