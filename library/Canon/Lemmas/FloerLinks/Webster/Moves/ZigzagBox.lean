/-
The identity of a block as the cycles of a zigzag inside a box.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BesideTor

/-!
# A zigzag inside a box

A zigzag is a crossing of a box that leaves nothing but strands beside it: below the box the
second bimodule is a module `M` of the box, over the ground field on the other side, followed by
strands, and the strands beside the empty box are the whole algebra `A`. So the regular bimodule
is the empty box with strands beside it, and a line among the cycles of the box gives the map that
the transfer of cycles asks for.

## Main definitions

* `FloerLinks.Webster.scalarGrading`: the ground field in degree zero.
* `FloerLinks.Webster.pointBimodule`: a module of the box as a bimodule to the ground field.
* `FloerLinks.Webster.regularBimodule`: an algebra as a bimodule over itself.
* `FloerLinks.Webster.unitBox`: the ground field placed in an algebra.
* `FloerLinks.Webster.unitBoxBeside`: an algebra as the empty box with strands beside it.

* `FloerLinks.Webster.lineMap`: the line through a cycle of the box.

## Main results

* `FloerLinks.Webster.lineMap_injective`
* `FloerLinks.Webster.exists_isRestPair_unitBox`
-/

noncomputable section

universe u v

open CategoryTheory MulOpposite BalancedTensorProduct RightGradedModuleCat
  RightGradedModuleCat.GradedBimodule

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

section Scalar

variable (k : Type v) [Field k]

/-- The ground field in degree zero. -/
def scalarGrading (n : ℤ) : Submodule k (ULift.{u} k) := if n = 0 then ⊤ else ⊥

variable {k}

/-- A scalar of nonzero degree is zero. -/
theorem eq_zero_of_mem_scalarGrading {n : ℤ} (hn : n ≠ 0) {r : ULift.{u} k}
    (hr : r ∈ scalarGrading k n) : r = 0 := by
  simpa [scalarGrading, hn] using hr

/-- The ground field is its part of degree zero. -/
theorem mem_scalarGrading_zero (r : ULift.{u} k) : r ∈ scalarGrading k 0 := by
  simp [scalarGrading]

/-- The ground field is the direct sum of its parts. -/
theorem isInternal_scalarGrading : DirectSum.IsInternal (scalarGrading.{u} k) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp [scalarGrading]))⟩
  by_cases hi : i = 0
  · subst hi
    rw [iSup₂_eq_bot.2 fun j (hj : j ≠ 0) => show scalarGrading k j = ⊥ by simp [scalarGrading, hj]]
    exact disjoint_bot_right
  · simp [scalarGrading, hi]

instance : SetLike.GradedMonoid (scalarGrading.{u} k) where
  one_mem := mem_scalarGrading_zero 1
  mul_mem i j x y hx hy := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        exact mem_scalarGrading_zero _
      · rw [eq_zero_of_mem_scalarGrading hj hy, mul_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_scalarGrading hi hx, zero_mul]
      exact zero_mem _

instance : GradedAlgebra (scalarGrading.{u} k) :=
  { isInternal_scalarGrading.chooseDecomposition with }

/-- The ground field as a right module over itself. -/
abbrev scalarModule : RightGradedModuleCat (scalarGrading.{u} k) ℤ where
  carrier := ULift.{u} k
  deg n := (scalarGrading k n).toAddSubgroup
  isInternal := isInternal_scalarGrading
  smul_mem {n z a m} ha hm := by
    rw [Int.cast_id]
    exact SetLike.mul_mem_graded (A := scalarGrading k) hm ha

variable {P : Type (max u v)} [Ring P] [Algebra k P] {𝒟 : ℤ → Submodule k P} [GradedAlgebra 𝒟]

variable (P) in
/-- The scalars of the opposite ground field in an algebra. -/
def scalarHom : (ULift.{u} k)ᵐᵒᵖ →+* P where
  toFun r := algebraMap k P r.unop.down
  map_one' := map_one _
  map_mul' r s := (congrArg (algebraMap k P) (mul_comm _ _)).trans (map_mul _ _ _)
  map_zero' := map_zero _
  map_add' r s := map_add _ _ _

/-- A module of the box as a bimodule to the ground field. -/
def pointBimodule (M : GradedModuleCatB 𝒟) : GradedBimodule 𝒟 (scalarGrading.{u} k) ℤ where
  carrier := M
  isRightModule := Module.compHom M (scalarHom P)
  smulComm :=
    letI := Module.compHom M (scalarHom (k := k) P)
    ⟨fun a r m => by
      show a • algebraMap k P r.unop.down • m = algebraMap k P r.unop.down • a • m
      rw [← mul_smul, ← Algebra.commutes, mul_smul]⟩
  central r m := rfl
  deg := M.deg
  isInternal := M.isInternal
  smul_mem {n z a m} ha hm := by
    rw [Int.cast_id]
    exact M.smul_mem ha hm
  op_smul_mem {n z b m} hb hm := by
    show algebraMap k P b.down • m ∈ M.deg (z + n)
    by_cases hn : n = 0
    · subst hn
      have := M.smul_mem (SetLike.algebraMap_mem_graded 𝒟 b.down) hm
      rw [add_zero]
      rwa [zero_add] at this
    · rw [show b.down = 0 from congrArg ULift.down (eq_zero_of_mem_scalarGrading hn hb), map_zero,
        zero_smul]
      exact zero_mem _
  algebraMap_smul_mem r {z m} hm := by
    have := M.smul_mem (SetLike.algebraMap_mem_graded 𝒟 r) hm
    rwa [zero_add] at this

end Scalar

variable {k : Type v} [Field k] {A P R : Type (max u v)} [Ring A] [Algebra k A] [Ring P]
  [Algebra k P] [Ring R] [Algebra k R] {𝒜 : ℤ → Submodule k A} {𝒟 : ℤ → Submodule k P}
  {ℛ : ℤ → Submodule k R} [GradedAlgebra 𝒜] [GradedAlgebra 𝒟] [GradedAlgebra ℛ]

variable (𝒜) in
/-- An algebra as a bimodule over itself. -/
def regularBimodule : GradedBimodule 𝒜 𝒜 ℤ where
  carrier := A
  central r a := Algebra.commutes r a
  deg n := (𝒜 n).toAddSubgroup
  isInternal := DirectSum.Decomposition.isInternal 𝒜
  smul_mem {n z a p} ha hp := by
    rw [Int.cast_id]
    exact SetLike.mul_mem_graded (A := 𝒜) ha hp
  op_smul_mem {n z b p} hb hp := by
    rw [Int.cast_id]
    exact SetLike.mul_mem_graded (A := 𝒜) hp hb
  algebraMap_smul_mem r {z p} hp := by
    have := SetLike.mul_mem_graded (A := 𝒜) (SetLike.algebraMap_mem_graded 𝒜 r) hp
    rwa [zero_add] at this

variable (k A) in
/-- The ground field placed in an algebra. -/
def unitBox : ULift.{u} k →ₙₐ[k] A where
  toFun r := algebraMap k A r.down
  map_smul' c r := by
    show algebraMap k A (c * r.down) = c • algebraMap k A r.down
    rw [map_mul, Algebra.smul_def]
  map_zero' := map_zero _
  map_add' r s := map_add _ _ _
  map_mul' r s := map_mul _ _ _

omit [GradedAlgebra 𝒟] [GradedAlgebra ℛ] in
/-- The ground field is placed in degree zero. -/
theorem unitBox_mem (n : ℤ) (r : ULift.{u} k) (hr : r ∈ scalarGrading k n) :
    unitBox k A r ∈ 𝒜 n := by
  by_cases hn : n = 0
  · subst hn
    exact SetLike.algebraMap_mem_graded 𝒜 r.down
  · rw [eq_zero_of_mem_scalarGrading hn hr, map_zero]
    exact zero_mem _

/-- All of the algebra is beside the empty box. -/
def allBeside (a : A) : BesideStrip (unitBox k A) :=
  BesideStrip.mk a (by
    show algebraMap k A 1 * a = a
    rw [map_one, one_mul])

instance : Module.Projective (ULift.{u} k) (BesideStrip (unitBox k A)) :=
  letI : Field (ULift.{u} k) :=
    (MulEquiv.isField (Field.toIsField k) (ULift.ringEquiv (R := k)).toMulEquiv).toField
  Module.Projective.of_basis (Module.Basis.ofVectorSpace (ULift.{u} k) _)

variable (𝒜) in
/-- An algebra is the empty box with strands beside it. -/
def unitBoxBeside : BoxBeside (unitBox k A) (scalarModule (k := k)) (regularBimodule 𝒜) where
  pr := (AddMonoidHom.mk' (fun r : ULift.{u} k => algebraMap k A r.down)
    (fun _ _ => map_add _ _ _) :
    ULift.{u} k →+ A)
  pr_smul r (l : ULift.{u} k) :=
    (map_mul (algebraMap k A) l.down r.down :)
  pr_mem n r hr := (unitBox_mem (𝒜 := 𝒜) n r hr :)
  bijective := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun a => tmulHom (ULift.{u} k) _ _ (1 : ULift.{u} k) (allBeside a), fun z => ?_,
        fun a => ?_⟩
    · induction z using tmul_induction with
      | zero =>
        show tmulHom (ULift.{u} k) _ _ (1 : ULift.{u} k) (allBeside _) = 0
        rw [map_zero]
        exact (congrArg _ (BesideStrip.ext rfl : allBeside (0 : A) = 0)).trans (map_zero _)
      | tmul l y =>
        show tmulHom (ULift.{u} k) _ _ (1 : ULift.{u} k)
          (allBeside (algebraMap k A (l : ULift.{u} k).down * y.val)) = _
        refine Eq.trans ?_ ((tmulHom_balanced (1 : ULift.{u} k) l y).symm.trans
          (congrArg (fun i => tmulHom (ULift.{u} k) _ _ i y) (one_mul l)))
        exact congrArg _ (BesideStrip.ext rfl)
      | add z w hz hw =>
        show tmulHom (ULift.{u} k) _ _ (1 : ULift.{u} k) (allBeside _) = _
        rw [map_add]
        refine Eq.trans ?_ (congrArg₂ (· + ·) hz hw)
        exact (congrArg _ (BesideStrip.ext rfl :
            allBeside (_ + _) = allBeside _ + allBeside _)).trans
          (map_add _ _ _)
    · show algebraMap k A 1 * (show A from a) = (show A from a)
      rw [map_one, one_mul]

section Line

variable {L : RightGradedModuleCat 𝒟 ℤ} {M : GradedModuleCatB 𝒟}
  (z₀ : BalancedTensorProduct P L (pointBimodule M).carrier)

/-- The line through an element, as a map from the ground field. -/
def lineMap : scalarModule (k := k) →ₗ[(ULift.{u} k)ᵐᵒᵖ]
    BalancedTensorProduct P L (pointBimodule M).carrier where
  toFun r := op (r : ULift.{u} k) • z₀
  map_add' r s := (congrArg (· • z₀) (op_add r s)).trans (add_smul _ _ _)
  map_smul' r s := (congrArg (· • z₀) (op_mul s r.unop)).trans (mul_smul _ _ _)

variable {z₀}

/-- The line through a nonzero element is a copy of the ground field. -/
theorem lineMap_injective (hz₀ : z₀ ≠ 0) : Function.Injective (lineMap z₀) := fun r s h => by
  by_contra hne
  have h' : op ((r : ULift.{u} k) - s) • z₀ = 0 :=
    (congrArg (· • z₀) (op_sub r s)).trans ((sub_smul _ _ _).trans (sub_eq_zero.2 h))
  have := congrArg ((op ((r : ULift.{u} k) - s))⁻¹ • ·) h'
  simp only [smul_zero] at this
  rw [← mul_smul, inv_mul_cancel₀ (by simpa [sub_eq_zero] using hne), one_smul] at this
  exact hz₀ this

/-- The line through an element is the set of its multiples. -/
theorem range_lineMap {Z : AddSubgroup (BalancedTensorProduct P L (pointBimodule M).carrier)}
    (h : ∀ y, y ∈ Z ↔ ∃ c : (ULift.{u} k)ᵐᵒᵖ, c • z₀ = y) :
    Set.range (lineMap z₀) = Z :=
  Set.ext fun y => ⟨fun ⟨r, hr⟩ => (h y).2 ⟨op (r : ULift.{u} k), hr⟩,
    fun hy => ((h y).1 hy).elim fun c hc => ⟨c.unop, hc⟩⟩

/-- The line through an element of degree `a` raises degrees by `a`. -/
theorem lineMap_mem {a : ℤ} (hz₀ : z₀ ∈ tensorDeg (pointBimodule M) L a) (n : ℤ)
    (r : scalarModule (k := k)) (hr : r ∈ (scalarModule (k := k)).deg n) :
    lineMap z₀ r ∈ tensorDeg (pointBimodule M) L (n + a) := by
  show op (r : ULift.{u} k) • z₀ ∈ _
  by_cases hn : n = 0
  · subst hn
    rw [add_comm]
    exact rightAct_mem (pointBimodule M) L hr hz₀
  · rw [show r = 0 from eq_zero_of_mem_scalarGrading hn hr, op_zero, zero_smul]
    exact zero_mem _

end Line

variable {ι : P →ₙₐ[k] R} {L : RightGradedModuleCat 𝒟 ℤ} {X : GradedBimodule 𝒜 ℛ ℤ}
  {Y : GradedBimodule ℛ 𝒜 ℤ} {M : GradedModuleCatB 𝒟}

/-- An element above that is a diagram beside the box is itself beside the empty box. -/
theorem exists_isRestPair_unitBox (hX : BoxBeside ι L X)
    (hY : CrossBeside ι (unitBox k A) (pointBimodule M) Y) {x : A} {c : R}
    (hc : ∀ p, c * ι p = ι p * c) (hcX : ∀ l, x • hX.pr l = op c • hX.pr l)
    (hcY : ∀ m, c • hY.κ m = op x • hY.κ m) :
    ∃ c c', IsRestPair hX (unitBoxBeside 𝒜) hY x c c' :=
  ⟨c, x, hc, fun r => (Algebra.commutes r.down x).symm, hcX,
    fun l => (Algebra.commutes (l : ULift.{u} k).down x).symm, hcY⟩

end FloerLinks.Webster

end
