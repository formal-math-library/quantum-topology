/-
The algebra of a monad in graded 2-vector spaces.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect
import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Canon.CategoryTheory.Bicategory.Monad.SeparableMonad
import Mathlib.Algebra.Algebra.Basic
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The algebra of a monad on a graded 2-vector space

The basis vectors of a monad `p` span an algebra, the multiplication of two basis vectors being
zero unless they meet. The unit of each summand is an idempotent of it.

## Main definitions and results

* `HigherFusion.GradedTwoVect.MonadVec`: the algebra.
* `HigherFusion.GradedTwoVect.unitVec`: the idempotent of a summand.
-/

universe u v

open CategoryTheory Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {X Y Z : GradedTwoVect k G}

omit [Field k] in
/-- A sum over the basis vectors that meet, as a double sum. -/
theorem sum_meet {f : X ⟶ Y} {g : Y ⟶ Z} {M : Type*} [AddCommMonoid M]
    (F : f.basis → g.basis → M) :
    ∑ r : (f ≫ g).basis, F r.fst r.snd =
      ∑ b, ∑ c, if f.tgt b = g.src c then F b c else 0 := by
  change ∑ r : Meet f g, F r.fst r.snd = _
  rw [← Fintype.sum_prod_type' (fun b c => if f.tgt b = g.src c then F b c else 0),
    ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun r => by simp) fun r : f.basis × g.basis => F r.1 r.2).symm

section Monad

variable (p : X ⟶ X) [MonObj p]

/-- The coefficient of `d` in the product of the basis vectors `b` and `c`. -/
def mulCoeff (b c d : p.basis) : k :=
  if h : p.tgt b = p.src c then (monadMul p).mat (Meet.mk b c h) d else 0

theorem mulCoeff_of_meet (r : (p ≫ p).basis) (d : p.basis) :
    mulCoeff p r.fst r.snd d = (monadMul p).mat r d :=
  dif_pos r.meet

theorem mulCoeff_ends {b c d : p.basis} (h : mulCoeff p b c d ≠ 0) :
    p.tgt b = p.src c ∧ p.src d = p.src b ∧ p.tgt d = p.tgt c := by
  rw [mulCoeff] at h
  by_cases hm : p.tgt b = p.src c
  · rw [dif_pos hm] at h
    exact ⟨hm, (Hom₂.ends _ h).1.symm, (Hom₂.ends _ h).2.symm⟩
  · rw [dif_neg hm] at h
    exact absurd rfl h

theorem sum_unit_mulCoeff (c d : p.basis) :
    ∑ e, (monadUnit p).mat (p.src c) e * mulCoeff p e c d = if c = d then 1 else 0 := by
  have h := congrArg (fun t : 𝟙 X ≫ p ⟶ p =>
    t.mat (Meet.mk (f := 𝟙 X) (g := p) (p.src c) c rfl) d)
    (show monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom from MonObj.one_mul p)
  simp only [leftUnitor_eq, monoIso_hom, comp_mat, whiskerRight_mat] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (mulCoeff_of_meet p r d))
    refine Eq.trans ?_ (sum_meet (f := p) (g := p) fun e c' =>
      (if c = c' then (monadUnit p).mat (p.src c) e else 0) * mulCoeff p e c' d).symm
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single c]
    · by_cases hm : p.tgt e = p.src c
      · simp [hm]
      · simp [hm, mulCoeff]
    · intro c' _ hc
      simp [Ne.symm hc]
    · simp
  · simp [monoHom, Hom₂.mat, idCompEquiv, Meet.snd]
    congr

theorem sum_mulCoeff_unit (b d : p.basis) :
    ∑ e, (monadUnit p).mat (p.tgt b) e * mulCoeff p b e d = if b = d then 1 else 0 := by
  have h := congrArg (fun t : p ≫ 𝟙 X ⟶ p =>
    t.mat (Meet.mk (f := p) (g := 𝟙 X) b (p.tgt b) rfl) d)
    (show p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom from MonObj.mul_one p)
  simp only [rightUnitor_eq, monoIso_hom, comp_mat, whiskerLeft_mat] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (mulCoeff_of_meet p r d))
    refine Eq.trans ?_ (sum_meet (f := p) (g := p) fun b' e =>
      (if b = b' then (monadUnit p).mat (p.tgt b) e else 0) * mulCoeff p b' e d).symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single b]
    · by_cases hm : p.tgt b = p.src e
      · simp [hm]
      · simp [hm, mulCoeff]
    · intro b' _ hb
      simp [Ne.symm hb]
    · simp
  · simp [monoHom, Hom₂.mat, compIdEquiv, Meet.fst]
    congr

theorem sum_mulCoeff_assoc (b c f d : p.basis) :
    ∑ e, mulCoeff p b c e * mulCoeff p e f d = ∑ e, mulCoeff p c f e * mulCoeff p b e d := by
  by_cases hbc : p.tgt b = p.src c
  swap
  · refine Eq.trans (Finset.sum_eq_zero fun e _ => by simp [mulCoeff, hbc])
      (Finset.sum_eq_zero fun e _ => mul_eq_zero.2 ?_).symm
    by_contra! h
    exact hbc ((mulCoeff_ends p h.2).1.trans (mulCoeff_ends p h.1).2.1)
  by_cases hcf : p.tgt c = p.src f
  swap
  · refine Eq.trans (Finset.sum_eq_zero fun e _ => mul_eq_zero.2 ?_)
      (Finset.sum_eq_zero fun e _ => by simp [mulCoeff, hcf]).symm
    by_contra! h
    exact hcf ((mulCoeff_ends p h.1).2.2.symm.trans (mulCoeff_ends p h.2).1)
  have h := congrArg (fun t : (p ≫ p) ≫ p ⟶ p =>
    t.mat (Meet.mk (f := p ≫ p) (g := p) (Meet.mk b c hbc) f hcf) d)
    (show monadMul p ▷ p ≫ monadMul p = (α_ p p p).hom ≫ p ◁ monadMul p ≫ monadMul p from
      MonObj.mul_assoc p)
  simp only [associator_eq, monoIso_hom, Units.val_one] at h
  rw [comp_mat, monoHom_comp_mat, one_mul, comp_mat] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (mulCoeff_of_meet p r d))
    simp only [whiskerRight_mat]
    refine Eq.trans ?_ (sum_meet (f := p) (g := p) fun e f' =>
      (if f = f' then (monadMul p).mat (Meet.mk b c hbc) e else 0) * mulCoeff p e f' d).symm
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single f]
    · rw [show mulCoeff p b c e = _ from dif_pos hbc]
      by_cases hm : p.tgt e = p.src f
      · simp [hm]
      · simp [hm, mulCoeff]
    · intro f' _ hf
      simp [Ne.symm hf]
    · simp
  · refine Eq.trans (Finset.sum_congr rfl fun r _ =>
      congrArg (_ * ·) (mulCoeff_of_meet p r d).symm) ?_
    simp only [whiskerLeft_mat]
    refine Eq.trans (sum_meet (f := p) (g := p) fun b' e =>
      (if b = b' then (monadMul p).mat (Meet.mk c f hcf) e else 0) * mulCoeff p b' e d) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [show mulCoeff p c f e = _ from dif_pos hcf]
      by_cases hm : p.tgt b = p.src e
      · simp [hm]
      · simp [hm, mulCoeff]
    · intro b' _ hb
      simp [Ne.symm hb]
    · simp

/-- The span of the basis vectors of a monad, with the multiplication of the monad. -/
def MonadVec : Type u := p.basis → k

instance : AddCommGroup (MonadVec p) := inferInstanceAs (AddCommGroup (p.basis → k))

instance : Module k (MonadVec p) := inferInstanceAs (Module k (p.basis → k))

instance : Module.Finite k (MonadVec p) := inferInstanceAs (Module.Finite k (p.basis → k))

variable {p}

/-- The basis vector `b` in the algebra. -/
def vec (b : p.basis) : MonadVec p := fun d => if b = d then 1 else 0

omit [Field k] [MonObj p] in
@[ext]
theorem monadVec_ext {x y : MonadVec p} (h : ∀ d, x d = y d) : x = y := funext h

instance : Mul (MonadVec p) :=
  ⟨fun x y d => ∑ b, ∑ c, x b * y c * mulCoeff p b c d⟩

theorem mul_apply (x y : MonadVec p) (d : p.basis) :
    (x * y) d = ∑ b, ∑ c, x b * y c * mulCoeff p b c d :=
  rfl

variable (p) in
/-- The idempotent of a summand. -/
def unitVec (x : X.ι) : MonadVec p := fun e => (monadUnit p).mat x e

theorem unitVec_apply (x : X.ι) (e : p.basis) : unitVec p x e = (monadUnit p).mat x e := rfl

theorem unitVec_ends {x : X.ι} {e : p.basis} (h : unitVec p x e ≠ 0) :
    p.src e = x ∧ p.tgt e = x :=
  ⟨(Hom₂.ends _ h).1.symm, (Hom₂.ends _ h).2.symm⟩

instance : One (MonadVec p) := ⟨fun e => ∑ x, unitVec p x e⟩

theorem one_apply (e : p.basis) : (1 : MonadVec p) e = ∑ x, unitVec p x e := rfl

theorem unitVec_mul_apply (x : X.ι) (y : MonadVec p) (d : p.basis) :
    (unitVec p x * y) d = if p.src d = x then y d else 0 := by
  rw [mul_apply, Finset.sum_comm]
  calc ∑ c, ∑ b, unitVec p x b * y c * mulCoeff p b c d
      = ∑ c, if p.src c = x then (if c = d then y c else 0) else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hx : p.src c = x
        · subst hx
          rw [if_pos rfl]
          refine Eq.trans ?_ ((congrArg (y c * ·) (sum_unit_mulCoeff p c d)).trans (by simp))
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by rw [unitVec_apply]; ring
        · rw [if_neg hx]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_contra h
          exact hx ((mulCoeff_ends p (right_ne_zero_of_mul h)).1.symm.trans
            (unitVec_ends (left_ne_zero_of_mul (left_ne_zero_of_mul h))).2)
    _ = _ := by
        rw [Finset.sum_eq_single d (fun c _ hc => by simp [hc]) (by simp), if_pos (rfl : d = d)]

theorem mul_unitVec_apply (x : X.ι) (y : MonadVec p) (d : p.basis) :
    (y * unitVec p x) d = if p.tgt d = x then y d else 0 := by
  rw [mul_apply]
  calc ∑ b, ∑ c, y b * unitVec p x c * mulCoeff p b c d
      = ∑ b, if p.tgt b = x then (if b = d then y b else 0) else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hx : p.tgt b = x
        · subst hx
          rw [if_pos rfl]
          refine Eq.trans ?_ ((congrArg (y b * ·) (sum_mulCoeff_unit p b d)).trans (by simp))
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [unitVec_apply]; ring
        · rw [if_neg hx]
          refine Finset.sum_eq_zero fun c _ => ?_
          by_contra h
          exact hx ((mulCoeff_ends p (right_ne_zero_of_mul h)).1.trans
            (unitVec_ends (right_ne_zero_of_mul (left_ne_zero_of_mul h))).1)
    _ = _ := by
        rw [Finset.sum_eq_single d (fun b _ hb => by simp [hb]) (by simp), if_pos (rfl : d = d)]

theorem monadVec_one_mul (y : MonadVec p) : 1 * y = y := by
  ext d
  calc (1 * y) d = ∑ x, (unitVec p x * y) d := by
        simp only [mul_apply, one_apply, Finset.sum_mul]
        exact (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm
    _ = y d := by simp [unitVec_mul_apply]

theorem monadVec_mul_one (y : MonadVec p) : y * 1 = y := by
  ext d
  calc (y * 1) d = ∑ x, (y * unitVec p x) d := by
        simp only [mul_apply, one_apply, Finset.mul_sum, Finset.sum_mul]
        exact (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm
    _ = y d := by simp [mul_unitVec_apply]

theorem monadVec_mul_assoc (x y z : MonadVec p) : x * y * z = x * (y * z) := by
  ext d
  calc (x * y * z) d
      = ∑ e, ∑ f, ∑ b, ∑ c, x b * y c * z f * (mulCoeff p b c e * mulCoeff p e f d) := by
        simp only [mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ b, ∑ c, ∑ f, x b * y c * z f * ∑ e, mulCoeff p b c e * mulCoeff p e f d := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (γ := p.basis)]
        refine Eq.trans (Finset.sum_congr rfl fun f _ => (Finset.sum_comm).trans
          (Finset.sum_congr rfl fun b _ => Finset.sum_comm)) ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ f, x b * y c * z f * ∑ e, mulCoeff p c f e * mulCoeff p b e d := by
        simp only [sum_mulCoeff_assoc]
    _ = (x * (y * z)) d := by
        simp only [mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Eq.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm) (Finset.sum_comm.trans ?_)
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun f _ => by ring

instance : Ring (MonadVec p) :=
  { (inferInstance : AddCommGroup (MonadVec p)) with
    mul := (· * ·)
    one := 1
    mul_assoc := monadVec_mul_assoc
    one_mul := monadVec_one_mul
    mul_one := monadVec_mul_one
    zero_mul := fun y => funext fun d => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero
      fun c _ => by simp only [show (0 : MonadVec p) b = 0 from rfl, zero_mul]
    mul_zero := fun y => funext fun d => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero
      fun c _ => by simp only [show (0 : MonadVec p) c = 0 from rfl, mul_zero, zero_mul]
    left_distrib := fun x y z => funext fun d => by
      change _ = (x * y) d + (x * z) d
      simp only [mul_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
        rw [show (y + z) c = y c + z c from rfl]; ring
    right_distrib := fun x y z => funext fun d => by
      change _ = (x * z) d + (y * z) d
      simp only [mul_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
        rw [show (x + y) b = x b + y b from rfl]; ring }

theorem smul_apply (r : k) (x : MonadVec p) (d : p.basis) : (r • x) d = r * x d := rfl

instance : Algebra k (MonadVec p) :=
  Algebra.ofModule
    (fun r x y => by
      ext d
      simp only [mul_apply, smul_apply, Finset.mul_sum, mul_assoc])
    (fun r x y => by
      ext d
      simp only [mul_apply, smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring)

theorem sum_apply {T : Type*} (s : Finset T) (x : T → MonadVec p) (d : p.basis) :
    (∑ t ∈ s, x t) d = ∑ t ∈ s, x t d := by
  induction s using Finset.induction with
  | empty => rfl
  | insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht, ← ih]
      rfl

theorem eq_sum_vec (x : MonadVec p) : x = ∑ b, x b • vec b := by
  ext d
  rw [sum_apply, Finset.sum_eq_single d (fun b _ hb => by simp [smul_apply, vec, hb]) (by simp)]
  simp [smul_apply, vec]

theorem vec_mul_vec (b c : p.basis) : (vec b : MonadVec p) * vec c = ∑ d, mulCoeff p b c d
    • vec d := by
  ext d
  simp [mul_apply, sum_apply, smul_apply, vec]

theorem sum_unitVec : ∑ x, unitVec p x = 1 := by
  ext d
  rw [sum_apply, one_apply]

theorem unitVec_mul_unitVec (x y : X.ι) :
    unitVec p x * unitVec p y = if x = y then unitVec p x else 0 := by
  ext d
  rw [unitVec_mul_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos rfl]
    refine ite_eq_left_iff.2 fun hd => ?_
    exact (not_not.1 fun hne => hd (unitVec_ends hne).1).symm
  · rw [if_neg h]
    refine ite_eq_right_iff.2 fun hd => ?_
    show unitVec p y d = 0
    by_contra hne
    exact h (hd.symm.trans (unitVec_ends hne).1)

end Monad

end HigherFusion.GradedTwoVect

end
