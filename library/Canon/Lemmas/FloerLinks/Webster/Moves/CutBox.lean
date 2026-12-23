/-
A box beside fewer strands: placements cut by an idempotent.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BesideBox
import Mathlib.Algebra.Ring.Idempotent

/-!
# A box cut by strands beside it

An idempotent `e` commuting with a placement `ι` of a box cuts it to the placement `a ↦ e * ι a`.
The strands beside the cut box are a summand of those beside the box, and a module that is the
box with strands beside it and is kept by `e` is the cut box with strands beside it.

## Main definitions

* `FloerLinks.Webster.cutPlacement`: the cut placement.
* `FloerLinks.Webster.cutStripIncl`, `FloerLinks.Webster.cutStripProj`: the summand.
* `FloerLinks.Webster.BoxBeside.cut`: a box with strands beside it, cut.

## Main results

* `FloerLinks.Webster.projective_besideStrip_cutPlacement`
* `FloerLinks.Webster.cut_rest`: diagrams beside the box, cut.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct RightGradedModuleCat

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {k : Type v} [Field k] {A P R R' : Type u} [Ring A] [Algebra k A] [Ring P] [Algebra k P]
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R'] {𝒜 : ℤ → Submodule k A}
  {𝒟 : ℤ → Submodule k P} {ℛ : ℤ → Submodule k R}

/-- A placement cut by an idempotent that commutes with it. -/
def cutPlacement (ι : P →ₙₐ[k] R) {e : R} (he : IsIdempotentElem e)
    (hc : ∀ a, e * ι a = ι a * e) : P →ₙₐ[k] R where
  toFun a := e * ι a
  map_smul' c a := by rw [map_smul, mul_smul_comm, MonoidHom.id_apply]
  map_zero' := by rw [map_zero, mul_zero]
  map_add' a b := by rw [map_add, mul_add]
  map_mul' a b := by
    rw [map_mul, ← mul_assoc, mul_assoc e (ι a) (e * ι b), ← mul_assoc (ι a) e, ← hc,
      ← mul_assoc, ← mul_assoc, he.eq]

variable {ι : P →ₙₐ[k] R} {e : R} (he : IsIdempotentElem e) (hc : ∀ a, e * ι a = ι a * e)

/-- The cut placement of a diagram. -/
@[simp] theorem cutPlacement_apply (a : P) : cutPlacement ι he hc a = e * ι a := rfl

/-- The idempotent keeps the strands beside the cut box. -/
theorem mul_val_cut (y : BesideStrip (cutPlacement ι he hc)) : e * y.val = y.val := by
  have h := y.one_mul_val
  rw [cutPlacement_apply] at h
  conv_lhs => rw [← h, ← mul_assoc, ← mul_assoc, he.eq]
  exact h

/-- The unit of the box keeps the strands beside the cut box. -/
theorem one_mul_val_cut (y : BesideStrip (cutPlacement ι he hc)) : ι 1 * y.val = y.val := by
  have h := y.one_mul_val
  rw [cutPlacement_apply] at h
  conv_lhs => rw [← h, ← mul_assoc, ← mul_assoc, ← hc, mul_assoc e, ← map_mul, one_mul]
  exact h

/-- The strands beside the cut box are beside the box. -/
def cutStripIncl : BesideStrip (cutPlacement ι he hc) →ₗ[P] BesideStrip ι where
  toFun y := BesideStrip.mk y.val (one_mul_val_cut he hc y)
  map_add' _ _ := rfl
  map_smul' a y := BesideStrip.ext (by
    show e * ι a * y.val = ι a * y.val
    rw [hc, mul_assoc, mul_val_cut he hc])

/-- The strands beside the box, cut. -/
def cutStripProj : BesideStrip ι →ₗ[P] BesideStrip (cutPlacement ι he hc) where
  toFun y := BesideStrip.mk (e * y.val) (by
    rw [cutPlacement_apply, ← mul_assoc, mul_assoc e (ι 1), ← hc, ← mul_assoc, he.eq, mul_assoc,
      y.one_mul_val])
  map_add' _ _ := BesideStrip.ext (mul_add _ _ _)
  map_smul' a y := BesideStrip.ext (by
    show e * (ι a * y.val) = e * ι a * (e * y.val)
    rw [← mul_assoc, mul_assoc e (ι a) (e * _), ← mul_assoc (ι a) e, ← hc, ← mul_assoc,
      ← mul_assoc, he.eq])

/-- The strands beside the cut box are a summand. -/
theorem cutStripProj_comp_incl : (cutStripProj he hc).comp (cutStripIncl he hc) = LinearMap.id :=
  LinearMap.ext fun y => BesideStrip.ext (mul_val_cut he hc y)

/-- A summand of projective strands is projective. -/
theorem projective_besideStrip_cutPlacement [Module.Projective P (BesideStrip ι)] :
    Module.Projective P (BesideStrip (cutPlacement ι he hc)) :=
  Module.Projective.of_split (cutStripIncl he hc) (cutStripProj he hc)
    (cutStripProj_comp_incl he hc)

variable {L : RightGradedModuleCat 𝒟 ℤ} {X : GradedBimodule 𝒜 ℛ ℤ}

/-- **The box with strands beside it is the cut box with strands beside it** if the idempotent
keeps it. -/
def BoxBeside.cut (hX : BoxBeside ι L X) (hpr : ∀ l, op e • hX.pr l = hX.pr l) :
    BoxBeside (cutPlacement ι he hc) L X where
  pr := hX.pr
  pr_smul a l := by rw [hX.pr_smul, cutPlacement_apply, op_mul, mul_smul, hpr]
  pr_mem := hX.pr_mem
  bijective := by
    have hin : ∀ w, boxTensor (ι := cutPlacement ι he hc) hX.pr
        (fun a l => by rw [hX.pr_smul, cutPlacement_apply, op_mul, mul_smul, hpr]) w =
        boxTensor hX.pr hX.pr_smul
          (map (φ := LinearMap.id) (g := cutStripIncl he hc) w) := fun w => by
      induction w using tmul_induction with
      | zero => simp
      | tmul l y => rw [map_tmulHom, boxTensor_tmul, boxTensor_tmul]; rfl
      | add w w' h h' => rw [map_add, map_add, map_add, h, h']
    have hout : ∀ z, boxTensor (ι := cutPlacement ι he hc) hX.pr
        (fun a l => by rw [hX.pr_smul, cutPlacement_apply, op_mul, mul_smul, hpr])
          (map (φ := LinearMap.id) (g := cutStripProj he hc) z) =
        boxTensor hX.pr hX.pr_smul z := fun z => by
      induction z using tmul_induction with
      | zero => simp
      | tmul l y =>
        rw [map_tmulHom, boxTensor_tmul, boxTensor_tmul]
        show op (e * y.val) • hX.pr l = _
        rw [op_mul, mul_smul, hpr]
      | add w w' h h' => rw [map_add, map_add, map_add, h, h']
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun x => ?_⟩
    · have h0 : map (φ := LinearMap.id) (g := cutStripIncl he hc) w = 0 :=
        (map_eq_zero_iff _ hX.bijective.1).1 ((hin w).symm.trans hw)
      have hid : map (φ := LinearMap.id) (g := cutStripProj he hc)
          (map (φ := LinearMap.id) (g := cutStripIncl he hc) w) = w := by
        clear h0 hw
        induction w using tmul_induction with
        | zero => simp
        | tmul l y =>
          rw [map_tmulHom, map_tmulHom, LinearMap.id_apply, LinearMap.id_apply]
          exact congrArg _ (BesideStrip.ext (mul_val_cut he hc y))
        | add w w' h h' => rw [map_add, map_add, h, h']
      rw [← hid, h0, map_zero]
    · obtain ⟨z, rfl⟩ := hX.bijective.2 x
      exact ⟨_, hout z⟩

omit [Algebra k A] in
/-- A diagram beside the box, cut, is one beside the cut box and acts on it in the same way. -/
theorem cut_rest {M : Type u} [AddCommGroup M] [Module A M] [Module Rᵐᵒᵖ M]
    [SMulCommClass A Rᵐᵒᵖ M] {c : R} (hι : ∀ p, c * ι p = ι p * c) {x : A} :
    (∀ p, e * c * e * cutPlacement ι he hc p = cutPlacement ι he hc p * (e * c * e)) ∧
      ∀ m : M, op e • m = m → x • m = op c • m → x • m = op (e * c * e) • m := by
  refine ⟨fun p => ?_, fun m hm hx => ?_⟩
  · rw [cutPlacement_apply, hc]
    calc e * c * e * (ι p * e) = e * c * (e * ι p) * e := by simp only [mul_assoc]
      _ = e * (c * ι p) * (e * e) := by rw [hc]; simp only [mul_assoc]
      _ = ι p * (e * c * e) := by
        rw [he.eq, hι, ← mul_assoc, hc]; simp only [mul_assoc]
      _ = ι p * e * (e * c * e) := by
        rw [← mul_assoc (ι p * e), ← mul_assoc (ι p * e), mul_assoc (ι p) e e, he.eq]
        simp only [mul_assoc]
  · calc x • m = x • op e • m := by rw [hm]
      _ = op e • x • m := smul_comm x (op e) m
      _ = op (c * e) • m := by rw [hx, op_mul, mul_smul]
      _ = op (e * (c * e)) • m := by rw [op_mul e, mul_smul, hm]
      _ = op (e * c * e) • m := by rw [mul_assoc]

/-- On what the cut box keeps, a cut diagram beside the box acts as the diagram. -/
theorem cut_rest_cross {Y : Type u} [AddCommGroup Y] [Module R Y] [Module R'ᵐᵒᵖ Y]
    [SMulCommClass R R'ᵐᵒᵖ Y] {c : R} {x : R'} {y : Y} (hy : e • y = y)
    (hx : c • y = op x • y) : (e * c * e) • y = op x • y := by
  rw [mul_smul, mul_smul, hy, hx, smul_comm e (op x) y, hy]

end FloerLinks.Webster

end
