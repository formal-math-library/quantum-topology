/-
The pointed fusion theory of a finite group.
-/
import Canon.Lemmas.FusionTheory.Examples

/-!
# The pointed fusion theory of a finite group

The elements of a finite group `G` are the labels of a fusion theory in which `a` and `b` fuse
to the product `a * b` and to nothing else, with trivial associativity relations. For a group
that is not commutative the order of the two particles matters: `c` splits into `a b` exactly
when `a * b = c`, which is not the condition `b * a = c`.
-/

namespace FusionTheory

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The pointed fusion theory of a finite group `G` with trivial 3-cocycle: the labels are the
elements of `G`, the label `c` splits into `a b` exactly when `a * b = c`, and every F-symbol
is `1`. -/
noncomputable def pointed : FusionTheory G :=
  ofMultiplicityFree (fun a b c => a * b = c) (fun _ _ _ _ _ _ => 1) 1
    (fun a => a⁻¹) (fun a => mul_one a) (fun a => one_mul a) (fun a => mul_inv_cancel a)
    (fun a => inv_mul_cancel a) (fun a _ h => (mul_one a).symm.trans h)
    (fun a _ h => (one_mul a).symm.trans h)
    (fun a b c u e e' =>
      Anyon.F_mul_star_group (fun _ _ _ => 1) (fun _ _ _ => norm_one) a b c u e e')
    (fun a b c u f f' =>
      Anyon.star_F_mul_group (fun _ _ _ => 1) (fun _ _ _ => norm_one) a b c u f f')
    (fun _ _ _ _ => rfl)
    Anyon.pentagon_group_one
    (fun _ => one_ne_zero)

variable {G}

/-- In the pointed theory of a group the label `c` splits into `a b` in exactly one way when
`a * b = c`, and in no way otherwise. -/
theorem card_V_pointed (a b c : G) :
    Fintype.card ((pointed G).V a b c) = if a * b = c then 1 else 0 := by
  change Fintype.card (PLift (a * b = c)) = _
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨h⟩, fun _ => Subsingleton.elim _ _⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun x => h x.down⟩

/-- The vacuum of the pointed theory of a group is the unit element. -/
theorem one_pointed : (pointed G).one = 1 :=
  rfl

/-- The antiparticle of a label of the pointed theory of a group is its inverse. -/
theorem dual_pointed (a : G) : (pointed G).dual a = a⁻¹ :=
  rfl

end FusionTheory
