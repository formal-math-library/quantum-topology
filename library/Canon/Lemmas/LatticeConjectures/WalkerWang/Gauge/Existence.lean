/-
Existence of the lift of a pointed braided fusion theory.
-/
import Canon.FusionTheory.Nondegenerate
import Canon.Lemmas.LatticeConjectures.Pointed.Braiding
import Canon.Lemmas.LatticeConjectures.WalkerWang.Gauge.Trivialisation
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Lift

/-!
# Every pointed braided fusion theory has a lift

The phases of the associativity and exchange matrices of a pointed braided fusion theory are an
abelian 3-cocycle with values in the circle, so on the free abelian group on the labels they are
a coboundary times a bicharacter. The symmetrisation of this bicharacter is the monodromy, which
for a nondegenerate braiding detects the labels.

## Main results

* `LatticeConjectures.nonempty_pointedLift`: the lift exists.
* `LatticeConjectures.PointedLift.R_mul_R_eq`: the double exchange of two lifted labels.
* `LatticeConjectures.PointedLift.proj_eq_one_of_forall_c_mul_c`: nondegeneracy on the lift.
-/

namespace LatticeConjectures

open FusionTheory Pointed groupCohomology

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A braided fusion theory in which every label is invertible has a lift to the free abelian
group on its labels. -/
theorem nonempty_pointedLift (B : T.Braiding)
    (h : ∀ a, ∃ b, ∀ c, Fintype.card (T.V a b c) = (if c = T.one then 1 else 0) ∧
      Fintype.card (T.V b a c) = (if c = T.one then 1 else 0)) :
    Nonempty (PointedLift B (Additive M →₀ ℤ)) := by
  obtain ⟨_, hV⟩ := exists_commGroup B h
  let ω : M → M → M → Circle := fun a b d =>
    ⟨cocycle T a b d, mem_sphere_zero_iff_norm.mpr (norm_cocycle hV a b d)⟩
  let R : M → M → Circle := fun a b =>
    ⟨phase B a b, mem_sphere_zero_iff_norm.mpr (norm_phase hV B a b)⟩
  have hω : ∀ a b d, (ω a b d : ℂ) = cocycle T a b d := fun _ _ _ => rfl
  have hR₀ : ∀ a b, (R a b : ℂ) = phase B a b := fun _ _ => rfl
  have hc : IsAbelianMulCocycle₃ ω R := by
    refine ⟨fun a b d e => ?_, fun a b d => ?_, fun a b d => ?_⟩
    · apply Subtype.ext
      simpa [hω] using cocycle_pentagon hV a b d e
    · apply Subtype.ext
      simp only [Circle.coe_mul, hω, hR₀]
      have e := hexagon_eq hV B a b d
      linear_combination -e
    · rw [← inv_inj]
      simp only [mul_inv_rev, inv_inv]
      apply Subtype.ext
      simp only [Circle.coe_mul, Circle.coe_inv, hω, hR₀]
      have e := hexagon_clockwise_eq hV B d a b
      have h₁ := phase_ne_zero hV B a d
      have h₂ := phase_ne_zero hV B b d
      have h₃ := phase_ne_zero hV B (a * b) d
      field_simp
      linear_combination -e
  obtain ⟨μ, c, hl, hr, -, -, hF, hR⟩ := WalkerWang.exists_circle_trivialisation hc
    (fun a b => Subtype.ext (cocycle_one_left hV a b))
    (fun a b => Subtype.ext (cocycle_one_right hV a b))
  exact ⟨{
    proj := WalkerWang.freeProj
    μ := μ
    c := c
    proj_surjective := WalkerWang.freeProj_surjective
    proj_zero := WalkerWang.freeProj_zero.trans (one_eq hV).symm
    proj_neg := fun x => (WalkerWang.freeProj_neg x).trans (dual_eq hV _).symm
    nonempty_V := fun x y => (nonempty_V_iff hV).mpr (WalkerWang.freeProj_add x y).symm
    eq_proj_add := fun x y w h =>
      ((nonempty_V_iff hV).mp h).symm.trans (WalkerWang.freeProj_add x y).symm
    subsingleton_V := subsingleton_V hV
    qdim_eq_one := qdim_eq_one hV
    c_add_left := hl
    c_add_right := hr
    F_eq := fun x y z w l r => (F_eq hV l r).trans (congrArg Subtype.val (hF x y z))
    R_eq := fun x y w i j => (R_eq hV B i j).trans (congrArg Subtype.val (hR x y)) }⟩

namespace PointedLift

variable {B : T.Braiding} {A : Type*} [AddCommGroup A] (K : PointedLift B A)

/-- The double exchange of two lifted labels multiplies by the symmetrised bicharacter. -/
theorem R_mul_R_eq (x y : A) (w : M) (i j : T.V (K.proj x) (K.proj y) w) :
    (B.R (K.proj x) (K.proj y) w * B.R (K.proj y) (K.proj x) w) i j =
      ((K.c x y * K.c y x : Circle) : ℂ) := by
  have hw : w = K.proj (y + x) := by rw [add_comm y x]; exact K.eq_proj_add x y w ⟨i⟩
  subst hw
  obtain ⟨k⟩ := K.nonempty_V y x
  have := K.subsingleton_V (K.proj y) (K.proj x) (K.proj (y + x))
  rw [Matrix.mul_apply, Fintype.sum_subsingleton _ k, K.R_eq, K.R_eq, ← Circle.coe_mul]
  refine congrArg (fun z : Circle => (z : ℂ)) ?_
  calc K.c x y * K.μ y x / K.μ x y * (K.c y x * K.μ x y / K.μ y x)
      = K.c x y * K.c y x * (K.μ x y / K.μ x y) * (K.μ y x / K.μ y x) := by
        simp only [div_eq_mul_inv, _root_.mul_comm, mul_left_comm, _root_.mul_assoc]
    _ = K.c x y * K.c y x := by simp

/-- In a nondegenerate theory only the vacuum has trivial symmetrised bicharacter with every
lattice point. -/
theorem proj_eq_one_of_forall_c_mul_c (hB : B.IsNondegenerate) {x : A}
    (hx : ∀ y, K.c x y * K.c y x = 1) : K.proj x = T.one := by
  by_contra hne
  obtain ⟨a, w, hw⟩ := hB (K.proj x) hne
  obtain ⟨y, rfl⟩ := K.proj_surjective a
  refine hw (Matrix.ext fun i j => ?_)
  have := K.subsingleton_V (K.proj x) (K.proj y) w
  obtain rfl := Subsingleton.elim i j
  rw [K.R_mul_R_eq, hx, Circle.coe_one, Matrix.one_apply_eq]

end PointedLift

end LatticeConjectures
