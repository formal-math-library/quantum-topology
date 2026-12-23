/-
Braided fusion theories without multiplicities, from their F- and R-symbols in the labels.
-/
import Canon.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.Labels

/-!
# Braided fusion theories without multiplicities

F-symbols in the labels that satisfy the axioms of a fusion theory with duality give the fusion
theory `FusionTheory.ofLabels`. Unitary R-symbols in the labels that satisfy the hexagon equations
give a braiding of it (`FusionTheory.Braiding.ofLabels`), and the topological spin of this
braided theory is the invariant `Anyon.topologicalSpin` of the symbols.
-/

open Matrix

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

variable {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {one : M} {dual : M → M}

/-- The complex conjugate of an exchange scalar of absolute value one is its inverse. -/
theorem star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ :=
  (Complex.inv_eq_conj hz).symm

variable {R : M → M → M → ℂ}

/-- The braiding given by unitary R-symbols in the labels that satisfy the hexagon equations:
on the one basis vector of an allowed vertex `a b → c` it is the scalar `R a b c`. -/
def Braiding.ofLabels (hP : Anyon.Pentagon N F) (hU : Anyon.Unitary N F)
    (hT : Anyon.Triangle N F one) (hD : Anyon.Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Anyon.Hexagon N F R) :
    (FusionTheory.ofLabels hP hU hT hD).Braiding where
  R a b c := Matrix.of fun _ _ => R a b c
  R_mul_conjTranspose a b c := by
    refine Matrix.ext fun i i' => ?_
    obtain rfl : i = i' := Subsingleton.elim (α := PLift (N a b c)) i i'
    rw [Matrix.one_apply_eq, Matrix.mul_apply]
    refine (sum_plift (P := N b a c) _ (R a b c * star (R a b c)) fun _ => rfl).trans ?_
    rw [if_pos (hR a b c i.down).1, Complex.star_def, Complex.mul_conj', (hR a b c i.down).2]
    norm_num
  conjTranspose_mul_R a b c := by
    refine Matrix.ext fun i i' => ?_
    obtain rfl : i = i' := Subsingleton.elim (α := PLift (N b a c)) i i'
    rw [Matrix.one_apply_eq, Matrix.mul_apply]
    refine (sum_plift (P := N a b c) _ (star (R a b c) * R a b c) fun _ => rfl).trans ?_
    have h := (hR b a c i.down).1
    rw [if_pos h, Complex.star_def, Complex.conj_mul', (hR a b c h).2]
    norm_num
  hexagon x y z u p q i j k l := by
    have hi : N x y p := i.down
    have hj : N p z u := j.down
    have hk : N y q u := k.down
    have hl : N z x q := l.down
    have key := hH.2.1 x y z u p q hi hj hl hk
    refine (sum_plift (P := N y x p) _ (R x y p * F y x z u p q * R x z q) fun i' => ?_).trans ?_
    · exact (sum_plift (P := N x z q) _ (R x y p * F y x z u p q * R x z q)
        fun _ => rfl).trans (if_pos (hR z x q hl).1)
    rw [if_pos (hR x y p hi).1,
      show R x y p * F y x z u p q * R x z q = R x z q * F y x z u p q * R x y p by ring, key]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Eq.symm ((sum_plift (P := N x r u) _
      (if N y z r then F x y z u p r * R x r u * F y z x u r q else 0) fun g => ?_).trans ?_)
    · refine sum_plift (P := N y z r) _ _ fun h => ?_
      exact (sum_plift (P := N r x u) _ (F x y z u p r * R x r u * F y z x u r q)
        fun _ => rfl).trans (if_pos (hR x r u g.down).1)
    by_cases h1 : N x r u <;> by_cases h2 : N y z r <;> simp [h1, h2]
    ring
  hexagon_clockwise x y z u p q i j k l := by
    have hi : N x y p := i.down
    have hj : N p z u := j.down
    have hk : N y q u := k.down
    have hl : N z x q := l.down
    have key := hH.2.2 x y z u p q hi hj hl hk
    rw [← star_eq_inv_of_norm_eq_one (hR z x q hl).2,
      ← star_eq_inv_of_norm_eq_one (hR y x p (hR x y p hi).1).2] at key
    refine (sum_plift (P := N y x p) _ (star (R y x p) * F y x z u p q * star (R z x q))
      fun i' => ?_).trans ?_
    · exact (sum_plift (P := N x z q) _ (star (R y x p) * F y x z u p q * star (R z x q))
        fun _ => rfl).trans (if_pos (hR z x q hl).1)
    rw [if_pos (hR x y p hi).1,
      show star (R y x p) * F y x z u p q * star (R z x q) =
        star (R z x q) * F y x z u p q * star (R y x p) by ring, key]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Eq.symm ((sum_plift (P := N x r u) _
      (if N y z r then F x y z u p r * star (R r x u) * F y z x u r q else 0) fun g => ?_).trans ?_)
    · refine sum_plift (P := N y z r) _ _ fun h => ?_
      exact (sum_plift (P := N r x u) _ (F x y z u p r * star (R r x u) * F y z x u r q)
        fun _ => rfl).trans (if_pos (hR x r u g.down).1)
    by_cases h1 : N x r u <;> by_cases h2 : N y z r <;> simp [h1, h2]
    rw [← star_eq_inv_of_norm_eq_one (hR r x u (hR x r u h1).1).2, Complex.star_def]
    ring

/-- The topological spin of the braided fusion theory of F- and R-symbols in the labels is the
invariant `Anyon.topologicalSpin` of these symbols. -/
theorem topologicalSpin_ofLabels (hP : Anyon.Pentagon N F) (hU : Anyon.Unitary N F)
    (hT : Anyon.Triangle N F one) (hD : Anyon.Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Anyon.Hexagon N F R) (a : M) :
    (FusionTheory.ofLabels hP hU hT hD).topologicalSpin (Braiding.ofLabels hP hU hT hD hR hH) a =
      Anyon.topologicalSpin N F one dual R a := by
  rw [Anyon.topologicalSpin, if_pos ⟨hP, hU, hT, hD,
    fun x s h => Anyon.eq_of_fusion_vacuum_right hU hD h, hR, hH⟩, topologicalSpin,
    qdim_ofLabels]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [qdim_ofLabels]
  refine (congrArg _ (sum_plift (P := N a a c) _ (R a a c) fun _ => rfl)).trans ?_
  split_ifs <;> simp

end FusionTheory
