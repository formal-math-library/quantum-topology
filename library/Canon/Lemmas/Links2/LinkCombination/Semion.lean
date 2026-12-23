/-
Framed links coloured by the two lines of the semion category.
-/
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.TensorCat.PointedCyclicModular
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Framed links coloured by the two lines of the semion

The semion category has two simple objects up to isomorphism, lines with the twists `1` and `i`.
A framed link with linking matrix `A` whose components are coloured by these lines has the
invariant `i ^ (xᵀ A x)`, where `x` has the entry `0` or `1` according to the colour.

## Main results

* `Published2.LinkCombination.colouredTrace_semion`: this value, on a closed braid.
* `Published2.LinkCombination.sum_colouredTrace_semion`: sums over the colourings of a framed link.
-/

namespace Published2.LinkCombination

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.VecG groupCohomology
open ReshetikhinTuraev
open scoped Manifold

/-- The line of degree `x` of the semion category. -/
noncomputable abbrev semionLine (x : ZMod 2) : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) :=
  VecG.single ℂ (mulAbelianCocycles₃.toCocycle semion) (Multiplicative.ofAdd x)

/-- Every simple object of the semion category is one of the two lines. -/
theorem existsUnique_semionLine (S : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) [Simple S] :
    ∃! x : ZMod 2, Nonempty (S ≅ semionLine x) := by
  obtain ⟨g, hg⟩ := semionClass_surjective (SimpleClass.mk S)
  rw [semionClass, simpleClassEquiv_apply] at hg
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hg
  refine ⟨g.toAdd, ⟨e.symm⟩, fun y ⟨e'⟩ => ?_⟩
  refine congrArg Multiplicative.toAdd (a₁ := Multiplicative.ofAdd y) (semionClass_injective ?_)
  rw [semionClass, semionClass, simpleClassEquiv_apply, simpleClassEquiv_apply]
  exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e'.symm ≪≫ e.symm⟩

/-- The twists of the two lines. -/
theorem twistScalar_semionLine (x : ZMod 2) :
    twistScalar ℂ (VecG.twist semion) (semionLine x) = Complex.I ^ (x.val ^ 2) := by
  rw [twistScalar_twist_single, semion_braid]
  obtain rfl | rfl : x = 0 ∨ x = 1 := by revert x; decide
  · rw [if_neg (fun h => absurd h.1 (by decide)), ZMod.val_zero, zero_pow two_ne_zero, pow_zero,
      Units.val_one]
  · rw [if_pos ⟨rfl, rfl⟩, show (1 : ZMod 2).val = 1 from rfl, one_pow, pow_one]
    rfl

/-- Every simple object of the semion category has dimension `1`. -/
theorem ribbonScalarDim_semion (S : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) (_ : Simple S) :
    ribbonScalarDim ℂ (VecG.twist semion) S = 1 := by
  obtain ⟨x, ⟨i⟩, -⟩ := existsUnique_semionLine S
  exact (ribbonScalarDim_eq_of_iso ℂ _ i).trans (ribbonScalarDim_twist_single _ _)

/-- **A closed braid coloured by the two lines** has the invariant `i ^ (xᵀ A x)`. -/
theorem colouredTrace_semion {n : ℕ} (w : List (Fin (n - 1) × Bool)) (col : Component w → ZMod 2) :
    endScalar ℂ (braidClosureValue.colouredTrace (VecG.twist semion) semionLine w col) =
      Complex.I ^ dotProduct (fun c => ((col c).val : ℤ))
        ((linkingMatrix w).mulVec fun c => ((col c).val : ℤ)) :=
  endScalar_colouredTrace_of_cyclic (isPremodular_twist semion) ribbonScalarDim_semion
    (fun _ => inferInstance) (fun S _ => existsUnique_semionLine S)
    (fun _ _ => nonempty_single_tensor_single_iso _ _) twistScalar_semionLine Complex.I_pow_four
    Complex.I_pow_four w col

variable {m n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → Component w}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **A sum over the colourings by the two lines** of a framed link with linking matrix `A`: the
colouring `x` has the invariant `i ^ (xᵀ A x)`. -/
theorem sum_colouredTrace_semion (h : Braid.IsFramedClosure w L e)
    (b : (Fin m → ZMod 2) → ℂ → ℂ) :
    ∑ col : Component w → ZMod 2, b (fun i => col (e i))
        (endScalar ℂ (braidClosureValue.colouredTrace (VecG.twist semion) semionLine w col)) =
      ∑ x : Fin m → ZMod 2, b x (Complex.I ^
        ∑ i, ∑ j, ((x i).val : ℤ) * L.toLink.linkingMatrix L.framing i j * (x j).val) := by
  let E : Fin m ≃ Component w := Equiv.ofBijective e h.bijective
  refine (Fintype.sum_equiv (E.arrowCongr (Equiv.refl (ZMod 2))) _ _ fun x => ?_).symm
  rw [colouredTrace_semion]
  have hx : ∀ i, (E.arrowCongr (Equiv.refl (ZMod 2))) x (e i) = x i := fun i =>
    congrArg x (E.symm_apply_apply i)
  congr 1
  · exact funext fun i => (hx i).symm
  · congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.linkingMatrix_apply i j, mul_assoc]
    change _ = (((E.arrowCongr (Equiv.refl (ZMod 2))) x (e i)).val : ℤ) *
      (linkingMatrix w (e i) (e j) * ((E.arrowCongr (Equiv.refl (ZMod 2))) x (e j)).val)
    rw [hx, hx]

end Published2.LinkCombination
