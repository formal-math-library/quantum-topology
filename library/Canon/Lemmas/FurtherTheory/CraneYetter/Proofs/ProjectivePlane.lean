/-
The Crane–Yetter invariant of the complex projective plane.
-/
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Dichromatic.ModularValues
import Canon.Lemmas.FurtherTheory.CraneYetter.Proofs.FramedLinks
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Degree
import Canon.Lemmas.Kirby.DottedProjectivePlane
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.GaussSum

/-!
# The Crane–Yetter invariant of the complex projective plane

The unknot with framing `1` presents the complex projective plane and the unknot with framing `-1`
the plane with the opposite orientation.  So for every premodular category the Crane–Yetter
invariants of the two planes are the Gauss sums of the twist and of the inverse twist, divided by
the dimension of the category.

For the three anyons of the cyclic group of order three they are `(1 + 2 ω) / 3` and
`(1 + 2 ω ^ 2) / 3`, which differ; for super vector spaces, whose twist is `-1` on the odd line,
both are zero.

## Main results

* `FurtherTheory.CraneYetter.isCraneYetterInvariant_projectivePlane_iff`
* `FurtherTheory.CraneYetter.isCraneYetterInvariant_neg_projectivePlane_iff`
-/

open CategoryTheory TensorCat Dichromatic HandleCalculus Limits ReshetikhinTuraev
open ReshetikhinTuraev.braidClosureValue
open scoped Manifold ContDiff

universe w v u

namespace FurtherTheory.CraneYetter

section General

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- The Crane–Yetter invariant of the complex projective plane for a premodular category is the
Gauss sum of the twist divided by the dimension, and nothing else. -/
theorem isCraneYetterInvariant_projectivePlane_iff (hC : IsPremodular k θ) (z : k) :
    IsCraneYetterInvariant k θ Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation z ↔
      z = gaussSum k θ 1 / premodularDim k θ := by
  let _ : PivotalCategoryB C := twistPivotal θ hC.2.1
  have := hC.1
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4))
    Kirby.ProjectivePlane
  have := HandleCalculus.ProjectivePlane.connectedSpace
  let _ : Unique (Component [((0 : Fin (2 - 1)), true)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  rw [isCraneYetterInvariant_iff_of_isDottedPresentation hC _ Braid.isFramedClosure_pos_kink
    Kirby.isDottedPresentation_projectivePlane, hC.gaussSum_eq, ← linkInvariant_pos_kink_id hC,
    linkInvariant, kirbyEvaluation_id θ (hC.2.scalarDim_twistPivotal k),
    HandleCalculus.Inclusion.kirbyDim_eq_premodularDim hC]
  simp

/-- On the complex projective plane with the opposite orientation the Crane–Yetter invariant for a
premodular category is the Gauss sum of the inverse twist divided by the dimension. -/
theorem isCraneYetterInvariant_neg_projectivePlane_iff (hC : IsPremodular k θ) (z : k) :
    IsCraneYetterInvariant k θ Kirby.ProjectivePlane (-Kirby.ProjectivePlane.orientation) z ↔
      z = gaussSum k θ (-1) / premodularDim k θ := by
  let _ : PivotalCategoryB C := twistPivotal θ hC.2.1
  have := hC.1
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4))
    Kirby.ProjectivePlane
  have := HandleCalculus.ProjectivePlane.connectedSpace
  let _ : Unique (Component [((0 : Fin (2 - 1)), false)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  rw [isCraneYetterInvariant_iff_of_isDottedPresentation hC _ Braid.isFramedClosure_neg_kink
    Kirby.isDottedPresentation_projectivePlane_neg, hC.gaussSum_eq,
    ← linkInvariant_neg_kink_id hC, linkInvariant,
    kirbyEvaluation_id θ (hC.2.scalarDim_twistPivotal k),
    HandleCalculus.Inclusion.kirbyDim_eq_premodularDim hC]
  simp

end General

section Pointed

open TensorCat.VecG groupCohomology groupCohomology.mulAbelianCocycles₃

/-- For the graded vector spaces of an abelian 3-cocycle on a finite group `G`, with the twists
`c(g, g)`, the complex projective plane has the Crane–Yetter invariant `(∑ c(g, g)) / |G|`, and the
plane with the opposite orientation has `(∑ c(g, g)⁻¹) / |G|`. -/
theorem isCraneYetterInvariant_projectivePlane_twist_iff {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {G : Type u} [CommGroup G] [Fintype G] (ζ : mulAbelianCocycles₃ G kˣ) (z : k) :
    (IsCraneYetterInvariant k (twist ζ) Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation z ↔
        z = (∑ g : G, ((ζ.1.2 g g : kˣ) : k)) / Fintype.card G) ∧
      (IsCraneYetterInvariant k (twist ζ) Kirby.ProjectivePlane
          (-Kirby.ProjectivePlane.orientation) z ↔
        z = (∑ g : G, ((ζ.1.2 g g : kˣ) : k)⁻¹) / Fintype.card G) := by
  rw [isCraneYetterInvariant_projectivePlane_iff (isPremodular_twist ζ),
    isCraneYetterInvariant_neg_projectivePlane_iff (isPremodular_twist ζ), gaussSum_twist,
    gaussSum_twist, premodularDim_twist, Nat.card_eq_fintype_card]
  simp

/-- For super vector spaces, whose odd line has the twist `-1`, the Crane–Yetter invariant of the
complex projective plane is zero. -/
theorem isCraneYetterInvariant_projectivePlane_sVec_iff (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (z : k) :
    IsCraneYetterInvariant k (twist (sVecCocycle k)) Kirby.ProjectivePlane
      Kirby.ProjectivePlane.orientation z ↔ z = 0 := by
  rw [isCraneYetterInvariant_projectivePlane_iff (isPremodular_twist _), gaussSum_twist_sVec,
    zero_div]

/-- For the three anyons of the cyclic group of order three, with the twists `1`, `ω`, `ω`, the
complex projective plane has the Crane–Yetter invariant `(1 + 2 ω) / 3`, and the plane with the
opposite orientation has `(1 + 2 ω ^ 2) / 3`. -/
theorem isCraneYetterInvariant_projectivePlane_cyclicThree_iff (z : ℂ) :
    (IsCraneYetterInvariant ℂ (twist cyclicThreeComplex) Kirby.ProjectivePlane
        Kirby.ProjectivePlane.orientation z ↔ z = (1 + 2 * (cubeRootUnit : ℂ)) / 3) ∧
      (IsCraneYetterInvariant ℂ (twist cyclicThreeComplex) Kirby.ProjectivePlane
        (-Kirby.ProjectivePlane.orientation) z ↔ z = (1 + 2 * (cubeRootUnit : ℂ) ^ 2) / 3) := by
  have h3 : (cubeRootUnit : ℂ) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, cubeRootUnit_pow_three, Units.val_one]
  have h4 : (cubeRootUnit : ℂ) ^ 4 = cubeRootUnit := by rw [pow_succ, h3, one_mul]
  have hi : (cubeRootUnit : ℂ)⁻¹ = (cubeRootUnit : ℂ) ^ 2 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', h3])
  have hsum (f : Multiplicative (ZMod 3) → ℂ) : ∑ g, f g =
      f (.ofAdd 0) + f (.ofAdd 1) + f (.ofAdd 2) :=
    Fin.sum_univ_three (M := ℂ) f
  obtain ⟨h, h'⟩ := isCraneYetterInvariant_projectivePlane_twist_iff cyclicThreeComplex z
  rw [h, h', hsum, hsum]
  simp only [cyclicThreeComplex_braid, toAdd_ofAdd, Fintype.card_multiplicative, ZMod.card,
    Units.val_pow_eq_pow_val]
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  simp only [ZMod.val_zero, v1, v2]
  norm_num [h4, hi]
  constructor <;> rw [add_assoc, ← two_mul]

end Pointed

end FurtherTheory.CraneYetter
