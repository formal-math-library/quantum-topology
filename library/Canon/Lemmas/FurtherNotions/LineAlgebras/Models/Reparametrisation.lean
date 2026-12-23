/-
The restriction of an algebra on [-1, 1] to the line does not depend on the coordinate.
-/
import Canon.Lemmas.FactorizationHomology.IntervalRestriction
import Canon.Lemmas.FurtherNotions.LineAlgebras.Models.AssociativeAlgebras

/-!
# Algebras on the line and increasing bijections

An algebra on `[-1, 1]` is read on the line through an increasing bijection of the line onto
`(-1, 1)`.  Two such bijections differ by an increasing bijection of the line, which keeps the order
of the intervals, and an algebra on the line depends only on this order.

## Main results

* `FurtherNotions.LineAlgebras.areNaturallyEquivalentOver_reparam`
-/

open CategoryTheory SSet Simplicial Opposite Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace FurtherNotions.LineAlgebras

open IntervalFam

/-- The image of an open interval under an increasing bijection of the line is one. -/
theorem isBasic_image (ψ : ℝ ≃o ℝ) {I : Set ℝ} (h : IsBasic univ I) : IsBasic univ (ψ '' I) := by
  obtain ⟨hne, hc, ho⟩ := isBasic_univ_iff.1 h
  exact isBasic_univ_iff.2 ⟨hne.image _, ordConnected_image ψ, ψ.toHomeomorph.isOpenMap _ ho⟩

/-- The families of intervals moved by an increasing bijection of the line. -/
def imageIntervals (ψ : ℝ ≃o ℝ) : IntervalFam ⥤ IntervalFam where
  obj X := ⟨X.card, fun i => ⟨ψ '' X.mem i, isBasic_image ψ (X.interval i).2⟩⟩
  map f := ⟨f.1, fun i i' j hi hi' h => (disjoint_image_iff ψ.injective).2 (f.2.1 i i' j hi hi' h),
    fun i j hi => image_mono (f.2.2 i j hi)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The order of the intervals is kept. -/
theorem imageIntervals_comp_orders (ψ : ℝ ≃o ℝ) : imageIntervals ψ ⋙ orders = orders := by
  refine Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  refine (eq_orderMap ((imageIntervals ψ).map f) (orderMap (X := X) (Y := Y) f)
    (fun _ => rfl) fun j => ?_).symm
  refine (pairwise_fibre_orderMap f j).imp fun h => ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ψ.strictMono (h x hx y hy)

/-- Morphisms of families with the same members and the same map of index sets are equal. -/
theorem heq_homMk {J : Set ℝ} {k l : ℕ} {U U' : Fin k → {U : Set ℝ // IsDiscLike J U}}
    {W W' : Fin l → {U : Set ℝ // IsDiscLike J U}} (hU : U = U') (hW : W = W')
    {α : Fin k → Option (Fin l)} (h : Fam.IsAdmissible.{0} (Fam.of U) (Fam.of W) α)
    (h' : Fam.IsAdmissible.{0} (Fam.of U') (Fam.of W') α) :
    HEq (Fam.homMk (X := Fam.of U) (Y := Fam.of W) α h)
      (Fam.homMk (X := Fam.of U') (Y := Fam.of W') α h') := by
  subst hU hW
  rfl

/-- Two increasing bijections of the line onto `(-1, 1)` differ by one of the line. -/
theorem inclusion_comp_reparamFunctor (φ φ' : ℝ ≃o Ioo (-1 : ℝ) 1) :
    inclusion.{0} ⋙ reparamFunctor φ' =
      imageIntervals (φ'.trans φ.symm) ⋙ inclusion ⋙ reparamFunctor φ := by
  have h (I : Set ℝ) : (fun x : ℝ => (φ' x : ℝ)) '' I =
      (fun x : ℝ => (φ x : ℝ)) '' ((φ'.trans φ.symm) '' I) := by
    simp [image_image]
  have h' (X : IntervalFam) : ((inclusion.{0} ⋙ reparamFunctor φ').obj X).down.2 =
      ((imageIntervals (φ'.trans φ.symm) ⋙ inclusion.{0} ⋙ reparamFunctor φ).obj X).down.2 :=
    funext fun i => Subtype.ext (h (X.mem i))
  exact Functor.hext (fun X => congrArg Fam.of (h' X)) fun X Y f => heq_homMk (h' X) (h' Y) _ _

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} {T : (IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ V}

/-- **The restriction of an algebra on `[-1, 1]` to the line does not depend on the increasing
bijection of the line onto `(-1, 1)`.** -/
theorem areNaturallyEquivalentOver_reparam (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T)
    (φ φ' : ℝ ≃o Ioo (-1 : ℝ) 1) :
    AreNaturallyEquivalentOver q (reparam φ ≫ T) (reparam φ' ≫ T) := by
  have hq := hT.1.isCoCartesianFibration
  obtain ⟨S, -, hS⟩ := exists_intervalsOrders_comp (hT.reparam_comp φ)
  let ψ : intervalFamilies.{1} ⟶ intervalFamilies.{1} :=
    SSet.uliftFunctor.{1, 0}.map (nerveMap (imageIntervals (φ'.trans φ.symm)))
  have h₁ : ψ ≫ intervalsOrders = intervalsOrders := by
    ext m x
    exact congrArg (fun F => ULift.up (x.down ⋙ F)) (imageIntervals_comp_orders _)
  have h₂ : ψ ≫ intervals ≫ reparam φ = intervals ≫ reparam φ' := by
    ext m x
    exact congrArg (x.down ⋙ ·) (inclusion_comp_reparamFunctor φ φ').symm
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left ψ hS
  rw [← Category.assoc, h₁, ← Category.assoc intervals, ← Category.assoc ψ, h₂,
    Category.assoc] at h
  exact areNaturallyEquivalentOver_of_intervals (hT.reparam_comp φ) (hT.reparam_comp φ')
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq hS) h)

end FurtherNotions.LineAlgebras

end
