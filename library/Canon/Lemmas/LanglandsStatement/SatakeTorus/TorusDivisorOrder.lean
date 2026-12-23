import Canon.LanglandsStatement.TorusDivisor
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.ClassOrder
import Canon.Lemmas.LanglandsStatement.SatakeTorus.FusionCoefficient
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.KrullDimension.PID

/-!
# The divisor of a trivialised torus torsor by orders

At a point whose local ring is a discrete valuation ring the coefficient of a trivialised torsor
of a torus is its order there: the order of vanishing is the order of the valuation, and the
values of the characters are the rational characters.  Hence on a smooth curve the divisor of a
class is its family of orders at the rational points.

## Main results

* `LanglandsStatement.hasCoefficientAt_iff`: coefficients are orders.
* `LanglandsStatement.isTorusDivisor_iff`: the divisor is the family of the orders.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace LanglandsStatement

open AlgebraicGeometry.SplitTorus

section Order

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

omit [IsLocallyNoetherian X] in
/-- A point whose local ring is a discrete valuation ring has codimension one. -/
theorem coheight_eq_one_of_isDiscreteValuationRing (p : X)
    [IsDiscreteValuationRing (X.presheaf.stalk p)] : Order.coheight p = 1 := by
  have h := ringKrullDim_stalk_eq_coheight p
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)] at h
  exact_mod_cast h.symm

/-- The order of vanishing at such a point is the order of the valuation. -/
theorem ord_eq_pointOrder (p : X) [IsDiscreteValuationRing (X.presheaf.stalk p)]
    (f : X.functionFieldˣ) :
    Scheme.ord (f : X.functionField) p = Multiplicative.toAdd (pointOrder p f) :=
  (Scheme.ord_eq_iff (coheight_eq_one_of_isDiscreteValuationRing p) f.ne_zero).2
    ((pointOrder_eq_iff (f := f)).1 rfl)

end Order

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]

/-- The rational characters of a point of the torus are the values of the characters. -/
theorem genericChar_eq_characterValue {W : X.left.Opens} [Nonempty W]
    (g : Over.mk (W.ι ≫ X.hom) ⟶ torusScheme k M) (χ : M) :
    (genericChar W g (Multiplicative.ofAdd χ) : X.left.functionField) =
      X.left.germToFunctionField W (characterValue g χ) :=
  congrArg (X.left.germToFunctionField W) (characterValue_eq_charactersEquiv g χ).symm

omit [IsIntegral X.left] in
/-- The restriction along the identity is the inclusion of open subschemes. -/
theorem openRestriction_id_eq {V W : X.left.Opens} (h : W ≤ V) :
    openRestriction (𝟙 X) (show W ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ V from h) = openIncl h :=
  openι_cancel ((openRestriction_comp_inclusion (𝟙 X) _).trans
    ((Category.comp_id _).trans (openIncl_ι h).symm))

variable [IsLocallyNoetherian X.left] [Module.Free ℤ M] {U : X.left.Opens} [Nonempty U]

/-- **Coefficients are orders.** -/
theorem hasCoefficientAt_iff (a : TrivialisedTorsor (torusScheme k M) (openInclusion U))
    (p : X.left) [IsDiscreteValuationRing (X.left.presheaf.stalk p)] (l : M →+ ℤ) :
    HasCoefficientAt a p l ↔ trivialisedOrder p a = l := by
  have := a.torsor.flat
  have := a.torsor.surjective
  have := a.torsor.locallyOfFinitePresentation
  let _ := torsorActObj a.torsor
  have key : ∀ (V : X.left.Opens) [Nonempty V] (e : openOver V ⟶ a.torsor.tot)
      (he : e ≫ a.torsor.proj = openι V) (_ : p ∈ V) [Nonempty (V ⊓ U : X.left.Opens)]
      (g : openOver (V ⊓ U) ⟶ torusScheme k M),
      lift (openIncl (inf_le_left : V ⊓ U ≤ V) ≫ e) g ≫ a.torsor.act =
        openIncl (inf_le_right : V ⊓ U ≤ U) ≫ a.triv →
      ∀ χ : M, Scheme.ord (X.left.germToFunctionField (V ⊓ U) (characterValue g χ)) p =
        trivialisedOrder p a χ := by
    intro V _ e he hp _ g hg χ
    rw [← genericChar_eq_characterValue, ord_eq_pointOrder]
    have h₁ := torsorOrder_eq (M := M) a.torsor.isPullback a.triv_proj he hp
    rw [ratTranslation_eq (M := M) a.torsor.isPullback he a.triv_proj (inf_le_left : V ⊓ U ≤ V)
      inf_le_right g hg] at h₁
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h₁ (Multiplicative.ofAdd χ))
  constructor
  · rintro ⟨V, e, g, hne, hp, he, htriv, hord⟩
    rw [openRestriction_id_eq (inf_le_right : V ⊓ U ≤ U),
      openRestriction_id_eq (inf_le_left : V ⊓ U ≤ V)] at htriv
    have : Nonempty V := ⟨⟨p, hp⟩⟩
    have : Nonempty (V ⊓ U : X.left.Opens) := hne
    exact AddMonoidHom.ext fun χ ↦ (key V e he hp g htriv.symm χ).symm.trans (hord χ)
  · rintro rfl
    obtain ⟨V, hp, e, he⟩ := exists_section_nhds (M := M) a.torsor.proj a.torsor.isPullback p
    have : Nonempty V := ⟨⟨p, hp⟩⟩
    have := nonempty_inf V U
    obtain ⟨g, hg, -⟩ := RightActObj.existsUnique_translation (G := torusScheme k M)
      a.torsor.isPullback _ _
      (openIncl_comp_eq he a.triv_proj (inf_le_left : V ⊓ U ≤ V) inf_le_right)
    refine ⟨V, e, g, this, hp, he, ?_, key V e he hp g hg⟩
    rw [openRestriction_id_eq (inf_le_right : V ⊓ U ≤ U),
      openRestriction_id_eq (inf_le_left : V ⊓ U ≤ V)]
    exact hg.symm

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]

omit [IsIntegral X.left] [IsLocallyNoetherian X.left] in
/-- A rational point of a curve is a closed point. -/
theorem isClosed_singleton_point (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    IsClosed ({p.left (IsLocalRing.closedPoint k)} : Set X.left) :=
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  (pointEquivClosedPoint X.hom ⟨p.left, Over.w p⟩).2

omit [IsLocallyNoetherian X.left] in
/-- The local ring of a curve at a rational point is a discrete valuation ring. -/
instance isDiscreteValuationRing_point (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    IsDiscreteValuationRing (X.left.presheaf.stalk (p.left (IsLocalRing.closedPoint k))) :=
  ClassicalLanglands.CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_point p)

/-- **The divisor is the family of the orders** at the rational points. -/
theorem isTorusDivisor_iff (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U))
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :
    IsTorusDivisor c D ↔ ∀ p, classOrder (p.left (IsLocalRing.closedPoint k)) c = D p := by
  constructor
  · rintro ⟨-, -, a, rfl, ha⟩ p
    exact (hasCoefficientAt_iff a _ _).1 (ha p)
  · intro h
    obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
    exact ⟨‹_›, ‹_›, a, rfl, fun p ↦ (hasCoefficientAt_iff a _ _).2 (h p)⟩

end LanglandsStatement
