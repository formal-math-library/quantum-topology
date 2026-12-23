import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Mathlib.Data.Set.Card

/-!
# Restrictions from a curve to discs

For a connected reductive group on a smooth projective curve a chain on the curve restricts to discs
over every map of operations and algebras, and another restriction factors through it uniquely.
The roots of a restriction can be changed by a sign for each step, so they are data.

## Main results

* `LanglandsStatement.DiscRestrictions.exists_restriction`
* `LanglandsStatement.DiscRestrictions.existsUnique_factor`
* `LanglandsStatement.DiscRestrictions.exists_ne`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsSpectral
open scoped TensorProduct

namespace LanglandsStatement.DiscRestrictions

section General

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {A : RootedGlobalChain.{u, u + 1} L} {B : RootedColourChain.{u, u + 1} k H X}

/-- The map of operations and algebras under a restriction to discs. -/
abbrev base (x : ((partMaps χ hχ).obj (op A)).obj (.inl B)) :
    (RootedGlobalChain.toBase L).obj A ⟶ (RootedColourChain.toBase k H X).obj B :=
  (HeckeChain.toBase χ hχ).map (X := .left A) (Y := .right (.inl B)) x

/-- A sign for each step of a run. -/
abbrev sign (D : RootSet B.point.chain.operation) : B.point.chain.algebra :=
  (-1) ^ D.carrier.ncard

/-- Signs square to one. -/
theorem sign_mul_self (D : RootSet B.point.chain.operation) : sign D * sign D = 1 := by
  rw [sign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The same restriction of bundles, the map of roots of every run changed by a sign for each of its
steps. -/
def changeSigns (x : RootedCrossChain χ A B) : RootedCrossChain χ A B where
  __ := x
  root D := sign D • x.root D
  span_root D := by
    refine top_unique ((x.span_root D).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨u, rfl⟩
    have h : x.root D u = sign D • (sign D • x.root D) u := by
      rw [LinearMap.smul_apply, smul_smul, sign_mul_self, one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  root_square D u v w h := by
    refine Eq.trans ?_ (x.root_square D u v w h)
    refine congrArg (B.square D) ?_
    change (sign D • x.root D u) ⊗ₜ (sign D • x.root D v) = _
    rw [TensorProduct.smul_tmul_smul, sign_mul_self, one_smul]
  root_mul {D₁ D₂ D₃} h u₁ u₂ := by
    have e : (sign D₃ : B.point.chain.algebra) = sign D₁ * sign D₂ := by
      rw [sign, ← h.union_eq, Set.ncard_union_eq h.disjoint, pow_add]
    change sign D₃ • x.root D₃ _ = B.point.mul h ((sign D₁ • x.root D₁ u₁) ⊗ₜ (sign D₂ • _))
    rw [TensorProduct.smul_tmul_smul, map_smul, e]
    exact congrArg _ (x.root_mul h u₁ u₂)

/-- **The roots of a restriction are data**: where an odd number of steps is run through there is
another restriction over the same map of operations and algebras. -/
theorem exists_ne [CharZero k] [Nontrivial B.point.chain.algebra]
    (D : RootSet B.point.chain.operation) (hD : Odd D.carrier.ncard)
    (x : ((partMaps χ hχ).obj (op A)).obj (.inl B)) :
    ∃ y : ((partMaps χ hχ).obj (op A)).obj (.inl B), base y = base x ∧ y ≠ x := by
  refine ⟨changeSigns x, rfl, fun e => ?_⟩
  have key : ∀ {f g : RootedCrossChain χ A B} (_ : f = g) (h : f.chain = g.chain)
      (u : f.chain.RootRatio D), f.root D u = g.root D (h ▸ u) := by
    rintro f _ rfl h u
    rfl
  have h₁ : ∀ u, x.root D u = 0 := fun u => by
    have h : (-1 : B.point.chain.algebra) • x.root D u = x.root D u := by
      have := key e rfl u
      rwa [show (changeSigns x).root D u = sign D • x.root D u from rfl, sign, hD.neg_one_pow]
        at this
    have h₂ : IsUnit (2 : B.point.chain.algebra) := by
      have := (isUnit_iff_ne_zero.2 (two_ne_zero (α := k))).map (algebraMap k B.point.chain.algebra)
      rwa [map_ofNat] at this
    refine h₂.smul_eq_zero.1 ?_
    rw [two_smul]
    nth_rw 1 [← h]
    rw [neg_one_smul, neg_add_cancel]
  have h₂ : (⊤ : Submodule B.point.chain.algebra (B.point.root D)) = ⊥ := by
    refine (x.span_root D).symm.trans (Submodule.span_eq_bot.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact h₁ u
  obtain ⟨t, ht⟩ := (B.point.invertible D).bijective.2 1
  have h₃ : Subsingleton (B.point.root D) := (Submodule.subsingleton_iff _).1
    (subsingleton_of_bot_eq_top h₂.symm)
  rw [Subsingleton.elim t 0, map_zero] at ht
  exact zero_ne_one ht

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hH : HopfAlgebra.IsReductive k H) (A : RootedGlobalChain.{u, u + 1} L)

include hH in
/-- **A chain on the curve restricts to discs** over every map of operations and algebras. -/
theorem exists_restriction {τ : ColourOperation.{u + 1}} {R : CommAlgCat.{u} k}
    (f : (RootedGlobalChain.toBase L).obj A ⟶ (τ.whole, R)) :
    ∃ (B : RootedColourChain.{u, u + 1} k H X)
      (x : ((partMaps χ hχ).obj (op A)).obj (.inl B))
      (e : (RootedColourChain.toBase k H X).obj B = (τ.whole, R)), base x ≫ eqToHom e = f := by
  obtain ⟨c, φ, hφ⟩ := exists_isHomLift_of_leftFibrations ((leftFibrations_chains hH).2 L χ hχ)
    (.left A) f
  have e := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ f φ hφ
  have h := @IsHomLift.fac' _ _ _ _ _ _ _ _ _ f φ hφ
  rcases c with A' | B | s
  · exact ((isEmpty_colour_to_module τ A'.chain.operation).false
      (eqToHom (congrArg Prod.fst e).symm)).elim
  · exact ⟨B, φ, e, (congrArg (· ≫ eqToHom e) h).trans (by
      rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact Category.id_comp f)⟩
  · exact ((isEmpty_colour_to_scalar τ s.1).false (eqToHom (congrArg Prod.fst e).symm)).elim

include hH in
/-- Another restriction factors through a given one uniquely. -/
theorem existsUnique_factor {B C : RootedColourChain.{u, u + 1} k H X}
    (x : ((partMaps χ hχ).obj (op A)).obj (.inl B)) (y : ((partMaps χ hχ).obj (op A)).obj (.inl C))
    (w : (RootedColourChain.toBase k H X).obj B ⟶ (RootedColourChain.toBase k H X).obj C)
    (h : base x ≫ w = base y) :
    ∃! m : B ⟶ C, (RootedColourChain.toBase k H X).map m = w ∧
      ((partMaps χ hχ).obj (op A)).map ((CategoryTheory.Sum.inl_ _ _).map m) x = y := by
  obtain ⟨m, ⟨hm, hm'⟩, hu⟩ := existsUnique_factor_of_leftFibrations
    ((leftFibrations_chains hH).2 L χ hχ) (a := .left A) (b := .right (.inl B))
    (c := .right (.inl C)) x y w h
  change (Sum.inl B : PartChain k H X) ⟶ .inl C at m
  cases m with
  | inl _ _ m =>
    refine ⟨m, ⟨hm, hm'⟩, fun m' ⟨h₁, h₂⟩ => ?_⟩
    have e := hu ((CategoryTheory.Sum.inl_ _ _).map m') ⟨h₁, h₂⟩
    injection e

end LanglandsStatement.DiscRestrictions

end
