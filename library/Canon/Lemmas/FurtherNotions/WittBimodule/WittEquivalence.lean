import Canon.HigherFusion.FusionTwo.Classification.WittEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.FurtherNotions.WittBimodule.LeftAction
import Canon.Lemmas.ShortProofs.HigherFusion.WittInvertible
import Canon.Lemmas.ShortProofs.WeakEquivalence.Condensation

/-!
# The endomorphisms of a bimodule are a Witt equivalence

In a context of invertible bimodules let `x` be a nonzero 1-morphism from `i` to `j`.  The
endomorphisms of `x` form a multifusion category, on which the endomorphisms of the two units act
centrally.  Those of the unit of `j` embed in its Drinfeld centre as the centralizer of those of the
unit of `i`, and the centralizer of both is the source of the central functor: the endomorphisms of
`x` are a Witt equivalence over it.  At the unit of an object this needs no context.

## Main results

* `ShortProofs.HigherFusion.InvertibleContext.isWittEquivalenceOver`: the Witt equivalence of a
  nonzero 1-morphism.
* `FurtherNotions.WittBimodule.isWittEquivalenceOver_unit`: the identity Witt equivalence.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits HigherFusion LinearTwoCat TensorCat
open ShortProofs.HigherFusion

namespace FurtherNotions.WittBimodule

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {ι : Type} {i j : ι}

section Condensate

variable {D : LinearGrayCat.{w, u} k ι} {x : D.hom i j} {y : D.hom j i}

/-- If the unit of `i` has `x ⊗ y` as a condensate and `y ⊗ x` has the unit of `j` as one, then the
endomorphisms of `x` are a Witt equivalence. -/
theorem isWittEquivalenceOver_of_condensates (J : D.CentralFunctor E)
    (hx : IsMultifusion k (x ⟶ x)) (hJ : IsNondegenerateOver k (J.fn j))
    (hq : ∃ (p : D.tensor x y ⟶ D.unit i) (q : D.unit i ⟶ D.tensor x y)
      (η : 𝟙 (D.tensor x y) ⟶ p ≫ q) (θ : p ≫ q ⟶ 𝟙 (D.tensor x y)), η ≫ θ = 𝟙 _)
    (hS : ∃ (f : D.unit j ⟶ D.tensor y x) (g : D.tensor y x ⟶ D.unit j)
      (S : 𝟙 (D.unit j) ⟶ f ≫ g) (R : f ≫ g ⟶ 𝟙 (D.unit j)), S ≫ R = 𝟙 _) :
    IsWittEquivalenceOver k (J.fn j) (J.fn i) (D.centralLeft x) (D.centralRight x)
      (J.centreIso x) := by
  obtain ⟨p, q, η, θ, hq⟩ := hq
  obtain ⟨f, g, S, R, hS⟩ := hS
  have : IsIdempotentComplete (D.EndUnit j) := by
    obtain ⟨_, -⟩ := hJ.isMultifusion.abelian
    infer_instance
  have := centralLeft_full D hq hS
  have := centralLeft_faithful D (x := x) hS
  obtain ⟨_, _⟩ := hJ.fullyFaithful
  obtain ⟨_, _⟩ := (D.left x).linear (D.unit j) (D.unit j)
  obtain ⟨_, _⟩ := (D.right x).linear (D.unit i) (D.unit i)
  exact
    { isMultifusion := hx
      linear_left := ⟨inferInstanceAs (_ ⋙ castEnd (D.tensor_unit x)).Additive,
        inferInstanceAs ((_ ⋙ castEnd (D.tensor_unit x)).Linear k)⟩
      linear_right := ⟨inferInstanceAs (_ ⋙ castEnd (D.unit_tensor x)).Additive,
        inferInstanceAs ((_ ⋙ castEnd (D.unit_tensor x)).Linear k)⟩
      braided_right := D.centralRight_braided x
      centralize := D.centralize_centralLeft_centralRight x
      isMonoidal := J.isMonoidal_centreIso x
      fullyFaithful := ⟨inferInstance, inferInstance⟩
      essImage_eq := essImage_comp_centralLeft D hq hS (J.fn j) hJ.essImage_eq }

/-- Equal objects are condensates of each other. -/
theorem exists_condensate_of_eq {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) :
    ∃ (p : a ⟶ b) (q : b ⟶ a) (η : 𝟙 a ⟶ p ≫ q) (θ : p ≫ q ⟶ 𝟙 a), η ≫ θ = 𝟙 _ := by
  subst h
  exact ⟨𝟙 a, 𝟙 a, (λ_ _).inv, (λ_ _).hom, (λ_ _).inv_hom_id⟩

/-- **The identity Witt equivalence.**  The endomorphisms of a unit that are nondegenerate over `E`
are a Witt equivalence over `E` with themselves. -/
theorem isWittEquivalenceOver_unit (J : D.CentralFunctor E)
    (h : IsNondegenerateOver k (J.fn i)) :
    IsWittEquivalenceOver k (J.fn i) (J.fn i) (D.centralLeft (D.unit i))
      (D.centralRight (D.unit i)) (J.centreIso (D.unit i)) :=
  isWittEquivalenceOver_of_condensates J h.isMultifusion h
    (exists_condensate_of_eq (D.unit_tensor _)) (exists_condensate_of_eq (D.unit_tensor _).symm)

/-- A left dual of a nonzero 1-morphism is nonzero. -/
theorem not_isZero_id_leftDual (hyx : D.IsDualPair y x) (hx : ¬ IsZero (𝟙 x)) :
    ¬ IsZero (𝟙 y) := by
  obtain ⟨ev, coev, -, ⟨z⟩⟩ := hyx
  intro hy
  have hyx' : IsZero (𝟙 (D.tensor y x)) := by
    have := ((D.right x).linear y y).1
    rw [← (D.right x).map_id y]
    exact CategoryTheory.Functor.map_isZero _ hy
  have hc : IsZero coev :=
    (isZero_comp_left coev hyx').of_iso (eqToIso (Strict.comp_id coev).symm)
  have := ((D.left x).linear (D.unit j) (D.tensor y x)).1
  exact hx (IsZero.of_iso (isZero_comp_left _
    (isZero_comp_right _ (CategoryTheory.Functor.map_isZero _ hc))) z.symm)

end Condensate

/-- The endomorphisms of each unit are nondegenerate over the source of the central functor. -/
theorem _root_.ShortProofs.HigherFusion.InvertibleContext.isNondegenerateOver
    {X : CentralCat.{w, u} k ι E} (h : InvertibleContext k X) (i : ι) :
    IsNondegenerateOver k (X.central.fn i) where
  isMultifusion := (h.isFusion i).toIsMultifusion
  linear := X.central.linear i
  fullyFaithful := ⟨(h.mugerCenter_eq i).1, (h.mugerCenter_eq i).2.1⟩
  essImage_eq := (h.mugerCenter_eq i).2.2

/-- **The endomorphisms of a nonzero bimodule are a Witt equivalence** over the source of the
central functor, from the endomorphisms of the unit of `j` to those of the unit of `i`. -/
theorem _root_.ShortProofs.HigherFusion.InvertibleContext.isWittEquivalenceOver
    {X : CentralCat.{w, u} k ι E} (h : InvertibleContext k X) (x : X.toGrayCat.hom i j)
    (hx : ¬ IsZero (𝟙 x)) :
    IsWittEquivalenceOver k (X.central.fn j) (X.central.fn i) (X.toGrayCat.centralLeft x)
      (X.toGrayCat.centralRight x) (X.central.centreIso x) := by
  obtain ⟨-, y, hyx⟩ := h.hasDuals x
  have hss (a b : ι) (u v : X.toGrayCat.hom a b) := (h.isFiniteSemisimple a b u v).1
  have := hss i i (X.toGrayCat.tensor x y) (X.toGrayCat.unit i)
  have := hss i i (X.toGrayCat.unit i) (X.toGrayCat.tensor x y)
  have := hss j j (X.toGrayCat.tensor y x) (X.toGrayCat.unit j)
  have := hss j j (X.toGrayCat.unit j) (X.toGrayCat.tensor y x)
  exact isWittEquivalenceOver_of_condensates X.central
    (isMultifusion_end (h.isFiniteSemisimple i j x x) fun f => h.hasAdjoints f)
    (h.isNondegenerateOver j)
    (ShortProofs.WeakEquivalence.isCondensate_const_iff.1
      (WittInvertible.generates_unit h i (X.toGrayCat.tensor x y)))
    (ShortProofs.WeakEquivalence.isCondensate_const_iff.1
      (WittInvertible.isCondensate_unit h hyx (not_isZero_id_leftDual hyx hx)))

end FurtherNotions.WittBimodule
