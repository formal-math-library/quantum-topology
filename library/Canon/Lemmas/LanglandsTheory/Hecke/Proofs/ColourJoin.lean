import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TransportComparison
import Canon.Lemmas.LanglandsSpectral.HK.HeckeOutputs

/-!
# Transports between operations with a colour as output

The chains of Hecke actions over an operation with a colour as output are the chains with roots on
discs over the operation of colours under it, and transports of the ones are those of the others.
So universal left adjointability of the transports of chains with roots on discs gives it for the
transports along pushes of colours.

## Main definitions and results

* `LanglandsTheory.Hecke.colourChains`: the comparison over an operation.
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_colourTransport`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! χ' : b ⟶ c, (HeckeChain.toBase χ hχ).map χ' = w ∧ φ ≫ χ' = g)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)

variable (k H X) in
/-- The chains over colours among those over colours and scalars. -/
abbrev partColour : RootedColourChain.{u, u + 1} k H X ⥤ PartChain k H X :=
  CategoryTheory.Sum.inl_ _ _

/-- A map of chains with roots over an operation of colours, on the chains over colours. -/
def colourHom {τ : ColourOperation.{u + 1}}
    {a b : (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber
      (ColourOperation.toFactorisation.obj τ)} (φ : a ⟶ b) :
    (⟨τ, a.1, a.2⟩ : RootedColourChain.{u, u + 1} k H X) ⟶ ⟨τ, b.1, b.2⟩ :=
  ⟨𝟙 τ, φ.1, by
    have h : ChainPoint.Hom.operation (RootedChainPoint.Hom.chain φ.1) =
        eqToHom (a.2.trans b.2.symm) := fiber_map_fst (RootedChainPoint.toBase k H X) φ
    rw [ColourOperation.toFactorisation.map_id, h]
    exact (congrArg (eqToHom _ ≫ ·) (eqToHom_trans (a.2.trans b.2.symm) b.2)).trans
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))⟩

/-- **The chains of Hecke actions over an operation with a colour as output** from the chains with
roots on discs over its operation of colours. -/
def colourChains (τ : ColourOperation.{u + 1}) :
    (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (ColourOperation.toFactorisation.obj τ)).toBasedCategory ⥤ᵇ
    (operationFibre (HeckeChain.toBase χ hχ) hlift hfac τ.whole).toBasedCategory where
  obj a := ⟨.right (.inl ⟨τ, a.1, a.2⟩), rfl⟩
  map {_ _} φ := ⟨Collage.inclRight.map ((partColour k H X).map (colourHom φ)),
    IsHomLift.of_fac' _ _ _ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  map_id _ := Subtype.ext (congrArg
    (fun h => Collage.inclRight.map ((partColour k H X).map h))
    (RootedColourChain.Hom.ext' rfl rfl))
  map_comp φ ψ := Subtype.ext (congrArg
    (fun h => Collage.inclRight.map ((partColour k H X).map h))
    (RootedColourChain.Hom.ext' (g := colourHom φ ≫ colourHom ψ) (Category.id_comp _).symm rfl))
  w := rfl

/-- A colour operation is determined by its whole operation. -/
theorem colourOperation_eq_of_whole {τ τ' : ColourOperation.{u + 1}} (h : τ.whole = τ'.whole) :
    τ = τ' := by
  obtain ⟨s, t, f, r⟩ := τ
  obtain ⟨s', t', f', r'⟩ := τ'
  obtain ⟨rfl, rfl, h₁, h₂⟩ := (Operation.mk.injEq ..).mp h
  obtain rfl := eq_of_heq h₁
  obtain rfl :=
    (HeckeActionOperad.algebraEmbedding.strictMono _).injective (eq_of_heq h₂)
  rfl

/-- **The comparison is an equivalence over every algebra.** -/
theorem isEquivalence_fiber_colourChains (τ : ColourOperation.{u + 1}) (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
      (colourChains χ hχ hlift hfac hR hR' τ) R)).IsEquivalence := by
  let G := Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
    (colourChains χ hχ hlift hfac hR hR' τ) R)
  have : G.Faithful := ⟨fun {a b φ ψ} h => by
    refine Subtype.ext (Subtype.ext ?_)
    have h' := congrArg (fun m => m.1.1) h
    change Collage.inclRight.map ((partColour k H X).map (colourHom φ.1)) =
      Collage.inclRight.map ((partColour k H X).map (colourHom ψ.1)) at h'
    have h'' : colourHom φ.1 = colourHom ψ.1 := congrArg ULift.down h'
    exact congrArg RootedColourChain.Hom.point h''⟩
  have : G.Full := ⟨fun {a b} g => by
    let A : RootedColourChain.{u, u + 1} k H X := ⟨τ, a.1.1, a.1.2⟩
    let B : RootedColourChain.{u, u + 1} k H X := ⟨τ, b.1.1, b.1.2⟩
    obtain ⟨m, hm⟩ : ∃ m : A ⟶ B,
        Collage.inclRight.map ((partColour k H X).map m) = g.1.1 := by
      have hh : ∀ x : (Sum.inl A : PartChain k H X) ⟶ Sum.inl B,
          ∃ m : A ⟶ B, (partColour k H X).map m = x := by
        intro x
        cases x with
        | inl _ _ m => exact ⟨m, rfl⟩
      obtain ⟨m, hm⟩ := hh g.1.1
      exact ⟨m, hm⟩
    have hop : m.operation = 𝟙 τ := by
      have e := fiber_map_fst (HeckeChain.toBase χ hχ) g.1
      rw [← hm] at e
      exact e
    have hpt : ChainPoint.Hom.operation (RootedChainPoint.Hom.chain m.point) =
        eqToHom (a.1.2.trans b.1.2.symm) := by
      have key : ∀ {x y z : FactorisationOperation.{u + 1}} (o : x ⟶ y) (e : x = z) (e' : y = z),
          eqToHom e.symm ≫ o ≫ eqToHom e' = 𝟙 z → o = eqToHom (e.trans e'.symm) := by
        intro x y z o e e' h
        subst e e'
        simpa using h
      exact key _ A.operation_eq B.operation_eq (m.operation_eq.trans
        ((congrArg ColourOperation.toFactorisation.map hop).trans
          (ColourOperation.toFactorisation.map_id τ)))
    refine ⟨⟨⟨m.point, IsHomLift.of_fac' _ _ _ a.1.2 b.1.2
      (hpt.trans ((eqToHom_trans a.1.2 b.1.2.symm).symm.trans
        (congrArg (eqToHom a.1.2 ≫ ·) (Category.id_comp _).symm)))⟩, ?_⟩, ?_⟩
    · refine IsHomLift.of_fac' _ _ _ a.2 b.2 ?_
      have := g.2
      have e := IsHomLift.fac' (operationFibre (HeckeChain.toBase χ hχ) hlift hfac τ.whole).p
        (𝟙 R) g.1
      have e₂ : ((HeckeChain.toBase χ hχ).map g.1.1).2 =
          ((RootedChainPoint.toBase k H X).map m.point).2 := by
        rw [← hm]
        rfl
      exact e₂.symm.trans e
    · refine Subtype.ext (Subtype.ext (Eq.trans ?_ hm))
      exact congrArg (fun h => Collage.inclRight.map ((partColour k H X).map h))
        (RootedColourChain.Hom.ext' (f := colourHom _) (g := m) hop.symm rfl)⟩
  have : G.EssSurj := ⟨fun c => by
    obtain ⟨⟨x, hx⟩, hxR⟩ := c
    rcases x with A | B | s
    · exact ((isEmpty_colour_to_module τ A.chain.operation).false (eqToHom hx.symm)).elim
    · obtain ⟨τ', P, hP⟩ := B
      obtain rfl : τ' = τ := colourOperation_eq_of_whole hx
      exact ⟨⟨⟨P, hP⟩, hxR⟩, ⟨Iso.refl _⟩⟩
    · exact ((isEmpty_colour_to_scalar τ s.1).false (eqToHom hx.symm)).elim⟩
  exact { }

variable [CharZero k] [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]

/-- **Universal left adjointability of transports of chains with roots gives that of transports of
chains of Hecke actions between operations with colours as outputs.** -/
theorem isUniversallyLeftAdjointable_colourTransport {τ σ : ColourOperation.{u + 1}} (f : τ ⟶ σ)
    (h : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (RootedChainPoint.toBase k H X) hR hR'
        (ColourOperation.toFactorisation.map f)))) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) hlift hfac
        ((KeptOperation.toWhole algebraEmbedding).map f))) := by
  let t := fun a => transportHom (RootedChainPoint.toBase k H X) hR
    (ColourOperation.toFactorisation.map f) a
  let b := fun a => transportObj (RootedChainPoint.toBase k H X) hR
    (ColourOperation.toFactorisation.map f) a
  let mc : ∀ a, (⟨τ, a.1, a.2⟩ : RootedColourChain.{u, u + 1} k H X) ⟶ ⟨σ, (b a).1, (b a).2⟩ :=
    fun a => ⟨f, t a, by
      have key : ∀ {x y z w : FactorisationOperation.{u + 1}} (o : x ⟶ y) (o' : z ⟶ w)
          (e : x = z) (e' : y = w), o = eqToHom e ≫ o' ≫ eqToHom e'.symm →
          eqToHom e.symm ≫ o ≫ eqToHom e' = o' := by
        intro x y z w o o' e e' h
        subst e e'
        simpa using h
      exact key _ _ a.2 (b a).2 (congrArg Prod.fst (map_transportHom
        (RootedChainPoint.toBase k H X) hR (ColourOperation.toFactorisation.map f) a))⟩
  refine isUniversallyLeftAdjointable_transport_of_comparison (HeckeChain.toBase χ hχ)
    (RootedChainPoint.toBase k H X) hlift hfac hR hR'
    ((KeptOperation.toWhole algebraEmbedding).map f) (ColourOperation.toFactorisation.map f)
    (colourChains χ hχ hlift hfac hR hR' τ) (colourChains χ hχ hlift hfac hR hR' σ)
    (fun a => Collage.inclRight.map ((partColour k H X).map (mc a)))
    (fun a => ⟨transportObj_snd (RootedChainPoint.toBase k H X) hR
      (ColourOperation.toFactorisation.map f) a, ?_⟩) (fun {a a'} φ => ?_)
    (isEquivalence_fiber_colourChains χ hχ hlift hfac hR hR' τ)
    (isEquivalence_fiber_colourChains χ hχ hlift hfac hR hR' σ) h
  · exact Prod.ext ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
      (congrArg Prod.snd (map_transportHom (RootedChainPoint.toBase k H X) hR
        (ColourOperation.toFactorisation.map f) a) :)
  · refine congrArg (fun h => Collage.inclRight.map ((partColour k H X).map h))
      (RootedColourChain.Hom.ext' (f := colourHom φ ≫ mc a') (g := mc a ≫ colourHom _) ?_ ?_)
    · exact (Category.id_comp f).trans (Category.comp_id f).symm
    · exact (existsUnique_transportMap (RootedChainPoint.toBase k H X) hR hR'
        (ColourOperation.toFactorisation.map f) φ).choose_spec.1.2.symm

end LanglandsTheory.Hecke

end
