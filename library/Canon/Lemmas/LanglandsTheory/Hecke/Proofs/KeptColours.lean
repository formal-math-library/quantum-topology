import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourJoin
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ComparisonEquivalence
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.RootedBackLift
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.StepChanges

/-!
# Objects correspond at kept colours

A part at a colour with no further step after it, in which every colour under the output has one
input, has the nodes and runs of the whole, so transport of chains along it is an equivalence.

## Main results

* `LanglandsTheory.Hecke.objectsCorrespond_colour_kept`: at a kept colour.
* `LanglandsTheory.Hecke.objectsCorrespond_colour_below`: below kept colours.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsStatement.FactorisationOperation
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.Hecke

section Parts

/-- A part with nothing after it over whose inputs there is one input each has the nodes and runs
of the whole. -/
theorem isBijectivePart_of_uniqueInputs {a b z : FactorisationOperad.{u}} {w : a ⟶ z}
    {g : b ⟶ z} {r : Fin (FactorisationOperad.toFinPtd.obj z).card}
    (o : (⟨a, z, w, r⟩ : FactorisationOperation.{u}) ⟶ ⟨b, z, g, r⟩) (hpost : o.post = 𝟙 z)
    (huniq : ∀ x, g.index x = some r → ∀ p q, o.pre.index p = some x → o.pre.index q = some x →
      p = q) : IsBijectivePart o := by
  obtain ⟨pre, post, fac, hr⟩ := o
  dsimp only at hpost
  subst hpost
  have hl : ∀ i, labelMap (⟨pre, 𝟙 z, fac, hr⟩ :
      (⟨a, z, w, r⟩ : FactorisationOperation.{u}) ⟶ ⟨b, z, g, r⟩) i = i := fun i => Fin.ext rfl
  have e : pre.index ≫ g.index = w.index :=
    congrArg (fun h => h.index) ((congrArg (pre ≫ ·) (Category.comp_id g).symm).trans fac)
  have under : ∀ {p}, w.index p = some r → ∃ x, pre.index p = some x ∧ g.index x = some r :=
    fun h => FactorisationOperad.exists_of_comp_eq_some (f := pre.index) (g := g.index) (e ▸ h)
  refine isBijectivePart_of_inputs (fun {p q x} hp hq hpx hqx => ?_) (fun i j h => ?_)
    ⟨fun i j h => by rwa [hl, hl] at h, fun i => ⟨i, hl i⟩⟩ id
    (Set.Subset.antisymm inputsBelow_subset fun p hp => ?_)
  · obtain ⟨x', hx', hgx⟩ := under hp.2
    obtain rfl := Option.some_injective _ (hx'.symm.trans hpx)
    exact huniq x' hgx p q hpx hqx
  · rwa [hl, hl]
  · obtain ⟨x, hx, hgx⟩ := under hp.2
    exact ⟨hp.1, x, trivial, hx, hgx⟩

end Parts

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

/-- A map over a map of operations goes over it between the objects named by their operations. -/
theorem eqToHom_conj {C : Type*} [Category* C] {x y z w : C} (o : x ⟶ y) (o' : z ⟶ w)
    (e : x = z) (e' : y = w) (h : o = eqToHom e ≫ o' ≫ eqToHom e'.symm) :
    eqToHom e.symm ≫ o ≫ eqToHom e' = o' := by
  subst e e'
  simpa using h

/-- **Transport of chains of Hecke actions between colours is an equivalence** when that of chains
with roots on discs is. -/
theorem isEquivalence_fiber_colourTransport {τ σ : ColourOperation.{u + 1}} (f : τ ⟶ σ)
    (R : CommAlgCat.{u} k)
    (h : (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
      (operationTransport (RootedChainPoint.toBase k H X) hR hR'
        (ColourOperation.toFactorisation.map f)) R)).IsEquivalence) :
    (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
      (operationTransport (HeckeChain.toBase χ hχ) hlift hfac
        ((KeptOperation.toWhole algebraEmbedding).map f)) R)).IsEquivalence := by
  let mc : ∀ a, (⟨τ, a.1, a.2⟩ : RootedColourChain.{u, u + 1} k H X) ⟶
      ⟨σ, (transportObj (RootedChainPoint.toBase k H X) hR
        (ColourOperation.toFactorisation.map f) a).1, (transportObj _ hR _ a).2⟩ := fun a =>
    ⟨f, transportHom (RootedChainPoint.toBase k H X) hR (ColourOperation.toFactorisation.map f) a,
      eqToHom_conj _ _ a.2 (transportObj (RootedChainPoint.toBase k H X) hR
        (ColourOperation.toFactorisation.map f) a).2 (congrArg Prod.fst (map_transportHom
          (RootedChainPoint.toBase k H X) hR (ColourOperation.toFactorisation.map f) a))⟩
  refine isEquivalence_fiber_transport_of_comparison (HeckeChain.toBase χ hχ)
    (RootedChainPoint.toBase k H X) hlift @hfac hR @hR'
    ((KeptOperation.toWhole algebraEmbedding).map f) (ColourOperation.toFactorisation.map f)
    (colourChains χ hχ hlift hfac hR hR' τ) (colourChains χ hχ hlift hfac hR hR' σ)
    (fun a => Collage.inclRight.map ((partColour k H X).map (mc a)))
    (fun a => ⟨transportObj_snd (RootedChainPoint.toBase k H X) hR
      (ColourOperation.toFactorisation.map f) a, ?_⟩) (fun {a a'} φ => ?_) R
    (isEquivalence_fiber_colourChains χ hχ hlift @hfac hR @hR' τ R)
    (isEquivalence_fiber_colourChains χ hχ hlift @hfac hR @hR' σ R) h
  · exact Prod.ext ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
      (congrArg Prod.snd (map_transportHom (RootedChainPoint.toBase k H X) hR
        (ColourOperation.toFactorisation.map f) a) :)
  · refine congrArg (fun h => Collage.inclRight.map ((partColour k H X).map h))
      (RootedColourChain.Hom.ext' (f := colourHom φ ≫ mc a') (g := mc a ≫ colourHom _) ?_ ?_)
    · exact (Category.id_comp f).trans (Category.comp_id f).symm
    · exact (existsUnique_transportMap (RootedChainPoint.toBase k H X) hR @hR'
        (ColourOperation.toFactorisation.map f) φ).choose_spec.1.2.symm

variable
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)

include hR hR' hinv hpush hmul hcomp in
/-- **Objects correspond below kept colours**: along a part at a colour with nothing after it,
when every position under that colour is kept. -/
theorem objectsCorrespond_colour_below [CharZero k]
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) {g : b ⟶ z} {w : a ⟶ z}
    (c : Fin z.points.index.card)
    (hbelow : ∀ d, positionMap HeckeActionOperad.toFinPtd g d = some (Fin.castAdd _ c) →
      HeckeSteps.IsKeptPosition h d)
    (f : (⟨a, z, w, Fin.castAdd _ c⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶
      ⟨b, z, g, Fin.castAdd _ c⟩) (hpre : f.pre = h) (hpost : f.post = 𝟙 z) :
    ObjectsCorrespond χ hχ hG f := by
  intro R _
  let τ : ColourOperation.{u + 1} := ⟨a, z, w, c⟩
  let σ : ColourOperation.{u + 1} := ⟨b, z, g, c⟩
  refine isEquivalence_fiber_colourTransport χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) hR @hR' (τ := τ) (σ := σ) f R
    (isEquivalence_fiber_rootedTransport_of_isBijectivePart hinv @hpush hmul @hcomp hR @hR' ?_ R)
  refine isBijectivePart_of_uniqueInputs _ (congrArg (fun e => e.points) hpost)
    fun x hx p q hp hq => ?_
  obtain ⟨p₀, hp₀, -⟩ := (HeckeSteps.isKeptPosition_castAdd h x).1
    (hbelow _ ((algebraEmbedding.map_eq_some g _ c).2 ⟨x, rfl, hx⟩))
  subst hpre
  exact ((hp₀ p).1 hp).trans ((hp₀ q).1 hq).symm

include hR hR' hinv hpush hmul hcomp in
/-- **Objects correspond at a kept colour.** -/
theorem objectsCorrespond_colour_kept [CharZero k]
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (c : Fin b.points.index.card)
    (hc : HeckeSteps.IsKeptPosition h (Fin.castAdd _ c))
    (f : (⟨a, b, h, Fin.castAdd _ c⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶
      ⟨b, b, 𝟙 b, Fin.castAdd _ c⟩) (hpre : f.pre = h) (hpost : f.post = 𝟙 b) :
    ObjectsCorrespond χ hχ hG f :=
  objectsCorrespond_colour_below χ hχ hR @hR' hinv @hpush hmul @hcomp hG h c
    (fun d hd => Option.some_injective _
      ((congrFun (positionMap_id (π := HeckeActionOperad.toFinPtd) b) d).symm.trans hd) ▸ hc)
    f hpre hpost

end LanglandsTheory.Hecke

end
