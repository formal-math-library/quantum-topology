import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalUniversalEdges
import Canon.Lemmas.LanglandsTheory.Hecke.GlobalFromTensorBaseChange
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EquivalenceTransport
import Canon.Lemmas.LanglandsTheory.Hecke.TensorBaseChangeOne
import Canon.Lemmas.LanglandsTheory.Hecke.UniversalMiddle
import Canon.Lemmas.LanglandsTheory.HeckeSteps.KeptPositions

/-!
# The changes of spaces under a step

In a triangle on the global spaces whose first operator is a step, the squares of the positions of
the middle level under an output satisfy base change of tensor products, when objects correspond
along transports at kept positions and along those to the middle level without a position that is
not kept below, and the one that is not kept has base change with the projection formula.

## Main results

* `LanglandsTheory.Hecke.isTensorBaseChange_of_isStep`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- Over every reduced algebra objects correspond along a map of operations. -/
def ObjectsCorrespond {ρ ρ' : Operation HeckeActionOperad.toFinPtd.{u + 1}} (f : ρ ⟶ ρ') : Prop :=
  ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) f) R)).IsEquivalence

/-- The transports along a map of parts along which objects correspond pull sections back by an
equivalence. -/
theorem isEquivalence_pullFunctor_of_objectsCorrespond {n : ℕ}
    {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
    {x y : SubOperation HeckeActionOperad.toFinPtd σ} {f : x ⟶ y}
    (hf : ObjectsCorrespond χ hχ hG ((SubOperation.toOperation σ).map f))
    (T : PartTransport (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) f) :
    (T.pullFunctor (moduleFamilyProj k)).IsEquivalence := by
  have hWa : SSet.leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)) :=
    (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _) :
      lift (globalAutomorphicPoints.toOperation χ hχ) (globalAutomorphicPoints.toAlgebras χ hχ) =
        (globalAutomorphicPoints χ hχ).hom) ▸ MorphismProperty.of_isPullback
          (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _).flip hG
  exact isEquivalence_pullFunctor_of_fibre (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ) hWa hf T

variable [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (hkept : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
    (r : Fin (HeckeActionOperad.toFinPtd.obj b).card), HeckeSteps.IsKeptPosition h r →
      ∀ f : (⟨a, b, h, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, r⟩,
        f.pre = h → f.post = 𝟙 b → ObjectsCorrespond χ hχ hG f)
  (hbelow : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z)
    (r : Fin (HeckeActionOperad.toFinPtd.obj z).card),
    (∀ d, positionMap HeckeActionOperad.toFinPtd g d = some r → HeckeSteps.IsKeptPosition h d) →
      ∀ f : (⟨a, z, h ≫ g, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩,
        f.pre = h → f.post = 𝟙 z → ObjectsCorrespond χ hχ hG f)

include hkept hbelow in
/-- **The changes under a step satisfy base change of tensor products**, when the position that is
not kept has base change with the projection formula. -/
theorem isTensorBaseChange_of_isStep (t : (globalHeckeSheaves χ hχ) _⦋2⦌)
    (hstep : HeckeSteps.IsStep (t.1.map (homOfLE (Fin.zero_le (1 : Fin 3)))))
    (c : Fin (HeckeActionOperad.toFinPtd.obj (t.1.obj 2)).card)
    {T : PartTransport (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
      (initialPush (σ := t.1) c)}
    (S : Fin (middlePart (σ := t.1) c).leaves.card → PartSquare T)
    (hl : ∀ i, (S i).left = leafStart i) (hr : ∀ i, (S i).right = leafEnd i)
    (hkeep : ∀ i, ¬ HeckeSteps.IsKeptPosition (t.1.map (homOfLE (Fin.zero_le (1 : Fin 3))))
        (leafPosition (c := c) i) →
      (partsChange T S).KeepsTensor (isCoCartesianFamily_moduleFamilyProj (k := k)) i) :
    (partsChange T S).IsTensorBaseChange (isCoCartesianFamily_moduleFamilyProj (k := k)) := by
  have hleaf : ∀ i, HeckeSteps.IsKeptPosition (t.1.map (homOfLE (Fin.zero_le (1 : Fin 3))))
      (leafPosition (c := c) i) → (sectionsFunctor (moduleFamilyProj k)
        ((partsChange T S).push i) ((partsChange T S).push_over i)).IsEquivalence := fun i hi => by
    refine isEquivalence_pullFunctor_of_objectsCorrespond χ hχ hG ?_ _
    have key : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ b) (_ : g = 𝟙 b)
        (r : Fin (HeckeActionOperad.toFinPtd.obj b).card), HeckeSteps.IsKeptPosition h r →
        ∀ f : (⟨a, b, h, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, g, r⟩,
          f.pre = h → f.post = 𝟙 b → ObjectsCorrespond χ hχ hG f := by
      intro a b h g hg
      subst hg
      exact hkept h
    have hl' := hl i
    have hr' := hr i
    generalize S i = P at hl' hr'
    obtain ⟨x', z, a, h, g, _, _, _, _, _, _, _, _, _, _⟩ := P
    dsimp only at hl' hr'
    subst hl' hr'
    obtain rfl : h = leafPush i := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
    exact key _ _ (t.1.map_id 1) _ hi _ rfl (t.1.map_id 1)
  by_cases hex : ∃ i, ¬ HeckeSteps.IsKeptPosition (t.1.map (homOfLE (Fin.zero_le (1 : Fin 3))))
      (leafPosition (c := c) i)
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ChangeFamily.isTensorBaseChange_of_one i₀ (fun i hi => hleaf i ?_) (hkeep i₀ hi₀)
    by_contra h
    exact hi (((middlePart c).leaves.orderEmbOfFin rfl).injective
      (hstep.eq_of_not_isKeptPosition h hi₀))
  · simp only [not_exists, Classical.not_not] at hex
    refine ChangeFamily.isTensorBaseChange_of_isEquivalence ?_ fun i => hleaf i (hex i)
    refine isEquivalence_pullFunctor_of_objectsCorrespond χ hχ hG ?_ T
    have key : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z) (w : a ⟶ z)
        (_ : h ≫ g = w) (r : Fin (HeckeActionOperad.toFinPtd.obj z).card),
        (∀ d, positionMap HeckeActionOperad.toFinPtd g d = some r →
          HeckeSteps.IsKeptPosition h d) →
        ∀ f : (⟨a, z, w, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩,
          f.pre = h → f.post = 𝟙 z → ObjectsCorrespond χ hχ hG f := by
      intro a b z h g w hw
      subst hw
      exact hbelow h g
    refine key _ _ _ (SubOperation.map_map _ _) c (fun d hd => ?_) _ rfl (t.1.map_id 2)
    obtain ⟨i, hi⟩ : ∃ i, (middlePart c).leaves.orderEmbOfFin rfl i = d := by
      have h : d ∈ Set.range ((middlePart c).leaves.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact SubOperation.mem_leaves.2 hd
      exact h
    exact hi ▸ hex i

omit [CharZero k] [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] in
/-- The first operator of a triangle over a step is a step. -/
theorem isStep_of_edge (t : (globalHeckeSheaves χ hχ) _⦋2⦌) {a b : HeckeActionOperad.{u + 1}}
    {f : a ⟶ b} (hf : HeckeSteps.IsStep f)
    (ht : (globalProjection χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 2 t) =
      ComposableArrows.mk₁ f) :
    HeckeSteps.IsStep (t.1.map (homOfLE (Fin.zero_le (1 : Fin 3)))) := by
  have key : ∀ F : ComposableArrows HeckeActionOperad.{u + 1} 1, F = ComposableArrows.mk₁ f →
      HeckeSteps.IsStep (F.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
    rintro _ rfl
    exact hf
  exact key _ ht

end LanglandsTheory.Hecke

end
