import Canon.Lemmas.LanglandsTheory.Family.KeepHornLift
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursFibration
import Canon.Lemmas.LanglandsSpectral.HK.HeckeOutputs

/-!
# Restriction to colours keeps coCartesian edges

Every global point over operations with colours as outputs is a kept colour point, and the loops
of negation on the curve only see outputs in the module.  So horns of half-twisted colours lift to
horns of the automorphic family, and restriction to colours carries coCartesian edges of the
automorphic family to locally coCartesian edges of its local part.

## Main results

* `LanglandsTheory.exists_keptColourDgPoints_eq`: global points over colour outputs are kept.
* `LanglandsTheory.isLocallyCoCartesianEdge_keepColours`: the statement on edges.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The chain on discs of a point lies over the operation of a colour. -/
theorem colourChain_operation_eq :
    RootedColourChain.toPoint k H X ⋙ RootedChainPoint.toChain k H X ⋙
        ChainPoint.toOperation =
      RootedColourChain.toOperation k H X ⋙ ColourOperation.toFactorisation.{u + 1} := by
  refine CategoryTheory.Functor.ext (fun B => B.operation_eq) fun B C f => ?_
  have h := RootedColourChain.Hom.operation_eq f
  exact (by simp; rfl : (RootedColourChain.toPoint k H X ⋙ RootedChainPoint.toChain k H X ⋙
      ChainPoint.toOperation).map f = eqToHom B.operation_eq ≫ (eqToHom B.operation_eq.symm ≫
    ChainPoint.Hom.operation (RootedChainPoint.Hom.chain (RootedColourChain.Hom.point f)) ≫
      eqToHom C.operation_eq) ≫ eqToHom C.operation_eq.symm).trans
    (congrArg (fun g => eqToHom B.operation_eq ≫ g ≫ eqToHom C.operation_eq.symm) h)

variable {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- An operation with a colour as output is its colour operation. -/
theorem colourOperation_whole_injective {τ τ' : ColourOperation.{u + 1}}
    (h : τ.whole = τ'.whole) : τ = τ' := by
  obtain ⟨s, t, f, r⟩ := τ
  obtain ⟨s', t', f', r'⟩ := τ'
  change Operation.mk s t f _ = Operation.mk s' t' f' _ at h
  obtain ⟨rfl, rfl, h₁, h₂⟩ := (Operation.mk.injEq ..).mp h
  obtain rfl := eq_of_heq h₁
  obtain rfl :=
    (HeckeActionOperad.algebraEmbedding.strictMono _).injective (eq_of_heq h₂)
  rfl

/-- A chain over operations with colours as outputs consists of chains on discs. -/
theorem exists_colourChains {n : ℕ} (c : ComposableArrows (HeckeChain χ hχ) n)
    (τ : ComposableArrows ColourOperation.{u + 1} n)
    (h : c ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _ =
      τ ⋙ KeptOperation.toWhole _) :
    ∃ G : ComposableArrows (RootedColourChain.{u, u + 1} k H X) n,
      G ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight = c ∧
      G ⋙ RootedColourChain.toOperation k H X = τ := by
  have hB : ∀ i, ∃ B, (Collage.right (Sum.inl B) : HeckeChain χ hχ) = c.obj i := fun i => by
    have hi : ((HeckeChain.toBase χ hχ).obj (c.obj i)).1 = (τ.obj i).whole :=
      Functor.congr_obj h i
    generalize c.obj i = x at hi ⊢
    rcases x with A | B | s
    · exact ((isEmpty_colour_to_module (τ.obj i) A.chain.operation).false
        (eqToHom hi.symm)).elim
    · exact ⟨B, rfl⟩
    · exact ((isEmpty_colour_to_scalar (τ.obj i) s.1).false (eqToHom hi.symm)).elim
  choose B hB using hB
  let F : RootedColourChain.{u, u + 1} k H X ⥤ HeckeChain χ hχ :=
    CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight
  have : (Collage.inclRight (P := partMaps χ hχ)).Faithful := ⟨fun {_ _} _ _ e => e⟩
  have : (Collage.inclRight (P := partMaps χ hχ)).Full := ⟨fun {_ _} f => ⟨f, rfl⟩⟩
  have : (CategoryTheory.Sum.inl_ (RootedColourChain.{u, u + 1} k H X) (ScalarPoint.{u} k)).Full :=
    ⟨fun f => ⟨f.down, rfl⟩⟩
  have : (CategoryTheory.Sum.inl_ (RootedColourChain.{u, u + 1} k H X)
      (ScalarPoint.{u} k)).Faithful := ⟨fun {_ _} _ _ e => congrArg ULift.down e⟩
  have : F.Full := Functor.Full.comp _ _
  have : F.Faithful := Functor.Faithful.comp _ _
  let e : ∀ i, F.obj (B i) ≅ c.obj i := fun i => eqToIso (hB i)
  let G : ComposableArrows (RootedColourChain.{u, u + 1} k H X) n :=
    { obj := B
      map := fun f => F.preimage ((e _).hom ≫ c.map f ≫ (e _).inv)
      map_id := fun i => F.map_injective (by simp)
      map_comp := fun f g => F.map_injective (by simp) }
  have hG : G ⋙ F = c :=
    CategoryTheory.Functor.ext hB fun i j f => by
      change F.map (F.preimage _) = _
      rw [Functor.map_preimage]
      rfl
  refine ⟨G, hG, ?_⟩
  have : (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}).Faithful :=
    ⟨fun {_ _} _ _ e => e⟩
  refine nerveMap_app_injective (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1})
    (fun _ _ e => colourOperation_whole_injective e) (op ⦋n⦌) ?_
  refine Eq.trans ?_ h
  rw [← hG]
  rfl

/-- **A global point over operations with colours as outputs is a kept colour point.** -/
theorem exists_keptColour_eq {d : SimplexCategoryᵒᵖ}
    (z : (globalAutomorphicPoints χ hχ).left.obj d)
    (τ : ComposableArrows ColourOperation.{u + 1} d.unop.len)
    (h : (globalAutomorphicPoints.toOperation χ hχ).app d z = τ ⋙ KeptOperation.toWhole _) :
    ∃ x, (globalAutomorphicPoints.keptColour χ hχ).app d x = z := by
  have hc : reducedHeckeChains.app d ((globalAutomorphicPoints χ hχ).hom.app d z) =
      (globalAutomorphicPoints.toChains χ hχ).app d z ⋙ HeckeChain.toBase χ hχ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d) z
  obtain ⟨G, hG, rfl⟩ := exists_colourChains χ hχ _ τ
    ((congrArg (fun T : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
      T ⋙ CategoryTheory.Prod.fst _ _) hc).symm.trans h)
  let a := ((globalAutomorphicPoints χ hχ).hom.app d z).2
  have halg : reducedChains.app d
      ((G ⋙ RootedColourChain.toOperation k H X ⋙ ColourOperation.toFactorisation, a) :
        (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k).obj d) =
      G ⋙ RootedColourChain.toPoint k H X ⋙ RootedChainPoint.toBase k H X := by
    have ha : (animatedAlgebras.reducedPiZero k).app d a =
        G ⋙ RootedColourChain.toPoint k H X ⋙ RootedChainPoint.toChain k H X ⋙
          ChainPoint.toAlgebra := by
      refine (congrArg (fun T : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
        T ⋙ CategoryTheory.Prod.snd _ _) hc).trans ?_
      rw [← hG]
      rfl
    exact congrArg₂ (fun (o : ComposableArrows FactorisationOperation.{u + 1} d.unop.len)
      (b : ComposableArrows (CommAlgCat.{u} k) d.unop.len) => o.prod' b)
      (congrArg (G ⋙ ·) colourChain_operation_eq).symm ha
  obtain ⟨x', hx'₁, hx'₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (reducedChains (k := k))
      (nerveMap (RootedChainPoint.toBase k H X))) _ (G ⋙ RootedColourChain.toPoint k H X) halg
  obtain ⟨x, hx₁, hx₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)) (G ⋙ RootedColourChain.toOperation k H X) x'
    (congrArg Prod.fst hx'₁).symm
  refine ⟨x, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Prod.ext ?_ ?_) ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (globalAutomorphicPoints.keptColour_toOperation χ hχ) d) x).trans ?_
    exact (congrArg (fun T : ComposableArrows ColourOperation.{u + 1} _ =>
      T ⋙ KeptOperation.toWhole _) hx₁).trans h.symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (globalAutomorphicPoints.keptColour_toAlgebras χ hχ) d) x).trans ?_
    exact (congrArg ((automorphicPoints.toAlgebras k H X).app d) hx₂).trans
      (congrArg Prod.snd hx'₁)
  · have hs : globalAutomorphicPoints.keptColour χ hχ ≫
        globalAutomorphicPoints.toChains χ hχ =
          keptColourChains k H X ≫
            nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) :=
      pullback.lift_snd _ _ _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hs d) x).trans ?_
    refine (congrArg (fun T : ComposableArrows (RootedColourChain.{u, u + 1} k H X) _ =>
      T ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) ?_).trans hG
    have key : ∀ (τ' : ComposableArrows ColourOperation.{u + 1} d.unop.len)
        (c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) d.unop.len)
        (e : c ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toOperation =
          τ' ⋙ ColourOperation.toFactorisation),
        τ' = G ⋙ RootedColourChain.toOperation k H X → c = G ⋙ RootedColourChain.toPoint k H X →
          RootedColourChain.ofChains τ' c e = G := by
      rintro _ _ e rfl rfl
      rfl
    exact key _ _ (keptColourChains_compat k H X d x) hx₁
      ((congrArg ((automorphicPoints.toChains k H X).app d) hx₂).trans hx'₂)

variable [CharZero k]

omit [CharZero k] in
/-- **A global dg point over operations with colours as outputs is a kept one.** -/
theorem exists_keptColourDgPoints_eq (d : SimplexCategoryᵒᵖ)
    (w : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)).obj d)
    (τ : ComposableArrows ColourOperation.{u + 1} d.unop.len)
    (h : (globalOperations χ hχ).app d w = τ ⋙ KeptOperation.toWhole _) :
    ∃ a, (keptColourDgPoints χ hχ).app d a = w := by
  obtain ⟨x, hx⟩ := exists_keptColour_eq χ hχ _ τ h
  let R := (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app d w
  have hR := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (globalAutomorphicPoints.keptColour_toAlgebras χ hχ) d) x).symm.trans
    ((congrArg ((globalAutomorphicPoints.toAlgebras χ hχ).app d) hx).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := globalAutomorphicPoints.toAlgebras χ hχ) (g := toAnimated k)) d) w))
  obtain ⟨y, hy₁, hy₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (automorphicPoints.toAlgebras k H X) (toAnimated k)) _ R hR
  have hop := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (ColourOperation.toFactorisation.{u + 1}))
    (g := automorphicPoints.toOperation k H X)) d) x
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback
      (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X))
    ((pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)).app d x) y
    (hop.trans (congrArg ((automorphicPoints.toOperation k H X).app d) hy₁).symm)
  let j := pullback.lift (pullback.fst (nerveMap (KeptOperation.toKept
      HeckeActionOperad.algebraEmbedding.{u + 1})) _)
    (pullback.snd _ (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) ≫ pullback.fst _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have h₁ : keptColourDgPoints χ hχ ≫ pullback.fst _ _ =
      j ≫ globalAutomorphicPoints.keptColour χ hχ := pullback.lift_fst _ _ _
  have h₂ : keptColourDgPoints χ hχ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  refine ⟨a, app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) a).trans ?_
    refine (congrArg ((globalAutomorphicPoints.keptColour χ hχ).app d)
      (?_ : j.app d a = x)).trans hx
    have j₁ : j ≫ pullback.fst _ _ = _ := pullback.lift_fst _ _ _
    have j₂ : j ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
    exact app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app j₁ d) a).trans ha₁)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app j₂ d) a).trans
        ((congrArg ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app d)
          ha₂).trans hy₁))
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) a).trans ?_
    exact (congrArg ((pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app d)
      ha₂).trans hy₂

omit [CharZero k] in
/-- The parts under a loop of negation on the curve have the module as output. -/
theorem not_isKept_of_isGlobalNegationLoop {n : ℕ}
    {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
    (a : (partPoints (globalOperations χ hχ) σ) _⦋1⦌)
    (ha : IsGlobalNegationLoop χ hχ ((pullback.snd (nerveMap (SubOperation.toOperation σ))
      (globalOperations χ hχ)).app _ a)) (i : Fin 2) :
    ¬ IsKept HeckeActionOperad.algebraEmbedding.{u + 1}
      (partAt (globalOperations χ hχ) σ a i) := by
  obtain ⟨-, -, A, f, -, hf⟩ := ha
  rintro ⟨b, hb⟩
  let w := (pullback.snd (nerveMap (SubOperation.toOperation σ))
    (globalOperations χ hχ)).app (op ⦋1⦌) a
  let z := (pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app (op ⦋1⦌) w
  have h₁ : (SubOperation.toOperation σ).obj (partAt (globalOperations χ hχ) σ a i) =
      ((globalOperations χ hχ).app _ w).obj i :=
    congrArg (fun T : ComposableArrows HeckeOperation.{u} 1 => T.obj i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation σ)) (g := globalOperations χ hχ)) (op ⦋1⦌)) a)
  have h₂ : ((globalOperations χ hχ).app _ w).obj i =
      ((HeckeChain.toBase χ hχ).obj
        (((globalAutomorphicPoints.toChains χ hχ).app _ z).obj i)).1 := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) (op ⦋1⦌)) z
    exact congrArg (fun T : ComposableArrows (HeckeOperationWithAlgebra k) 1 => (T.obj i).1) this
  have h₃ : ((globalAutomorphicPoints.toChains χ hχ).app _ z).obj i =
      (Collage.left A : HeckeChain χ hχ) := by
    refine (congrArg (fun T : ComposableArrows (HeckeChain χ hχ) 1 => T.obj i) hf).trans ?_
    fin_cases i <;> rfl
  have h : (SubOperation.toOperation σ).obj (partAt (globalOperations χ hχ) σ a i) =
      A.chain.operation.toOperationObj :=
    h₁.trans (h₂.trans (congrArg (fun c => ((HeckeChain.toBase χ hχ).obj c).1) h₃))
  generalize partAt (globalOperations χ hχ) σ a i = y at h b hb
  let τ : ColourOperation.{u + 1} :=
    ⟨σ.obj y.first, σ.obj y.last, σ.map (homOfLE (y.first_le.trans y.le_last)), b⟩
  have hτ : τ.whole = (SubOperation.toOperation σ).obj y :=
    congrArg (Operation.mk _ _ (σ.map (homOfLE (y.first_le.trans y.le_last)))) hb
  exact (isEmpty_colour_to_module τ A.chain.operation).false (eqToHom (hτ.trans h))

omit [CharZero k] in
/-- Half-twisting on the curve only depends on the values off the colours. -/
theorem isHalfTwistedOnCurve_of_agreesOffKept {x y : (globalHeckeSheaves χ hχ) _⦋0⦌}
    (h : AgreesOffKept HeckeActionOperad.algebraEmbedding.{u + 1} (moduleFamilyProj k) x y)
    (hy : IsHalfTwistedOnCurve χ hχ y) : IsHalfTwistedOnCurve χ hχ x := by
  obtain ⟨σ, s⟩ := x
  obtain ⟨σ', s'⟩ := y
  obtain ⟨hσ, hs⟩ := h
  change σ = σ' at hσ
  subst hσ
  change ∀ e : (partPoints (globalOperations χ hχ) σ) _⦋1⦌, _
  intro e hq hr
  have hk := not_isKept_of_isGlobalNegationLoop χ hχ e hr
  have e₁ : s.1.app _ e = s'.1.app _ e := hs _ e hk
  have e₀ : s.1.app _ ((partPoints (globalOperations χ hχ) σ).δ 1 e) =
      s'.1.app _ ((partPoints (globalOperations χ hχ) σ).δ 1 e) := by
    refine hs _ _ fun j => ?_
    exact (partAt_map (globalOperations χ hχ) σ (SimplexCategory.δ 1).op e j).symm ▸ hk _
  have hy' := hy e hq hr
  change Prestack.IsNegationEdge _ (s'.1.app _ _) (s'.1.app _ e) at hy'
  change Prestack.IsNegationEdge _ (s.1.app _ _) (s.1.app _ e)
  rwa [e₀, e₁]

/-- **Restriction to colours carries coCartesian edges of the automorphic family to locally
coCartesian edges of its local part.** -/
theorem isLocallyCoCartesianEdge_keepColours
    (e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌)
    (he : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e) :
    IsLocallyCoCartesianEdge (automorphicFamily.proj k H X)
      ((globalAutomorphicFamily.keepColours χ hχ).app _ e) := by
  have := mono_keptColourDgPoints χ hχ
  refine isLocallyCoCartesianEdge_of_fillsHornsOverEdge ?_
  exact fillsHornsOverEdge_keep HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
    (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (exists_keptColourDgPoints_eq χ hχ) (globalAutomorphicFamily.keepColours χ hχ)
    (Subcomplex.lift_ι _ _)
    (fun x y hy hx hxy => ⟨isHalfTwistedOnCurve_of_agreesOffKept χ hχ hxy hy.1, hx⟩)
    he.fillsHornsOverEdge

end LanglandsTheory
