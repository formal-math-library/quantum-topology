import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.BracketingOperations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationBaseChange
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleFirstMoves

/-!
# The pairs of steps at a point of three translations

The points of two steps met by the first moves at a point of three translations lie under
translation chains of two steps, read at a smaller algebra, compatibly with the translation point
of their sum.  So those moves are slot injective once the product of two steps is so at all such
points.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.exists_isMapOver_of_spaceEdge`: maps of chains under edges;
* `LanglandsTheory.UnitAssociative.isSlotInjective_firstPairs_of_translations`: the pairs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (IsMapOver)
open LanglandsTheory.Translations (stepsOperation isHecke_stepsOperation isHecke_outputPart
  translationsAt translationPoint translationChain translationHom partCocharacters)

namespace LanglandsTheory.UnitAssociative

/-- The operation of the first two of three steps convolved, at their output. -/
abbrev joinedOperation : FactorisationOperation.{u + 1} :=
  ⟨steps.{u + 1} 3, steps 2, stepsMap joinFirst surjective_joinFirst, (0 : Fin 2)⟩

/-- The operation of three steps with the last forgotten at the output. -/
abbrev spectatorOperation : FactorisationOperation.{u + 1} :=
  ⟨steps.{u + 1} 3, steps 1, stepsMap joinFirst surjective_joinFirst ≫
    selectSteps (fun _ : Fin 1 => (0 : Fin 2)) (Function.injective_of_subsingleton _), (0 : Fin 1)⟩

instance : Subsingleton (Label joinedOperation.{u}) :=
  inferInstanceAs (Subsingleton (Fin 1))

instance : Subsingleton (Label spectatorOperation.{u}) :=
  inferInstanceAs (Subsingleton (Fin 1))

/-- The whole of three steps over the first output of the left bracketing. -/
abbrev toJoined : stepsOperation.{u} 2 ⟶ joinedOperation :=
  ⟨𝟙 _, stepsMap (all 2) (surjective_all 1),
    (Category.id_comp _).trans (stepsMap_comp joinFirst surjective_joinFirst (all 2)
      (surjective_all 1)), rfl⟩

/-- The selection of the first two steps. -/
abbrev toPair : spectatorOperation.{u} ⟶ stepsOperation 1 :=
  ⟨selectSteps firstPair strictMono_firstPair.injective, 𝟙 _,
    ((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans
      (stepsMap_comp_selectSteps joinFirst surjective_joinFirst 0 firstPair strictMono_firstPair
        joinFirst_eq_zero_iff).symm, rfl⟩

/-- The restriction to the first output lies over the map of operations. -/
theorem mk₁_toJoined
    (g : partAtLevel FactorisationOperad.toFinPtd leftSteps.{u + 1} (i := 0) (l := 0) (j := 2)
        le_rfl (Fin.zero_le _) (0 : Fin 1) ⟶
      partAtLevel FactorisationOperad.toFinPtd leftSteps.{u + 1} (i := 0) (l := 0) (j := 1) le_rfl
        (Fin.zero_le _) (0 : Fin 2)) :
    ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps.{u + 1}).map g) =
      ComposableArrows.mk₁ toJoined.{u} := by
  refine ComposableArrows.ext₁ toOperation_leftSteps rfl (Operation.Hom.ext ?_ ?_)
  · change _ = (eqToHom toOperation_leftSteps.{u}).pre ≫ 𝟙 _ ≫ 𝟙 _
    rw [(operation_eqToHom _).1, Category.comp_id]
    exact ((leftSteps.{u + 1}).map_id 0).trans (Category.id_comp _).symm
  · change _ = (𝟙 _ ≫ stepsMap (all 2) (surjective_all 1)) ≫
      (eqToHom toOperation_leftSteps.{u}).post
    rw [(operation_eqToHom _).2, Category.id_comp]
    exact (Category.comp_id _).symm

/-- The lift along the forgotten step lies over the part at the kept output. -/
theorem mk₁_spectatorPart :
    ComposableArrows.mk₁ ((SubOperation.toOperation firstOutputSteps.{u}).map
        (dropLast (positionMap_spectatorSteps joinFirst surjective_joinFirst 0)
          (Fin.zero_le 1))) =
      ComposableArrows.mk₁ (spectatorPart.{u} joinFirst surjective_joinFirst 0) :=
  congrArg ComposableArrows.mk₁
    (Operation.Hom.ext ((firstOutputSteps.{u}).map_id (0 : Fin 3)) rfl)

/-- The restriction to the two steps lies over the selection. -/
theorem mk₁_toPair :
    ComposableArrows.mk₁ ((SubOperation.toOperation firstPairSteps.{u}).map
        (dropFirst (π := FactorisationOperad.toFinPtd) (σ := firstPairSteps) (0 : Fin 1)
          (le_refl (1 : Fin 3)))) =
      ComposableArrows.mk₁ toPair.{u} := by
  have hobj : (SubOperation.toOperation firstPairSteps.{u}).obj (partAtLevel
      FactorisationOperad.toFinPtd firstPairSteps.{u} (i := 0) (l := 0) (j := 2) le_rfl
        (Fin.zero_le _) (0 : Fin 1)) = spectatorOperation.{u} :=
    (congrArg (fun h => (⟨steps.{u + 1} 3, steps 1, h, (0 : Fin 1)⟩ :
      FactorisationOperation.{u + 1})) (stepsMap_comp_selectSteps joinFirst surjective_joinFirst 0
        firstPair strictMono_firstPair joinFirst_eq_zero_iff)).symm
  refine ComposableArrows.ext₁ hobj rfl (Operation.Hom.ext ?_ ?_)
  · change _ = (eqToHom hobj).pre ≫ selectSteps firstPair strictMono_firstPair.injective ≫ 𝟙 _
    rw [(operation_eqToHom _).1, Category.comp_id]
    exact (Category.id_comp _).symm
  · change _ = (𝟙 _ ≫ 𝟙 _) ≫ (eqToHom hobj).post
    rw [(operation_eqToHom _).2, Category.id_comp]
    exact ((firstPairSteps.{u}).map_id 2).trans (Category.id_comp _).symm

section Cocharacters

variable {Λ : Type*} [AddCommGroup Λ] (l : Fin 3 → (Λ →+ ℤ))

/-- The steps below the first output are the same before and after forgetting the last one. -/
theorem partCocharacters_spectatorPart :
    partCocharacters (spectatorPart.{u} joinFirst surjective_joinFirst 0) l =
      partCocharacters toJoined.{u} l := by
  funext b
  change Translations.stepsSum l (inputsOver (spectatorPart.{u} joinFirst _ 0) {b}) =
    Translations.stepsSum l (inputsOver toJoined.{u} {b})
  exact congrArg _ (Set.ext fun a => ⟨fun ⟨hk, a', hb, ha, hr⟩ => ⟨hk, a', hb, ha, hr⟩,
    fun ⟨hk, a', hb, ha, hr⟩ => ⟨hk, a', hb, ha, hr⟩⟩)

/-- The two steps. -/
theorem partCocharacters_toPair :
    partCocharacters toPair.{u} l = fun b : Fin 2 => l b.castSucc := by
  funext b
  change Translations.stepsSum l (inputsOver toPair.{u} {b}) = _
  rw [Translations.stepsSum, Finset.sum_eq_single (b.castSucc : Fin 3)]
  · exact if_pos ⟨rfl, b, rfl, (positionMap_selectSteps_eq_some.{u + 1} firstPair
      strictMono_firstPair.injective).2 rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  · exact fun a _ hne => if_neg fun ⟨_, z, hz, ha, _⟩ => by
      obtain rfl : z = b := hz
      exact hne ((positionMap_selectSteps_eq_some.{u + 1} firstPair
        strictMono_firstPair.injective).1 ha).symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Their sum at the output. -/
theorem partCocharacters_toPair_toOutputPart :
    partCocharacters (toPair.{u} ≫ Hecke.toOutputPart (stepsOperation 1)) l =
      fun _ => l 0 + l 1 := by
  funext z
  change Translations.stepsSum l
    (inputsOver (toPair.{u} ≫ Hecke.toOutputPart (stepsOperation 1)) {z}) = _
  have hmem : ∀ a : Fin 3, a ∈ inputsOver (toPair.{u} ≫ Hecke.toOutputPart (stepsOperation 1)) {z} ↔
      a ≠ 2 := fun a => by
    refine ⟨fun ⟨_, _, _, ha, _⟩ h => ?_, fun h => ⟨rfl, z, rfl, ?_, congrArg some
      (Subsingleton.elim (α := Fin 1) _ _)⟩⟩
    · obtain ⟨c, hc, -⟩ := FactorisationOperad.exists_of_comp_eq_some ha
      have := (positionMap_selectSteps_eq_some.{u + 1} firstPair
        strictMono_firstPair.injective (a := a) (b := c)).1 hc
      exact absurd (this.trans h) (Fin.castSucc_lt_last c).ne
    · obtain ⟨c, hc⟩ : ∃ c : Fin 2, c.castSucc = a := ⟨a.castPred h, Fin.castSucc_castPred a h⟩
      have hc' := (positionMap_selectSteps_eq_some.{u + 1} firstPair
        strictMono_firstPair.injective (a := a) (b := c)).2 hc
      exact (congrArg (Option.bind · _) hc').trans
        (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  classical
  rw [Translations.stepsSum, Fin.sum_univ_three]
  simp [hmem]

end Cocharacters

section Space

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **An edge over a constant algebra lies over its map of operations.** -/
theorem exists_isMapOver_of_spaceEdge {R : (DGAlgebra k) _⦋0⦌}
    {v w : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    {A B : RootedChainPoint.{u, u + 1} k H X} (hv : chainsOf v = ComposableArrows.mk₀ A)
    (hw : chainsOf w = ComposableArrows.mk₀ B) (e : SSet.Edge v w)
    (he : algebrasOf e.edge = (DGAlgebra k).σ 0 R) {σ τ : FactorisationOperation.{u + 1}}
    (o : σ ⟶ τ) (ho : operationsOf e.edge = ComposableArrows.mk₁ o) :
    ∃ f : A ⟶ B, chainsOf e.edge = ComposableArrows.mk₁ f ∧
      IsMapOver (RootedChainPoint.toBase k H X) o f := by
  obtain ⟨f, h, hf, hfm, hfo⟩ := exists_hom_of_spaceEdge hv hw e he
  have key := hfo.symm.trans ho
  have h₀ := congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 1 => c.obj 0) key
  have h₁ := congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 1 => c.obj 1) key
  refine ⟨f, hf, h₀, h₁, h, Prod.ext ?_ hfm⟩
  exact Functor.congr_hom key (homOfLE (Fin.zero_le (1 : Fin 2)))

end Space

section Pairs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The pairs of steps at a point of three translations.**  The convolution of two steps is slot
injective at the points met by the first moves once it is so at every point over chains of two
steps that lie, compatibly, under the translation chain of two steps and the translation point of
their sum over the smaller algebra. -/
theorem isSlotInjective_firstPairs_of_translations
    (hW : SSet.leftFibrations (lift (spaceOperations k H X) (spaceAlgebras k H X)))
    {R A : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {y : testScheme A ⟶ X} (φ : R ⟶ A)
    (hy : y = testHom φ ≫ x)
    (w : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart.{u} 1)).disc fun _ => x) : Type u)ˣ)
    (l : Λ →+ ℤ) (Q : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    {Y : RootedChainPoint.{u, u + 1} k H X} (hQ : chainsOf Q = ComposableArrows.mk₀ Y)
    (hY : Y.chain = translationsAt P (isHecke_stepsOperation 2) (imageUnit φ hy w) ![l, l, l])
    (q : ℤ)
    (hcore : ∀ (C Z : RootedChainPoint.{u, u + 1} k H X) (n : C ⟶ Z)
      (c z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (hc : (spaceOperations k H X).app _ c = ComposableArrows.mk₀
        ((SubOperation.toOperation pairSteps).obj (partAtLevel FactorisationOperad.toFinPtd _
          (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (0 : Fin 1))))
      (wc : SSet.Edge c z), chainsOf c = ComposableArrows.mk₀ C →
      chainsOf z = ComposableArrows.mk₀ Z → chainsOf wc.edge = ComposableArrows.mk₁ n →
      algebrasOf c = algebrasOf Q → algebrasOf wc.edge = (DGAlgebra k).σ 0 (algebrasOf Q) →
      IsMapOver (RootedChainPoint.toBase k H X) (Hecke.toOutputPart (stepsOperation 1)) n →
      ∀ (hC : C.chain.operation = stepsOperation 1)
        (hZ : Z.chain.operation = Hecke.outputPart (stepsOperation 1))
        (hA : A = C.chain.algebra) (hA' : A = Z.chain.algebra)
        (ψ : (translationChain P w ![l, l]).1 ⟶ C.chain)
        (ν : (translationPoint P w (l + l)).1 ⟶ Z.chain),
      ψ.operation = eqToHom hC.symm → ψ.map = φ ≫ eqToHom hA → ν.operation = eqToHom hZ.symm →
      ν.map = φ ≫ eqToHom hA' →
      translationHom P w ![l, l] (c := l + l) (Fin.sum_univ_two _) ≫ ν =
        ψ ≫ RootedChainPoint.Hom.chain n →
      ∀ i, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
        (0 : Fin 1) c hc).map (sectionAt F hF pairSteps))) i fun _ => q)
    (b₁ : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) (ρ₁ : SSet.Edge Q b₁)
    (g : partAtLevel FactorisationOperad.toFinPtd leftSteps (i := 0) (l := 0) (j := 2) le_rfl
        (Fin.zero_le _) (0 : Fin 1) ⟶
      partAtLevel FactorisationOperad.toFinPtd leftSteps (i := 0) (l := 0) (j := 1) le_rfl
        (Fin.zero_le _) (0 : Fin 2))
    (hρ₁ : (spaceOperations k H X).app _ ρ₁.edge =
      ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps).map g))
    (hρ₁β : (spaceAlgebras k H X).app _ ρ₁.edge =
      (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ Q))
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) (ρ : SSet.Edge a b₁)
    (hρ : (spaceOperations k H X).app _ ρ.edge =
      ComposableArrows.mk₁ ((SubOperation.toOperation firstOutputSteps).map
        (dropLast (positionMap_spectatorSteps joinFirst surjective_joinFirst 0) (Fin.zero_le 1))))
    (hρβ : (spaceAlgebras k H X).app _ ρ.edge =
      (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ a))
    (c : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hc : (spaceOperations k H X).app _ c = ComposableArrows.mk₀ ((SubOperation.toOperation
      pairSteps).obj (partAtLevel FactorisationOperad.toFinPtd _ (i := 0) (l := 0)
        (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (ρ' : SSet.Edge a c) (hρ' : (spaceOperations k H X).app _ ρ'.edge =
      ComposableArrows.mk₁ ((SubOperation.toOperation firstPairSteps).map
        (dropFirst (0 : Fin 1) (le_refl (1 : Fin 3)))))
    (hρ'β : (spaceAlgebras k H X).app _ ρ'.edge =
      (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ a)) (i) :
    IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
      (0 : Fin 1) c hc).map (sectionAt F hF pairSteps))) i fun _ => q := by
  have htgt : ∀ {v v' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
      (e : SSet.Edge v v') {S : (DGAlgebra k) _⦋0⦌},
      algebrasOf e.edge = (DGAlgebra k).σ 0 S → algebrasOf v' = S := fun {v v'} e {S} he => by
    rw [← e.tgt_eq]
    exact (SSet.δ_naturality_apply _ 0 e.edge).trans
      ((congrArg ((DGAlgebra k).δ 0) he).trans (SSet.δ_comp_σ_self_apply 0 _))
  have haQ : algebrasOf a = algebrasOf Q := (htgt ρ hρβ).symm.trans (htgt ρ₁ hρ₁β)
  have hcQ : algebrasOf c = algebrasOf Q := (htgt ρ' hρ'β).trans haQ
  let g₀ : partAtLevel FactorisationOperad.toFinPtd pairSteps.{u + 1} (i := 0) (l := 0)
      (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (0 : Fin 1) ⟶ endPart
        (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1}) (0 : Fin 1) :=
    pushHom (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1}) (0 : Fin 1)
  obtain ⟨z, wc, -, hwc, hwcβ⟩ := exists_restriction hW g₀ c hc
  replace hwcβ : algebrasOf wc.edge = (DGAlgebra k).σ 0 (algebrasOf Q) :=
    hwcβ.trans (congrArg ((DGAlgebra k).σ 0) hcQ)
  obtain ⟨B, hB, -, -⟩ := exists_chain_of_spacePoint b₁
  obtain ⟨S, hS, -, -⟩ := exists_chain_of_spacePoint a
  obtain ⟨C, hC, -, -⟩ := exists_chain_of_spacePoint c
  obtain ⟨Z, hZ, -, -⟩ := exists_chain_of_spacePoint z
  obtain ⟨r, -, hr⟩ := exists_isMapOver_of_spaceEdge hQ hB ρ₁ hρ₁β toJoined
    (hρ₁.trans (mk₁_toJoined g))
  obtain ⟨e, -, he⟩ := exists_isMapOver_of_spaceEdge hS hB ρ hρβ
    (spectatorPart joinFirst surjective_joinFirst 0) (hρ.trans mk₁_spectatorPart)
  obtain ⟨m, -, hm⟩ := exists_isMapOver_of_spaceEdge hS hC ρ' hρ'β toPair
    (hρ'.trans mk₁_toPair)
  obtain ⟨n, hn, hn'⟩ := exists_isMapOver_of_spaceEdge hC hZ wc hwcβ
    (Hecke.toOutputPart (stepsOperation 1)) (hwc.trans rfl)
  have hL : partCocharacters toPair.{u} ![l, l, l] = ![l, l] := by
    rw [partCocharacters_toPair]
    funext b
    fin_cases b <;> rfl
  obtain ⟨hC', hZ', hA, hA', ψ, ν, hψ₁, hψ₂, hν₁, hν₂, hcomm⟩ :=
    exists_translationRestrictions_backPart P φ hy (isHecke_stepsOperation 2) w
      (hσ := (rfl : (colour spectatorOperation.{u}).isHecke = true))
      (hτ := (rfl : (colour joinedOperation.{u}).isHecke = true))
      (isBijectivePart_spectatorPart joinFirst surjective_joinFirst 0)
      (partCocharacters_spectatorPart _) hL (c := l + l) (Fin.sum_univ_two _)
      (partCocharacters_toPair_toOutputPart _) hY n hr he hm hn'
  exact hcore C Z n c z hc wc hC hZ hn hcQ hwcβ hn' hC' hZ' hA hA' ψ ν hψ₁ hψ₂ hν₁ hν₂ hcomm i

end Pairs

end LanglandsTheory.UnitAssociative

end
