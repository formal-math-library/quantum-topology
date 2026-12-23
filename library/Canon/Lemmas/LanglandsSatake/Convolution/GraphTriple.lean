import Canon.Lemmas.LanglandsSatake.Convolution.PairShear

/-!
# Descent to triples of lattices

The product of the lift of a module `A` on lattices to the graphs with an equivariant module `F` on
pairs of lattices is invariant under the jets.  So it descends to triples of lattices, along the map
`(Γ, (V, V')) ↦ (Γ Λ₀, (Γ V, Γ V'))`.  Forgetting the second lattice of a triple, by a direct image,
commutes with the descent, naturally in `A` and `F`.

## Main results

* `LanglandsSatake.isClosedTorsor_graphLocus`: the loop graphs are a torsor of the jets.
* `LanglandsSatake.isInvariantAlong_lift_pairs`: the products are invariant.
* `LanglandsSatake.nonempty_directImage_graphLatticeTriple_iso`: descent and the direct image.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open AlgebraicGeometry (ArcGroup JetAlgebra)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints smooth_graphAmbient smooth_prod
  MatrixRealisation.smooth_latticeAmbient DerivedCategory.kInjectiveDerivedCommShift

section Support

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The external product of a lift to the graphs and a module is supported on the locus of loop
graphs. -/
theorem isZeroOn_graphLocus_externalProduct {b N : ℕ} {Y : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom]
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (b + N) k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    IsZeroOn (((externalProduct (graphAmbient ρ b (b + N)) Y).obj
        ((graphLift ρ b (b + N)).obj A)).obj B)
      ((prod.fst : graphAmbient ρ b (b + N) ⨯ Y ⟶ _).left ⁻¹ᵁ
        (graphLocus ρ b (b + N)).compl) := by
  refine isZeroOn_externalProduct (T := Set.univ) (graphLocus ρ b (b + N)).isClosed isClosed_univ
    (fun V hV O hO => isZeroOn_of_isZero_restrictModules
      (isZero_restrictModules_graphLift ρ b (b + N) A) O
        fun p hp => Set.disjoint_left.1 hV (hO hp))
    (fun V hV O hO => ?_) _ (Set.disjoint_left.2 fun p hp hpE => hp hpE.1)
  have : O = ⊥ := le_bot_iff.1 fun p hp => (Set.disjoint_left.1 hV (hO hp) trivial).elim
  subst this
  exact ⟨fun _ _ => dSections_ext_nhds fun _ hp => hp.elim⟩

/-- The products of the lifts of modules on lattices and modules on pairs of lattices. -/
abbrev liftTimesPairs {C : Type*} [Category* C] (b c : ℕ)
    (L : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (F : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b))) :
    C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ pairAmbient ρ b)) :=
  Functor.prod' (L ⋙ graphLift ρ b c) F ⋙
    Functor.uncurry.obj (externalProduct (graphAmbient ρ b c) (pairAmbient ρ b))

/-- The map that forgets the first lattice of a pair, beside a fixed factor. -/
abbrev forgetFirstLattice (Z : Over (Spec (CommRingCat.of k))) (b : ℕ) :
    Z ⨯ pairAmbient ρ b ⟶ Z ⨯ ρ.latticeAmbient b k :=
  prod.map (𝟙 Z) prod.snd

end Support

section Invariance

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {b c : ℕ} [Algebra.Smooth k H]

/-- **The product of a lift and an equivariant module on pairs is equivariant.** -/
theorem isInvariantAlong_lift_pairs {A : SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient c k))} (hA : IsHolonomicDModule A)
    {F : SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b))}
    (hF : IsHolonomicDModule F) {d : ℕ}
    (hd : SmoothOfRelativeDimension d (affineJetScheme k H (2 * b)).hom) (hbc : b ≤ c)
    (h : IsInvariantAlong (pairJetAction ρ b) prod.fst F) :
    IsInvariantAlong (prod.map (rightJetAction ρ b c) (𝟙 (pairAmbient ρ b)))
      (actionShear (pairJetAction ρ b) prod.snd ≫ prod.map prod.fst (𝟙 _))
      (((externalProduct (graphAmbient ρ b c) (pairAmbient ρ b)).obj ((graphLift ρ b c).obj A)).obj
        F) := by
  have := JetAlgebra.smooth k H (2 * b)
  have hJ : smoothSeparated k (affineJetScheme k H (2 * b)) :=
    smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * b))
  have := hJ.1
  have hS := smoothSeparated_prod (smoothSeparated_graphAmbient ρ b c)
    (smoothSeparated_prod (smoothSeparated_latticeAmbient ρ b) (smoothSeparated_latticeAmbient ρ b))
  obtain ⟨e⟩ := nonempty_transferPullback_graphLift_rightJetAction_iso ρ hd hbc hJ hA
  let ψ : (graphAmbient ρ b c ⨯ affineJetScheme k H (2 * b)) ⨯ pairAmbient ρ b ⟶
    pairAmbient ρ b ⨯ affineJetScheme k H (2 * b) := prod.lift prod.snd (prod.fst ≫ prod.snd)
  obtain ⟨e'⟩ := nonempty_transferPullback_comp_iso_of_isInvariantAlong ψ _ _ hF.isQuasicoherent h
  refine isInvariantAlong_externalProduct_shear (rightJetAction ρ b c) prod.fst _ ?_
    (isHolonomicDModule_externalProduct hS.1 (isHolonomicDModule_graphLift ρ hA) hF).isQuasicoherent
    ⟨e⟩ ⟨?_⟩
  · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst]
  · exact (transferPullbackCongr (by
      rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd])).app F ≪≫ e' ≪≫
        (transferPullbackCongr (prod.lift_fst _ _)).app F

end Invariance

section Descent

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P₀ : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) (b N : ℕ)

include hG P₀ in
/-- **The locus of loop graphs is a torsor of the jets** over the lattices. -/
theorem isClosedTorsor_graphLocus [Algebra.Smooth k (JetAlgebra k H (2 * b))]
    (hZ : smoothSeparated k (graphAmbient ρ b (b + N)))
    (hB : smoothSeparated k (ρ.latticeAmbient (b + N) k)) :
    IsClosedTorsor (latticeHom ρ hZ hB) (graphLocus ρ b (b + N))
      ⟨(closure (ρ.loopClosedPoint (b + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩ (JetAlgebra k H (2 * b))
      (prodVarietyFst ⟨_, hZ⟩ (jetVariety k H b))
        (ObjectProperty.homMk (rightJetAction ρ b (b + N))) where
  exists_cover :=
    have ⟨γ, hf, ha, hγ, hcover⟩ := exists_graphTorsor hG P₀ ρ b N hZ hB
    ⟨_, _, _, γ, isPullback_pullbackVariety _ _, hf, ha, hγ, hcover⟩
  mem_iff x :=
    haveI := hG.1
    rightJetAction_mem_graphLocus_iff ρ (Nat.le_add_right b N) (jetVariety k H b).property x
  exists_isPullback := ⟨_, isPullback_prod_left _ _⟩
  exists_chart _ hp := exists_productChart_graphLocus hG P₀ ρ b N hZ hB (not_not.1 hp)
  notMem := latticeHom_notMem ρ b N hZ hB

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include hG in
/-- An invariant module on graphs and pairs has one inverse image along the jets moving the graph
and along the jets moving the pair. -/
theorem nonempty_holPull_pairs_iso [Algebra.Smooth k (JetAlgebra k H (2 * b))]
    (hZ : smoothSeparated k (graphAmbient ρ b (b + N)))
    (θ : prodVariety (prodVariety ⟨_, hZ⟩ (jetVariety k H b)) (latticePairs ρ b) ≅
      prodVariety (prodVariety ⟨_, hZ⟩ (jetVariety k H b)) (latticePairs ρ b))
    (hθ : θ.hom.hom = actionShear (pairJetAction ρ b)
      (prod.snd : graphAmbient ρ b (b + N) ⨯ affineJetScheme k H (2 * b) ⟶ _))
    {M : SheafOfModules.{u}
      (differentialOperatorSheaf (prodVariety ⟨_, hZ⟩ (latticePairs ρ b)).obj)}
    (hM : IsHolonomicDModule M)
    (h : IsInvariantAlong (prod.map (rightJetAction ρ b (b + N)) (𝟙 (pairAmbient ρ b)))
      (actionShear (pairJetAction ρ b) prod.snd ≫ prod.map prod.fst (𝟙 _)) M) :
    Nonempty ((P.holPull (prodVarietyMap (A := prodVariety ⟨_, hZ⟩ (jetVariety k H b))
        (B := ⟨_, hZ⟩) (ObjectProperty.homMk (rightJetAction ρ b (b + N))) (latticePairs ρ b))).obj
          ⟨_, holonomicComplexes_single _ hM⟩ ≅
      (P.holPull (θ.hom ≫ prodVarietyMap (prodVarietyFst _ _) (latticePairs ρ b))).obj
        ⟨_, holonomicComplexes_single _ hM⟩) := by
  let J := jetVariety k H b
  let d := jetsDimension k H (2 * b)
  have hd : SmoothOfRelativeDimension d (affineJetScheme k H (2 * b)).hom :=
    smoothOfRelativeDimension_jets hG (2 * b)
  have : Algebra.Smooth k H := hG.1
  let f : prodVariety ⟨_, hZ⟩ J ⟶ ⟨_, hZ⟩ := prodVarietyFst _ _
  let g : prodVariety ⟨_, hZ⟩ J ⟶ ⟨_, hZ⟩ := ObjectProperty.homMk (rightJetAction ρ b (b + N))
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
  have h₁ : SmoothOfRelativeDimension d (toSchemeHom (prodVarietyMap g (latticePairs ρ b))) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
      (isPullback_prodVarietyFst _ _ _ g) (smoothOfRelativeDimension_rightJetAction ρ b (b + N) d)
  have h₂ : SmoothOfRelativeDimension d
      (toSchemeHom (θ.hom ≫ prodVarietyMap f (latticePairs ρ b))) := by
    have : SmoothOfRelativeDimension d (toSchemeHom (prodVarietyMap f (latticePairs ρ b))) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
        (isPullback_prodVarietyFst _ _ _ f) (smoothOfRelativeDimension_prod_fst b d _)
    have : IsIso (toSchemeHom θ.hom) :=
      (((ObjectProperty.ι _) ⋙ Over.forget _).mapIso θ).isIso_hom
    have h : SmoothOfRelativeDimension (0 + d)
      (toSchemeHom θ.hom ≫ toSchemeHom (prodVarietyMap f (latticePairs ρ b))) := inferInstance
    rwa [zero_add] at h
  refine nonempty_holPull_iso_of_isInvariantAlong (P := P)
    (M := ⟨_, holonomicComplexes_single _ hM⟩) (Iso.refl _) hM
    (prodVarietyMap g (latticePairs ρ b)) (θ.hom ≫ prodVarietyMap f (latticePairs ρ b)) d ?_
  rw [← hθ] at h
  exact h

variable {C : Type*} [Category* C]
  (L : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (b + N) k)))
  (F : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
  (hL : ∀ x, IsHolonomicDModule (L.obj x)) (hF : ∀ x, IsHolonomicDModule (F.obj x))
  (hinv : ∀ x, IsInvariantAlong (pairJetAction ρ b) prod.fst (F.obj x))
  (h₀ : ∀ x, HasModuleImage (forgetFirstLattice ρ (graphAmbient ρ b (b + N)) b)
    ((liftTimesPairs ρ b (b + N) L F).obj x))

include hG P₀ I hL hF hinv h₀ in
/-- **Descent to triples of lattices commutes with the direct image** that forgets the second
lattice of a triple. -/
theorem nonempty_directImage_graphLatticeTriple_iso :
    (∀ x, HasModuleImage (forgetFirstLattice ρ (ρ.latticeAmbient (b + N) k) (b + N))
      ((imageCohomology (graphLatticeTriple ρ b (b + N)) (-(jetsDimension k H (2 * b) : ℤ))).obj
        ((liftTimesPairs ρ b (b + N) L F).obj x))) ∧
    Nonempty (liftTimesPairs ρ b (b + N) L F ⋙
        imageCohomology (graphLatticeTriple ρ b (b + N)) (-(jetsDimension k H (2 * b) : ℤ)) ⋙
          imageCohomology (forgetFirstLattice ρ (ρ.latticeAmbient (b + N) k) (b + N)) 0 ≅
      liftTimesPairs ρ b (b + N) L F ⋙
        imageCohomology (forgetFirstLattice ρ (graphAmbient ρ b (b + N)) b) 0 ⋙
          imageCohomology (graphPair ρ b (b + N)) (-(jetsDimension k H (2 * b) : ℤ))) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.smooth k H (2 * b)
  have := JetAlgebra.isDomain_of_smooth k H (2 * b)
  have hZ := smoothSeparated_graphAmbient ρ b (b + N)
  have hB := smoothSeparated_latticeAmbient ρ (b + N)
  obtain ⟨θ, hθ⟩ := exists_jetPairShear ρ hZ
  have : IsClosedImmersion (toSchemeHom (latticePairShear ρ hZ)) :=
    isClosedImmersion_latticePairShear ρ b (b + N)
  have : IsClosedImmersion (toSchemeHom (graphShear ρ hZ)) :=
    isClosedImmersion_graphShear ρ b (b + N)
  have hP : Smooth (graphAmbient ρ b (b + N) ⨯ pairAmbient ρ b).hom :=
    (prodVariety ⟨_, hZ⟩ (latticePairs ρ b)).property.1
  have hN (x : C) : IsHolonomicDModule ((liftTimesPairs ρ b (b + N) L F).obj x) :=
    have h := isHolonomicDModule_graphLift ρ (a := b) (hL x)
    isHolonomicDModule_externalProduct hP h (hF x)
  have hi (x : C) := nonempty_holPull_pairs_iso (P := P) hG ρ b N hZ θ hθ (hN x)
    (isInvariantAlong_lift_pairs ρ (hL x) (hF x) (smoothOfRelativeDimension_jets hG (2 * b))
      (Nat.le_add_right b N) (hinv x))
  exact nonempty_directImage_shear_descent_iso I (isClosedTorsor_graphLocus hG P₀ ρ b N hZ hB)
    (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * b)) (smoothOfRelativeDimension_jets hG (2 * b))
    (s := latticePairShear ρ hZ) (s' := graphShear ρ hZ)
    (ObjectProperty.hom_ext _ (prod.lift_fst _ _))
    (y := ObjectProperty.homMk prod.snd) (v := ObjectProperty.homMk prod.snd)
    (latticePairShear_mapSndVariety ρ hZ) θ (ObjectProperty.hom_ext _
      (by rw [ObjectProperty.FullSubcategory.comp_hom, hθ]; exact prod.lift_fst _ _))
    (map_rightJetAction_latticePairShear ρ hZ hθ) (liftTimesPairs ρ b (b + N) L F) hN
    (fun x => isZeroOn_graphLocus_externalProduct ρ (L.obj x) (F.obj x)) hi h₀
    (π := ObjectProperty.homMk (graphLatticeTriple ρ b (b + N)))
    (ObjectProperty.hom_ext _ ((prod.lift_map _ _ _ _).trans (congrArg _ (Category.comp_id _))))
    (π' := ObjectProperty.homMk (graphPair ρ b (b + N)))
    (ObjectProperty.hom_ext _ (graphShear_map_latticeHom ρ hZ hB))

end Descent

end LanglandsSatake
