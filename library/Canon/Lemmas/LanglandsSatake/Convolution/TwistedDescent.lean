import Canon.Lemmas.LanglandsSatake.Convolution.GraphPairDescent
import Canon.Lemmas.LanglandsSatake.Fibre.ProductMember

/-!
# The twisted exterior product descends from the torsor

The twisted exterior product `A ⊠~ B` of a module `A` on the affine Grassmannian and an equivariant
module `B` on it is the module on the twisted product whose inverse image to the torsor times the
Grassmannian is `p^* A ⊠ B`, for `p` the projection of the torsor. In windows of lattices the torsor
is the locus of loop graphs, `p^* A` is the lift of `A` to the graphs, and `A ⊠~ B` is defined as
the lowest cohomology of the direct image of `p^* A ⊠ B`. Here the description by inverse images is
proved: the sections of the inverse image of `A ⊠~ B` with support on the locus are `p^* A ⊠ B`, and
`A ⊠~ B` is the only holonomic module with this property among those supported on the closure of the
image of the locus.

## Main results

* `LanglandsSatake.isHolonomicDModule_twistedProduct_and_isZeroOn`: `A ⊠~ B` is holonomic and
  supported on the closure of the image of the locus.
* `LanglandsSatake.nonempty_pairLift_twistedProduct_iso`: the inverse image of `A ⊠~ B` to the pairs
  of a graph and a lattice is `p^* A ⊠ B`.
* `LanglandsSatake.nonempty_iso_twistedProduct_of_pairLift`: it is the only such module.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints smooth_graphAmbient smooth_prod
  quasiCompact_torsorProduct

/-- A descended module and its lift, read at equal spaces. -/
theorem nonempty_lowest_sections_iso_congr {k : Type u} [Field k] [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {Z Z' B B' : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth Z'.hom] [Smooth B.hom]
    [Smooth B'.hom] [QuasiCompact Z.hom] [QuasiCompact Z'.hom] {π : Z ⟶ B} {E : Closeds Z.left}
    {T : SheafOfModules.{u} (differentialOperatorSheaf Z)} {n : ℤ}
    (e : (derivedSupportedSections E (differentialOperatorSheaf Z)).obj ((shriekPullback π).obj
      ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj ((directImage π).obj
        ((singleFunctor _ 0).obj T))))) ≅ (singleFunctor _ n).obj T)
    (hZ : Z = Z') (hB : B = B') {π' : Z' ⟶ B'} (hπ : π ≍ π') {E' : Closeds Z'.left} (hE : E ≍ E')
    {T' : SheafOfModules.{u} (differentialOperatorSheaf Z')} (hT : T ≍ T')
    {D : SheafOfModules.{u} (differentialOperatorSheaf Z') ⥤
      SheafOfModules.{u} (differentialOperatorSheaf B')}
    (hD : D = singleFunctor _ 0 ⋙ directImage π' ⋙ homologyFunctor _ n)
    {K : SheafOfModules.{u} (differentialOperatorSheaf B')} (hK : K = D.obj T') :
    Nonempty ((homologyFunctor _ n).obj ((derivedSupportedSections E' (differentialOperatorSheaf
      Z')).obj ((shriekPullback π').obj ((singleFunctor _ 0).obj K))) ≅ T') := by
  subst hZ hB hK hD
  cases hπ
  cases hE
  cases hT
  exact ⟨(homologyFunctor _ _).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso _ _).app T⟩

/-- The direct image of a module with twisted charts is in degrees at least `-d`. -/
theorem HasTwistedCharts.isGE_directImage {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {S T X : SmoothVariety k}
    [Smooth S.obj.hom] [Smooth T.obj.hom] {π : S ⟶ T} {J : SmoothVariety k} {d : ℕ}
    [SmoothOfRelativeDimension d J.obj.hom]
    {E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} {R}
    (h : HasTwistedCharts π J d E N R)
    (hE : IsHolonomicDModule E) (hN : IsHolonomicDModule N) :
    ((directImage π.hom).obj ((singleFunctor _ 0).obj E)).IsGE (-(d : ℤ)) :=
  h.isGE_push I hE hN

/-- A bound on a direct image, read at equal spaces. -/
theorem isGE_directImage_congr {k : Type u} [Field k] [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {Z Z' B B' : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth Z'.hom] [Smooth B.hom]
    [Smooth B'.hom] {π : Z ⟶ B} {T : SheafOfModules.{u} (differentialOperatorSheaf Z)} {n : ℤ}
    (h : ((directImage π).obj ((singleFunctor _ 0).obj T)).IsGE n) (hZ : Z = Z') (hB : B = B')
    {π' : Z' ⟶ B'} (hπ : π ≍ π') {T' : SheafOfModules.{u} (differentialOperatorSheaf Z')}
    (hT : T ≍ T') : ((directImage π').obj ((singleFunctor _ 0).obj T')).IsGE n := by
  subst hZ hB
  cases hπ
  cases hT
  exact h

/-- Modules with one lift, read at equal spaces. -/
theorem nonempty_sectionsLift_iso_congr {k : Type u} [Field k] [CharZero k]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {Z B : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth B.hom] [QuasiCompact Z.hom]
    {π : Z ⟶ B} {E : Closeds Z.left} {d : ℕ}
    {C C' : SheafOfModules.{u} (differentialOperatorSheaf B)}
    {T : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (e : Nonempty ((homologyFunctor _ (-(d : ℤ))).obj ((derivedSupportedSections E
      (differentialOperatorSheaf Z)).obj ((shriekPullback π).obj ((singleFunctor _ 0).obj C))) ≅ T))
    (e' : Nonempty ((homologyFunctor _ (-(d : ℤ))).obj ((derivedSupportedSections E
      (differentialOperatorSheaf Z)).obj ((shriekPullback π).obj ((singleFunctor _ 0).obj C'))) ≅
        T))
    {Z₁ B₁ : SmoothVariety k} (hZ : Z = Z₁.obj) (hB : B = B₁.obj) {π₁ : Z₁ ⟶ B₁} (hπ : π ≍ π₁.hom)
    {E₁ : Closeds Z₁.obj.left} (hE : E ≍ E₁)
    {C₁ C₁' : SheafOfModules.{u} (differentialOperatorSheaf B₁.obj)} (hC : C ≍ C₁)
    (hC' : C' ≍ C₁') :
    Nonempty ((sectionsLift E₁ d π₁).obj C₁ ≅ (sectionsLift E₁ d π₁).obj C₁') := by
  subst hZ hB
  cases hπ
  cases hE
  cases hC
  cases hC'
  exact e.elim fun e => e'.map fun e' => e ≪≫ e'.symm

/-- The descended module is holonomic and vanishes on the opens over which the module does. -/
theorem isHolonomicDModule_and_isZeroOn_of_eq_descent {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {Z B : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth B.hom] (hZ : smoothSeparated k Z)
    (hB : smoothSeparated k B) {π : Z ⟶ B} {T : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hT : IsHolonomicDModule T) {W : B.left.Opens} (hW : IsZeroOn T (π.left ⁻¹ᵁ W)) {n : ℤ}
    {D : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf B)}
    (hD : D = singleFunctor _ 0 ⋙ directImage π ⋙ homologyFunctor _ n)
    {C : SheafOfModules.{u} (differentialOperatorSheaf B)} (hC : C = D.obj T) :
    IsHolonomicDModule C ∧ IsZeroOn C W := by
  subst hD hC
  exact ⟨isHolonomicDModule_homology_directImage_single hZ hB π hT n,
    isZeroOn_homology_directImage_single hZ hB π hT hW n⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {a N : ℕ}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The descent along the map to pairs of lattices. -/
theorem pairDescent_eq :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    pairDescent ρ a (a + N) = singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
        (torsorProduct ρ a (a + N)))) 0 ⋙ directImage (graphPair ρ a (a + N)) ⋙
      homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ (a + N))))
        (-(jetsDimension k H (2 * a) : ℤ)) :=
  rfl

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The external product of a lift to the graphs and a module is supported on the locus of loop
graphs. -/
theorem isZeroOn_externalProduct_graphLift_compl
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))) :
    IsZeroOn (((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
        ((graphLift ρ a (a + N)).obj A)).obj B)
      ((prod.fst : graphAmbient ρ a (a + N) ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹ᵁ
        (graphLocus ρ a (a + N)).compl) := by
  refine isZeroOn_externalProduct (T := Set.univ) (graphLocus ρ a (a + N)).isClosed isClosed_univ
    (fun V hV O hO => isZeroOn_of_isZero_restrictModules
      (isZero_restrictModules_graphLift ρ a (a + N) A) O
        fun p hp => Set.disjoint_left.1 hV (hO hp))
    (fun V hV O hO => ?_) _ (Set.disjoint_left.2 fun p hp hpE => hp hpE.1)
  have : O = ⊥ := le_bot_iff.1 fun p hp => (Set.disjoint_left.1 hV (hO hp) trivial).elim
  subst this
  exact ⟨fun _ _ => dSections_ext_nhds fun _ hp => hp.elim⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **The twisted exterior product is holonomic** and supported on the closure of the pairs of
lattices `(Γ Λ₀, Γ ∘ V)` for `Γ` in the locus of loop graphs. -/
theorem isHolonomicDModule_twistedProduct_and_isZeroOn
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B) :
    IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj A).obj B) ∧
      IsZeroOn (((twistedProduct ρ a (a + N)).obj A).obj B)
        ⟨(closure ((graphPair ρ a (a + N)).left ''
          {p | (prod.fst : torsorProduct ρ a (a + N) ⟶ _).left p ∈ graphLocus ρ a (a + N)}))ᶜ,
            isClosed_closure.isOpen_compl⟩ := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have hT : IsHolonomicDModule (((externalProduct (graphAmbient ρ a (a + N))
      (ρ.latticeAmbient a k)).obj ((graphLift ρ a (a + N)).obj A)).obj B) :=
    isHolonomicDModule_externalProduct inferInstance (isHolonomicDModule_graphLift ρ hA) hB
  refine isHolonomicDModule_and_isZeroOn_of_eq_descent
    (smoothSeparated_prod (smoothSeparated_graphAmbient ρ a (a + N))
      (smoothSeparated_latticeAmbient ρ a))
    (smoothSeparated_prod (smoothSeparated_latticeAmbient ρ (a + N))
      (smoothSeparated_latticeAmbient ρ (a + N))) hT ?_ (pairDescent_eq ρ) rfl
  exact fun O hO => isZeroOn_externalProduct_graphLift_compl ρ A B O fun p hp hpE =>
    hO hp (subset_closure ⟨p, hpE, rfl⟩)

section Lowest

variable [∀ Y : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

include hG P in
/-- The lowest cohomology of the direct image of `p^* A ⊠ B` lifts to `p^* A ⊠ B`. -/
theorem nonempty_pairLift_lowest_iso
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    (hA₀ : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B)
    (hinv : IsInvariantAlong (ρ.ambientAction a)
      (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B)
    {D : SheafOfModules.{u} (differentialOperatorSheaf (torsorProduct ρ a (a + N))) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ (a + N)))}
    (hD : D = singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
        (torsorProduct ρ a (a + N)))) 0 ⋙ directImage (graphPair ρ a (a + N)) ⋙
      homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ (a + N))))
        (-(jetsDimension k H (2 * a) : ℤ)))
    {C : SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ (a + N)))}
    (hC : C = D.obj (((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
      ((graphLift ρ a (a + N)).obj A)).obj B)) :
    Nonempty ((homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf
        (torsorProduct ρ a (a + N)))) (-(jetsDimension k H (2 * a) : ℤ))).obj
        ((derivedSupportedSections ((graphLocus ρ a (a + N)).preimage
            (prod.fst : torsorProduct ρ a (a + N) ⟶ _).left.continuous)
              (differentialOperatorSheaf (torsorProduct ρ a (a + N)))).obj
          ((shriekPullback (graphPair ρ a (a + N))).obj
            ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
              (pairAmbient ρ (a + N)))) 0).obj C))) ≅
      ((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
        ((graphLift ρ a (a + N)).obj A)).obj B) := by
  have hP : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * a)
  let L := (graphLift ρ a (a + N)).obj A
  let T := ((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj L).obj B
  have hT : IsHolonomicDModule T :=
    isHolonomicDModule_externalProduct inferInstance (isHolonomicDModule_graphLift ρ hA) hB
  have hd : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      (affineJetScheme k H (2 * a)).hom := smoothOfRelativeDimension_jets hG (2 * a)
  have hJ : smoothSeparated k (affineJetScheme k H (2 * a)) := (jetVariety k H a).property
  have : Smooth (affineJetScheme k H (2 * a)).hom := hJ.1
  have hT₀ := isZeroOn_externalProduct_graphLift_compl ρ A B
  have hlow := (hasTwistedCharts_externalProduct ρ hG P I hA hA₀ hB hinv).isGE_directImage I hT
    (isHolonomicDModule_externalProduct inferInstance hA hB)
  have hsh : (shearHom (prod.snd : graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a) ⟶ _)
      (fun j => ρ.jetMatrix j a) (fun j => ρ.jetMatrix_rightInverse j a) ≫
        prod.map prod.fst (𝟙 _)) ≫ prod.fst = prod.fst ≫ prod.fst := by
    rw [Category.assoc, prod.map_fst, shearHom_jet_fst_assoc]
  have hT₁ := isInvariantAlong_externalProduct_shear (rightJetAction ρ a (a + N)) prod.fst
    (shearHom (prod.snd : graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a) ⟶ _)
          (fun j => ρ.jetMatrix j a) (fun j => ρ.jetMatrix_rightInverse j a) ≫
        prod.map prod.fst (𝟙 _)) hsh hT.1.1
      (nonempty_transferPullback_graphLift_rightJetAction_iso ρ hd (Nat.le_add_right a N) hJ hA) (by
        have e := nonempty_transferPullback_shearHom_iso ρ
          (prod.snd : graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a) ⟶ _) hB.1.1 hinv
        rwa [Category.assoc, prod.map_snd, Category.comp_id])
  obtain ⟨e⟩ := nonempty_supportedSections_graphPair_lowest_iso hG P ρ a N I
    (smoothSeparated_graphAmbient ρ a (a + N)) (smoothSeparated_latticeAmbient ρ (a + N))
    (ObjectProperty.homMk (graphPair ρ a (a + N))) rfl hT hT₀ hT₁ (by
      refine isGE_directImage_congr hlow ?_ ?_ ?_ ?_
      · exact rfl
      · exact rfl
      · exact HEq.rfl
      · exact HEq.rfl)
  refine nonempty_lowest_sections_iso_congr e ?_ ?_ ?_ ?_ ?_ hD hC
  · exact rfl
  · exact rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl

end Lowest

include hG P in
/-- **The twisted exterior product descends from the torsor.** Let `A` be a holonomic module
supported on the lattices of the loops bounded by `N`, and `B` a holonomic module that is invariant
under the jets. The lowest cohomology with support on the locus of loop graphs of the inverse image
of `A ⊠~ B` along `(Γ, V) ↦ (Γ Λ₀, Γ ∘ V)` is `p^* A ⊠ B`, with `p^* A` the lift of `A`. -/
theorem nonempty_pairLift_twistedProduct_iso
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    (hA₀ : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B)
    (hinv : IsInvariantAlong (ρ.ambientAction a)
      (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf
        (torsorProduct ρ a (a + N)))) (-(jetsDimension k H (2 * a) : ℤ))).obj
        ((derivedSupportedSections ((graphLocus ρ a (a + N)).preimage
            (prod.fst : torsorProduct ρ a (a + N) ⟶ _).left.continuous)
              (differentialOperatorSheaf (torsorProduct ρ a (a + N)))).obj
          ((shriekPullback (graphPair ρ a (a + N))).obj
            ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
              (pairAmbient ρ (a + N)))) 0).obj (((twistedProduct ρ a (a + N)).obj A).obj B)))) ≅
      ((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
        ((graphLift ρ a (a + N)).obj A)).obj B) :=
  letI : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  nonempty_pairLift_lowest_iso hG P ρ hA hA₀ hB hinv (pairDescent_eq ρ) rfl

include hG P in
/-- **The twisted exterior product is the only module with this lift**, among the holonomic modules
supported on the closure of the pairs of lattices `(Γ Λ₀, Γ ∘ V)` for `Γ` in the locus of loop
graphs. -/
theorem nonempty_iso_twistedProduct_of_pairLift
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    (hA₀ : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B)
    (hinv : IsInvariantAlong (ρ.ambientAction a)
      (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B)
    {C : SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ (a + N)))}
    (hC : IsHolonomicDModule C)
    (hC₀ : IsZeroOn C ⟨(closure ((graphPair ρ a (a + N)).left ''
      {p | (prod.fst : torsorProduct ρ a (a + N) ⟶ _).left p ∈ graphLocus ρ a (a + N)}))ᶜ,
        isClosed_closure.isOpen_compl⟩) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf
        (torsorProduct ρ a (a + N)))) (-(jetsDimension k H (2 * a) : ℤ))).obj
        ((derivedSupportedSections ((graphLocus ρ a (a + N)).preimage
            (prod.fst : torsorProduct ρ a (a + N) ⟶ _).left.continuous)
              (differentialOperatorSheaf (torsorProduct ρ a (a + N)))).obj
          ((shriekPullback (graphPair ρ a (a + N))).obj
            ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
              (pairAmbient ρ (a + N)))) 0).obj C))) ≅
      ((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
        ((graphLift ρ a (a + N)).obj A)).obj B) →
    Nonempty (C ≅ ((twistedProduct ρ a (a + N)).obj A).obj B) := by
  intro e
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  have : Algebra.Smooth k H := hG.1
  have := JetAlgebra.smooth k H (2 * a)
  have e' := nonempty_pairLift_twistedProduct_iso hG P ρ hA hA₀ hB hinv
  obtain ⟨hC', hC₀'⟩ := isHolonomicDModule_twistedProduct_and_isZeroOn ρ hA hB (a := a) (N := N)
  refine nonempty_iso_of_sectionsLift_graphPair_iso hG P ρ a N I
    (smoothSeparated_graphAmbient ρ a (a + N)) (smoothSeparated_latticeAmbient ρ (a + N))
    (ObjectProperty.homMk (graphPair ρ a (a + N))) rfl hC hC' rfl hC₀ hC₀' ?_
  refine nonempty_sectionsLift_iso_congr e e' ?_ ?_ ?_ ?_ ?_ ?_
  · exact rfl
  · exact rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl

end LanglandsSatake
end
