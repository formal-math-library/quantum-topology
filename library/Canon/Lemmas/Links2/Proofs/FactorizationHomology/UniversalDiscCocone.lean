/-
Universal disc cocones on a surface and its factorization homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ClosedValue

/-!
# Universal disc cocones compute factorization homology

The proofs about factorization homology with coefficients in a balanced braided category `A` use
cocones on the families of discs in an oriented surface: functors of several variables in `A`, one
for each family of discs, with isomorphisms for isotopies and for discs inside discs.  A universal
cocone is what they call the factorization homology of the surface, and its value at no discs the
distinguished object.

The official factorization homology is a left Kan extension from the discs to all surfaces, between
∞-categories.  For a connected surface without boundary the two notions agree: the official value is
the category of a universal disc cocone, and every universal disc cocone is obtained from this one
by an equivalence of categories.  The equivalence takes the official distinguished object, the image
of the empty surface, to that of the proofs.

## Main results

* `Published2.Links.FactorizationHomology.isFactorizationHomology_iff_exists`: the universal disc
  cocones are those obtained from one of them by an equivalence.
* `Published2.Links.FactorizationHomology.exists_isFactorizationHomology_iff`: a category has a
  universal disc cocone exactly when it is equivalent to the official factorization homology.
* `Published2.Links.FactorizationHomology.exists_distinguished_iff`: the distinguished objects
  correspond under the equivalence.
-/

universe w v u uD uS

open CategoryTheory Limits MonoidalCategory InfinityCat PrTensor
open FactorizationHomology FactorizationHomology.Bridge
open Canon (BalancedBraided DiscCocone PresentableLinearCategory SurfaceOrientation)

noncomputable section

namespace Published2.Links.FactorizationHomology

section Equivalence

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {D D' : PresentableLinearCategory.{w, v, uD} k}

/-- Composition with a morphism of presentable linear categories. -/
def precompose (Φ : D ⟶ D') (E : PresentableLinearCategory.{w, v, uD} k) :
    (D' ⟶ E) ⥤ (D ⟶ E) where
  obj F := Φ ≫ F
  map η := ⟨Functor.isoWhiskerLeft Φ.functor η.iso⟩

/-- Composition with an equivalence is an equivalence. -/
theorem isEquivalence_precompose (Φ : D ⟶ D') [Φ.functor.IsEquivalence]
    (E : PresentableLinearCategory.{w, v, uD} k) : (precompose Φ E).IsEquivalence where
  faithful := ⟨fun {F G} η η' h => CoreHom.ext (Iso.ext
    (((Functor.whiskeringLeft _ _ E.carrier).obj Φ.functor).map_injective
      (congrArg (fun ζ => ζ.iso.hom) h)))⟩
  full := ⟨fun {F G} ζ => ⟨⟨((Functor.whiskeringLeft _ _ E.carrier).obj Φ.functor).preimageIso
    ζ.iso⟩, CoreHom.ext (Iso.ext
      (((Functor.whiskeringLeft _ _ E.carrier).obj Φ.functor).map_preimage ζ.iso.hom))⟩⟩
  essSurj := ⟨fun G => by
    have := G.linear
    have := G.preservesColimits
    have : Φ.functor.asEquivalence.functor.Additive := Φ.additive
    have : Φ.functor.asEquivalence.functor.Linear k := Φ.linear
    have : Φ.functor.asEquivalence.inverse.Linear k := Φ.functor.asEquivalence.inverseLinear k
    exact ⟨{ functor := Φ.functor.asEquivalence.inverse ⋙ G.functor },
      ⟨PresentableLinearCategory.isoMk ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight Φ.functor.asEquivalence.unitIso.symm G.functor ≪≫
        G.functor.leftUnitor)⟩⟩⟩

variable {σ : DiscCocone k A D.carrier o} {τ : DiscCocone k A D'.carrier o}

/-- A universal disc cocone followed by an equivalence is universal. -/
theorem isFactorizationHomology_of_isEquivalence (hσ : σ.IsFactorizationHomology) (Φ : D ⟶ D')
    [Φ.functor.IsEquivalence] (i : (σ.postcompFunctor D').obj Φ ≅ τ) :
    τ.IsFactorizationHomology := fun E => by
  have := hσ E
  have := isEquivalence_precompose Φ E
  let e : precompose Φ E ⋙ σ.postcompFunctor E ≅ τ.postcompFunctor E :=
    NatIso.ofComponents (fun F =>
      have := F.linear
      have := F.preservesColimits
      homToIso (postcompComp Φ F) ≪≫ homToIso (postcompHom F.functor i.hom)) fun {F G} η =>
        DiscCocone.Hom.ext (funext fun r => by
          ext e X
          exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
            ((η.iso.hom.naturality _).symm.trans (congrArg (· ≫ _) (Category.id_comp _)).symm))
  exact Functor.isEquivalence_of_iso e

/-- The universal disc cocones are those obtained from one of them by an equivalence. -/
theorem isFactorizationHomology_iff_exists (hσ : σ.IsFactorizationHomology) :
    τ.IsFactorizationHomology ↔
      ∃ Φ : D ⟶ D', Φ.functor.IsEquivalence ∧ Nonempty ((σ.postcompFunctor D').obj Φ ≅ τ) :=
  ⟨fun hτ => exists_isEquivalence_of_isFactorizationHomology hτ hσ,
    fun ⟨Φ, _, ⟨i⟩⟩ => isFactorizationHomology_of_isEquivalence hσ Φ i⟩

/-- An isomorphism of disc cocones at no discs. -/
def distinguishedIso (Φ : D ⟶ D') (i : (σ.postcompFunctor D').obj Φ ≅ τ) :
    Φ.functor.obj σ.distinguished ≅ τ.distinguished :=
  homAt i.hom _ _

end Equivalence

section Surface

universe uM

open InfinityCat.OperadicNerve PrTensor.PrOp.Fam

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
  {S : Surface.{w + 1} false} [BoundarylessManifold S.corners S] [ConnectedSpace S] [Small.{w} S]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} (h : S ≃ₜ M)
  (ho : ∀ (κ : ℂ → S) (p : ℂ),
    (surfaceOrientation S).IsPositiveAt κ p ↔ o.IsPositiveAt (h ∘ κ) p)
  {D : Pr.{w, w, w + 1} k}

omit [ConnectedSpace S] [Small.{w} S] in
include h ho in
/-- Tame planes in a surface as discs in a topological surface with the same orientation. -/
theorem exists_discsMap : ∃ φ : DiscSystem.Map (DiscSystem.smooth S) (DiscSystem.disc o),
    ∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence := by
  refine ⟨(DiscSystem.smoothMap S).comp (discsSystemMap h ho), fun r => ?_⟩
  change (FundamentalGroupoid.map (((discsSystemMap h ho).toMap r).comp
    ((DiscSystem.smoothMap S).toMap r))).IsEquivalence
  rw [FundamentalGroupoid.map_comp]
  infer_instance

include h ho in
/-- The official factorization homology of a surface is a universal disc cocone. -/
theorem exists_isFactorizationHomology
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k} (hA : IsDiskAlgebraOf 𝔸 A θ)
    {F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (underlying (PrOp.proj.{w} k) : SSet.{w + 2})}
    (hF : IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) 𝔸 F)
    (hD : (F.app _ (Mfld2Op.vertex S)).1 = PrOp.pt D) :
    letI := balancedBraided hθ
    ∃ ν : DiscCocone k A.carrier (ofPr D).carrier o, ν.IsFactorizationHomology := by
  let := balancedBraided hθ
  obtain ⟨φ, hφ⟩ := exists_discsMap h ho
  obtain ⟨K, eB, O, hO, hone', hone⟩ := exists_isBalanced_readFunctor hA fun _ => rfl
  obtain ⟨E, hU, h₁, hE, hG⟩ := exists_isUniversal_readCocone hA.1
    (Φ := F ≫ (underlying (PrOp.proj k)).ι) hF.2.1 (M := S) inferInstance _
    (Category.assoc _ _ _) (x := F.app _ (Mfld2Op.vertex S)) rfl (hF.2.2 S inferInstance)
  obtain rfl : D = E := PrOp.Fam.single_injective <| (congrArg PrOp.family hD).symm.trans <|
    (congrArg (fun f => PrOp.family (f.app _ (F.app _ (Mfld2Op.vertex S))))
      (CellMap.toHom_ofHom (underlying (PrOp.proj.{w} k)).ι)).symm.trans <|
      (CellMap.obj_eq_family _ _).symm.trans hE
  exact ⟨_, isFactorizationHomology_surfaceSmoothDiscCocone
    (isUniversal_unionProducts hA.1 O eB hone' hone) (laws_unionProducts hA.1 O hO.laws_products)
    φ _ hG⟩

include h ho in
/-- **Universal disc cocones compute factorization homology.**  A category is the category of values
of a universal disc cocone on a connected surface exactly when it is equivalent to the official
factorization homology of the surface. -/
theorem exists_isFactorizationHomology_iff
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k} (hA : IsDiskAlgebraOf 𝔸 A θ)
    {F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (underlying (PrOp.proj.{w} k) : SSet.{w + 2})}
    (hF : IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) 𝔸 F)
    (hD : (F.app _ (Mfld2Op.vertex S)).1 = PrOp.pt D)
    (E : PresentableLinearCategory.{w, w, w + 1} k) :
    letI := balancedBraided hθ
    (∃ σ : DiscCocone k A.carrier E.carrier o, σ.IsFactorizationHomology) ↔
      ∃ Φ : ofPr D ⟶ E, Φ.functor.IsEquivalence := by
  let := balancedBraided hθ
  obtain ⟨ν, hν⟩ := exists_isFactorizationHomology hθ h ho hA hF hD
  exact ⟨fun ⟨σ, hσ⟩ => ((isFactorizationHomology_iff_exists hν).1 hσ).imp fun _ => And.left,
    fun ⟨Φ, hΦ⟩ => ⟨_, isFactorizationHomology_of_isEquivalence hν Φ (Iso.refl _)⟩⟩

include h ho in
/-- **The distinguished objects.**  A category with an object is the category of values of a
universal disc cocone on a connected surface, with the value at no discs, exactly when it is
equivalent to the official factorization homology with its distinguished object. -/
theorem exists_distinguished_iff {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    (hA : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ) {OS : D.carrier}
    (hOS : IsDistinguishedObject 𝔽 S D OS) (E : PresentableLinearCategory.{w, w, w + 1} k)
    (P : E.carrier) :
    letI := balancedBraided hθ
    (∃ σ : DiscCocone k A.carrier E.carrier o,
        σ.IsFactorizationHomology ∧ Nonempty (σ.distinguished ≅ P)) ↔
      ∃ Φ : ofPr D ⟶ E, Φ.functor.IsEquivalence ∧ Nonempty (Φ.functor.obj OS ≅ P) := by
  let := balancedBraided hθ
  obtain ⟨φ, hφ⟩ := exists_discsMap h ho
  obtain ⟨⟨-, -, hK⟩, hE⟩ := hOS
  obtain ⟨K, eB, O, hO, hone', hone⟩ := exists_isBalanced_readFunctor hA fun _ => rfl
  let y : TamePlanes S 0 := ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  have eS : readObj (familiesData 𝔽) ⟨Mfld2Op.single S, trivial⟩ = PrOp.Fam.single D :=
    congrArg (fun T : Arr k => T.tgt) (arr_of_sendsEmptyTo hE (X := Disk2Op.planes 0) rfl
      ((smoothModel S (P := IsFamily.{w}) fun _ => trivial).map 0 y))
  have hU := isUniversal_readingRestricted hA.1 eS inferInstance hK
  obtain ⟨ω⟩ := nonempty_readingDiscCocone_distinguished_iso hA.1 O hO eB hone' hone φ eS
    hU.isLinearLeg y
  obtain ⟨ω'⟩ := nonempty_singleEquiv_value_zero_iso eS hE O.ofDisk y
  have hν := isFactorizationHomology_readingDiscCocone hA.1 O hO eB hone' hone φ eS inferInstance hK
  refine ⟨fun ⟨σ, hσ, ⟨i⟩⟩ => ?_, fun ⟨Φ, hΦ, ⟨i⟩⟩ =>
    ⟨_, isFactorizationHomology_of_isEquivalence hν Φ (Iso.refl _),
      ⟨Φ.functor.mapIso (ω ≪≫ ω') ≪≫ i⟩⟩⟩
  obtain ⟨Φ, hΦ, ⟨j⟩⟩ := (isFactorizationHomology_iff_exists hν).1 hσ
  exact ⟨Φ, hΦ, ⟨Φ.functor.mapIso (ω ≪≫ ω').symm ≪≫ distinguishedIso Φ j ≪≫ i⟩⟩

end Surface

end Published2.Links.FactorizationHomology

end
