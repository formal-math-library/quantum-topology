/-
Families of bundles on a curve that a local system of the centre twists.
-/
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SectionPaths
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.CurveTwist
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.MovedSections
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.Proofs.TwistedTorsors

/-!
# Twisted families of bundles on the curve

A family of `G`-bundles with connection on a curve `X` is classified by a map to the stack of local
systems, with the torsors of the bundles at the classical points of `X_dR` as its values.  If the
bundles and a local system of the centre `Z` come from torsors of `G × Z`, the twist of the map by
the local system classifies the torsors which these induce along multiplication `G × Z ⟶ G`.

## Main definitions

* `LanglandsStatement.constantSystem r τ`: one local system over every algebra of a family.

## Main results

* `LanglandsStatement.isClassifyingFamily_curveTwist`
* `LanglandsStatement.isClassifyingFamily_constantSystem`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry SSet InfinityCat InfinityCat.mappingFibration DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.DerivedFoundations SatakeTheory LanglandsTheory
open SSet.ArrowRetraction LanglandsSpectral
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

section Sections

variable {S : SSet.{u}} {N W V T K : Over S} (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left)
  (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S)) (u' : K ⟶ N)
  (α β : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst T.left K.left ≫ T.hom)
  (hβ : β ≫ arrowSource S = snd T.left K.left ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)

/-- The sections of a map `G` taken at every point are its values at the transported points. -/
theorem sectionsAdjunct_composeSection (G : N ⟶ W) (t : T ⟶ Over.mk (𝟙 S)) :
    sectionsAdjunct ρ hρ u' α β hα hβ hαβ (t ≫ composeSection G) =
      movedPoint ρ u' α β hβ hαβ ≫ G.left := by
  refine (congrArg (sectionsTriple ρ hρ u' α β hα hβ hαβ ≫ ·)
    (adjunctMap_comp_composeSection G t)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ G.left) (triplesLift_end _ _ _ _ _ _ _))

/-- Where `V` acts on `W`, the sections of a map on which a map `G` to `V` acts are its sections,
acted on by those of `G`. -/
theorem sectionsAdjunct_act (m : Over.mk (pullback.fst W.hom V.hom ≫ W.hom) ⟶ W) (G : N ⟶ V)
    (a : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W)
    (ha : a.left = pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ G.left)
      (by rw [Category.assoc, Over.w G, pullback.condition]) ≫ m.left)
    (t : T ⟶ Over.mk (𝟙 S)) (f : T ⟶ mappingFibration N W) :
    sectionsAdjunct ρ hρ u' α β hα hβ hαβ (f ≫ postcompAt a) =
      pullback.lift (sectionsAdjunct ρ hρ u' α β hα hβ hαβ f)
        (sectionsAdjunct ρ hρ u' α β hα hβ hαβ (t ≫ composeSection G))
        ((sectionsAdjunct_hom ρ hρ u' α β hα hβ hαβ f).trans
          (sectionsAdjunct_hom ρ hρ u' α β hα hβ hαβ _).symm) ≫ m.left := by
  rw [sectionsAdjunct_postcompAt, ha, ← Category.assoc]
  refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
      sectionsAdjunct_composeSection]

end Sections

section Classifying

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J]
  {r : C ⥤ CommAlgCat.{u} k} {q : J ⥤ CommAlgCat.{u} k} {Φ : C × J ⥤ LocallyTrivialTorsor k H}
  {V : Prestack k} {ψ : (torsors k H).animatedPoints ⟶ V.obj}

/-- A map classifies a family of torsors if its sections are equivalent to them over the base. -/
theorem isClassifyingFamily_iff {N : Over (animatedAlgebras k : SSet.{u + 1})}
    {ρ : arrowTriples N.hom (𝟙 _) ⟶ N.left} {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
    {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
    {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      mappingFibration N V.obj} :
    IsClassifyingFamily r q ψ ρ hρ u' Φ f ↔
      AreNaturallyEquivalentOver V.obj.hom
        (sectionsAdjunct (T := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)) ρ hρ u'
          (tensorArrows (nerveMap r) q (tensorLeft k)) (tensorArrows (nerveMap r) q (tensorRight k))
          (tensorArrows_left_source _ q) (tensorArrows_right_source _ q)
          (tensorArrows_common_target _ q) f) (torsorPoints ψ Φ) := by
  have := animatedAlgebras.quasicategory k
  constructor
  · rintro ⟨K, h₀, h₁, hK⟩
    exact areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (tensorValuesMap (nerveMap r) q))
      V.property K h₀ h₁ hK
  · intro h
    obtain ⟨K, h₀, h₁, hK, -⟩ := h.exists_invertibleTransformation
    exact ⟨K, h₀, h₁, hK.trans (congrArg (fst _ _ ≫ ·)
      ((sectionsAdjunct_hom ρ hρ u' _ _ _ _ _ f).trans (tensorArrows_target _ q _)))⟩

variable {X : Over (Spec (CommRingCat.of k))} {τ : schemeDeRham X ⟶ V}

variable (r τ) in
/-- A local system over every algebra of a family. -/
def constantSystem :
    Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X V).obj :=
  Over.homMk (V := Over.mk (𝟙 _)) (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)
    (Category.comp_id _) ≫ composeSection τ.hom

variable (r τ) in
/-- Restriction to a family of algebras. -/
theorem homMk_constantSystem :
    (Over.homMk (U := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k))
        (V := Over.mk (nerveMap (𝟭 _) ≫ animatedAlgebras.ofAlgebraFunctor k)) (nerveMap r) rfl) ≫
      constantSystem (𝟭 _) τ = constantSystem r τ :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ composeSection τ.hom)
    (Over.OverMorphism.ext rfl))

/-- A local system with the values of some torsors over every algebra has them over a family of
algebras. -/
theorem isClassifyingFamily_constantSystem
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    {Θ : CommAlgCat.{u} k × ReductionPoint X ⥤ LocallyTrivialTorsor k H}
    (hΘ : Θ ⋙ LocallyTrivialTorsor.forget k H =
      (𝟭 _).prod (ReductionPoint.forget X) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    {u' : Over.mk (nerveMap (ReductionPoint.forget X) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (schemeDeRham X).obj}
    (hτ : IsClassifyingFamily (𝟭 _) (ReductionPoint.forget X) ψ ρ hρ u' Θ
      (constantSystem (𝟭 _) τ)) :
    IsClassifyingFamily r (ReductionPoint.forget X) ψ ρ hρ u' (r.prod (𝟭 _) ⋙ Θ)
      (constantSystem r τ) := by
  have e := isClassifyingFamily_comp_index (N := (schemeDeRham X).obj) (BG := V)
    (r := 𝟭 (CommAlgCat.{u} k)) hΘ r (r' := r) rfl hτ
  exact (congrArg (IsClassifyingFamily (N := (schemeDeRham X).obj) (BG := V) r _ ψ ρ hρ _ _)
    (homMk_constantSystem r τ)).mp e

end Classifying

variable {k : Type u} [Field k] [CharZero k] {H Hz : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing Hz] [HopfAlgebra k Hz] [Algebra.FinitePresentation k H]
  [Algebra.FinitePresentation k Hz] {i : H →ₐc[k] Hz} {hi : IsCentreInclusion i}
  {BG BZ : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {ηZ : classifyingPoints k Hz ⟶ BZ.obj}
  {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
  {ψ : (torsors k H).animatedPoints ⟶ BG.obj} {ψZ : (torsors k Hz).animatedPoints ⟶ BZ.obj}
  {X : Over (Spec (CommRingCat.of k))} {C : Type (u + 1)} [Category.{u} C]
  {r : C ⥤ CommAlgCat.{u} k}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {Q : C × ReductionPoint X ⥤ LocallyTrivialTorsor k (H ⊗[k] Hz)}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}

/-- **The twist of a family of bundles.**  For a family `Q` of torsors of `G × Z`, let `f` classify
the bundles which it induces along the first projection, and let it induce the local system `τ`
along the second one.  Then the twist of `f` by `τ` classifies the bundles which `Q` induces along
multiplication. -/
theorem isClassifyingFamily_curveTwist (h : IsCentralAction η ηZ hi m)
    (hψ : AreNaturallyEquivalentOver BG.proj
      (animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψZ : AreNaturallyEquivalentOver BZ.proj
      (animatedPointsMap (classifyingToTorsors k Hz) ≫ ψZ).left ηZ.left)
    (hf : IsClassifyingFamily r (ReductionPoint.forget X) ψ ρ hρ (classicalPointsMap X)
      (Q ⋙ inducedTorsorFunctor (FDComod.includeLeftBialgHom k H Hz)) f)
    {τ : schemeDeRham X ⟶ BZ}
    (hτ : IsClassifyingFamily r (ReductionPoint.forget X) ψZ ρ hρ (classicalPointsMap X)
      (Q ⋙ inducedTorsorFunctor (FDComod.includeRightBialgHom k H Hz)) (constantSystem r τ)) :
    IsClassifyingFamily r (ReductionPoint.forget X) ψ ρ hρ (classicalPointsMap X)
      (Q ⋙ inducedTorsorFunctor (centreComul hi)) (f ≫ (curveTwist X m τ).hom) := by
  have := animatedAlgebras.quasicategory k
  have hBG : leftFibrations BG.proj := BG.property
  have := hBG.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.proj
  let c : nerve C ⊗ nerve (ReductionPoint X) ⟶ nerve (LocallyTrivialTorsor k (H ⊗[k] Hz)) :=
    (nerveProdIso C (ReductionPoint X)).inv ≫ nerveMap Q
  let a := (animatedPointsMap (torsorInduction (FDComod.includeLeftBialgHom k H Hz)) ≫ ψ).left
  let b := (animatedPointsMap (torsorInduction (FDComod.includeRightBialgHom k H Hz)) ≫ ψZ).left
  have hab : a ≫ BG.proj = b ≫ BZ.proj :=
    (Over.w (animatedPointsMap (torsorInduction _) ≫ ψ)).trans
      (Over.w (animatedPointsMap (torsorInduction _) ≫ ψZ)).symm
  have e := sectionsAdjunct_act (N := (schemeDeRham X).obj) (W := BG.obj) (V := BZ.obj)
    (T := Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k))
    (K := Over.mk (nerveMap (ReductionPoint.forget X) ≫ animatedAlgebras.ofAlgebraFunctor k))
    ρ hρ (classicalPointsMap X) _ _
    (tensorArrows_left_source (nerveMap r) (ReductionPoint.forget X))
    (tensorArrows_right_source (nerveMap r) (ReductionPoint.forget X))
    (tensorArrows_common_target (nerveMap r) (ReductionPoint.forget X)) m τ.hom
    (Over.homMk (actAt m τ) (actAt_proj m τ)) rfl
    (Over.homMk (V := Over.mk (𝟙 _)) (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)
      (Category.comp_id _)) f
  refine isClassifyingFamily_iff.2 (areNaturallyEquivalentOver_trans
    ((congrArg₂ (AreNaturallyEquivalentOver BG.proj) e.symm (Category.assoc _ _ _)).mp
      (areNaturallyEquivalentOver_lift_action (v := c ≫ pullback.lift a b hab) ?_ ?_ _))
    (CatTransfer.areNaturallyEquivalentOver_comp_left c
      (h.areNaturallyEquivalentOver_torsorInduction hψ hψZ)))
  · exact (congrArg (AreNaturallyEquivalentOver BG.proj _) ((Category.assoc _ _ _).trans
      (congrArg (c ≫ ·) (pullback.lift_fst _ _ hab))).symm).mp (isClassifyingFamily_iff.1 hf)
  · exact (congrArg (AreNaturallyEquivalentOver BZ.proj _) ((Category.assoc _ _ _).trans
      (congrArg (c ≫ ·) (pullback.lift_snd _ _ hab))).symm).mp (isClassifyingFamily_iff.1 hτ)

end LanglandsStatement

end
