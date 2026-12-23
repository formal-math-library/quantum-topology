/-
Maps from a diagram of ordinary algebras into the classifying stack.
-/
import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SectionDescent
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.LocalOverBaseIso
import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Values of a classifying stack on ordinary algebras

Let a map from the torsors over ordinary algebras to a prestack be a weak equivalence on the fibres
over each ordinary algebra, as for the classifying stack.  Then for a diagram `D` of ordinary
algebras the maps over animated algebras into the prestack are the nerve of the category of
sections of the torsors along `D`, naturally in the index.

## Main definitions

* `DerivedGeometry.TorsorValues.toMapOver`

## Main results

* `DerivedGeometry.TorsorValues.isWeakEquivalence_curry_ev_comp`
* `DerivedGeometry.TorsorValues.isWeakEquivalence_toMapOver`
* `DerivedGeometry.TorsorValues.whiskerLeft_toMapOver_ev`
* `DerivedGeometry.TorsorValues.toMapOver_precomp`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat DerivedGeometry.ClassicalPrestack

noncomputable section

namespace DerivedGeometry.TorsorValues

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {K : Type (u + 1)} [Category.{u} K]

/-- A diagram of algebras, between small categories. -/
abbrev smallValues (D : K ⥤ CommAlgCat.{u} k) :
    AsSmall.{u + 1} K ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k) :=
  AsSmall.down ⋙ D ⋙ AsSmall.up

variable (H) in
/-- The sections of the torsors along a diagram. -/
abbrev Sections (D : K ⥤ CommAlgCat.{u} k) : Type (u + 1) :=
  SectionCat (torsors k H).smallProjection (smallValues D)

variable (D : K ⥤ CommAlgCat.{u} k)

variable (H) in
/-- The torsors of the sections, as points over ordinary algebras. -/
def evaluation : nerve K ⊗ nerve (Sections H D) ⟶ (torsors k H).points :=
  (nerveToAsSmall K ▷ _) ≫ (nerveProdIso (AsSmall.{u + 1} K) (Sections H D)).inv ≫
    nerveMap (SectionCat.evalFunctor (torsors k H).smallProjection (smallValues D)) ≫
      nerveOfAsSmall (torsors k H).obj

/-- They lie over the diagram. -/
theorem evaluation_projection :
    evaluation H D ≫ (torsors k H).pointsProjection = fst _ _ ≫ nerveMap D := by
  have h := congrArg (fun G ↦ (nerveToAsSmall K ▷ nerve (Sections H D)) ≫
    (nerveProdIso (AsSmall.{u + 1} K) (Sections H D)).inv ≫ nerveMap G ≫
      nerveOfAsSmall (CommAlgCat.{u} k))
    (SectionCat.evalFunctor_comp (torsors k H).smallProjection (smallValues D))
  exact Eq.trans rfl (h.trans rfl)

variable {BG : Prestack k} (ψ : (torsors k H).animatedPoints ⟶ BG.obj)

/-- The torsors of the sections, as points of the prestack, lie over the diagram. -/
theorem evaluation_comp_hom :
    (evaluation H D ≫ ψ.left) ≫ BG.obj.hom =
      fst _ _ ≫ nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k := by
  refine (Category.assoc _ _ _).trans ((congrArg (evaluation H D ≫ ·) (Over.w ψ)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (evaluation_projection D)).trans
      (Category.assoc _ _ _))

/-- **Maps into the torsors are maps into the prestack**, over any diagram of ordinary algebras,
when the map from the torsors is a weak equivalence on the fibres over ordinary algebras. -/
theorem isWeakEquivalence_curry_ev_comp
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (torsors k H).pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm A))
        BG.obj.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {Z : SSet.{u + 1}} (g : Z ⟶ nerve (CommAlgCat.{u} k))
    (h : (mapOver.ev g (torsors k H).pointsProjection ≫ ψ.left) ≫ BG.obj.hom =
      fst _ _ ≫ g ≫ animatedAlgebras.ofAlgebraFunctor k) :
    HigherCat.IsWeakEquivalence (mapOver.curry (g ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom
      (mapOver.ev g (torsors k H).pointsProjection ≫ ψ.left) h) := by
  have sq := IsPullback.of_hasPullback BG.obj.hom (animatedAlgebras.ofAlgebraFunctor k)
  let ψ₀ : (torsors k H).points ⟶ pullback BG.obj.hom (animatedAlgebras.ofAlgebraFunctor k) :=
    pullback.lift ψ.left (torsors k H).pointsProjection (Over.w ψ)
  have hψ₀ : ψ₀ ≫ pullback.snd BG.obj.hom (animatedAlgebras.ofAlgebraFunctor k) = (torsors k H).pointsProjection :=
    pullback.lift_snd _ _ _
  have hψ₁ : ψ₀ ≫ pullback.fst BG.obj.hom (animatedAlgebras.ofAlgebraFunctor k) = ψ.left :=
    pullback.lift_fst _ _ _
  have h₃ : HigherCat.IsWeakEquivalence (mapOver.postcomp g ψ₀ hψ₀) := by
    refine mapOver.isWeakEquivalence_postcomp_of_fibrewise _
      (torsors k H).leftFibrations_pointsProjection
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq BG.property) _ hψ₀
      fun v ↦ ?_
    obtain ⟨A, hA⟩ := nerveEquiv.symm.surjective (g.app _ v)
    rw [← hA]
    let e : pullback (pullback.snd BG.obj.hom (animatedAlgebras.ofAlgebraFunctor k)) (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) ≅
        pullback BG.obj.hom (SSet.const (X := Δ[0])
          ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))) :=
      pullbackLeftPullbackSndIso BG.obj.hom (animatedAlgebras.ofAlgebraFunctor k) _ ≪≫ pullback.congrHom rfl (SSet.const_comp _ _)
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
    convert hψ A using 1
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [e, hψ₁, Iso.trans_hom, pullback.congrHom_hom, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
      pullbackLeftPullbackSndIso_hom_fst]
  have key : mapOver.curry (g ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom
      (mapOver.ev g (torsors k H).pointsProjection ≫ ψ.left) h =
      mapOver.postcomp g ψ₀ hψ₀ ≫ (mapOverIsoOfIsPullback sq g).hom := by
    apply mapOver.hom_ext
    rw [mapOver.whiskerLeft_curry_ev]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOverIsoOfIsPullback,
      mapOver.whiskerLeft_curry_ev]
    rw [reassoc_of% (mapOver.whiskerLeft_postcomp_ev g ψ₀ hψ₀), hψ₁]
  rw [key]
  exact h₃.comp (HigherCat.isWeakEquivalence_of_isIso _)

/-- **Sections of the torsors as maps into the prestack.** -/
def toMapOver :
    nerve (Sections H D) ⟶
      mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom :=
  mapOver.curry _ _ _ (evaluation_comp_hom D ψ)

/-- The map classified by the sections is their torsors. -/
theorem whiskerLeft_toMapOver_ev :
    (nerve K ◁ toMapOver D ψ) ≫
        mapOver.ev (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom =
      evaluation H D ≫ ψ.left :=
  mapOver.whiskerLeft_curry_ev _ _ _ _

variable (H) in
/-- Restriction of sections along a functor of indices. -/
abbrev restrictSections {K' : Type (u + 1)} [Category.{u} K'] (ι : K' ⥤ K) :
    Sections H D ⥤ Sections H (ι ⋙ D) :=
  SectionCat.restrict (torsors k H).smallProjection (smallValues D)
    (AsSmall.down ⋙ ι ⋙ AsSmall.up)

/-- **Naturality in the index.** -/
theorem toMapOver_precomp {K' : Type (u + 1)} [Category.{u} K'] (ι : K' ⥤ K) :
    toMapOver D ψ ≫ mapOver.precomp (nerveMap ι)
        (Category.assoc _ _ _).symm BG.obj.hom =
      nerveMap (restrictSections H D ι) ≫ toMapOver (ι ⋙ D) ψ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- **Maps into the prestack are sections of torsors**, when the map from the torsors is a weak
equivalence on the fibres over ordinary algebras. -/
theorem isWeakEquivalence_toMapOver
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (torsors k H).pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm A))
        BG.obj.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    HigherCat.IsWeakEquivalence (toMapOver D ψ) := by
  let πS := nerveMap (torsors k H).smallProjection
  let up := nerveToAsSmall K
  let down := nerveOfAsSmall K
  let α := nerveToAsSmall (CommAlgCat.{u} k)
  let i : (torsors k H).points ≅ nerve (AsSmall.{u + 1} (torsors k H).obj) :=
    ⟨nerveToAsSmall _, nerveOfAsSmall _, rfl, rfl⟩
  have hup : up ≫ nerveMap (smallValues D) = nerveMap D ≫ α := rfl
  have hdown : down ≫ nerveMap D ≫ α = nerveMap (smallValues D) := rfl
  have hiso : IsIso (mapOver.precomp up hup πS) := by
    refine ⟨mapOver.precomp down hdown πS, ?_, ?_⟩ <;>
      refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
    · change (down ▷ _) ≫ (up ▷ _) ≫ h.1 = h.1
      rw [← comp_whiskerRight_assoc, show down ≫ up = 𝟙 _ from rfl, id_whiskerRight,
        Category.id_comp]
    · change (up ▷ _) ≫ (down ▷ _) ≫ h.1 = h.1
      rw [← comp_whiskerRight_assoc, show up ≫ down = 𝟙 _ from rfl, id_whiskerRight,
        Category.id_comp]
  let β := mapOver.baseIso (nerveMap D) (q := (torsors k H).pointsProjection) (q' := πS) α i rfl
  have hev : (nerve K ◁ β.inv) ≫ mapOver.ev (nerveMap D) (torsors k H).pointsProjection =
      mapOver.ev (nerveMap D ≫ α) πS ≫ i.inv := rfl
  have key₀ : (nerve K ◁ sectionsToMapOver (torsors k H).smallProjection (smallValues D)) ≫
      (nerve K ◁ mapOver.precomp up hup πS) ≫ (nerve K ◁ β.inv) ≫
        mapOver.ev (nerveMap D) (torsors k H).pointsProjection = evaluation H D := by
    rw [hev, reassoc_of% (mapOver.whiskerLeft_precomp_ev up hup πS), whisker_exchange_assoc,
      sectionsToMapOver, reassoc_of% (mapOver.whiskerLeft_curry_ev)]
    simp only [evaluation, Category.assoc]
    rfl
  have hw : (mapOver.ev (nerveMap D) (torsors k H).pointsProjection ≫ ψ.left) ≫ BG.obj.hom =
      fst _ _ ≫ nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k :=
    (Category.assoc _ _ _).trans ((congrArg (mapOver.ev _ _ ≫ ·) (Over.w ψ)).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (mapOver.ev_comp _ _)).trans
        (Category.assoc _ _ _))))
  have key : toMapOver D ψ =
      sectionsToMapOver (torsors k H).smallProjection (smallValues D) ≫
        mapOver.precomp up hup πS ≫ β.inv ≫ mapOver.curry _ BG.obj.hom
          (mapOver.ev (nerveMap D) (torsors k H).pointsProjection ≫ ψ.left) hw := by
    apply mapOver.hom_ext
    rw [whiskerLeft_toMapOver_ev]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
    exact (congrArg (· ≫ ψ.left) key₀).symm.trans
      ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (Category.assoc _ _ _)))))
  rw [key]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp ((HigherCat.isWeakEquivalence_of_isIso _).comp
    ((HigherCat.isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_curry_ev_comp ψ hψ _ hw)))

end DerivedGeometry.TorsorValues

end
