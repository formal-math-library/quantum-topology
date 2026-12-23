import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DiscreteDiagonal
import Canon.Lemmas.FurtherNotions.DerivedSchemes.ElementsPrestack

/-!
# Opens and affine parts of the prestack of a functor

Conditions on the elements of a functor `F` cut out parts of its prestack.  An open condition
gives a Zariski open and every Zariski open is an open condition on ordinary algebras; a
compatible family of elements gives an affine part, and the elements in an affine part are
corepresented by an algebra.

## Main results

* `FurtherNotions.isZariskiOpen_elementsIn`, `FurtherNotions.exists_opens_classicalPoint`
* `FurtherNotions.isAffineSubprestack_elementsIn`, `FurtherNotions.exists_corepresents`
* `FurtherNotions.isAffineSubprestack_agreement`: with an affine diagonal, two maps from an affine
  agree on an affine part.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat

noncomputable section

namespace FurtherNotions

section Sections

variable {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}} (r : S ⟶ nerve B)
  {F : B ⥤ Type (u + 1)} (j : ∀ b, F.obj b) (hj : ∀ ⦃b c⦄ (f : b ⟶ c), F.map f (j b) = j c)

/-- The functor to elements given by a compatible family of elements. -/
abbrev toElements : B ⥤ F.Elements where
  obj b := ⟨b, j b⟩
  map f := CategoryOfElements.homMk _ _ f (hj f)

/-- The section of the elements given by a compatible family of elements. -/
def elementsSection : S ⟶ (nerveElements r F).left :=
  pullback.lift (𝟙 S) (r ≫ nerveMap (toElements j hj)) (by rw [Category.id_comp]; rfl)

theorem elementsSection_hom : elementsSection r j hj ≫ (nerveElements r F).hom = 𝟙 S :=
  pullback.lift_fst _ _ _

theorem elementsSection_app (s : S _⦋0⦌) :
    (elementsSection r j hj).app _ s = elementsOverVertex r F s (j _) := by
  have hsnd : elementsSection r j hj ≫ pullback.snd r (nerveMap (CategoryOfElements.π F)) =
      r ≫ nerveMap (toElements j hj) := pullback.lift_snd _ _ _
  refine elementsOver_ext r ?_ ?_
  · refine Eq.trans ?_ (fst_elementsOverMk r (F := F) s (j _)).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (elementsSection_hom r j hj) (op ⦋0⦌)) s
  · refine Eq.trans ?_ (snd_elementsOverMk r (F := F) s (j _)).symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hsnd (op ⦋0⦌)) s).trans ?_
    exact ComposableArrows.ext₀ (liftElements_obj_zero F _ (j _)).symm

end Sections

open DerivedGeometry

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type (u + 1)}

/-- The points of the prestack of `F` whose elements lie in given subsets. -/
def elementsIn (P : ∀ R, Set (F.obj R)) : Set ((elementsPrestack F).points _⦋0⦌) :=
  {x | elementAt x ∈ P _}

/-- **Open conditions give Zariski opens**: conditions on elements that hold after a map of
algebras exactly when it maps into an open of the spectrum. -/
theorem isZariskiOpen_elementsIn {P : ∀ R, Set (F.obj R)}
    (h : ∀ R (a : F.obj R), ∃ W : TopologicalSpace.Opens (PrimeSpectrum R),
      ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), F.map φ a ∈ P S ↔
        Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ⊆ (W : Set (PrimeSpectrum R))) :
    IsZariskiOpen (animatedAlgebras.piZero k) (elementsPrestack F).proj (elementsIn P) := fun x ↦ by
  obtain ⟨W, hW⟩ := h _ (elementAt x)
  refine ⟨W, fun y e ↦ ?_⟩
  rw [← hW _ (pointMap (animatedAlgebras.piZero k) (elementsPrestack F).proj e), map_elementAt]
  rfl

/-- **Zariski opens are open conditions on ordinary algebras.** -/
theorem exists_opens_classicalPoint {P : Set ((elementsPrestack F).points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) (elementsPrestack F).proj P)
    {R : CommAlgCat.{u} k} (b : F.obj R) : ∃ W : TopologicalSpace.Opens (PrimeSpectrum R),
      ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), (classicalPoint (F.map φ b)).pt ∈ P ↔
        Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ⊆ (W : Set (PrimeSpectrum R)) := by
  obtain ⟨i, hi⟩ : ∃ i : pointRing (animatedAlgebras.piZero k) (elementsPrestack F).proj
      (classicalPoint b).pt ≅ R, ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
        ∃ (e : Edge (classicalPoint b).pt (classicalPoint (F.map φ b)).pt)
          (j : pointRing (animatedAlgebras.piZero k) (elementsPrestack F).proj
            (classicalPoint (F.map φ b)).pt ≅ S),
          pointMap (animatedAlgebras.piZero k) (elementsPrestack F).proj e =
            i.hom ≫ φ ≫ j.inv :=
    ⟨(classicalPoint b).ringIso, fun S φ ↦
      (exists_edge_classicalPoint_map b φ).imp fun _ he ↦ ⟨_, he⟩⟩
  obtain ⟨W, hW⟩ := hP (classicalPoint b).pt
  refine ⟨TopologicalSpace.Opens.comap ⟨PrimeSpectrum.comap i.hom.hom.toRingHom, by fun_prop⟩ W,
    fun S φ ↦ ?_⟩
  obtain ⟨e, j, he⟩ := hi S φ
  rw [hW _ e, he]
  have hs := Prestack.surjective_comap_of_isIso j.inv
  change Set.range (PrimeSpectrum.comap i.hom.hom.toRingHom ∘
    PrimeSpectrum.comap φ.hom.toRingHom ∘ PrimeSpectrum.comap j.inv.hom.toRingHom) ⊆ _ ↔ _
  rw [← Function.comp_assoc, hs.range_comp, Set.range_comp, Set.image_subset_iff]
  rfl

/-- Compatible families of elements give parts corepresented by the ground ring. -/
theorem exists_isStronglyInitial_elementsIn {j : ∀ R, F.obj R}
    (hj : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S), F.map f (j R) = j S) :
    ∃ x : (InfinityCat.fullSubcomplex (elementsPrestack F).points (elementsIn fun R ↦ {j R}) :
      SSet.{u + 1}) _⦋0⦌, IsStronglyInitial x ∧
        (elementsPrestack F).proj.app _ x.1 = animatedAlgebras.ofAlgebra k := by
  let r := animatedAlgebras.piZero k
  have hmem : ∀ x : (elementsPrestack F).points _⦋0⦌, x ∈ elementsIn (fun R ↦ {j R}) ↔
      (elementsSection r j hj).app _ ((elementsPrestack F).proj.app _ x) = x := fun x ↦ by
    rw [elementsSection_app]
    refine ⟨fun h ↦ (congrArg _ (show elementAt x = j _ from h).symm).trans
      (eq_elementsOverVertex x).symm, fun h ↦ ?_⟩
    exact elementsOverVertex_injective r F _ ((eq_elementsOverVertex x).symm.trans h.symm)
  have hps := elementsSection_hom r j hj
  exact ⟨_, (isDiscreteLeftFibration_nerveElements r F).isStronglyInitial_section hps
    animatedAlgebras.isStronglyInitial_ofAlgebra hmem ((hmem _).2 (congrArg _
      (ConcreteCategory.congr_hom (NatTrans.congr_app hps (op ⦋0⦌)) _))),
    ConcreteCategory.congr_hom (NatTrans.congr_app hps (op ⦋0⦌)) _⟩

/-- **Compatible families of elements give affine parts.** -/
theorem isAffineSubprestack_elementsIn {j : ∀ R, F.obj R}
    (hj : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S), F.map f (j R) = j S) :
    IsAffineSubprestack (elementsIn fun R ↦ {j R}) :=
  (exists_isStronglyInitial_elementsIn hj).imp fun _ ↦ And.left

/-- **The elements in an affine part are corepresented by an algebra.** -/
theorem exists_corepresents {Q : Set ((elementsPrestack F).points _⦋0⦌)}
    (hQ : ∀ {x y}, Edge x y → x ∈ Q → y ∈ Q) (h : IsAffineSubprestack Q) :
    ∃ (B : CommAlgCat.{u} k) (a : F.obj B),
      (∀ (R : CommAlgCat.{u} k) (φ : B ⟶ R), (classicalPoint (F.map φ a)).pt ∈ Q) ∧
      ∀ (R : CommAlgCat.{u} k) (b : F.obj R), (classicalPoint b).pt ∈ Q →
        ∃! φ : B ⟶ R, F.map φ a = b := by
  obtain ⟨⟨v, hv⟩, hinit⟩ := h
  have hvQ := (vertex_mem_fullSubcomplex_iff _).1 hv
  refine ⟨_, elementAt v, fun R φ ↦ ?_, fun R b hb ↦ ?_⟩
  · obtain ⟨e, -⟩ := exists_edge_classicalPoint v φ
    exact hQ e hvQ
  · obtain ⟨e⟩ := hinit.nonempty_edge ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hb⟩
    let e' : Edge v (classicalPoint b).pt := e.map (InfinityCat.fullSubcomplex _ Q).ι
    refine ⟨pointMap (animatedAlgebras.piZero k) (elementsPrestack F).proj e' ≫
      (classicalPoint b).ringIso.hom, ?_, fun ψ hψ ↦ ?_⟩
    · exact (map_elementAt_value e').trans (value_classicalPoint b)
    · subst hψ
      obtain ⟨e₁, he₁⟩ := exists_edge_classicalPoint v ψ
      refine he₁.symm.trans (congrArg (· ≫ _) ?_)
      exact Prestack.pointMap_eq_of_isStronglyInitial hvQ hb hinit e₁ e'

section Stable

variable {P : ∀ R, Set (F.obj R)}
  (hP : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S) (a), a ∈ P R → F.map f a ∈ P S)
include hP

/-- The points over discrete animated algebras in a part given by a condition on elements. -/
theorem classicalPoint_mem_elementsIn {R : CommAlgCat.{u} k} (b : F.obj R) :
    (classicalPoint b).pt ∈ elementsIn P ↔ b ∈ P R := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← value_classicalPoint b]
    exact hP _ _ h
  · have hb : F.map (classicalPoint b).ringIso.inv (value (classicalPoint b)) =
        elementAt (classicalPoint b).pt := by
      rw [value, ← Functor.map_comp_apply, Iso.hom_inv_id, Functor.map_id_apply]
    show elementAt _ ∈ P _
    rw [← hb]
    exact hP _ _ ((value_classicalPoint b).symm ▸ h)

/-- Conditions on elements that are stable under maps give parts closed under edges. -/
theorem elementsIn_of_edge {x y : (elementsPrestack F).points _⦋0⦌} (e : Edge x y)
    (hx : x ∈ elementsIn P) : y ∈ elementsIn P := by
  show elementAt y ∈ P _
  rw [← map_elementAt e]
  exact hP _ _ hx

end Stable

/-- **Two maps from an affine agree on an affine part** when the diagonal is affine. -/
theorem isAffineSubprestack_agreement {G : CommAlgCat.{u} k ⥤ Type (u + 1)} (α β : G ⟶ F)
    (hF : HasAffineDiagonal (elementsPrestack F).proj)
    (hG : ∃ o : (elementsPrestack G).points _⦋0⦌, IsStronglyInitial o) :
    IsAffineSubprestack (elementsIn fun R ↦ {g | α.app R g = β.app R g}) := by
  have := animatedAlgebras.quasicategory k
  let r := animatedAlgebras.piZero k
  have h : ∀ γ : G ⟶ F, (elementsOverMap r γ).left ≫ (elementsPrestack F).proj =
    (elementsPrestack G).proj := fun γ ↦ Over.w (elementsOverMap r γ)
  have hset : (elementsIn fun R ↦ {g | α.app R g = β.app R g}) =
      {x | (elementsOverMap r α).left.app _ x = (elementsOverMap r β).left.app _ x} := by
    refine Set.ext fun x ↦ ?_
    have hx : ∀ γ : G ⟶ F, (elementsOverMap r γ).left.app _ x =
        elementsOverVertex r F ((elementsPrestack G).proj.app _ x) (γ.app _ (elementAt x)) :=
      fun γ ↦ (congrArg _ (eq_elementsOverVertex x)).trans (elementsOverMap_mk r γ _ _)
    show α.app _ _ = β.app _ _ ↔
      (elementsOverMap r α).left.app _ x = (elementsOverMap r β).left.app _ x
    rw [hx, hx]
    exact (elementsOverVertex_injective r F _).eq_iff.symm
  rw [hset]
  exact (isDiscreteLeftFibration_nerveElements r F).hasAffineDiagonal_iff.1 hF _ _ _
    ((h α).trans (h β).symm) ((h α).symm ▸ (elementsPrestack G).property) hG

end FurtherNotions

end
