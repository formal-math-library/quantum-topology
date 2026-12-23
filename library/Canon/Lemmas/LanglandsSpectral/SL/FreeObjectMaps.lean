import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.InfinityCat.MappingSpaceInvertible
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.LanglandsSpectral.SL.CoCartesianInjective

/-!
# Maps out of pushforwards along a map from an initial base vertex

Let `s` be a section of `p : X ⟶ S`, let `v` be strongly initial in `S`, and let `U` be a functor
out of `X` such that `s ≫ U` is fully faithful.  Let `c : b ⟶ B` be coCartesian over a map from
`v`, such that `U` is an equivalence on the maps out of `b` and out of `s v` to the values of
`s`, and let `B` have arrows from a value of `s`, invertible in `S`, and to a value of `s`, made
invertible by `U`.  Then `U` is an equivalence on the maps from `B` to the values of `s`.

## Main results

* `LanglandsSpectral.isHomotopyEquivalence_mapSpaceMap_of_pushforward`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MappingClass SimplicialCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (mapVertex)

noncomputable section

namespace LanglandsSpectral

section

variable {𝒳 𝒮 𝒴 : Type*} [Category* 𝒳] [Category* 𝒮] [Category* 𝒴] {P : 𝒳 ⥤ 𝒮} {S : 𝒮 ⥤ 𝒳}
  {U : 𝒳 ⥤ 𝒴}

/-- Maps out of a pushforward from an initial object are those of the images. -/
theorem bijective_map_of_pushforward (e : S ⋙ P ≅ 𝟭 𝒮) {v R Q y : 𝒮} {b B : 𝒳}
    [Subsingleton (v ⟶ y)]
    (hR : Function.Bijective fun f : R ⟶ y => U.map (S.map f))
    (hQ : Function.Bijective fun f : Q ⟶ y => U.map (S.map f))
    (hv : Function.Surjective fun f : v ⟶ y => U.map (S.map f))
    (hb : Function.Injective fun f : b ⟶ S.obj y => U.map f)
    (hsv : Function.Injective fun f : S.obj v ⟶ S.obj y => U.map f)
    (w : v ⟶ R) (hw : ∀ r r' : S.obj R ⟶ S.obj y, P.map r = P.map r' →
      S.map w ≫ r = S.map w ≫ r' → r = r')
    (c : b ⟶ B) (hc : ∀ r r' : B ⟶ S.obj y, P.map r = P.map r' → c ≫ r = c ≫ r' → r = r')
    (ι : S.obj R ⟶ B) [IsIso (P.map ι)] (η : B ⟶ S.obj Q) [IsIso (U.map η)] :
    Function.Bijective fun f : B ⟶ S.obj y => U.map f := by
  have hS : ∀ h : S.obj R ⟶ S.obj y, ∃ g : R ⟶ y, h = S.map g := fun h => by
    refine ⟨e.inv.app R ≫ P.map h ≫ e.hom.app y, hw _ _ ?_ (hsv ?_)⟩
    · have hn := e.hom.naturality (e.inv.app R ≫ P.map h ≫ e.hom.app y)
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        Iso.hom_inv_id_app_assoc, cancel_mono] at hn
      exact hn.symm
    · obtain ⟨f, hf⟩ := hv (U.map (S.map w ≫ h))
      obtain ⟨f', hf'⟩ := hv (U.map (S.map w ≫ S.map (e.inv.app R ≫ P.map h ≫ e.hom.app y)))
      exact hf.symm.trans ((congrArg (fun t => U.map (S.map t)) (Subsingleton.elim f f')).trans hf')
  have hinj : ∀ h h' : S.obj R ⟶ S.obj y, U.map h = U.map h' → h = h' := fun h h' hh => by
    obtain ⟨g, rfl⟩ := hS h
    obtain ⟨g', rfl⟩ := hS h'
    exact congrArg S.map (hR.1 hh)
  refine ⟨fun r r' h => hc r r' ?_ (hb ?_), fun m => ?_⟩
  · have h₁ := hinj (ι ≫ r) (ι ≫ r') (by
      simp only [Functor.map_comp, show U.map r = U.map r' from h])
    have h₂ := congrArg P.map h₁
    simpa [cancel_epi] using h₂
  · simp only [Functor.map_comp, show U.map r = U.map r' from h]
  · obtain ⟨f, hf⟩ := hQ.2 (inv (U.map η) ≫ m)
    exact ⟨η ≫ S.map f, by simp [show U.map (S.map f) = inv (U.map η) ≫ m from hf]⟩

end

variable {X T Y : SSet.{u}}

/-- The functor of classes of maps out of `M` of a functor. -/
abbrev classFunctor (M : SSet.{u}) (F : X ⟶ T) :
    ((truncation 2).obj (sHom M X)).HomotopyCategory ⥤
      ((truncation 2).obj (sHom M T)).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map (MappingClass.postcomp (K := M) F))

/-- A constant map, as an object of the classes of maps out of `M`. -/
abbrev constObj (M : SSet.{u}) (x : X _⦋0⦌) : ((truncation 2).obj (sHom M X)).HomotopyCategory :=
  HomotopyCategory.mk (mapVertex (SSet.const x))

/-- The classes of the composite are the composite of the classes. -/
theorem classFunctor_comp (M : SSet.{u}) (F : X ⟶ T) (G : T ⟶ Y) :
    classFunctor M (F ≫ G) = classFunctor M F ⋙ classFunctor M G := by
  refine Eq.trans ?_ (mapHomotopyCategory_comp _ _)
  exact congrArg (fun φ => mapHomotopyCategory ((truncation 2).map φ)) ((ihom M).map_comp F G)

/-- The classes of the identity are the identity. -/
theorem classFunctor_id (M : SSet.{u}) : classFunctor M (𝟙 X) = 𝟭 _ := by
  refine (congrArg (fun φ => mapHomotopyCategory ((truncation 2).map φ))
    ((ihom M).map_id X)).trans ?_
  exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id (sHom M X))

variable [Quasicategory X] [Quasicategory T]

/-- A constant coCartesian edge from over a strongly initial vertex detects classes, together
with the projection. -/
theorem eq_of_constCls_comp_eq {p : X ⟶ T} [InnerFibration p] {a b : X _⦋0⦌} {c : Edge a b}
    (hc : IsCoCartesianEdge p c.edge) (ha : IsStronglyInitial (p.app _ a)) (M : SSet.{u})
    {A B : ((truncation 2).obj (sHom M X)).HomotopyCategory} (hA : A = constObj M a)
    (hB : B = constObj M b) {m : A ⟶ B}
    (hm : m = eqToHom hA ≫ constCls M c ≫ eqToHom hB.symm)
    {Z : ((truncation 2).obj (sHom M X)).HomotopyCategory} {r r' : B ⟶ Z}
    (h : (classFunctor M p).map r = (classFunctor M p).map r') (h' : m ≫ r = m ≫ r') : r = r' := by
  subst hA hB hm
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h'
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective Z
  obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq r
  obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq r'
  refine homMk_eq_of_isCoCartesianEdge (p := (ihom M).map p)
    (e := MapEdge.mapEdge (constEdge M c) (ι₀_constEdge c) (ι₁_constEdge c))
    (isCoCartesianEdge_ihom_map inferInstance _ fun l => ?_) ?_ ?_ h'
  · exact cast (congrArg (IsCoCartesianEdge p)
      (Equiv.apply_symm_apply SSet.yonedaEquiv c.edge).symm) hc
  · have hv : ((ihom M).map p).app _ (mapVertex (SSet.const a : M ⟶ X)) =
        mapVertex (SSet.const (p.app _ a)) := by
      apply Functor.functorHom_ext
      intro d q
      ext l
      exact NatTrans.naturality_apply p _ a
    rw [hv]
    exact isStronglyInitial_mapVertex_const ha M
  · exact (Truncated.mapHomotopyCategory_homMk _ _).symm.trans
      (h.trans (Truncated.mapHomotopyCategory_homMk _ _))

variable [Quasicategory Y] {p : X ⟶ T} [InnerFibration p] {s : T ⟶ X} {U : X ⟶ Y}

/-- **Maps out of a pushforward from an initial base vertex.** -/
theorem isHomotopyEquivalence_mapSpaceMap_of_pushforward (hs : s ≫ p = 𝟙 T)
    (hG : InfinityCat.IsFullyFaithful (s ≫ U)) {v R Q : T _⦋0⦌} (hv : IsStronglyInitial v)
    {b B : X _⦋0⦌} {c : Edge b B} (hc : IsCoCartesianEdge p c.edge) (hb₀ : p.app _ b = v)
    {w : Edge v R} (hw : IsCoCartesianEdge p (w.map s).edge)
    (ι : Edge (s.app _ R) B) (hι : InfinityCat.IsInvertibleEdge (ι.map p))
    (η : Edge B (s.app _ Q)) (hη : InfinityCat.IsInvertibleEdge (η.map U))
    (hUb : ∀ z, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap U b z))
    (hUv : ∀ z, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap U (s.app _ v) z))
    (y : T _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap U B (s.app _ y)) := by
  refine MappingClass.isHomotopyEquivalence_mapSpaceMap_of_bijective U fun M => ?_
  let eo : ∀ d : T _⦋0⦌, (classFunctor M s).obj (constObj M d) = constObj M (s.app _ d) :=
    obj_mk_const (K := M) s
  have hGd : ∀ d, Function.Bijective fun f : constObj M d ⟶ constObj M y =>
      (classFunctor M U).map ((classFunctor M s).map f) := fun d => by
    have h : Function.Bijective fun f : constObj M d ⟶ constObj M y =>
        (classFunctor M (s ≫ U)).map f :=
        bijective_of_isHomotopyEquivalence (K := M) _ (isFullyFaithful_iff.1 hG d y)
    rw [classFunctor_comp] at h
    exact h
  have hsub : Subsingleton (constObj M v ⟶ constObj M y) := by
    obtain ⟨hu⟩ := nonempty_unique_hom_of_isStronglyInitial
      (y := mapVertex (SSet.const y)) (isStronglyInitial_mapVertex_const hv M)
    exact @Unique.instSubsingleton _ hu
  have key := fun hw' hc' hι' hη' => @bijective_map_of_pushforward _ _ _ _ _ _ (classFunctor M p)
    (classFunctor M s) (classFunctor M U)
    (eqToIso ((classFunctor_comp M s p).symm.trans ((congrArg (classFunctor M) hs).trans
      (classFunctor_id M))))
    (constObj M v) (constObj M R) (constObj M Q) (constObj M y) (constObj M b) (constObj M B)
    hsub (hGd R) (hGd Q) (hGd v).2
    (by rw [eo y]; exact (bijective_of_isHomotopyEquivalence (K := M) U (hUb _)).1)
    (by rw [eo v, eo y]; exact (bijective_of_isHomotopyEquivalence (K := M) U (hUv _)).1)
    (constCls M w) hw' (constCls M c) hc' (eqToHom (eo R) ≫ constCls M ι) hι'
    (constCls M η ≫ eqToHom (eo Q).symm) hη'
  have hS : ∀ {d d'} (e : Edge d d'), (classFunctor M s).map (constCls M e) =
      eqToHom (eo d) ≫ constCls M (e.map s) ≫ eqToHom (eo d').symm := fun e => by
    rw [← map_constCls s e M]
    simp
  have hmap : ∀ {Z : SSet.{u}} (F : X ⟶ Z) [Quasicategory Z] {x x' : X _⦋0⦌} (e : Edge x x'),
      (classFunctor M F).map (constCls M e) = eqToHom (obj_mk_const F x) ≫
        constCls M (e.map F) ≫ eqToHom (obj_mk_const F x').symm := fun F _ _ _ e => by
    rw [← map_constCls F e M]
    simp
  have key' := key
    (fun r r' h h' => eq_of_constCls_comp_eq hw (by
      rw [← NatTrans.comp_app_apply, hs]; exact hv) M (eo v) (eo R) (hS w) h h')
    (fun r r' h h' => eq_of_constCls_comp_eq hc (hb₀ ▸ hv) M rfl rfl (by simp) h h')
    (by
      have := MappingClass.isIso_constCls M hι
      rw [Functor.map_comp, hmap p ι]
      infer_instance)
    (by
      have := MappingClass.isIso_constCls M hη
      rw [Functor.map_comp, hmap U η]
      infer_instance)
  rw [eo y] at key'
  exact key'

end LanglandsSpectral

end
