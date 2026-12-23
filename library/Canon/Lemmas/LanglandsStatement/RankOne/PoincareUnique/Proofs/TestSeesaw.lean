import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ProductDetect
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.PrestackClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.Seesaw

/-!
# The seesaw principle over a covering of the base

Let `W` be a perfect Artin stack with a point and with only constant functions, and `D' ⟶ D` a
map of prestacks along which pullback of sheaves detects isomorphisms.  Dualisable generators of
`W` and base change show that pullback from `W × D` to `W × D'` detects isomorphisms too.  So a
sheaf on `W × D` that becomes trivial on `W × D'` is pulled back from `D`.

Original citation: Mumford, Abelian Varieties.
See more: Stacks Project, Tag 0EX7; Colliot-Thélène, Skorobogatov, The Brauer–Grothendieck group,
for schemes.

## Main results

* `DerivedGeometry.Prestack.reflectsIsomorphisms_pullback_prodMap`: detection on products.
* `DerivedGeometry.Prestack.eq_pullbackClass_snd_of_test`: the seesaw principle.
* `DerivedGeometry.Prestack.eq_one_of_test`: triviality on a triple product.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityFoundations DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
open CategoryTheory.Limits (IsZero HasZeroObject)
open SatakeTheory.RankOne.LanglandsSpectral (hoPullback hoPullback_comp)
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (exists_colourAdjunction
  isZero_of_forall_subsingleton toSkeleton_pullbackColourMap isIso_unit_app_of_section
  exists_pushforward_point_square prodFst_point_inverse)

noncomputable section

namespace SatakeTheory.RankOne

namespace CategoryTheory

/-- A functor that reflects isomorphisms reflects zero objects. -/
theorem isZero_of_isZero_obj {C D : Type*} [Category C] [Category D] [HasZeroObject C] (F : C ⥤ D)
    [F.ReflectsIsomorphisms] {X : C} (h : IsZero (F.obj X)) : IsZero X := by
  let _ := HasZeroObject.zeroMorphismsOfZeroObject (C := C)
  have : IsIso (F.map (0 : X ⟶ X)) := ⟨𝟙 _, h.eq_of_src _ _, h.eq_of_src _ _⟩
  have := isIso_of_reflects_iso (0 : X ⟶ X) F
  refine (IsZero.iff_id_eq_zero X).2 ?_
  rw [← IsIso.hom_inv_id (0 : X ⟶ X), Limits.zero_comp]

/-- Equivalences preserve zero objects. -/
theorem isZero_obj_of_isEquivalence {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.IsEquivalence] {X : C} (h : IsZero X) : IsZero (F.obj X) :=
  IsZero.of_full_of_faithful_of_isZero F.inv _ (h.of_iso (F.asEquivalence.unitIso.app X).symm)

/-- A counit is invertible at an object if after restriction, along which the adjunctions commute
and which detects isomorphisms, it lands in the image of an object with commuting endomorphisms at
which the unit is invertible. -/
theorem isIso_counit_app_of_isIso_unit {C D C' D' : Type*} [Category C] [Category D] [Category C']
    [Category D'] {L : D ⥤ C} {G : C ⥤ D} {L' : D' ⥤ C'} {G' : C' ⥤ D'} (adj : L ⊣ G)
    (adj' : L' ⊣ G') {U : C ⥤ C'} [U.ReflectsIsomorphisms] {u : D ⥤ D'} (sq : L ⋙ U ≅ u ⋙ L')
    (bc : G ⋙ u ≅ U ⋙ G') {X : C} {Y : D'} [IsIso (adj'.unit.app Y)] (e : U.obj X ≅ L'.obj Y)
    (hY : ∀ f g : Y ⟶ Y, f ≫ g = g ≫ f) : IsIso (adj.counit.app X) := by
  let ε := adj.counit.app X
  let j : U.obj (L.obj (G.obj X)) ≅ L'.obj Y :=
    sq.app (G.obj X) ≪≫ L'.mapIso (bc.app X ≪≫ G'.mapIso e ≪≫ (asIso (adj'.unit.app Y)).symm)
  let φ : L'.obj Y ⟶ L'.obj Y := j.inv ≫ U.map ε ≫ e.hom
  let ψ := adj'.unit.app Y ≫ G'.map φ ≫ inv (adj'.unit.app Y)
  have hφ : L'.map ψ = φ := by
    have h : L'.map (inv (adj'.unit.app Y)) = adj'.counit.app (L'.obj Y) := by
      rw [Functor.map_inv, IsIso.inv_eq_of_hom_inv_id (adj'.left_triangle_components Y)]
    simp only [ψ, Functor.map_comp, h]
    exact (congrArg (L'.map (adj'.unit.app Y) ≫ ·) (adj'.counit.naturality φ)).trans
      (adj'.left_triangle_components_assoc Y φ)
  have h₁ : IsSplitEpi (G.map ε) := IsSplitEpi.mk' ⟨adj.unit.app (G.obj X),
    adj.right_triangle_components X⟩
  have h₂ : G'.map (U.map ε) = bc.inv.app _ ≫ u.map (G.map ε) ≫ bc.hom.app X := by
    have h := bc.hom.naturality ε
    simp only [Functor.comp_map] at h
    exact (Iso.inv_hom_id_app_assoc bc _ _).symm.trans (congrArg (bc.inv.app _ ≫ ·) h.symm)
  have h₃ : IsSplitEpi (G'.map φ) := by
    simp only [φ, Functor.map_comp, h₂]
    infer_instance
  have : IsSplitEpi ψ := by dsimp only [ψ]; infer_instance
  have : IsIso ψ := ⟨section_ ψ, (hY _ _).trans (IsSplitEpi.id ψ), IsSplitEpi.id ψ⟩
  have : IsIso φ := hφ ▸ inferInstanceAs (IsIso (L'.map ψ))
  have : IsIso (U.map ε) := by
    rw [show U.map ε = j.hom ≫ φ ≫ e.inv by simp [φ]]
    infer_instance
  exact isIso_of_reflects_iso ε U

end CategoryTheory

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {W D D' : Prestack k}

/-- **Detection on products**: if pullback along `D' ⟶ D` detects isomorphisms, then so does
pullback from `W × D` to `W × D'`, for a perfect Artin stack `W`. -/
theorem reflectsIsomorphisms_pullback_prodMap (hW : IsPerfectArtinStack W) {π : D' ⟶ D}
    (hπ : (hoPullback π).ReflectsIsomorphisms) :
    (hoPullback (Prestack.prod.map (𝟙 W) π)).ReflectsIsomorphisms := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (underlyingQCat (qcohMonoidal hq Y)).property
  have := hQ D
  have := hQ D'
  have := hQ (Prestack.prod W D)
  have := hQ (Prestack.prod W D')
  have := hQ (Prestack.fibreProduct (toPoint D) (toPoint W))
  refine InfinityCat.reflectsIsomorphisms_of_isZero.{u, u + 1} (isStableCategory_qcoh _)
    (isStableCategory_qcoh _) (isCocomplete_qcoh _)
    (preservesSmallColimits_underlyingPullback_field _) fun x hx => ?_
  obtain ⟨c, hc₁, hc₂⟩ := exists_iso_fibreProduct_prod (W := W) (toPoint D)
  let E := colourPullback hq c.hom
  have : E.IsEquivalence := by
    refine isEquivalence_colourMap (C := qcohMonoidal hq (Prestack.prod W D))
      (D := qcohMonoidal hq (Prestack.fibreProduct (toPoint D) (toPoint W))) _ ?_
    have : IsIso (underlyingPullback c.hom) := ⟨underlyingPullback c.inv,
      by rw [← underlyingPullback_comp, c.inv_hom_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, c.hom_inv_id, underlyingPullback_id]⟩
    exact isEquivalence_of_isIso (underlyingPullback c.hom)
  have := isEquivalence_underlyingToColours (qcohMonoidal hq (Prestack.prod W D))
  have := isEquivalence_underlyingToColours (qcohMonoidal hq (Prestack.prod W D'))
  have := isEquivalence_underlyingToColours (qcohMonoidal hq D)
  let H := underlyingToColours (qcohMonoidal hq (Prestack.prod W D))
  let H' := underlyingToColours (qcohMonoidal hq (Prestack.prod W D'))
  refine IsZero.of_full_of_faithful_of_isZero (H ⋙ E) x ?_
  obtain ⟨S, _, hS, hSdet⟩ := hW.2.1.exists_detectsInvertible
  obtain ⟨κ, n, hn, hndet⟩ := exists_dualisable_detecting (C := qcohMonoidal hq W)
    (isStableCategory_qcoh W) (isCocomplete_qcoh W)
    (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hq W hT) S
    (fun s hs => (hW.2.2 s).1 (hS s hs)) hSdet
  have hzero : ∀ Y : Prestack k,
      HasZeroObject (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y))) := fun Y =>
    (isStableCategory_qcoh Y).exists_zero.elim fun _ hz => ⟨⟨_, isZero_objColour hz⟩⟩
  have := hzero D
  have := hzero (Prestack.prod W D')
  have := hasZeroObject_hoFunctor (isStableCategory_qcoh D).exists_zero
  have := hasZeroObject_hoFunctor (isStableCategory_qcoh D').exists_zero
  refine fibreProduct.isZero_of_exterior_products_leftFibration hq (toPoint W) hW
    (isPerfectArtinStack_pointPrestack k) (toPoint D) (leftFibrations_dgPointsMap _ D.property)
    id n hn (fun Z hZ => isZero_of_forall_subsingleton hZ) hndet (E.obj (H.obj x)) fun m j => ?_
  obtain ⟨d, ⟨_⟩⟩ := hn j
  let P := colourPullback hq (Prestack.prod.snd W D)
  let Q := colourPullback hq (Prestack.prod.fst W D)
  let U := colourPullback hq (Prestack.prod.map (𝟙 W) π)
  let _ : ExactPairing (Q.obj (n j)) (Q.obj d) := Functor.Monoidal.mapExactPairing Q (n j) d
  let _ : ExactPairing (U.obj (Q.obj (n j))) (U.obj (Q.obj d)) :=
    Functor.Monoidal.mapExactPairing U (Q.obj (n j)) (Q.obj d)
  have he : toSkeleton (E.obj (P.obj m ⊗ Q.obj (n j))) =
      toSkeleton ((colourPullback hq (fibreProduct.fst (toPoint D) (toPoint W))).obj (id m) ⊗
        (colourPullback hq (fibreProduct.snd (toPoint D) (toPoint W))).obj (n j)) := by
    rw [Skeleton.toSkeleton_tensorObj, toSkeleton_pullbackColourMap hq,
      toSkeleton_pullbackColourMap hq, toSkeleton_pullbackColourMap hq,
      Skeleton.toSkeleton_tensorObj, map_mul, toSkeleton_pullbackColourMap hq,
      toSkeleton_pullbackColourMap hq, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
      hc₁, hc₂]
    rfl
  obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 he
  refine ((e.homCongr (Iso.refl (E.obj (H.obj x)))).subsingleton_congr).1 ?_
  refine ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv).subsingleton_congr.1 ?_
  refine (tensorRightHomEquiv (P.obj m) (Q.obj (n j)) (Q.obj d) (H.obj x)).subsingleton_congr.2 ?_
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  obtain ⟨G', adj', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D'
  obtain ⟨Γ, adjC, hΓ⟩ := exists_colourAdjunction (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (Prestack.prod W D))
    (isSymMonFunctor_pullback hq (Prestack.prod.snd W D)) adj
  refine (adjC.homEquiv m (H.obj x ⊗ Q.obj d)).subsingleton_congr.2 ?_
  obtain ⟨y, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hq (Prestack.prod W D))
    (H.obj x ⊗ Q.obj d)
  obtain ⟨i'⟩ := hΓ y
  obtain ⟨θ⟩ := (areNaturallyEquivalent_pullback_prodSnd hq hW π adj adj').nonempty_iso_hoFunctor
  let ν := underlyingToColoursIso (C := qcohMonoidal hq (Prestack.prod W D))
    (D := qcohMonoidal hq (Prestack.prod W D'))
    (isSymMonFunctor_pullback hq (Prestack.prod.map (𝟙 W) π))
  -- the sheaf `y` becomes zero on `W × D'`
  have hxU : IsZero (U.obj (H.obj x)) :=
    (CategoryTheory.isZero_obj_of_isEquivalence H' hx).of_iso (ν.app x)
  have hyU : IsZero (U.obj (H.obj x ⊗ Q.obj d)) := by
    refine IsZero.of_iso ?_ (Functor.Monoidal.μIso U (H.obj x) (Q.obj d)).symm
    refine isZero_of_forall_subsingleton fun T => ?_
    refine (tensorRightHomEquiv T (U.obj (Q.obj (n j))) (U.obj (Q.obj d))
      (U.obj (H.obj x))).subsingleton_congr.1 ⟨fun a b => hxU.eq_of_tgt a b⟩
  have hy : IsZero ((hoPullback (Prestack.prod.map (𝟙 W) π)).obj (hoObj y)) :=
    IsZero.of_full_of_faithful_of_isZero H' _
      (hyU.of_iso ((ν.app (hoObj y)).symm ≪≫ U.mapIso i))
  have hG : IsZero (hoObj (G.hom.app _ y)) := by
    refine CategoryTheory.isZero_of_isZero_obj (hoPullback π) ?_
    refine IsZero.of_iso (isZero_of_forall_subsingleton fun T => ?_) (θ.app (hoObj y))
    exact (adj'.homotopyCategoryAdjunction.homEquiv T _).subsingleton_congr.1
      ⟨fun a b => hy.eq_of_tgt a b⟩
  have hΓy : IsZero (Γ.obj (H.obj x ⊗ Q.obj d)) :=
    (CategoryTheory.isZero_obj_of_isEquivalence (underlyingToColours (qcohMonoidal hq D)) hG).of_iso
      (Γ.mapIso i.symm ≪≫ i')
  exact ⟨fun a b => hΓy.eq_of_tgt a b⟩

section Seesaw

variable (hW : IsPerfectArtinStack W) [(hoPullback (toPoint W)).Full]
  [(hoPullback (toPoint W)).Faithful] (w : Prestack.point k ⟶ W)

include hW w in
/-- **The unit of pullback and pushforward is invertible at the structure sheaf** when `W` has a
point and only constant functions. -/
theorem isIso_unit_structureSheaf [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (Prestack.prod W D))
      (isSymMonFunctor_pullback hq (Prestack.prod.snd W D))) G) :
    IsIso (adj.homotopyCategoryAdjunction.unit.app (hoObj (structureSheaf D))) := by
  have hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}) :=
    fun Y => (underlyingQCat (qcohMonoidal hq Y)).property
  have := hQ D
  have := hQ W
  have := hQ (Prestack.prod W D)
  have := hQ (Prestack.prod W (Prestack.point k))
  obtain ⟨G₀, adj₀, hG⟩ := exists_pushforward_point_square hq hW adj
  -- pushforward from `W × pt` fixes the structure sheaf
  let P₀ := hoPullback (Prestack.prod.snd W (Prestack.point k))
  obtain ⟨h₁, h₂⟩ := prodFst_point_inverse W
  have : IsIso (underlyingPullback (Prestack.prod.fst W (Prestack.point k))) :=
    ⟨underlyingPullback _, by rw [← underlyingPullback_comp, h₁, underlyingPullback_id],
      by rw [← underlyingPullback_comp, h₂, underlyingPullback_id]⟩
  have : (hoPullback (Prestack.prod.fst W (Prestack.point k))).IsEquivalence :=
    isEquivalence_hoFunctor_map
      (isEquivalence_of_isIso (underlyingPullback (Prestack.prod.fst W (Prestack.point k))))
  have hP₀ : P₀ = hoPullback (toPoint W) ⋙ hoPullback (Prestack.prod.fst W (Prestack.point k)) :=
    (congrArg hoPullback (toPoint_ext _ _)).trans (hoPullback_comp _ _)
  have : P₀.Full := hP₀ ▸ inferInstance
  have : P₀.Faithful := hP₀ ▸ inferInstance
  let adj₁ : P₀ ⊣ (hoFunctor.map G₀.hom).toFunctor := adj₀
  let i₀ : hoObj (structureSheaf (Prestack.point k)) ≅
      hoObj (G₀.hom.app _ (structureSheaf (Prestack.prod W (Prestack.point k)))) :=
    asIso (adj₁.unit.app (hoObj (structureSheaf (Prestack.point k)))) ≪≫
      (hoFunctor.map G₀.hom).toFunctor.mapIso (eqToIso (congrArg hoObj
        (underlyingPullback_structureSheaf (Prestack.prod.snd W (Prestack.point k)))))
  obtain ⟨i⟩ := hG (structureSheaf (Prestack.prod W (Prestack.point k)))
  let a : hoPullback (Prestack.prod.snd W D) ⊣ (hoFunctor.map G.hom).toFunctor :=
    adj.homotopyCategoryAdjunction
  let σ := Prestack.prod.lift (toPoint D ≫ w) (𝟙 D)
  let s : hoPullback (Prestack.prod.snd W D) ⋙ hoPullback σ ≅ 𝟭 _ := eqToIso (by
    rw [← hoPullback_comp, Prestack.prod.lift_snd, hoPullback, underlyingPullback_id,
      hoFunctor.map_id]
    rfl)
  let f := Prestack.prod.map (𝟙 W) (toPoint D)
  let R := (hoFunctor.map G.hom).toFunctor
  have hs : (underlyingPullback (Prestack.prod.snd W D)).app (op ⦋0⦌) (structureSheaf D) =
      (underlyingPullback f).app (op ⦋0⦌) (structureSheaf (Prestack.prod W (Prestack.point k))) :=
    (underlyingPullback_structureSheaf _).trans (underlyingPullback_structureSheaf f).symm
  let j₁ : R.obj ((hoPullback (Prestack.prod.snd W D)).obj (hoObj (structureSheaf D))) ≅
      hoObj (G.hom.app _ ((underlyingPullback f).app (op ⦋0⦌)
        (structureSheaf (Prestack.prod W (Prestack.point k))))) :=
    eqToIso (congrArg (fun M => R.obj (hoObj M)) hs)
  let j₂ : hoObj (G.hom.app _ ((underlyingPullback f).app (op ⦋0⦌)
        (structureSheaf (Prestack.prod W (Prestack.point k))))) ≅
      (hoPullback (toPoint D)).obj
        (hoObj (G₀.hom.app _ (structureSheaf (Prestack.prod W (Prestack.point k))))) := i
  let j₃ : (hoPullback (toPoint D)).obj (hoObj (structureSheaf (Prestack.point k))) ≅
      hoObj (structureSheaf D) :=
    eqToIso (congrArg hoObj (underlyingPullback_structureSheaf (toPoint D)))
  let θ : R.obj ((hoPullback (Prestack.prod.snd W D)).obj (hoObj (structureSheaf D))) ≅
      hoObj (structureSheaf D) := j₁ ≪≫ j₂ ≪≫ (hoPullback (toPoint D)).mapIso i₀.symm ≪≫ j₃
  have : IsIso (a.unit.app (hoObj (structureSheaf D))) :=
    isIso_unit_app_of_section a (hoPullback σ) s θ (comp_comm_structureSheaf D)
  exact this

variable {π : D' ⟶ D} (hπ : (hoPullback π).ReflectsIsomorphisms)

include hW hπ in
/-- A sheaf on `W × D` that is trivial over a map detecting isomorphisms is pulled back. -/
theorem eq_pullbackClass_snd_of_eq_one {c : SheafClasses (Prestack.prod W D)}
    (h : pullbackClass (Prestack.prod.map (𝟙 W) π) c = 1) :
    c = pullbackClass (Prestack.prod.snd W D)
      (pullbackClass (Prestack.prod.lift (toPoint D ≫ w) (𝟙 D)) c) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  obtain ⟨G', adj', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D'
  obtain ⟨θ⟩ : Nonempty ((hoFunctor.map (G.hom ≫ underlyingPullback π)).toFunctor ≅
      (hoFunctor.map (underlyingPullback (Prestack.prod.map (𝟙 W) π) ≫ G'.hom)).toFunctor) := by
    have := (underlyingQCat (qcohMonoidal hq (Prestack.prod W D))).property
    have := (underlyingQCat (qcohMonoidal hq D')).property
    exact (areNaturallyEquivalent_pullback_prodSnd hq hW π adj adj').nonempty_iso_hoFunctor
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, ← sheafClass_structureSheaf, sheafClass_eq_iff] at h
  obtain ⟨e⟩ := h
  let R := (hoFunctor.map G.hom).toFunctor
  let R' := (hoFunctor.map G'.hom).toFunctor
  let a : hoPullback (Prestack.prod.snd W D) ⊣ R := adj.homotopyCategoryAdjunction
  let a' : hoPullback (Prestack.prod.snd W D') ⊣ R' := adj'.homotopyCategoryAdjunction
  let sq : hoPullback (Prestack.prod.snd W D) ⋙ hoPullback (Prestack.prod.map (𝟙 W) π) ≅
      hoPullback π ⋙ hoPullback (Prestack.prod.snd W D') := eqToIso (by
    rw [← hoPullback_comp, ← hoPullback_comp, Prestack.prod.map_snd])
  let bc : R ⋙ hoPullback π ≅ hoPullback (Prestack.prod.map (𝟙 W) π) ⋙ R' :=
    (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp G.hom _))).symm ≪≫ θ ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ G'.hom))
  let e' : (hoPullback (Prestack.prod.map (𝟙 W) π)).obj (hoObj M) ≅
      (hoPullback (Prestack.prod.snd W D')).obj (hoObj (structureSheaf D')) :=
    e ≪≫ eqToIso (congrArg hoObj (underlyingPullback_structureSheaf _).symm)
  have := reflectsIsomorphisms_pullback_prodMap hW hπ
  have : IsIso (a'.unit.app (hoObj (structureSheaf D'))) := isIso_unit_structureSheaf hW w hq adj'
  have := CategoryTheory.isIso_counit_app_of_isIso_unit a a' sq bc e' (comp_comm_structureSheaf _)
  let N : (QCoh D : SSet.{u + 1}) _⦋0⦌ := G.hom.app _ M
  have hM : Nonempty (hoObj M ≅
      hoObj ((underlyingPullback (Prestack.prod.snd W D)).app (op ⦋0⦌) N)) :=
    ⟨(asIso (a.counit.app (hoObj M))).symm⟩
  have hN : sheafClass M = pullbackClass (Prestack.prod.snd W D) (sheafClass N) :=
    (sheafClass_eq_iff.2 hM).trans (pullbackClass_sheafClass _ N).symm
  rw [hN, pullbackClass_pullbackClass (Prestack.prod.lift _ _), Prestack.prod.lift_snd,
    pullbackClass_sheafClass (𝟙 D), underlyingPullback_id]
  rfl

include hW hπ in
/-- **The seesaw principle over a covering of the base**: a line bundle on `W × D` that is pulled
back from `D'` over a map `D' ⟶ D` detecting isomorphisms is pulled back from `D`. -/
theorem eq_pullbackClass_snd_of_test {c : SheafClasses (Prestack.prod W D)} (hc : IsUnit c)
    {c' : SheafClasses D'}
    (h : pullbackClass (Prestack.prod.map (𝟙 W) π) c = pullbackClass (Prestack.prod.snd W D') c') :
    c = pullbackClass (Prestack.prod.snd W D)
      (pullbackClass (Prestack.prod.lift (toPoint D ≫ w) (𝟙 D)) c) := by
  let σ := Prestack.prod.lift (toPoint D ≫ w) (𝟙 D)
  let σ' := Prestack.prod.lift (toPoint D' ≫ w) (𝟙 D')
  let f := Prestack.prod.map (𝟙 W) π
  let ρ := Prestack.prod.snd W D ≫ σ
  obtain ⟨v, rfl⟩ := hc
  have hf : f ≫ ρ = Prestack.prod.snd W D' ≫ σ' ≫ f := by
    rw [← Category.assoc, Prestack.prod.map_snd, Category.assoc]
    congr 1
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst,
        Category.comp_id, Prestack.prod.lift_fst, ← Category.assoc]
      exact congrArg (· ≫ w) (toPoint_ext _ _)
    · rw [Category.assoc, Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd,
        Category.comp_id, ← Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
  have hσ : σ ≫ ρ = σ := by
    rw [← Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
  have hmul : ∀ {Y : Prestack k} (g : Y ⟶ Prestack.prod W D),
      pullbackClass (g ≫ ρ) (Units.val v) = pullbackClass g (Units.val v) →
      pullbackClass g (Units.val (v * (Units.map (pullbackClass ρ) v)⁻¹)) = 1 := fun {Y} g hg => by
    rw [← Units.coe_map, Units.val_eq_one, map_mul, map_inv, mul_inv_eq_one]
    refine Units.ext ?_
    change pullbackClass g (Units.val v) = pullbackClass g (pullbackClass ρ (Units.val v))
    rw [pullbackClass_pullbackClass, hg]
  have h₂ := eq_pullbackClass_snd_of_eq_one hW w hπ (hmul f (by
    rw [hf, ← pullbackClass_pullbackClass, ← pullbackClass_pullbackClass, h,
      pullbackClass_pullbackClass σ', Prestack.prod.lift_snd]
    obtain ⟨M, rfl⟩ := exists_sheafClass_eq c'
    rw [pullbackClass_sheafClass (𝟙 D'), underlyingPullback_id]
    rfl))
  rw [hmul σ (by rw [hσ]), map_one, Units.val_eq_one, mul_inv_eq_one] at h₂
  exact (congrArg Units.val h₂).trans (pullbackClass_pullbackClass _ _ _).symm

include hW hπ in
/-- **Triviality on a triple product**: a sheaf on `(W × Y) × D` that is trivial over `D'` and over
the point of `W` is trivial. -/
theorem eq_one_of_test {Y : Prestack k} (hY : IsPerfectArtinStack Y)
    {c : SheafClasses (Prestack.prod (Prestack.prod W Y) D)}
    (h : pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod W Y)) π) c = 1)
    (h₀ : pullbackClass
      (Prestack.prod.map (Prestack.prod.lift (toPoint Y ≫ w) (𝟙 Y)) (𝟙 D)) c = 1) : c = 1 := by
  let R : ∀ V : Prestack k, Prestack.prod W (Prestack.prod Y V) ⟶
      Prestack.prod (Prestack.prod W Y) V := fun V =>
    Prestack.prod.lift (Prestack.prod.map (𝟙 W) (Prestack.prod.fst Y V))
      (Prestack.prod.snd W _ ≫ Prestack.prod.snd Y V)
  let R' : Prestack.prod (Prestack.prod W Y) D ⟶ Prestack.prod W (Prestack.prod Y D) :=
    Prestack.prod.lift (Prestack.prod.fst _ D ≫ Prestack.prod.fst W Y)
      (Prestack.prod.map (Prestack.prod.snd W Y) (𝟙 D))
  have hR : R' ≫ R D = 𝟙 _ := by
    refine Prestack.prod.hom_ext (Prestack.prod.hom_ext ?_ ?_) ?_
    · simp only [R, R', Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst,
        Category.id_comp, Category.comp_id]
    · simp only [R, R', Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_snd,
        Category.id_comp]
      rw [← Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_fst]
    · simp only [R, R', Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
      rw [← Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd, Category.comp_id]
  have hRn : Prestack.prod.map (𝟙 W) (Prestack.prod.map (𝟙 Y) π) ≫ R D =
      R D' ≫ Prestack.prod.map (𝟙 _) π := by
    refine Prestack.prod.hom_ext ?_ ?_
    · simp only [R, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst, Category.comp_id,
        Prestack.prod.map_map]
    · simp only [R, Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd]
      rw [← Category.assoc, Prestack.prod.map_snd, Category.assoc, Prestack.prod.map_snd,
        ← Category.assoc (Prestack.prod.lift _ _), Prestack.prod.lift_snd, Category.assoc]
  have hRw : Prestack.prod.lift (toPoint (Prestack.prod Y D) ≫ w) (𝟙 _) ≫ R D =
      Prestack.prod.map (Prestack.prod.lift (toPoint Y ≫ w) (𝟙 Y)) (𝟙 D) := by
    refine Prestack.prod.hom_ext (Prestack.prod.hom_ext ?_ ?_) ?_
    · simp only [R, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst, Category.comp_id]
      rw [← Category.assoc]
      exact congrArg (· ≫ w) (toPoint_ext _ _)
    · simp only [R, Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_fst,
        Prestack.prod.map_snd, Prestack.prod.lift_snd, Category.comp_id]
      rw [← Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
    · simp only [R, Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_snd, Category.comp_id]
      rw [← Category.assoc, Prestack.prod.lift_snd, Category.id_comp]
  have h₁ := eq_pullbackClass_snd_of_eq_one hW w (reflectsIsomorphisms_pullback_prodMap hY hπ)
    (c := pullbackClass (R D) c) (by
      rw [pullbackClass_pullbackClass, hRn, ← pullbackClass_pullbackClass, h, map_one])
  rw [pullbackClass_pullbackClass (Prestack.prod.lift _ _), hRw, h₀, map_one] at h₁
  have h₂ := congrArg (pullbackClass R') h₁
  rw [pullbackClass_pullbackClass, hR, map_one] at h₂
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  rwa [pullbackClass_sheafClass, underlyingPullback_id] at h₂

end Seesaw

end DerivedGeometry.Prestack

end SatakeTheory.RankOne

end
