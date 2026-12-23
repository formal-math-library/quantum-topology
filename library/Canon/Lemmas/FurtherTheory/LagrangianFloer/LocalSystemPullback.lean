/-
The inverse image of the local system of a double cover.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemMap
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm

/-!
# Inverse images of local systems

The germ of an odd function on a double cover is determined by the value at a point of the fibre,
which is arbitrary.  So the inverse image of the local system of a double cover along a continuous
map is the local system of the inverse image of the cover.

## Main results

* `FurtherTheory.LagrangianFloer.isIso_adjunct_localSystemMap`: the adjunct of the map of local
  systems is an isomorphism.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- The adjunct of a map of complexes in degree zero is an isomorphism if that of the map is. -/
theorem isIso_adjunct_single {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]
    {G : A ⥤ B} {F : B ⥤ A} [G.Additive] [F.Additive] (adj : G ⊣ F) {X : A} {Y : B}
    (a : X ⟶ F.obj Y) (ha : IsIso ((adj.homEquiv _ _).symm a)) :
    IsIso ((adj.mapComplexes.homEquiv _ _).symm ((HomologicalComplex.single _ (.up ℤ) 0).map a ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app Y)) := by
  rw [Adjunction.homEquiv_counit] at ha ⊢
  have (n : ℤ) : IsIso (((G.mapHomologicalComplex (.up ℤ)).map
      ((HomologicalComplex.single _ (.up ℤ) 0).map a ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app Y) ≫
          adj.mapComplexes.counit.app _).f n) := by
    change IsIso (G.map _ ≫ adj.counit.app _)
    by_cases hn : n = 0
    · subst hn
      let x := HomologicalComplex.singleObjXSelf (.up ℤ) 0 X
      let y := HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y
      have e : ((HomologicalComplex.single _ (.up ℤ) 0).map a ≫
          (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app Y).f 0 =
          x.hom ≫ a ≫ F.map y.inv :=
        (congrArg₂ (· ≫ ·) (HomologicalComplex.single_map_f_self _ _ a)
          (HomologicalComplex.singleMapHomologicalComplex_inv_app_self ..)).trans
            ((Category.assoc _ _ _).trans (congrArg (x.hom ≫ ·) ((Category.assoc _ _ _).trans
              (congrArg (a ≫ ·) (Iso.inv_hom_id_assoc _ _)))))
      have h : G.map (x.hom ≫ a ≫ F.map y.inv) ≫ adj.counit.app _ =
          G.map x.hom ≫ (G.map a ≫ adj.counit.app Y) ≫ y.inv := by
        simp
      exact (congrArg (G.map · ≫ adj.counit.app _) e).trans h ▸ inferInstance
    · have hX := G.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X n hn)
      exact isIso_of_source_target_iso_zero _ hX.isoZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Y n hn).isoZero
  exact HomologicalComplex.Hom.isIso_of_components _

section Sheaf

variable {k : Type} [Ring k] {U U' : TopCat.{0}} {G : U' ⟶ U}

/-- The adjunct of a map of sheaves is an isomorphism if the maps of germs are. -/
theorem isIso_adjunct_of_stalkTranspose {F : U.Sheaf (ModuleCat.{0} k)}
    {F' : U'.Sheaf (ModuleCat.{0} k)} (a : F ⟶ (TopCat.Sheaf.pushforward _ G).obj F')
    (h : ∀ x, IsIso (stalkTranspose G a.hom x)) : IsIso
      (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G).homEquiv _ _).symm a) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2 fun x => ?_
  have e : pullbackStalkHom G F x ≫ (moduleStalk k x).map ((adj.homEquiv F F').symm a) =
      stalkTranspose G a.hom x :=
    (stalkTranspose_comp _ _ x).symm.trans (congrArg (fun b => stalkTranspose G b x)
      (congrArg (·.hom) ((adj.homEquiv_unit _ _ _).symm.trans
        ((adj.homEquiv F F').apply_symm_apply a))))
  have h₁ := isIso_pullbackStalkHom G F x
  have h₂ := e.symm ▸ h x
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (pullbackStalkHom G F x) _ h₁ h₂

/-- The map of germs given by the sheafification of a map of presheaves. -/
theorem isIso_stalkTranspose_sheafifyLift {P : U.Presheaf (ModuleCat.{0} k)}
    {P' : U'.Presheaf (ModuleCat.{0} k)} (b : P ⟶ (TopCat.Presheaf.pushforward _ G).obj P') (x : U')
    (hb : IsIso (stalkTranspose G b x)) (h) : IsIso (stalkTranspose G (sheafifyLift
      (Opens.grothendieckTopology U) (b ≫ Functor.whiskerLeft (Opens.map G).op
        (toSheafify (Opens.grothendieckTopology U') P')) h) x) := by
  have h₁ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (G x) (ModuleCat.{0} k) P
  have h₂ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) P'
  have e := (comp_stalkTranspose _ _ x).symm.trans ((congrArg (fun a => stalkTranspose G a x)
    (toSheafify_sheafifyLift _ _ h)).trans (stalkTranspose_comp b (toSheafify _ P') x))
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₁ (e.symm ▸ IsIso.comp_isIso' hb h₂)

end Sheaf

section Odd

variable {k : Type} [CommRing k] {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  {hp : IsDoubleCovering p}

/-- An odd function which vanishes at a point vanishes near the fibre of the point. -/
theorem exists_eq_zero_of_apply_eq_zero {V : Set U} (hV : IsOpen V) {s : p ⁻¹' V → k}
    (hs : s ∈ oddFunctions k hp V) {y : Q} (hy : p y ∈ V) (h : s ⟨y, hy⟩ = 0) :
    ∃ W : Set U, IsOpen W ∧ p y ∈ W ∧ W ⊆ V ∧ ∀ z (hz : p z ∈ V), p z ∈ W → s ⟨z, hz⟩ = 0 := by
  have ho : IsOpen (Subtype.val '' (s ⁻¹' {0})) :=
    (hV.preimage hp.1.continuous).isOpenMap_subtype_val _ (hs.1.isOpen_fiber 0)
  refine ⟨_, hp.1.isOpenMap _ ho, ⟨y, ⟨⟨y, hy⟩, h, rfl⟩, rfl⟩, ?_, fun z hz => ?_⟩
  · rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
    exact z.2
  · rintro ⟨_, ⟨w, hw, rfl⟩, hwz⟩
    by_cases e : z = w
    · subst e
      exact hw
    · have e' : hp.sheetSwap w = z := Set.eq_of_ne_of_ncard_preimage_eq_two hp.2
        (hp.otherPoint_ne _) (hp.apply_otherPoint _) e hwz.symm
      subst e'
      exact (hs.2 w.1 w.2 hz).trans (neg_eq_zero.2 hw)

/-- Odd functions take every value at a given point. -/
theorem exists_oddFunction_apply_eq (y : Q) (a : k) : ∃ V : Set U, IsOpen V ∧ ∃ hy : p y ∈ V,
    ∃ s ∈ oddFunctions k hp V, s ⟨y, hy⟩ = a := by
  classical
  obtain ⟨A, B, hA, hB, hyA, hyB, hAB⟩ := hp.1.isSeparatedMap y (hp.sheetSwap y)
    (hp.apply_otherPoint y).symm (hp.otherPoint_ne y).symm
  let N := A ∩ hp.sheetSwap ⁻¹' B
  have hN : IsOpen N := hA.inter (hB.preimage hp.sheetSwap.continuous)
  have h₁ : ∀ z ∈ N, hp.sheetSwap z ∉ N := fun z hz h => Set.disjoint_left.1 hAB h.1 hz.2
  have h₂ : ∀ z, p z ∈ p '' N → z ∉ N → hp.sheetSwap z ∈ N := by
    rintro z ⟨w, hw, e⟩ hz
    have e' : w = hp.sheetSwap z := Set.eq_of_ne_of_ncard_preimage_eq_two hp.2
      (fun h : w = z => hz (h ▸ hw)) e (hp.otherPoint_ne z) (hp.apply_otherPoint z)
    exact e' ▸ hw
  refine ⟨p '' N, hp.1.isOpenMap _ hN, ⟨y, ⟨hyA, hyB⟩, rfl⟩, fun z => if z.1 ∈ N then a else -a,
    ⟨(IsLocallyConstant.iff_exists_open _).2 fun z => ?_, fun z h h' => ?_⟩, if_pos ⟨hyA, hyB⟩⟩
  · by_cases hz : z.1 ∈ N
    · exact ⟨_, hN.preimage continuous_subtype_val, hz, fun w hw => by
        rw [if_pos hz, if_pos (show w.1 ∈ N from hw)]⟩
    · exact ⟨_, (hN.preimage hp.sheetSwap.continuous).preimage continuous_subtype_val, h₂ z z.2 hz,
        fun w hw => by rw [if_neg hz, if_neg fun h => h₁ _ h hw]⟩
  · by_cases hz : z ∈ N
    · exact (if_neg (h₁ z hz)).trans (congrArg Neg.neg (if_pos hz).symm)
    · exact (if_pos (h₂ z h hz)).trans ((neg_neg a).symm.trans (congrArg Neg.neg (if_neg hz).symm))

/-- The germs of odd functions agree if and only if the values at a point of the fibre do. -/
theorem germ_oddFunction_eq_iff {V W : Opens (TopCat.of U)}
    (s : (oddFunctionPresheaf k hp).obj (op V)) (t : (oddFunctionPresheaf k hp).obj (op W)) {y : Q}
    {x : U} (hy : p y = x) (hV : x ∈ V) (hW : x ∈ W) :
    (oddFunctionPresheaf k hp).germ V x hV s = (oddFunctionPresheaf k hp).germ W x hW t ↔
      s.1 ⟨y, show p y ∈ V from hy ▸ hV⟩ = t.1 ⟨y, show p y ∈ W from hy ▸ hW⟩ := by
  subst hy
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, h', i, j, e⟩ := TopCat.Presheaf.germ_eq _ (p y) hV hW s t h
    exact congrFun (congrArg Subtype.val e) ⟨y, h'⟩
  · let F := oddFunctionPresheaf k hp
    obtain ⟨W', h₁, h₂, h₃, h⟩ := exists_eq_zero_of_apply_eq_zero (V ⊓ W).2
      (F.map (homOfLE inf_le_left).op s - F.map (homOfLE inf_le_right).op t).2 ⟨hV, hW⟩
      (sub_eq_zero.2 h)
    exact TopCat.Presheaf.germ_ext F ⟨W', h₁⟩ h₂ (homOfLE fun _ h => (h₃ h).1)
      (homOfLE fun _ h => (h₃ h).2)
      (Subtype.ext (funext fun z => sub_eq_zero.1 (h z.1 (h₃ z.2) z.2)))

variable {U' Q' : Type} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'}
  (hp' : IsDoubleCovering p') (G : C(U', U)) (m : C(Q', Q)) (hm : ∀ y, p (m y) = G (p' y))
  (hm' : ∀ y z, p' y = p' z → m y = m z → y = z)

/-- Pull back of odd functions along a map of double covers is bijective on germs. -/
theorem isIso_stalkTranspose_oddFunctionPresheafMap (x : U') :
    IsIso (stalkTranspose (TopCat.ofHom G) (oddFunctionPresheafMap k hp hp' G m hm hm') x) := by
  obtain ⟨y, rfl⟩ : ∃ y, p' y = x :=
    Set.nonempty_of_ncard_ne_zero (s := p' ⁻¹' {x}) (by rw [hp'.2]; norm_num)
  let b := oddFunctionPresheafMap k hp hp' G m hm hm'
  have hb {V : Opens (TopCat.of U)} (hV : G (p' y) ∈ V)
      (s : (oddFunctionPresheaf k hp).obj (op V)) :
      stalkTranspose (TopCat.ofHom G) b (p' y) ((oddFunctionPresheaf k hp).germ V _ hV s) =
        (oddFunctionPresheaf k hp').germ ((Opens.map (TopCat.ofHom G)).obj V) (p' y) hV
          (b.app (op V) s) :=
    ConcreteCategory.congr_hom (germ_stalkTranspose b (p' y) V hV) s
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a a' h => ?_, fun c => ?_⟩
  · obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ a
    obtain ⟨V', hV', s', rfl⟩ := TopCat.Presheaf.exists_germ_eq _ a'
    exact (germ_oddFunction_eq_iff s s' (hm y) hV hV').2
      ((germ_oddFunction_eq_iff (b.app (op V) s) (b.app (op V') s') rfl _ _).1
        ((hb hV s).symm.trans (h.trans (hb hV' s'))))
  · obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ c
    obtain ⟨V, hV, hy, s, hs, e⟩ := exists_oddFunction_apply_eq (hp := hp) (m y) (t.1 ⟨y, hW⟩)
    exact ⟨(oddFunctionPresheaf k hp).germ ⟨V, hV⟩ _ (hm y ▸ hy) ⟨s, hs⟩,
      (hb _ _).trans ((germ_oddFunction_eq_iff _ _ rfl _ _).2 e)⟩

/-- **The inverse image of the local system of a double cover is the local system of the inverse
image of the cover.** -/
theorem isIso_adjunct_localSystemMap :
    IsIso (((imageAdjunction k (TopCat.ofHom G)).homEquiv _ _).symm
      (localSystemMap k hp hp' G m hm hm')) :=
  isIso_adjunct_single _ _ (isIso_adjunct_of_stalkTranspose _ fun x =>
    isIso_stalkTranspose_sheafifyLift _ x
      (isIso_stalkTranspose_oddFunctionPresheafMap hp' G m hm hm' x) _)

end Odd

end FurtherTheory.LagrangianFloer

end
