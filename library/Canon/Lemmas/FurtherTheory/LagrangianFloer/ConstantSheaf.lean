/-
The local system of a trivial double cover is the constant sheaf.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Resolution
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemPullback

/-!
# Constant sheaves and trivial double covers

The inverse image of a constant sheaf is constant, and the local system of a double cover with a
continuous section is the constant sheaf.

## Main results

* `FurtherTheory.LagrangianFloer.isIso_adjunct_unitSheafMap`: inverse images of constant sheaves.
* `FurtherTheory.LagrangianFloer.trivialLocalSystemIso`: the local system of a trivial cover.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal
  FarTopology.CochainSheaf

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [CommRing k]

section Constant

/-- The presheaf of constants. -/
abbrev constantPresheaf (X : TopCat.{0}) : X.Presheaf (ModuleCat.{0} k) :=
  (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of k k)

variable {k} {X Y : TopCat.{0}}

/-- Every germ of the presheaf of constants is that of a constant. -/
theorem exists_germ_constantPresheaf_eq {x : X} (z : (constantPresheaf k X).stalk x) :
    ∃ c : k, ∀ (V : Opens X) (hV : x ∈ V), (constantPresheaf k X).germ V x hV c = z := by
  obtain ⟨W, hW, c, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ z
  exact ⟨c, fun V hV => TopCat.Presheaf.germ_ext (constantPresheaf k X) (V ⊓ W) ⟨hV, hW⟩
    (homOfLE inf_le_left) (homOfLE inf_le_right) rfl⟩

/-- Constants with the same germ are equal. -/
theorem germ_constantPresheaf_injective {x : X} {V : Opens X} (hV : x ∈ V) {c c' : k}
    (h : (constantPresheaf k X).germ V x hV c = (constantPresheaf k X).germ V x hV c') :
    c = c' := by
  obtain ⟨_, _, _, _, e⟩ := TopCat.Presheaf.germ_eq (constantPresheaf k X) x hV hV c c' h
  exact e

variable (k) in
/-- Constants pull back to constants. -/
def constantPresheafMap (g : Y ⟶ X) :
    constantPresheaf k X ⟶ (TopCat.Presheaf.pushforward _ g).obj (constantPresheaf k Y) where
  app _ := 𝟙 _

variable (k) in
/-- The map from a constant sheaf to the direct image of a constant sheaf. -/
def unitSheafMap (g : Y ⟶ X) :
    unitSheaf k X ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).obj (unitSheaf k Y) :=
  ⟨sheafifyLift (Opens.grothendieckTopology X) (constantPresheafMap k g ≫
    Functor.whiskerLeft (Opens.map g).op (toSheafify _ (constantPresheaf k Y)))
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).obj (unitSheaf k Y)).property⟩

/-- **The inverse image of a constant sheaf is constant.** -/
theorem isIso_adjunct_unitSheafMap (g : Y ⟶ X) : IsIso
    (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) g).homEquiv _ _).symm
      (unitSheafMap k g)) := by
  refine isIso_adjunct_of_stalkTranspose _ fun y =>
    isIso_stalkTranspose_sheafifyLift _ y ?_ _
  have h (c : k) : stalkTranspose g (constantPresheafMap k g) y
      ((constantPresheaf k X).germ ⊤ (g y) trivial c) = (constantPresheaf k Y).germ ⊤ y trivial c :=
    ConcreteCategory.congr_hom (germ_stalkTranspose (constantPresheafMap k g) y ⊤ trivial) c
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a a' e => ?_, fun b => ?_⟩
  · obtain ⟨c, hc⟩ := exists_germ_constantPresheaf_eq a
    obtain ⟨c', hc'⟩ := exists_germ_constantPresheaf_eq a'
    rw [← hc ⊤ trivial, ← hc' ⊤ trivial] at e ⊢
    exact congrArg _ (germ_constantPresheaf_injective (V := ⊤) trivial
      ((h c).symm.trans (e.trans (h c'))))
  · obtain ⟨c, hc⟩ := exists_germ_constantPresheaf_eq b
    exact ⟨_, (h c).trans (hc ⊤ trivial)⟩

/-- A map of presheaves which is bijective on germs gives an isomorphism of sheaves. -/
theorem isIso_presheafToSheaf_map {P P' : X.Presheaf (ModuleCat.{0} k)} {b : P ⟶ P'}
    (hb : ∀ x, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map b)) :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)).map b) := by
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2 fun x => ?_
  have h₁ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) P
  have h₂ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) P'
  have e := congrArg (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map
    (toSheafify_naturality (Opens.grothendieckTopology X) b)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₁ (e ▸ IsIso.comp_isIso' (hb x) h₂)

end Constant

section Trivial

variable {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p) {s : C(U, Q)} (hs : ∀ x, p (s x) = x)

include hp hs in
theorem isClopen_sheet : IsClopen {y | s (p y) = y} := by
  have h : Continuous fun y => s (p y) := s.continuous.comp hp.1.continuous
  have e : p ∘ (fun y => s (p y)) = p ∘ id := funext fun y => hs (p y)
  exact ⟨hp.1.isSeparatedMap.isClosed_eqLocus h continuous_id e,
    hp.1.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus h continuous_id e⟩

include hs in
theorem sheetSwap_eq_of_ne {y : Q} (hy : s (p y) ≠ y) : s (p y) = hp.sheetSwap y :=
  Set.eq_of_ne_of_ncard_preimage_eq_two hp.2 hy (hs _) (hp.otherPoint_ne y) (hp.apply_otherPoint y)

open Classical in
/-- The sign of a point of a double cover with a section: one on the section. -/
def sheetSign (p : Q → U) (s : C(U, Q)) (y : Q) : k :=
  if s (p y) = y then 1 else -1

include hs in
theorem sheetSign_section (x : U) : sheetSign k p s (s x) = 1 :=
  if_pos (congrArg s (hs x))

include hs in
theorem sheetSign_mem (V : Opens (TopCat.of U)) :
    (fun y : p ⁻¹' V => sheetSign k p s y) ∈ oddFunctions k hp V := by
  have hc : IsLocallyConstant (sheetSign k p s) := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun y => ?_
    by_cases hy : s (p y) = y
    · exact ⟨_, (isClopen_sheet hp hs).isOpen, hy, fun z hz => (if_pos hz).trans (if_pos hy).symm⟩
    · exact ⟨_, (isClopen_sheet hp hs).compl.isOpen, hy,
        fun z hz => (if_neg hz).trans (if_neg hy).symm⟩
  refine ⟨hc.comp_continuous continuous_subtype_val, fun y h h' => ?_⟩
  have e : s (p (hp.sheetSwap y)) = s (p y) := congrArg s (hp.apply_otherPoint y)
  by_cases hy : s (p y) = y
  · exact (if_neg fun h => hp.otherPoint_ne y (h.symm.trans (e.trans hy))).trans
      (congrArg Neg.neg (if_pos hy).symm)
  · exact (if_pos (e.trans (sheetSwap_eq_of_ne hp hs hy))).trans
      ((neg_neg _).symm.trans (congrArg Neg.neg (if_neg hy).symm))

/-- Constants as odd functions on a double cover with a section. -/
def constantToOdd : constantPresheaf k (TopCat.of U) ⟶ oddFunctionPresheaf k hp where
  app V := ModuleCat.ofHom
    (LinearMap.toSpanSingleton k (oddFunctions k hp V.unop) ⟨_, sheetSign_mem k hp hs V.unop⟩)

/-- The constant sheaf is the sheaf of odd functions. -/
theorem isIso_constantToOdd : IsIso ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of U))
    (ModuleCat.{0} k)).map (constantToOdd k hp hs)) := by
  refine isIso_presheafToSheaf_map fun x => (ConcreteCategory.isIso_iff_bijective _).2 ?_
  have h (c : k) : (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map (constantToOdd k hp hs)
      ((constantPresheaf k (TopCat.of U)).germ ⊤ x trivial c) =
        (oddFunctionPresheaf k hp).germ ⊤ x trivial ((constantToOdd k hp hs).app (op ⊤) c) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x trivial (constantToOdd k hp hs) c
  have h' (c : k) : ((constantToOdd k hp hs).app (op ⊤) c).1 ⟨s x, trivial⟩ = c :=
    (congrArg (c • ·) (sheetSign_section k hs x)).trans (mul_one c)
  refine ⟨fun a a' e => ?_, fun b => ?_⟩
  · obtain ⟨c, hc⟩ := exists_germ_constantPresheaf_eq a
    obtain ⟨c', hc'⟩ := exists_germ_constantPresheaf_eq a'
    rw [← hc ⊤ trivial, ← hc' ⊤ trivial] at e ⊢
    refine congrArg _ ((h' c).symm.trans (Eq.trans ?_ (h' c')))
    exact (germ_oddFunction_eq_iff (V := ⊤) (W := ⊤) _ _ (hs x) trivial trivial).1
      ((h c).symm.trans (e.trans (h c')))
  · obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ b
    have hx : p (s x) ∈ V := (hs x).symm ▸ hV
    exact ⟨_, (h (t.1 ⟨s x, hx⟩)).trans
      ((germ_oddFunction_eq_iff (V := ⊤) _ t (hs x) trivial hV).2 (h' _))⟩

/-- **The local system of a double cover with a section is the constant sheaf.** -/
def trivialLocalSystemIso :
    (CochainComplex.singleFunctor _ 0).obj (unitSheaf k (TopCat.of U)) ≅ localSystem k hp :=
  (CochainComplex.singleFunctor _ 0).mapIso
    (@asIso _ _ _ _ ((presheafToSheaf _ _).map (constantToOdd k hp hs))
      (isIso_constantToOdd k hp hs))

end Trivial

end FurtherTheory.LagrangianFloer

end
