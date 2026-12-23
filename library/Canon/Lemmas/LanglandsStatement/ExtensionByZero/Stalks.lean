import Canon.LanglandsStatement.ExtensionByZero
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Stalks of an extension by zero

The stalk of `M_Z` at a point of `Z` is that of `M`, and it is zero elsewhere; hence `M ↦ M_Z` is
an exact functor.

## Main results

* `LanglandsStatement.isZero_stalkAb_extendByZero`, `LanglandsStatement.stalkExtendByZeroIso`.
* `LanglandsStatement.shortExact_map_extendByZero`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

instance (M : SheafOfModules.{u} R) (U : Opens X) : Mono (sectionsSupportedInι M U) := by
  refine ⟨fun {Q} g g' h => ?_⟩
  refine SheafOfModules.hom_ext ((cancel_mono (supportedInSubmodule M U).ι).1 ?_)
  exact congrArg SheafOfModules.Hom.val h

theorem sectionsSupportedInOfLE_ι (M : SheafOfModules.{u} R) {U U' : Opens X} (h : U ≤ U') :
    sectionsSupportedInOfLE M h ≫ sectionsSupportedInι M U' = sectionsSupportedInι M U :=
  rfl

theorem sectionsSupportedInMap_ι {M N : SheafOfModules.{u} R} (f : M ⟶ N) (U : Opens X) :
    sectionsSupportedInMap f U ≫ sectionsSupportedInι N U = sectionsSupportedInι M U ≫ f :=
  rfl

instance (M : SheafOfModules.{u} R) {U U' : Opens X} (h : U ≤ U') :
    Mono (sectionsSupportedInOfLE M h) :=
  mono_of_mono_fac (sectionsSupportedInOfLE_ι M h)

/-- The sections supported in an open have the stalk of the sheaf at a point of it. -/
theorem isIso_stalkAb_sectionsSupportedInι (M : SheafOfModules.{u} R) {U : Opens X} {x : X}
    (hx : x ∈ U) : IsIso ((stalkAb R x).map (sectionsSupportedInι M U)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(AddCommGrpCat.mono_iff_injective _).1 inferInstance, fun t => ?_⟩
  obtain ⟨W, hW, s, rfl⟩ := exists_stalkGerm_eq t
  have hs : restrictSection M (inf_le_left : W ⊓ U ≤ W) s ∈
      (supportedInSubmodule M U).obj (op (W ⊓ U)) := fun y hy hyU => absurd hy.2 hyU
  refine ⟨stalkGerm _ (W ⊓ U) x ⟨hW, hx⟩ ⟨_, hs⟩, ?_⟩
  refine (stalkAb_map_stalkGerm _ _ _ _ _).trans ?_
  exact TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE inf_le_left) x _ s

/-- The sections supported in an open have stalk zero outside it. -/
theorem isZero_stalkAb_sectionsSupportedIn (M : SheafOfModules.{u} R) {U : Opens X} {x : X}
    (hx : x ∉ U) : IsZero ((stalkAb R x).obj (sectionsSupportedIn M U)) := by
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => ?_⟩
  suffices h : ∀ t : (stalkAb R x).obj (sectionsSupportedIn M U), t = 0 from (h a).trans (h b).symm
  intro t
  obtain ⟨W, hW, s, rfl⟩ := exists_stalkGerm_eq t
  obtain ⟨V, hV, hxV, hsV⟩ := s.2 x hW hx
  have h0 : (sectionsSupportedIn M U).val.presheaf.map (homOfLE hV).op s = 0 := Subtype.ext hsV
  refine ((TopCat.Presheaf.germ_res_apply (sectionsSupportedIn M U).val.presheaf
    (homOfLE hV) x hxV s).symm).trans ?_
  exact (congrArg _ h0).trans (map_zero _)

variable {Z : Set X} (hZ : IsLocallyClosed Z)

/-- The projection to an extension by zero. -/
def extendByZeroπ (M : SheafOfModules.{u} R) :
    sectionsSupportedIn M (coborderOpens hZ) ⟶ (extendByZero hZ).obj M :=
  cokernel.π _

instance (M : SheafOfModules.{u} R) : Epi (extendByZeroπ hZ M) :=
  inferInstanceAs (Epi (cokernel.π _))

theorem extendByZeroπ_map {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    extendByZeroπ hZ M ≫ (extendByZero hZ).map f =
      sectionsSupportedInMap f _ ≫ extendByZeroπ hZ N :=
  cokernel.π_desc _ _ _

instance : (extendByZero (R := R) hZ).Additive where
  map_add {M N f g} := by
    rw [← cancel_epi (extendByZeroπ hZ M), Preadditive.comp_add, extendByZeroπ_map,
      extendByZeroπ_map, extendByZeroπ_map, ← Preadditive.add_comp]
    refine congrArg (· ≫ extendByZeroπ hZ N) ((cancel_mono (sectionsSupportedInι N _)).1 ?_)
    simp only [Preadditive.add_comp, sectionsSupportedInMap_ι, Preadditive.comp_add]

instance {k : Type*} [Semiring k] [Linear k (SheafOfModules.{u} R)] :
    (extendByZero (R := R) hZ).Linear k where
  map_smul {M N} f c := by
    rw [← cancel_epi (extendByZeroπ hZ M), Linear.comp_smul, extendByZeroπ_map, extendByZeroπ_map,
      ← Linear.smul_comp]
    refine congrArg (· ≫ extendByZeroπ hZ N) ((cancel_mono (sectionsSupportedInι N _)).1 ?_)
    simp only [Linear.smul_comp, sectionsSupportedInMap_ι, Linear.comp_smul]

/-- The defining short exact sequence of a quotient of sections with supports. -/
theorem shortExact_supportedQuotient (M : SheafOfModules.{u} R) {U W : Opens X} (h : W ≤ U) :
    (ShortComplex.mk (sectionsSupportedInOfLE M h) (cokernel.π _)
      (cokernel.condition _)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

/-- A quotient of sections with supports has stalk zero outside the difference of the opens. -/
theorem isZero_stalkAb_supportedQuotient (M : SheafOfModules.{u} R) {U W : Opens X} (h : W ≤ U)
    {x : X} (hx : x ∈ U → x ∈ W) :
    IsZero ((stalkAb R x).obj (cokernel (sectionsSupportedInOfLE M h))) := by
  have hS := (shortExact_supportedQuotient M h).map_of_exact (stalkAb R x)
  by_cases hc : x ∈ U
  · have h₁ := isIso_stalkAb_sectionsSupportedInι M (hx hc)
    have h₂ := isIso_stalkAb_sectionsSupportedInι M hc
    have : IsIso ((stalkAb R x).map (sectionsSupportedInOfLE M h)) :=
      IsIso.of_isIso_fac_right (((stalkAb R x).map_comp _ _).symm.trans
        (congrArg (stalkAb R x).map (sectionsSupportedInOfLE_ι M h)))
    exact hS.isIso_f_iff.1 this
  · have := hS.epi_g
    exact IsZero.of_epi ((stalkAb R x).map (cokernel.π (sectionsSupportedInOfLE M h)))
      (isZero_stalkAb_sectionsSupportedIn M hc)

/-- The projection is an isomorphism on the stalks at the points outside the smaller open. -/
theorem isIso_stalkAb_supportedQuotientπ (M : SheafOfModules.{u} R) {U W : Opens X} (h : W ≤ U)
    {x : X} (hx : x ∉ W) :
    IsIso ((stalkAb R x).map (cokernel.π (sectionsSupportedInOfLE M h))) :=
  ((shortExact_supportedQuotient M h).map_of_exact (stalkAb R x)).isIso_g_iff.2
    (isZero_stalkAb_sectionsSupportedIn M hx)

theorem mem_iff_mem_coborder_not_mem_exterior {x : X} :
    x ∈ Z ↔ x ∈ coborderOpens hZ ∧ x ∉ exteriorOpens Z := by
  refine ⟨fun h => ⟨subset_coborder h, fun h' => h' (subset_closure h)⟩, fun ⟨h, h'⟩ => ?_⟩
  have h₁ : x ∈ coborder Z := h
  rw [coborder_eq_union_closure_compl] at h₁
  exact h₁.resolve_right h'

/-- The extension by zero has stalk zero outside its subset. -/
theorem isZero_stalkAb_extendByZero (M : SheafOfModules.{u} R) {x : X} (hx : x ∉ Z) :
    IsZero ((stalkAb R x).obj ((extendByZero hZ).obj M)) :=
  isZero_stalkAb_supportedQuotient M (exteriorOpens_le hZ) fun hc =>
    by_contra fun he => hx ((mem_iff_mem_coborder_not_mem_exterior hZ).2 ⟨hc, he⟩)

/-- The projection is an isomorphism on the stalks at the points of the subset. -/
theorem isIso_stalkAb_extendByZeroπ (M : SheafOfModules.{u} R) {x : X} (hx : x ∈ Z) :
    IsIso ((stalkAb R x).map (extendByZeroπ hZ M)) :=
  isIso_stalkAb_supportedQuotientπ M (exteriorOpens_le hZ)
    ((mem_iff_mem_coborder_not_mem_exterior hZ).1 hx).2

/-- The stalk of the extension by zero at a point of the subset is that of the sheaf. -/
def stalkExtendByZeroIso (M : SheafOfModules.{u} R) {x : X} (hx : x ∈ Z) :
    (stalkAb R x).obj ((extendByZero hZ).obj M) ≅ (stalkAb R x).obj M :=
  haveI := isIso_stalkAb_extendByZeroπ hZ M hx
  haveI := isIso_stalkAb_sectionsSupportedInι M ((mem_iff_mem_coborder_not_mem_exterior hZ).1 hx).1
  (asIso ((stalkAb R x).map (extendByZeroπ hZ M))).symm ≪≫
    asIso ((stalkAb R x).map (sectionsSupportedInι M _))

theorem map_extendByZeroπ_stalkExtendByZeroIso (M : SheafOfModules.{u} R) {x : X} (hx : x ∈ Z) :
    (stalkAb R x).map (extendByZeroπ hZ M) ≫ (stalkExtendByZeroIso hZ M hx).hom =
      (stalkAb R x).map (sectionsSupportedInι M _) := by
  simp [stalkExtendByZeroIso]

/-- The stalk isomorphism is natural in the sheaf. -/
@[reassoc]
theorem stalkExtendByZeroIso_naturality {M N : SheafOfModules.{u} R} (f : M ⟶ N) {x : X}
    (hx : x ∈ Z) :
    (stalkAb R x).map ((extendByZero hZ).map f) ≫ (stalkExtendByZeroIso hZ N hx).hom =
      (stalkExtendByZeroIso hZ M hx).hom ≫ (stalkAb R x).map f := by
  rw [← cancel_epi ((stalkAb R x).map (extendByZeroπ hZ M)), ← Category.assoc,
    ← Functor.map_comp, extendByZeroπ_map, Functor.map_comp, Category.assoc,
    map_extendByZeroπ_stalkExtendByZeroIso, ← Functor.map_comp, sectionsSupportedInMap_ι,
    Functor.map_comp, ← Category.assoc, map_extendByZeroπ_stalkExtendByZeroIso]

theorem stalkExtendByZeroIso_inv_naturality {M N : SheafOfModules.{u} R} (f : M ⟶ N) {x : X}
    (hx : x ∈ Z) :
    (stalkExtendByZeroIso hZ M hx).inv ≫ (stalkAb R x).map ((extendByZero hZ).map f) =
      (stalkAb R x).map f ≫ (stalkExtendByZeroIso hZ N hx).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, stalkExtendByZeroIso_naturality]

/-- A sequence that is short exact on the stalks at the points of the subset becomes short exact
on extension by zero. -/
theorem shortExact_map_extendByZero_of_stalks {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : ∀ x ∈ Z, (S.map (stalkAb R x)).ShortExact) :
    (S.map (extendByZero hZ)).ShortExact := by
  rw [shortExact_iff_stalkAb]
  intro x
  by_cases hx : x ∈ Z
  · exact ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (stalkExtendByZeroIso hZ _ hx).symm (stalkExtendByZeroIso hZ _ hx).symm
        (stalkExtendByZeroIso hZ _ hx).symm
        (stalkExtendByZeroIso_inv_naturality hZ S.f hx)
        (stalkExtendByZeroIso_inv_naturality hZ S.g hx))
      (hS x hx)
  · have h := fun M => isZero_stalkAb_extendByZero (R := R) hZ M hx
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (h _))
      ⟨fun _ _ _ => (h _).eq_of_tgt _ _⟩ ⟨fun _ _ _ => (h _).eq_of_src _ _⟩

/-- Extension by zero maps short exact sequences to short exact sequences. -/
theorem shortExact_map_extendByZero {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : S.ShortExact) : (S.map (extendByZero hZ)).ShortExact :=
  shortExact_map_extendByZero_of_stalks hZ fun x _ => hS.map_of_exact (stalkAb R x)

end LanglandsStatement
