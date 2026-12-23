import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Mathlib.Topology.Sheaves.Abelian

/-!
# Stalks of sheaves of modules

The stalk at a point is an exact functor from sheaves of modules on a topological space to abelian
groups; a complex is exact, and a map is an isomorphism or is zero, if it is so on all stalks.

## Main results

* `SheafOfModules.exact_iff_stalkAb`, `SheafOfModules.shortExact_iff_stalkAb`.
* `SheafOfModules.hom_ext_stalkAb`: maps are determined on stalks.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The underlying abelian sheaf of a sheaf of modules is an exact functor. -/
theorem preservesFiniteColimits_toSheaf : PreservesFiniteColimits (toSheaf.{u} R) := by
  suffices h : PreservesFiniteLimits (toSheaf.{u} R) ∧ PreservesFiniteColimits (toSheaf.{u} R) from
    h.2
  refine ((toSheaf.{u} R).exact_tfae.out 0 3).1 fun S hS => ?_
  have := hS.mono_f
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
      mono_f := inferInstanceAs (Mono ((toSheaf R).map S.f))
      epi_g := AlgebraicGeometry.Scheme.Modules.epi_toSheaf_map R S.g (hg := hS.epi_g) }

variable (R) in
/-- The underlying abelian sheaf, valued in sheaves on the space. -/
abbrev toTopSheaf : SheafOfModules.{u} R ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  toSheaf R

variable (R) in
/-- The stalk at a point, as a functor from sheaves of modules to abelian groups. -/
def stalkAb (x : X) : SheafOfModules.{u} R ⥤ AddCommGrpCat.{u} :=
  toTopSheaf R ⋙ TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

instance : (toTopSheaf R).Additive := inferInstanceAs (toSheaf.{u} R).Additive

instance : PreservesFiniteLimits (toTopSheaf R) :=
  inferInstanceAs (PreservesFiniteLimits (toSheaf.{u} R))

instance : PreservesFiniteColimits (toTopSheaf R) :=
  preservesFiniteColimits_toSheaf

instance : (toTopSheaf R).Faithful := inferInstanceAs (toSheaf.{u} R).Faithful

instance (x : X) : (stalkAb R x).Additive := by
  unfold stalkAb; infer_instance

instance (x : X) : PreservesFiniteLimits (stalkAb R x) := by
  unfold stalkAb
  exact comp_preservesFiniteLimits (toTopSheaf R) _

instance (x : X) : PreservesFiniteColimits (stalkAb R x) := by
  unfold stalkAb
  exact comp_preservesFiniteColimits (toTopSheaf R) _

/-- The germ of a section in the stalk. -/
def stalkGerm (M : SheafOfModules.{u} R) (U : Opens X) (x : X) (hx : x ∈ U) :
    M.val.obj (op U) →+ (stalkAb R x).obj M :=
  (TopCat.Presheaf.germ M.val.presheaf U x hx).hom

theorem exists_stalkGerm_eq {M : SheafOfModules.{u} R} {x : X} (t : (stalkAb R x).obj M) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : M.val.obj (op U)), stalkGerm M U x hx s = t :=
  TopCat.Presheaf.exists_germ_eq M.val.presheaf t

theorem stalkAb_map_stalkGerm {M N : SheafOfModules.{u} R} (f : M ⟶ N) (U : Opens X) (x : X)
    (hx : x ∈ U) (s : M.val.obj (op U)) :
    (stalkAb R x).map f (stalkGerm M U x hx s) = stalkGerm N U x hx (f.val.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx ((toSheaf R).map f).hom s

/-- Exactness is checked on stalks. -/
theorem exact_iff_stalkAb (S : ShortComplex (SheafOfModules.{u} R)) :
    S.Exact ↔ ∀ x : X, (S.map (stalkAb R x)).Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful S (toTopSheaf R)]
  exact TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (S.map (toTopSheaf R))

/-- Maps of sheaves of modules that agree on all stalks are equal. -/
theorem hom_ext_stalkAb {M N : SheafOfModules.{u} R} {f g : M ⟶ N}
    (h : ∀ x, (stalkAb R x).map f = (stalkAb R x).map g) : f = g := by
  refine (toSheaf.{u} R).map_injective
    (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_)))
  ext s
  refine TopCat.Presheaf.section_ext ((toSheaf R).obj N) U.unop _ _ fun x hx => ?_
  exact (stalkAb_map_stalkGerm f U.unop x hx s).symm.trans
    ((ConcreteCategory.congr_hom (h x) _).trans (stalkAb_map_stalkGerm g U.unop x hx s))

/-- A sheaf of modules is zero if all its stalks are. -/
theorem isZero_of_stalkAb (M : SheafOfModules.{u} R) (h : ∀ x, IsZero ((stalkAb R x).obj M)) :
    IsZero M :=
  (IsZero.iff_id_eq_zero M).2 (hom_ext_stalkAb fun x => (h x).eq_of_src _ _)

/-- Short exactness is checked on stalks. -/
theorem shortExact_iff_stalkAb (S : ShortComplex (SheafOfModules.{u} R)) :
    S.ShortExact ↔ ∀ x : X, (S.map (stalkAb R x)).ShortExact := by
  refine ⟨fun h x => h.map_of_exact _, fun h => ?_⟩
  have : Mono S.f := Preadditive.mono_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => by
    have : Mono ((stalkAb R x).map S.f) := (h x).mono_f
    rw [Functor.map_zero, ← cancel_mono ((stalkAb R x).map S.f), zero_comp, ← Functor.map_comp, hg,
      Functor.map_zero]
  have : Epi S.g := Preadditive.epi_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => by
    have : Epi ((stalkAb R x).map S.g) := (h x).epi_g
    rw [Functor.map_zero, ← cancel_epi ((stalkAb R x).map S.g), comp_zero, ← Functor.map_comp, hg,
      Functor.map_zero]
  exact ShortComplex.ShortExact.mk' ((exact_iff_stalkAb S).2 fun x => (h x).exact) ‹_› ‹_›

/-- A map of sheaves of modules that is an isomorphism on all stalks is an isomorphism. -/
theorem isIso_of_stalkAb {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ x, IsIso ((stalkAb R x).map f)) : IsIso f := by
  have hm : Mono f := Preadditive.mono_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => by
    have := h x
    rw [Functor.map_zero, ← cancel_mono ((stalkAb R x).map f), zero_comp, ← Functor.map_comp, hg,
      Functor.map_zero]
  have he : Epi f := Preadditive.epi_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => by
    have := h x
    rw [Functor.map_zero, ← cancel_epi ((stalkAb R x).map f), comp_zero, ← Functor.map_comp, hg,
      Functor.map_zero]
  exact isIso_of_mono_of_epi f

end SheafOfModules
