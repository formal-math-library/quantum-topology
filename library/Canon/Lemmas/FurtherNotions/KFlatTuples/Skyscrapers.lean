import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact
import Canon.Lemmas.FurtherNotions.KFlatTuples.Stalks
import Canon.Lemmas.SatakeCategory.StalkSkyscraper

/-!
# Stalks of sheaves of modules on a scheme and skyscraper sheaves

The stalk at a point, as a functor to modules over the local ring, is left adjoint to the functor
of skyscraper sheaves.  Both functors are exact, and the stalk of a skyscraper sheaf is the module.

## Main definitions and results

* `FurtherNotions.KFlatTuples.skyscraperFunctor`, `FurtherNotions.KFlatTuples.stalkSkyscraperAdjunction`
* `FurtherNotions.KFlatTuples.exact_iff_stalkModule`: exactness is checked on stalks.
-/

universe u

open CategoryTheory Opposite TopologicalSpace Limits

noncomputable section

namespace FurtherNotions.KFlatTuples

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands.DerivedTensor (stalkDesc stalkDesc_germ)

variable {X : Scheme.{u}} (x : X)

/-- The stalk of the structure sheaf, computed in rings, maps to the local ring. -/
def ringStalkMap : TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x →+*
    X.presheaf.stalk x :=
  (colimit.desc ((OpenNhds.inclusion x).op ⋙ X.ringCatSheaf.obj)
    { pt := RingCat.of (X.presheaf.stalk x)
      ι :=
        { app := fun U => RingCat.ofHom (X.presheaf.germ U.unop.1 x U.unop.2).hom
          naturality := fun _ V i => RingCat.hom_ext <| RingHom.ext fun a =>
            X.presheaf.germ_res_apply ((OpenNhds.inclusion x).map i.unop) x V.unop.2 a } }).hom

theorem ringStalkMap_germ {U : X.Opens} (hx : x ∈ U) (a : Γ(X, U)) :
    ringStalkMap x (TopCat.Presheaf.germ (C := RingCat.{u}) X.ringCatSheaf.obj U x hx a) =
      X.presheaf.germ U x hx a :=
  ConcreteCategory.congr_hom (colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ X.ringCatSheaf.obj)
    _ (op ⟨U, hx⟩)) a

/-- Modules over the local ring as modules over the stalk computed in rings. -/
local instance ringStalkModule (L : ModuleCat.{u} (X.presheaf.stalk x)) :
    Module ↑(TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x) L :=
  Module.compHom L (ringStalkMap x)

/-- The skyscraper sheaf of a module over the local ring. -/
def skyscraper (L : ModuleCat.{u} (X.presheaf.stalk x)) : X.Modules :=
  SheafOfModules.skyscraperAt (R := X.ringCatSheaf) x L

variable {x}

/-- The value of a section of a skyscraper sheaf at the point. -/
def skyscraperValue (L : ModuleCat.{u} (X.presheaf.stalk x)) {U : X.Opens} (hx : x ∈ U) :
    Γ(skyscraper x L, U) →+ L :=
  AddMonoidHom.mk' (fun s : PLift (x ∈ U) → L => s ⟨hx⟩) fun _ _ => rfl

theorem skyscraperValue_smul (L : ModuleCat.{u} (X.presheaf.stalk x)) {U : X.Opens} (hx : x ∈ U)
    (r : Γ(X, U)) (s : Γ(skyscraper x L, U)) :
    skyscraperValue L hx (r • s) = X.presheaf.germ U x hx r • skyscraperValue L hx s :=
  congrArg (fun c : X.presheaf.stalk x => c • skyscraperValue L hx s) (ringStalkMap_germ x hx r)

theorem skyscraper_ext {L : ModuleCat.{u} (X.presheaf.stalk x)} {U : X.Opens}
    {s t : Γ(skyscraper x L, U)} (h : ∀ hx, skyscraperValue L hx s = skyscraperValue L hx t) :
    s = t :=
  funext fun hx : PLift (x ∈ U) => h hx.down

/-- The map into a skyscraper sheaf with given values at the point. -/
def toSkyscraper {M : X.Modules} (L : ModuleCat.{u} (X.presheaf.stalk x))
    (g : ∀ U : X.Opens, x ∈ U → (Γ(M, U) →+ L))
    (hres : ∀ {U V : X.Opens} (h : V ≤ U) (hx : x ∈ V) (s : Γ(M, U)),
      g V hx (M.res h s) = g U (h hx) s)
    (hsmul : ∀ {U : X.Opens} (hx : x ∈ U) (r : Γ(X, U)) (s : Γ(M, U)),
      g U hx (r • s) = X.presheaf.germ U x hx r • g U hx s) : M ⟶ skyscraper x L :=
  homOfSections (fun U => AddMonoidHom.mk' (fun (s : Γ(M, U)) (h : PLift (x ∈ U)) => g U h.down s)
      fun s t => funext fun h => map_add (g U h.down) s t)
    (fun h s => funext fun hx => hres h hx.down s)
    fun _ r s => skyscraper_ext fun hx =>
      (hsmul hx r s).trans (skyscraperValue_smul L hx r
        (show Γ(skyscraper x L, _) from fun h : PLift (x ∈ _) => g _ h.down s)).symm

variable (x) in
/-- Skyscraper sheaves, as a functor. -/
def skyscraperFunctor : ModuleCat.{u} (X.presheaf.stalk x) ⥤ X.Modules where
  obj := skyscraper x
  map {L L'} f := toSkyscraper L' (fun _ hx => f.hom.toAddMonoidHom.comp (skyscraperValue L hx))
    (fun _ _ _ => rfl) fun hx r s =>
      (congrArg f (skyscraperValue_smul L hx r s)).trans (map_smul f.hom _ _)
  map_id _ := rfl
  map_comp _ _ := Modules.hom_ext _ _ fun _ => rfl

/-- The stalk of a skyscraper sheaf maps to the module. -/
def stalkSkyscraperHom (L : ModuleCat.{u} (X.presheaf.stalk x)) :
    stalkObj (skyscraper x L) x →+ L :=
  stalkDesc (P := (skyscraper x L).presheaf) (fun _ hV => skyscraperValue L hV)
    fun _ _ _ _ _ _ => rfl

theorem stalkSkyscraperHom_germ (L : ModuleCat.{u} (X.presheaf.stalk x)) {U : X.Opens}
    (hx : x ∈ U) (s : Γ(skyscraper x L, U)) :
    stalkSkyscraperHom L (germ _ hx s) = skyscraperValue L hx s :=
  stalkDesc_germ (P := (skyscraper x L).presheaf) _ _ U hx s

/-- The stalk of a skyscraper sheaf maps linearly to the module. -/
def stalkSkyscraperMap (L : ModuleCat.{u} (X.presheaf.stalk x)) :
    (stalkModule x).obj (skyscraper x L) ⟶ L :=
  ModuleCat.ofHom (X := stalkObj (skyscraper x L) x)
    { stalkSkyscraperHom L with
      map_smul' := fun r t => by
        obtain ⟨U, hx, a, s, rfl, rfl⟩ := exists_germ_pair _ r t
        refine (congrArg (stalkSkyscraperHom L) (germ_smul _ hx a s).symm).trans ?_
        exact (stalkSkyscraperHom_germ L hx _).trans ((skyscraperValue_smul L hx a s).trans
          (congrArg _ (stalkSkyscraperHom_germ L hx s).symm)) }

variable (x) in
/-- Stalks are left adjoint to skyscraper sheaves. -/
def stalkSkyscraperAdjunction : stalkModule x ⊣ skyscraperFunctor x where
  unit :=
    { app := fun M => toSkyscraper ((stalkModule x).obj M) (fun _ hx => germ M hx)
        germ_res (germ_smul M)
      naturality := fun M N φ => Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun s =>
        skyscraper_ext fun hx => (stalkMap_germ φ hx s).symm }
  counit :=
    { app := stalkSkyscraperMap
      naturality := fun L L' f => ModuleCat.hom_ext <| LinearMap.ext fun t => by
        obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq (skyscraper x L) t
        refine (congrArg (stalkSkyscraperHom L') (stalkMap_germ _ hx s)).trans ?_
        exact (stalkSkyscraperHom_germ L' hx _).trans
          (congrArg f (stalkSkyscraperHom_germ L hx s).symm) }
  left_triangle_components M := ModuleCat.hom_ext <| LinearMap.ext fun t => by
    obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq M t
    exact (congrArg (stalkSkyscraperHom _) (stalkMap_germ _ hx s)).trans
      (stalkSkyscraperHom_germ _ hx _)
  right_triangle_components L := Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun s =>
    skyscraper_ext fun hx => stalkSkyscraperHom_germ L hx s

/-- The stalk of a skyscraper sheaf is the module. -/
instance isIso_stalkSkyscraperMap (L : ModuleCat.{u} (X.presheaf.stalk x)) :
    IsIso (stalkSkyscraperMap L) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero (stalkSkyscraperHom L)).2 fun t ht => ?_, fun l => ?_⟩
  · obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq (skyscraper x L) t
    rw [stalkSkyscraperHom_germ] at ht
    exact (congrArg (germ _ hx) (skyscraper_ext fun _ => ht.trans (map_zero _).symm)).trans
      (map_zero _)
  · let s : Γ(skyscraper x L, ⊤) := fun _ : PLift (x ∈ (⊤ : X.Opens)) => l
    exact ⟨germ _ (Opens.mem_top x) s, stalkSkyscraperHom_germ L (Opens.mem_top x) s⟩

instance : (skyscraperFunctor x).Additive where
  map_add := Modules.hom_ext _ _ fun _ => rfl

/-- Exactness is checked on stalks. -/
theorem exact_iff_stalkModule (S : ShortComplex X.Modules) :
    S.Exact ↔ ∀ x, (S.map (stalkModule x)).Exact :=
  (SheafOfModules.exact_iff_stalkAb (R := X.ringCatSheaf) S).trans <| forall_congr' fun x =>
    (ShortComplex.exact_iff_exact_map_forget₂ (S.map (stalkModule x))).symm

/-- Skyscraper sheaves of an exact sequence form an exact sequence. -/
theorem exact_map_skyscraperFunctor {S : ShortComplex (ModuleCat.{u} (X.presheaf.stalk x))}
    (hS : S.Exact) : (S.map (skyscraperFunctor x)).Exact := by
  refine (exact_iff_stalkModule _).2 fun y => ?_
  rw [ShortComplex.moduleCat_exact_iff] at hS ⊢
  intro t ht
  obtain ⟨U, hy, s, rfl⟩ := exists_germ_eq (skyscraper x S.X₂) t
  obtain ⟨V, hV, i, j, e⟩ := exists_res_eq
    (((stalkMap_germ ((skyscraperFunctor x).map S.g) hy s).symm.trans ht).trans
      (map_zero (germ (skyscraper x S.X₃) hy)).symm)
  have hs (h : x ∈ V) : S.g (skyscraperValue S.X₂ (i h) s) = 0 :=
    congrArg (skyscraperValue S.X₃ h) e
  choose a ha using fun h => hS _ (hs h)
  let s' : Γ(skyscraper x S.X₁, V) := fun h : PLift (x ∈ V) => a h.down
  refine ⟨germ _ hV s', (stalkMap_germ ((skyscraperFunctor x).map S.f) hV s').trans ?_⟩
  exact (congrArg (germ _ hV) (skyscraper_ext ha)).trans (germ_res i hV s)

end FurtherNotions.KFlatTuples

end
