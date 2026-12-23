import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lemmas.FurtherNotions.StackSections.Restriction

/-!
# Global sections of modules on a stack

Maps of modules on a stack take global sections to global sections. A stack with a universal object
has the sections of the module at this object. If the sections of a module on a scheme are those of
its inverse image on a stack `Z`, they are identified with those of a module on a stack under `Z`
exactly if each global section on `Z` extends to exactly one global section.

## Main results

* `FurtherNotions.StackSections.hom_mem_sections`: maps of modules on sections.
* `FurtherNotions.StackSections.existsUnique_section_of_isTerminal`: stacks with a universal object.
* `FurtherNotions.StackSections.existsUnique_section_of_essSurj`: equivalences of stacks.
* `FurtherNotions.StackSections.identifiesQuasicoherent_iff`: the sections of a descended module.
-/

universe u v v' w w'

open CategoryTheory Limits AlgebraicGeometry

namespace FurtherNotions.StackSections

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L L' : StackModule π}

/-- A map of modules takes global sections to global sections. -/
theorem hom_mem_sections (φ : L ⟶ L') {σ : ∀ y, Γ(L.obj y, ⊤)} (hσ : σ ∈ L.sections) :
    (fun y => (φ.app y).app ⊤ (σ y)) ∈ L'.sections := fun a b f => by
  refine (pullback_map_comp_pullbackSec (π.map f).left (φ.app b) (L'.map f) (σ b)).symm.trans ?_
  rw [φ.naturality f]
  exact congrArg ((φ.app a).app ⊤) (hσ a b f)

/-- On a stack with a universal object, a section of the module at this object extends to exactly
one global section. -/
theorem existsUnique_section_of_isTerminal (L : StackModule π) {t : Y} (ht : IsTerminal t)
    (s : Γ(L.obj t, ⊤)) : ∃! σ, σ ∈ L.sections ∧ σ t = s := by
  refine ⟨fun y => (L.map (ht.from y)).app ⊤ (pullbackSec (π.map (ht.from y)).left _ ⊤ s),
    ⟨fun a b f => ?_, ?_⟩, fun σ hσ => funext fun y => ?_⟩
  · refine (map_comp_pullbackSec L f (ht.from b) s).symm.trans ?_
    rw [ht.hom_ext (f ≫ ht.from b) (ht.from a)]
  · dsimp only
    rw [ht.hom_ext (ht.from t) (𝟙 t)]
    exact map_id_pullbackSec L t s
  · dsimp only
    rw [← hσ.2]
    exact (hσ.1 y t (ht.from y)).symm

variable {Z : Type w'} [Category.{v'} Z]

/-- Global sections do not change under an equivalence of stacks. -/
theorem existsUnique_section_of_essSurj (L : StackModule π) (F : Z ⥤ Y) [F.Full] [F.EssSurj]
    {τ : ∀ z, Γ((L.pullback F).obj z, ⊤)} (hτ : τ ∈ (L.pullback F).sections) :
    ∃! σ, σ ∈ L.sections ∧ ∀ z, σ (F.obj z) = τ z := by
  have key : ∀ {z z' : Z} (f : F.obj z ⟶ F.obj z'),
      (L.map f).app ⊤ (pullbackSec (π.map f).left _ ⊤ (τ z')) = τ z := fun {z z'} f => by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    exact hτ z z' g
  refine ⟨fun y => (L.map (F.objObjPreimageIso y).inv).app ⊤
    (pullbackSec (π.map (F.objObjPreimageIso y).inv).left _ ⊤ (τ (F.objPreimage y))),
    ⟨fun a b f => ?_, fun z => key _⟩, fun σ hσ => funext fun y => ?_⟩
  · refine (map_comp_pullbackSec L f _ _).symm.trans ?_
    have h := map_comp_pullbackSec L (F.objObjPreimageIso a).inv
      ((F.objObjPreimageIso a).hom ≫ f ≫ (F.objObjPreimageIso b).inv) (τ (F.objPreimage b))
    rw [key, Iso.inv_hom_id_assoc] at h
    exact h
  · dsimp only
    rw [← hσ.2]
    exact (hσ.1 _ _ _).symm

section OfScheme

variable {X : Over B}

/-- A section on the scheme gives a global section on the stack. -/
theorem pullbackSec_mem_sections (q : ∀ y, π.obj y ⟶ X)
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (M : X.left.Modules) [M.IsQuasicoherent]
    (s : Γ(M, ⊤)) :
    (fun y => pullbackSec (q y).left M ⊤ s) ∈ (StackModule.ofQuasicoherent q hq M).sections :=
  fun _ _ f => over_comp_pullbackSec (hq f) _ M s

/-- On a stack with a universal object the global sections of the inverse image of `M` are the
sections of `M`, if this holds at the universal object. -/
theorem existsUnique_pullbackSec {q : ∀ y, π.obj y ⟶ X}
    {hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a} {M : X.left.Modules} [M.IsQuasicoherent]
    {t : Y} (ht : IsTerminal t)
    (hM : Function.Bijective (pullbackSec (q t).left M ⊤))
    {τ : ∀ y, Γ((StackModule.ofQuasicoherent q hq M).obj y, ⊤)}
    (hτ : τ ∈ (StackModule.ofQuasicoherent q hq M).sections) :
    ∃! s : Γ(M, ⊤), ∀ y, pullbackSec (q y).left M ⊤ s = τ y := by
  obtain ⟨s, hs⟩ := hM.2 (τ t)
  refine ⟨s, congrFun ?_, fun s' hs' => hM.1 ((hs' t).trans hs.symm)⟩
  exact (existsUnique_section_of_isTerminal _ ht (τ t)).unique
    ⟨pullbackSec_mem_sections q hq M s, hs⟩ ⟨hτ, rfl⟩

variable {F : Z ⥤ Y} {q : ∀ z, (F ⋙ π).obj z ⟶ X}
  {hq : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q b = q a} {M : X.left.Modules} [M.IsQuasicoherent]
  {i : StackModule.ofQuasicoherent q hq M ≅ L.pullback F}

/-- Let the global sections of the inverse image on `Z` of a module `M` on a scheme be the sections
of `M`. Then the sections of `M` are identified with those of `L` exactly if each global section of
`L` on `Z` extends to exactly one global section of `L`. -/
theorem identifiesQuasicoherent_iff
    (hM : ∀ τ ∈ (StackModule.ofQuasicoherent q hq M).sections,
      ∃! s : Γ(M, ⊤), ∀ z, pullbackSec (q z).left M ⊤ s = τ z) :
    L.IdentifiesQuasicoherent F q hq M i ↔
      ∀ τ ∈ (L.pullback F).sections, ∃! σ, σ ∈ L.sections ∧ ∀ z, σ (F.obj z) = τ z := by
  have hom_inv : ∀ z x, (i.hom.app z).app ⊤ ((i.inv.app z).app ⊤ x) = x := fun z x =>
    congrArg (fun φ : L.pullback F ⟶ L.pullback F => (φ.app z).app ⊤ x) i.inv_hom_id
  have inv_hom : ∀ z x, (i.inv.app z).app ⊤ ((i.hom.app z).app ⊤ x) = x := fun z x =>
    congrArg (fun φ : StackModule.ofQuasicoherent q hq M ⟶ _ => (φ.app z).app ⊤ x) i.hom_inv_id
  have key : ∀ τ ∈ (L.pullback F).sections, ∃! s : Γ(M, ⊤), ∀ z,
      (i.hom.app z).app ⊤ (pullbackSec (q z).left M ⊤ s) = τ z := fun τ hτ => by
    obtain ⟨s, hs, hu⟩ := hM _ (hom_mem_sections i.inv hτ)
    exact ⟨s, fun z => (congrArg _ (hs z)).trans (hom_inv z _), fun s' hs' =>
      hu s' fun z => (inv_hom z _).symm.trans (congrArg _ (hs' z))⟩
  refine ⟨fun h τ hτ => ?_, fun h => ⟨fun σ hσ => key _ fun a b f => hσ _ _ (F.map f), fun s => ?_⟩⟩
  · obtain ⟨s, hs, -⟩ := key τ hτ
    obtain ⟨σ, hσ, hu⟩ := h.2 s
    exact ⟨σ, ⟨hσ.1, fun z => (hσ.2 z).symm.trans (hs z)⟩, fun σ' hσ' =>
      hu σ' ⟨hσ'.1, fun z => (hs z).trans (hσ'.2 z).symm⟩⟩
  · obtain ⟨σ, hσ, hu⟩ := h _ (hom_mem_sections i.hom (pullbackSec_mem_sections q hq M s))
    exact ⟨σ, ⟨hσ.1, fun z => (hσ.2 z).symm⟩, fun σ' hσ' => hu σ' ⟨hσ'.1, fun z => (hσ'.2 z).symm⟩⟩

/-- Let the stacks have universal objects `t` and `u`, and let the sections of `M` be those of its
inverse image at `u`. Then they are identified with those of `L` exactly if the sections of `L` at
`t` are those of their inverse image along `u ⟶ t`. -/
theorem identifiesQuasicoherent_iff_of_isTerminal {t : Y} (ht : IsTerminal t) {u : Z}
    (hu : IsTerminal u) (hM : Function.Bijective (pullbackSec (q u).left M ⊤)) :
    L.IdentifiesQuasicoherent F q hq M i ↔
      Function.Bijective (pullbackSec (π.map (ht.from (F.obj u))).left (L.obj t) ⊤) := by
  have ext : ∀ {τ τ'}, τ ∈ (L.pullback F).sections → τ' ∈ (L.pullback F).sections → τ u = τ' u →
      τ = τ' := fun {τ τ'} hτ hτ' h =>
    (existsUnique_section_of_isTerminal (L.pullback F) hu (τ' u)).unique ⟨hτ, h⟩ ⟨hτ', rfl⟩
  have hL : Function.Bijective ((L.map (ht.from (F.obj u))).app ⊤) :=
    ConcreteCategory.bijective_of_isIso _
  rw [identifiesQuasicoherent_iff fun τ hτ => ?_]
  · refine ⟨fun h => ⟨fun n n' hn => ?_, fun x => ?_⟩, fun h τ hτ => ?_⟩
    · obtain ⟨σ, ⟨hσ, rfl⟩, -⟩ := existsUnique_section_of_isTerminal L ht n
      obtain ⟨σ', ⟨hσ', rfl⟩, -⟩ := existsUnique_section_of_isTerminal L ht n'
      have e : ∀ z, σ' (F.obj z) = σ (F.obj z) := congrFun <|
        ext (fun a b f => hσ' _ _ (F.map f)) (fun a b f => hσ _ _ (F.map f)) <|
          (hσ' _ _ (ht.from (F.obj u))).symm.trans <|
            (congrArg _ hn.symm).trans (hσ _ _ (ht.from (F.obj u)))
      rw [(h _ fun a b f => hσ _ _ (F.map f)).unique ⟨hσ, fun _ => rfl⟩ ⟨hσ', e⟩]
    · obtain ⟨τ, ⟨hτ, hx⟩, -⟩ := existsUnique_section_of_isTerminal (L.pullback F) hu
        ((L.map (ht.from (F.obj u))).app ⊤ x)
      obtain ⟨σ, ⟨hσ, e⟩, -⟩ := h τ hτ
      exact ⟨σ t, hL.1 ((hσ _ _ (ht.from (F.obj u))).trans ((e u).trans hx))⟩
    · obtain ⟨x, hx⟩ := hL.2 (τ u)
      obtain ⟨n, rfl⟩ := h.2 x
      obtain ⟨σ, ⟨hσ, rfl⟩, hσu⟩ := existsUnique_section_of_isTerminal L ht n
      refine ⟨σ, ⟨hσ, congrFun (ext (fun a b f => hσ _ _ (F.map f)) hτ
        ((hσ _ _ (ht.from (F.obj u))).symm.trans hx))⟩, fun σ' hσ' => hσu σ' ⟨hσ'.1, h.1 (hL.1 ?_)⟩⟩
      exact (hσ'.1 _ _ (ht.from (F.obj u))).trans ((hσ'.2 u).trans hx.symm)
  · exact existsUnique_pullbackSec hu hM hτ

end OfScheme

end FurtherNotions.StackSections
