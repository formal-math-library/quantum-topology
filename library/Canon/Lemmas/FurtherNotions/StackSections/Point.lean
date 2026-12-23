import Canon.Lemmas.FurtherNotions.StackSections.Global

/-!
# Sections of a module over one point

Let `y` be a point of the scheme `X` with values in a scheme. Over the stack with the single object
`y` the sections of a module on `X` are identified with themselves exactly if no two of them agree
at `y`.

## Main results

* `FurtherNotions.StackSections.exists_identifiesQuasicoherent_point_iff`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits AlgebraicGeometry

namespace FurtherNotions.StackSections

open Scheme.Modules hiding pullback

section General

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L : StackModule π}
  {Z : Type w'} [Category.{v'} Z] {F : Z ⥤ Y} {X : Over B} {q : ∀ z, (F ⋙ π).obj z ⟶ X}
  {hq : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q b = q a} {M : X.left.Modules} [M.IsQuasicoherent]
  {i : StackModule.ofQuasicoherent q hq M ≅ L.pullback F}

/-- If the sections of `M` are identified with those of `L`, no two of them agree on `Z`. -/
theorem eq_of_identifiesQuasicoherent (h : L.IdentifiesQuasicoherent F q hq M i) {s s' : Γ(M, ⊤)}
    (e : ∀ z, pullbackSec (q z).left M ⊤ s = pullbackSec (q z).left M ⊤ s') : s = s' := by
  obtain ⟨σ, ⟨hσ, hs⟩, -⟩ := h.2 s'
  exact (h.1 σ hσ).unique (fun z => (congrArg _ (e z)).trans (hs z)) hs

/-- The sections of `M` are identified with those of `L` if they give all of these and no two of
them agree on `Z`. -/
theorem identifiesQuasicoherent_of_injective (σ : Γ(M, ⊤) → ∀ y, Γ(L.obj y, ⊤))
    (hσ : ∀ s, σ s ∈ L.sections) (hσ' : ∀ τ ∈ L.sections, ∃ s, σ s = τ)
    (hi : ∀ s z, (i.hom.app z).app ⊤ (pullbackSec (q z).left M ⊤ s) = σ s (F.obj z))
    (h : ∀ s s', (∀ z, σ s (F.obj z) = σ s' (F.obj z)) → s = s') :
    L.IdentifiesQuasicoherent F q hq M i := by
  refine ⟨fun τ hτ => ?_, fun s => ⟨σ s, ⟨hσ s, hi s⟩, fun τ hτ => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := hσ' τ hτ
    exact ⟨s, hi s, fun s' hs' => h s' s fun z => (hi s' z).symm.trans (hs' z)⟩
  · obtain ⟨s', rfl⟩ := hσ' τ hτ.1
    rw [h s s' fun z => (hi s z).symm.trans (hτ.2 z)]

end General

variable {B : Scheme.{u}} {X : Over B} (y : Over X) (M : X.left.Modules) [M.IsQuasicoherent]

/-- The inverse image of `M` at the point `y`, as a module on the stack with this point alone. -/
def pointIso :
    StackModule.ofQuasicoherent (π := (Functor.const (Discrete PUnit.{1})).obj y ⋙ Over.forget X)
        (fun _ => y.hom) (fun _ => Category.id_comp _) M ≅
      (StackModule.ofQuasicoherent (π := Over.forget X) (fun z => z.hom) (fun f => Over.w f)
        M).pullback ((Functor.const _).obj y) :=
  StackModule.isoMk (fun _ => Iso.refl ((Scheme.Modules.pullback y.hom.left).obj M)) fun _ =>
    (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem pointIso_pullbackSec (s : Γ(M, ⊤)) (z : Discrete PUnit.{1}) :
    ((pointIso y M).hom.app z).app ⊤ (pullbackSec y.hom.left M ⊤ s) =
      pullbackSec y.hom.left M ⊤ s :=
  rfl

/-- Over the point `y` the sections of `M` are identified with themselves exactly if no two of them
agree at `y`. -/
theorem exists_identifiesQuasicoherent_point_iff :
    (∃ i, (StackModule.ofQuasicoherent (π := Over.forget X) (fun z => z.hom) (fun f => Over.w f)
        M).IdentifiesQuasicoherent ((Functor.const (Discrete PUnit.{1})).obj y) (fun _ => y.hom)
        (fun _ => Category.id_comp _) M i) ↔
      Function.Injective (pullbackSec y.hom.left M ⊤) := by
  refine ⟨fun ⟨_, h⟩ _ _ e => eq_of_identifiesQuasicoherent h fun _ => e, fun h => ⟨pointIso y M,
    identifiesQuasicoherent_of_injective (fun s z => pullbackSec z.hom.left M ⊤ s)
      (pullbackSec_mem_sections _ _ M) (fun τ hτ => ?_) (pointIso_pullbackSec y M)
      fun _ _ e => h (e ⟨⟨⟩⟩)⟩⟩
  have ht : Function.Bijective (pullbackSec (Over.mk (𝟙 X)).hom.left M ⊤) :=
    bijective_pullbackSec_id rfl M
  exact (existsUnique_pullbackSec (π := Over.forget X) (q := fun z => z.hom)
    (hq := fun f => Over.w f) Over.mkIdTerminal ht hτ).exists.imp fun _ => funext

end FurtherNotions.StackSections

end
