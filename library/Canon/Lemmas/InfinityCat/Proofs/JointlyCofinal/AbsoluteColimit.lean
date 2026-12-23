import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarColimits
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit

/-!
# Diagrams with an absolute colimit

A diagram that factors through a cofinal functor to a category with a terminal object has the value
there as colimit, and all maps preserve this colimit.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.8.

## Main definitions and results

* `SSet.HasAbsoluteColimit`
* `InfinityCat.hasAbsoluteColimit_nerveMap_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SSet

variable {K X : SSet.{u}}

/-- A diagram *has an absolute colimit* if it has a colimit and every map to a quasicategory
preserves its colimits. -/
def HasAbsoluteColimit (d : K ⟶ X) : Prop :=
  (∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z) ∧
    ∀ {Y : SSet.{u}} [Quasicategory Y] (g : X ⟶ Y), PreservesColimitOf g d

/-- Equivalent diagrams have absolute colimits at the same time. -/
theorem HasAbsoluteColimit.congr [Quasicategory X] {d d' : K ⟶ X} (h : HasAbsoluteColimit d)
    (hd : AreEquivalentMaps d d') : HasAbsoluteColimit d' := by
  obtain ⟨⟨k, z, hk, hc⟩, hp⟩ := h
  exact ⟨InfinityCat.exists_isColimitCylinder_congr hd hk hc, fun g ↦ (hp g).congr_diagram hd⟩

end SSet

namespace InfinityCat

variable {K P : Type u} [Category.{0} K] [Category.{0} P]

/-- **A diagram that factors through a cofinal functor to a category with a terminal object** has an
absolute colimit. -/
theorem hasAbsoluteColimit_nerveMap_comp {X : SSet.{u}} [SSet.Quasicategory X] {Ψ : K ⥤ P}
    (hΨ : IsCofinal (nerveMap Ψ)) {t : P} (ht : IsTerminal t) (θ : nerve P ⟶ X) :
    HasAbsoluteColimit (nerveMap Ψ ≫ θ) := by
  let α : 𝟭 P ⟶ (Functor.const P).obj t := { app := ht.from }
  have key : ∀ {Y : SSet.{u}} [SSet.Quasicategory Y] (g : nerve P ⟶ Y),
      IsColimitCylinder (nerveMap Ψ ▷ Δ[1] ≫ nerveHomotopy α ≫ g)
        (g.app _ (nerveEquiv.symm t)) := fun g ↦ by
    have h := isColimitCocone_nerveHomotopy_of_isTerminal.{0, u} ht α g
    exact isColimitCocone_iff_isColimitCylinder.1 ((hΨ.isColimitCocone_precomp_iff h.1).2 h)
  have h₀ : ι₀ ≫ nerveMap Ψ ▷ Δ[1] ≫ nerveHomotopy α ≫ θ = nerveMap Ψ ≫ θ := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_nerveHomotopy]
    rfl
  refine ⟨⟨_, _, h₀, key θ⟩, fun g ↦ .of_isColimitCylinder h₀ (key θ) ?_⟩
  simp only [Category.assoc]
  exact key (θ ≫ g)

end InfinityCat
