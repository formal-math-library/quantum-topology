import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TransportComparison

/-!
# Equivalences of transports pass along comparisons

When morphisms of prestacks over two operations that are equivalences over an algebra come with
natural maps over a map of operations, transport along it is an equivalence over that algebra as
soon as the compared transport is one.

## Main results

* `LanglandsTheory.Hecke.isEquivalence_fiber_transport_of_comparison`
-/

universe u v

open CategoryTheory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {B B' C C' : Type (u + 1)} [Category.{v} B]
  [Category.{v} B'] [Category.{u} C] [Category.{u} C']
  (p : C ⥤ B × CommAlgCat.{u} k) (p' : C' ⥤ B' × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : C') {d : B' × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} (f : ρ ⟶ σ) {ρ' σ' : B'} (f' : ρ' ⟶ σ')
  (Φ : (operationFibre p' hlift' hfac' ρ').toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac ρ).toBasedCategory)
  (Ψ : (operationFibre p' hlift' hfac' σ').toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac σ).toBasedCategory)
  (m : ∀ a, (Φ.obj a).1 ⟶ (Ψ.obj ((operationTransport p' hlift' hfac' f').obj a)).1)
  (hm : ∀ a, ∃ h, p.map (m a) = Prod.mkHom (eqToHom (Φ.obj a).2 ≫ f ≫
    eqToHom (Ψ.obj ((operationTransport p' hlift' hfac' f').obj a)).2.symm) (eqToHom h))
  (hnat : ∀ {a b} (φ : a ⟶ b),
    (Φ.map φ).1 ≫ m b = m a ≫ (Ψ.map ((operationTransport p' hlift' hfac' f').map φ)).1)
  (R : CommAlgCat.{u} k)

include hm hnat in
/-- **Equivalence of transports passes along comparisons that are equivalences.** -/
theorem isEquivalence_fiber_transport_of_comparison
    (hΦ : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)
    (hΨ : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R)).IsEquivalence)
    (h : (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (operationTransport p' hlift' hfac' f') R)).IsEquivalence) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (operationTransport p hlift hfac f) R)).IsEquivalence := by
  obtain ⟨κ, hκ⟩ := exists_transportComparisonIso p p' hlift hfac hlift' hfac' f f' Φ Ψ m hm hnat
  let GΦ := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)
  let GΨ := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R)
  let G := Functor.Fiber.inducedFunctor
    (fiberInclusion_comp_eq (operationTransport p hlift hfac f) R)
  let G' := Functor.Fiber.inducedFunctor
    (fiberInclusion_comp_eq (operationTransport p' hlift' hfac' f') R)
  let e : GΦ ⋙ G ≅ G' ⋙ GΨ := NatIso.ofComponents
    (fun a =>
      { hom := ⟨κ.hom.app a.1, IsHomLift.of_fac' _ _ _ ((GΦ ⋙ G).obj a).2 ((G' ⋙ GΨ).obj a).2
          ((hκ a.1).trans (by simp; rfl))⟩
        inv := ⟨κ.inv.app a.1, IsHomLift.of_fac' _ _ _ ((G' ⋙ GΨ).obj a).2 ((GΦ ⋙ G).obj a).2
          (by
            have h₁ := congrArg (operationFibre p hlift hfac σ).p.map (κ.inv_hom_id_app a.1)
            rw [Functor.map_comp, hκ, CategoryTheory.Functor.map_id] at h₁
            exact ((comp_eqToHom_iff _ _ _).1 h₁ |>.trans (Category.id_comp _)).trans
              (by simp; rfl))⟩
        hom_inv_id := Subtype.ext (κ.hom_inv_id_app a.1)
        inv_hom_id := Subtype.ext (κ.inv_hom_id_app a.1) })
    fun φ => Subtype.ext (κ.hom.naturality φ.1)
  have : G'.IsEquivalence := h
  have : GΨ.IsEquivalence := hΨ
  have : GΦ.IsEquivalence := hΦ
  have : (GΦ ⋙ G).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_left GΦ G

end LanglandsTheory.Hecke

end
