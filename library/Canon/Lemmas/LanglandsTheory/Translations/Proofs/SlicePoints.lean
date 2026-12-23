import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice

/-!
# Points of the slice of a transport from morphisms over the map of operations

An object over the source with a morphism over the map of operations to `v`, over an identity of
algebras, is a point of the slice of the transport under `v`.

## Main results

* `LanglandsTheory.Translations.exists_slicePoint`
-/

universe u v

open CategoryTheory DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Translations

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} (f : ρ ⟶ σ) (v : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ)
  (y : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ)

/-- **A morphism over `f` to `v` is a point of the slice under `v`**, whose morphism from `v`
follows it by the map to the image. -/
theorem exists_slicePoint (ψ : y.1 ⟶ v.1) (e : (p.obj y.1).2 = (p.obj v.1).2)
    (hψ : p.map ψ = Prod.mkHom (eqToHom y.2 ≫ f ≫ eqToHom v.2.symm) (eqToHom e)) :
    ∃ x : (sliceTotal (V := operationFibre p hlift hfac σ)
        (operationTransport p hlift hfac f) v).obj,
      ∃ h : x.1 = y, (p.map x.2.1).2 =
          eqToHom (e.symm.trans ((congrArg (fun z => (p.obj z.1).2) h.symm).trans
            (transportObj_snd p hlift f x.1))) ∧
        eqToHom (congrArg Subtype.val h) ≫ ψ ≫ x.2.1 = transportHom p hlift f x.1 := by
  obtain ⟨χ, ⟨hχ, hc⟩, -⟩ := hfac ψ (transportHom p hlift f y)
    (Prod.mkHom (eqToHom (v.2.trans (transportObj p hlift f y).2.symm))
      (eqToHom (e.symm.trans (transportObj_snd p hlift f y))))
    (by rw [hψ, map_transportHom]; exact Prod.ext (by simp) (by simp))
  let γ : v ⟶ transportObj p hlift f y :=
    ⟨χ, IsHomLift.of_fac' _ _ _ v.2 (transportObj p hlift f y).2
      ((congrArg Prod.fst hχ).trans (by simp))⟩
  refine ⟨⟨y, γ⟩, rfl, congrArg Prod.snd hχ, ?_⟩
  exact (Category.id_comp _).trans hc

end LanglandsTheory.Translations

end
