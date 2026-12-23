/-
An equivariant framed family of local systems, as a diagram of systems.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Orbit
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SystemCategory

/-!
# Equivariant framed families as diagrams

Let a group act on an algebra `B`, and let a framed family of local systems over `B` be equivariant.
It gives a diagram of systems over `B`, over the functions on the group and over the functions on
two copies of the group, all with parameters in `B`: the systems of a cosimplicial diagram that
describes the action.

* `LanglandsSpectral.TwoChartSystem.of`: a family with connection, as a system.
* `LanglandsSpectral.TwoChartSystem.exists_diagram`: the diagram of an equivariant framed family.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

/-- **Maps of framed families** with connection agree if the maps of parameters do. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.Hom.agrees_of_frame {k H R R' : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [CommRing R] [Algebra k R] [IsNoetherianRing R] [CommRing R'] [Algebra k R']
    {C : TwoChartCurve k} {F : C.CoordinateFields} (hF : F.IsDual) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {w : C.A →ₐ[k] k} {T : TwoChartTorsor H C R}
    {T' : TwoChartTorsor H C R'} {f f' : R →ₐ[k] R'} (hf : f = f') {c : Hom f T T'}
    {c' : Hom f' T T'} {D : T.Connection F} {D' : T'.Connection F} {φ : T.FrameAt w}
    {φ' : T'.FrameAt w} (hD : c.Carries D D') (hD' : c'.Carries D D') (hφ : c.CarriesFrame φ φ')
    (hφ' : c'.CarriesFrame φ φ') : c.Agrees c' := by
  subst hf
  exact ⟨rfl, by simpa only [Hom.maps, Prod.mk.injEq] using
    Hom.maps_eq_of_frame hF hμ hD hD' hφ hφ'⟩

namespace LanglandsSpectral.TwoChartSystem

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {F : C.CoordinateFields} {B : Type u} [CommRing B] [Algebra k B] {T : TwoChartTorsor H C B}

/-- A family with connection, as a system. -/
abbrev of (D : T.Connection F) : TwoChartSystem H F :=
  ⟨⟨.of k B, T⟩, D⟩

/-- A map of families that carries the connections, as a map of systems. -/
abbrev ofHom {B' : Type u} [CommRing B'] [Algebra k B'] {T' : TwoChartTorsor H C B'}
    {D : T.Connection F} {D' : T'.Connection F} {f : B →ₐ[k] B'} (h : Hom f T T')
    (hD : h.Carries D D') : of D ⟶ of D' :=
  ⟨⟨CommAlgCat.ofHom f, h⟩, hD⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [IsNoetherianRing B]

/-- **An equivariant framed family, as a diagram of systems.** -/
theorem exists_diagram (hF : F.IsDual) {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    {w : C.A →ₐ[k] k} {D : T.Connection F} {φ : T.FrameAt w} {ρ : B →ₐ[k] B ⊗[k] H}
    (h : IsEquivariant ρ D φ)
    (hρ : ∀ b, Algebra.TensorProduct.map ρ (AlgHom.id k H) (ρ b) = orbitAction H B (ρ b))
    (hρ' : ∀ b, valueAtOne H B (ρ b) = b) :
    ∃ (T₂ : TwoChartTorsor H C (B ⊗[k] H)) (D₂ : T₂.Connection F) (φ₂ : T₂.FrameAt w)
      (c : Hom Algebra.TensorProduct.includeLeft T T₂) (e : Hom ρ T T₂) (hc : c.Carries D D₂)
      (he : e.Carries D D₂) (T₃ : TwoChartTorsor H C ((B ⊗[k] H) ⊗[k] H)) (D₃ : T₃.Connection F)
      (c₂ a d : of D₂ ⟶ of D₃) (r : of D₂ ⟶ of D), c.IsTwist φ φ₂ ∧ e.CarriesFrame φ φ₂ ∧
        (algebra H F).map c₂ = CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ∧
        (algebra H F).map a = CommAlgCat.ofHom (Algebra.TensorProduct.map ρ (AlgHom.id k H) :
          B ⊗[k] H →ₐ[k] (B ⊗[k] H) ⊗[k] H) ∧
        (algebra H F).map d = CommAlgCat.ofHom
          ((orbitAction H B).restrictScalars k : B ⊗[k] H →ₐ[k] (B ⊗[k] H) ⊗[k] H) ∧
        (algebra H F).map r =
          CommAlgCat.ofHom ((valueAtOne H B).restrictScalars k : B ⊗[k] H →ₐ[k] B) ∧
        ofHom c hc ≫ a = ofHom e he ≫ c₂ ∧ ofHom c hc ≫ d = ofHom c hc ≫ c₂ ∧
        ofHom e he ≫ a = ofHom e he ≫ d ∧ ofHom c hc ≫ r = 𝟙 _ ∧ ofHom e he ≫ r = 𝟙 _ := by
  obtain ⟨T₂, D₂, φ₂, c, e, hc, he, hcφ, heφ⟩ := h
  obtain ⟨T₃, D₃, φ₃, c₂, hc₂, hc₂φ⟩ := exists_isTwist D₂ φ₂
  have h₁ : (Algebra.TensorProduct.map ρ (AlgHom.id k H)).comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft.comp ρ := AlgHom.ext fun x ↦ by simp
  have h₂ : ((orbitAction (k := k) H B).restrictScalars k).comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft :=
    AlgHom.ext fun x ↦ show (Algebra.TensorProduct.assoc k k B B H H).symm
      (x ⊗ₜ Bialgebra.comulAlgHom k H 1) = _ by rw [map_one]; rfl
  have h₃ : ((valueAtOne (k := k) H B).restrictScalars k).comp Algebra.TensorProduct.includeLeft =
      AlgHom.id k B := AlgHom.ext fun x ↦ by simp [valueAtOne]
  obtain ⟨a, ha⟩ := c.exists_factor h₁.symm (c₂.comp e)
  obtain ⟨d, hd⟩ := c.exists_factor h₂.symm (c₂.comp c)
  obtain ⟨r, hr⟩ := c.exists_factor h₃.symm (Hom.id T)
  have hid : (Hom.id T).Carries D D := ⟨AffineTorsor.Hom.isRestriction_one.2 fun _ ↦ rfl,
    AffineTorsor.Hom.isRestriction_one.2 fun _ ↦ rfl⟩
  have haD : a.Carries D₂ D₃ := hc.of_comp ha (hc₂.comp he)
  have hdD : d.Carries D₂ D₃ := hc.of_comp hd (hc₂.comp hc)
  have hrD : r.Carries D₂ D := hc.of_comp hr hid
  have haφ : a.CarriesFrame φ₂ φ₃ := heφ.of_isTwist hcφ hc₂φ ha
  have hdφ : d.CarriesFrame φ₂ φ₃ := hcφ.carriesFrame_orbitAction hc₂φ hd
  have hrφ : r.CarriesFrame φ₂ φ := hcφ.carriesFrame_valueAtOne hr
  refine ⟨T₂, D₂, φ₂, c, e, hc, he, T₃, D₃, ofHom c₂ hc₂, ofHom a haD, ofHom d hdD, ofHom r hrD,
    hcφ, heφ, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine Subtype.ext (ChartFamily.hom_ext_of_agrees ?_)
  · exact ⟨h₁, congrArg (·.1) ha, congrArg (·.2.1) ha, congrArg (·.2.2) ha⟩
  · exact ⟨h₂, congrArg (·.1) hd, congrArg (·.2.1) hd, congrArg (·.2.2) hd⟩
  · exact Hom.agrees_of_frame hF hμ (AlgHom.ext hρ) (haD.comp he) (hdD.comp he) (haφ.comp heφ)
      (hdφ.comp heφ)
  · exact ⟨h₃, congrArg (·.1) hr, congrArg (·.2.1) hr, congrArg (·.2.2) hr⟩
  · exact Hom.agrees_of_frame hF hμ (AlgHom.ext hρ') (hrD.comp he) hid (hrφ.comp heφ) fun _ ↦ rfl

end LanglandsSpectral.TwoChartSystem
