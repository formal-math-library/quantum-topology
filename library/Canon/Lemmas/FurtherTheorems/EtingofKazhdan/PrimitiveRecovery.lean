/-
Lie bialgebras over the power series ring as primitive elements.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitiveLimit

/-!
# Recognising the primitive elements

A Lie bialgebra over `k⟦ħ⟧` with an inclusion into the primitive elements of a co-Poisson
deformation of an enveloping algebra `U(g)` that reduces to the inclusion of `g` modulo `ħ` is
isomorphic to the Lie bialgebra of all primitive elements.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.seriesObj`: a Lie bialgebra over `k⟦ħ⟧` as a Lie bialgebra in the
  category of series.

## Main results

* `FurtherTheorems.EtingofKazhdan.CoPoissonEnv.nonempty_iso`: the criterion.
-/

universe u v

open CategoryTheory MonoidalCategory
open FormalHom (SeriesModule)
open FormalHom.SeriesModule (envObj)
open FurtherTheorems.LieQuantization
open scoped TensorProduct

namespace FurtherTheorems.EtingofKazhdan

section Formal

variable {k : Type u} [Field k]

/-- Lie bialgebras over `k⟦ħ⟧` on the same space are equal if their structure maps are. -/
theorem formalLieBialg_congr {V : Type v} [AddCommGroup V] [Module k V]
    {β β' : ℕ → V →ₗ[k] V →ₗ[k] V} {δ δ' : ℕ → V →ₗ[k] V ⊗[k] V} (h : β = β') (h' : δ = δ')
    {p₁ p₂ p₃ p₄ p₅ p₁' p₂' p₃' p₄' p₅'} : FormalLieBialgCat.mk V β δ p₁ p₂ p₃ p₄ p₅ =
      FormalLieBialgCat.mk V β' δ' p₁' p₂' p₃' p₄' p₅' := by
  subst h h'
  rfl

variable (a : FormalLieBialgCat.{u, v} k)

/-- The space of constant terms of a Lie bialgebra over `k⟦ħ⟧`, as an object of the category of
series. -/
abbrev seriesObj : SeriesModule.{u, v} k :=
  ⟨ULift.{u} a.carrier⟩

noncomputable instance : LieBialgObj (seriesObj a) :=
  lieBialgObjOfFormal (transport a ULift.moduleEquiv.symm)

/-- The Lie bialgebra over `k⟦ħ⟧` of the object of the category of series is the given one. -/
theorem transport_formalLieBialg_seriesObj (h2 : (2 : k) ≠ 0) :
    transport (formalLieBialg (seriesObj a) h2) ULift.moduleEquiv = a :=
  formalLieBialg_congr rfl (funext fun n => LinearMap.ext fun x =>
    (TensorProduct.congr ULift.moduleEquiv ULift.moduleEquiv).apply_symm_apply (a.cobracket n x))

variable {V W : Type v} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [LieBialgObj (⟨ULift.{u} V⟩ : SeriesModule.{u, v} k)]
  [LieBialgObj (⟨ULift.{u} W⟩ : SeriesModule.{u, v} k)]

/-- An isomorphism of Lie bialgebras in the category of series, over `k⟦ħ⟧`. -/
def isoOfLieBialg (h2 : (2 : k) ≠ 0) (f : (⟨ULift.{u} V⟩ : SeriesModule.{u, v} k) ≅ ⟨ULift.{u} W⟩)
    (hf : LieBialgObj.bracket ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ LieBialgObj.bracket)
    (hf' : LieBialgObj.cobracket ≫ (f.hom ⊗ₘ f.hom) = f.hom ≫ LieBialgObj.cobracket) :
    transport (formalLieBialg (⟨ULift.{u} V⟩ : SeriesModule.{u, v} k) h2) ULift.moduleEquiv ≅
      transport (formalLieBialg (⟨ULift.{u} W⟩ : SeriesModule.{u, v} k) h2) ULift.moduleEquiv where
  hom := ⟨conj ULift.moduleEquiv ULift.moduleEquiv f.hom.series, (isHom_transport_iff _ _ _).mpr
    ((isHom_formalLieBialg_iff _ _).mpr ⟨hf, hf'⟩)⟩
  inv := ⟨conj ULift.moduleEquiv ULift.moduleEquiv f.inv.series, (isHom_transport_iff _ _ _).mpr
    ((isHom_formalLieBialg_iff _ _).mpr ⟨by
      rw [Iso.comp_inv_eq, Category.assoc, hf, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
        id_tensorHom_id, Category.id_comp], by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hf', Category.assoc, tensorHom_comp_tensorHom,
        Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]⟩)⟩
  hom_inv_id := Subtype.ext <| (conj_seriesComp _ _ _ _ _).symm.trans <|
    (congrArg (fun g => conj _ _ g.series) f.hom_inv_id).trans <| by
      rw [SeriesModule.series_id, ← FormalLinearMap.seriesConst_eq_const]
      exact conj_seriesConst_id _
  inv_hom_id := Subtype.ext <| (conj_seriesComp _ _ _ _ _).symm.trans <|
    (congrArg (fun g => conj _ _ g.series) f.inv_hom_id).trans <| by
      rw [SeriesModule.series_id, ← FormalLinearMap.seriesConst_eq_const]
      exact conj_seriesConst_id _

end Formal

namespace CoPoissonEnv

variable {k : Type u} [Field k] [CharZero k] {A : CoPoissonEnv.{u, v} k}
  {a : FormalLieBialgCat.{u, v} k} {i : seriesObj a ⟶ envObj k A.lie}

/-- A Lie bialgebra of primitive elements whose inclusion reduces to that of `g` in `U(g)` is
isomorphic to the Lie bialgebra of all primitive elements. -/
theorem nonempty_iso (hi : IsLieHom i) (hdef : i ≫ primitiveDefect _ = 0)
    (hcob : i ≫ CoPoissonObj.cobracket = LieBialgObj.cobracket ≫ (i ⊗ₘ i))
    (e : a.carrier ≃ₗ[k] A.lie)
    (he : ∀ x, i.series 0 x = UniversalEnvelopingAlgebra.ι k (e x.down)) :
    Nonempty ((primitiveFunctor k).obj A ≅ a) := by
  let P := A.primitivePart
  obtain ⟨f, hf⟩ : ∃ f : seriesObj a ⟶ A.lieObj, f ≫ P.incl = i :=
    ⟨i ≫ P.proj, (Category.assoc _ _ _).trans (P.comp_proj_incl hdef)⟩
  have h0 : ∀ x, f.series 0 x = ULift.up (e x.down) := fun x => incl_series_injective <| by
    refine Eq.trans ?_ ((he x).trans (A.incl_series_zero (ULift.up _)).symm)
    rw [← hf, series_comp_zero]
    rfl
  have : IsIso f := SeriesModule.isIso_of_bijective _ <| by
    rw [funext h0]
    exact (ULift.moduleEquiv.trans (e.trans ULift.moduleEquiv.symm)).bijective
  have := P.mono_incl
  have := P.mono_tensorHom_incl
  have hb : LieBialgObj.bracket ≫ f = (f ⊗ₘ f) ≫ P.bracket := by
    rw [← cancel_mono P.incl, Category.assoc, Category.assoc, hf, P.bracket_incl, hi,
      tensorHom_comp_tensorHom_assoc, hf]
    rfl
  have hc : LieBialgObj.cobracket ≫ (f ⊗ₘ f) = f ≫ P.cobracket := by
    rw [← cancel_mono (P.incl ⊗ₘ P.incl), Category.assoc, Category.assoc, P.cobracket_incl,
      tensorHom_comp_tensorHom, reassoc_of% hf, hf, hcob]
  exact ⟨(isoOfLieBialg two_ne_zero (asIso f) hb hc).symm.trans
    (eqToIso (transport_formalLieBialg_seriesObj a two_ne_zero))⟩

end CoPoissonEnv

end FurtherTheorems.EtingofKazhdan
