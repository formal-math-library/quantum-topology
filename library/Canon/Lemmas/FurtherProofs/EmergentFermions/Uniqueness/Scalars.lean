/-
The scalars of a comparison of two associators in normal form.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PentagonatorScalars
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Cocycles

/-!
# The scalars of a comparison

Let a homomorphism of groups keep the central involution. Associators of the two deloopings of an
Ising category are given by charges and twists. So are comparisons of the tensor products along the
homomorphism. If such a comparison has natural associativity cells, then its charges compare those
of the associators, and the cells are given by scalars. If they satisfy the axiom of a monoidal
homomorphism, then the scalars satisfy the law of such a homomorphism.

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_comparisonScalars`: the scalars.
-/

universe w' w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping Bicategory.TensorComparison

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K} {K' : Type w'} [Group K']
  {c' : CentralInvolution K'} (P : LineCrossing F) {φ : K →* K'} {hφ : φ c.elt = c'.elt}
  {x : AssociatorCochain c} {y : AssociatorCochain c'}

/-- **The scalars of a comparison in normal form.** -/
theorem exists_comparisonScalars (hF : F.IsIsing) {r : ComparisonCochain c}
    (ht : ∀ k l, x.twist k l + r.twist (k * l) = y.twist (φ k) (φ l) + (r.twist l + r.twist k))
    {ω : ∀ A B C, AssocCell (S := tensorAssociator P x)
        (S' := tensorAssociator P y) (comparison P φ hφ r).hom A B C}
    (hω : AssocCellNatural (S := tensorAssociator P x) (S' := tensorAssociator P y)
        (comparison P φ hφ r).hom ω) {L : K → K → K → K → ℂˣ} {L' : K' → K' → K' → K' → ℂˣ}
    (hL : IsPentagonScalar x L) (hL' : IsPentagonScalar y L') (hx : x.IsCocycle) (hy : y.IsCocycle)
    (h : HTA1 (comparison P φ hφ r).hom ω (pentagonator P x hL hx) (pentagonator P y hL' hy)) :
    ∃ (hc : r.Compares x (y.pullback φ hφ)) (S : K → K → K → ℂˣ), ω = assocCell P hc S ∧
      IsAssocScalar x (y.pullback φ hφ) r S ∧ IsHomomorphismScalar x (y.pullback φ hφ) r L
        (fun k l m p => L' (φ k) (φ l) (φ m) (φ p)) S := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have hc : r.Compares x (y.pullback φ hφ) := by
    refine ⟨ht, fun k l m => ?_⟩
    have e : (F.line (r.charge k l) ⊗ 𝟙_ M) ⊗ (F.line (r.charge (k * l) m) ⊗
        F.line (x.charge k l m)) ≅ F.line (y.charge (φ k) (φ l) (φ m)) ⊗
          ((𝟙_ M ⊗ F.line (r.charge l m)) ⊗ F.line (r.charge k (l * m))) :=
      morIso (ω ⟨k⟩ ⟨l⟩ ⟨m⟩)
    exact F.eq_of_iso ((F.mul rfl).symm ≪≫ whiskerRightIso (ρ_ _).symm _ ≪≫
      whiskerLeftIso _ (F.mul rfl).symm ≪≫ e ≪≫ whiskerLeftIso _ (whiskerRightIso (λ_ _) _ ≪≫
        F.mul rfl) ≪≫ F.mul rfl)
  have hX (e : ZMod 2) : ∃ X : M, ¬ IsZero X ∧ F.HasCharge e X := by
    obtain ⟨σ, _, hσ, -⟩ := hF
    obtain rfl | rfl := bit_cases e
    · exact ⟨𝟙_ M, Simple.not_isZero _, F.hasCharge_unit⟩
    · exact ⟨σ, Simple.not_isZero _, hσ⟩
  have h1 (A B C : FermionDelooping F c) : ∃ z : ℂˣ, ω A B C =
      homIso (scaleIso z (F.assocIso (hc.charge A.elt B.elt C.elt))) := by
    have (a b d : ZMod 2) : Simple (F.line a ⊗ ((𝟙_ M ⊗ F.line b) ⊗ F.line d)) :=
      have := F.simple_line (a + (b + d))
      .of_iso (whiskerLeftIso _ (whiskerRightIso (λ_ _) _ ≪≫ F.mul rfl) ≪≫ F.mul rfl)
    obtain ⟨z, hz⟩ := exists_eq_scaleIso (Y := F.line _ ⊗ ((𝟙_ M ⊗ F.line _) ⊗ F.line _))
      (morIso (ω A B C)) (F.assocIso (hc.charge A.elt B.elt C.elt))
    replace hz := congrArg Iso.hom hz
    exact ⟨z, Iso.ext hz⟩
  choose S hS using h1
  obtain rfl : ω = assocCell P hc fun k l m => S ⟨k⟩ ⟨l⟩ ⟨m⟩ :=
    funext fun A => funext fun B => funext (hS A B)
  refine ⟨hc, fun k l m => S ⟨k⟩ ⟨l⟩ ⟨m⟩, rfl, fun e₁ e₂ e₃ k l m => ?_, ?_⟩
  · obtain ⟨X₁, h₁, h₁'⟩ := hX e₁
    obtain ⟨X₂, h₂, h₂'⟩ := hX e₂
    obtain ⟨X₃, h₃, h₃'⟩ := hX e₃
    let f₁ : Hom (⟨k⟩ : FermionDelooping F c) ⟨c.shift e₁ k⟩ := ⟨X₁, .inr ⟨e₁, h₁', rfl⟩⟩
    let f₂ : Hom (⟨l⟩ : FermionDelooping F c) ⟨c.shift e₂ l⟩ := ⟨X₂, .inr ⟨e₂, h₂', rfl⟩⟩
    let f₃ : Hom (⟨m⟩ : FermionDelooping F c) ⟨c.shift e₃ m⟩ := ⟨X₃, .inr ⟨e₃, h₃', rfl⟩⟩
    have hz : ¬ IsZero ((X₁ ⊗ X₂) ⊗ X₃) := TensorCat.not_isZero_tensor_of_isFusion ℂ
      (TensorCat.not_isZero_tensor_of_isFusion ℂ h₁ h₂) h₃
    have h2 := hω f₁ f₂ f₃
    have h3 : (relabel F φ hφ).mapSquare
        ((tensorAssociator P x).assocNat f₁ f₂ f₃) = homIso (assocSquare P x f₁ f₂ f₃) :=
      Iso.ext ((Category.id_comp (obj := M) _).trans (Category.comp_id (obj := M) _))
    rw [h3] at h2
    exact (assoc_natural_iff P f₁ f₂ f₃ hc hz rfl h₂' rfl h₃' rfl).1 h2
  · exact (hta1_iff P (Simple.not_isZero _) (value_pentagonator P x hL hx)
      (value_pentagonator P y hL' hy) hc _).1 h

end FurtherProofs.EmergentFermions.FermionDelooping
