import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.SignAutomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.Signs
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.SourceComparison

/-!
# The normal form of comparisons of tensor products

Let an injective homomorphism of groups keep the central involution. Its functor between the
deloopings over an Ising category has comparisons of the tensor products given by charges and
twists. Every comparison that has associativity cells for two associators in normal form is
isomorphic to one of them, up to an automorphism of the functor, and its twists compare those of
the associators.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_normalComparison`
-/

universe w' w v u

open CategoryTheory MonoidalCategory
open CategoryTheory.Pseudofunctor.StrongTrans (postWhisker preWhisker)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping Bicategory.TensorComparison

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K} {K' : Type w'} [Group K']
  {c' : CentralInvolution K'} {φ : K →* K'} {hφ : φ c.elt = c'.elt} (P : LineCrossing F)
  {x : AssociatorCochain c} {y : AssociatorCochain c'}
  {Λ : Bicategory.Equivalence (((relabel F φ hφ).prod (relabel F φ hφ)).comp
    (tensorAssociator P y).tensor) ((tensorAssociator P x).tensor.comp (relabel F φ hφ))}
  {ω : ∀ A B C, AssocCell Λ.hom A B C}

/-- **The normal form of a comparison of tensor products.** -/
theorem exists_normalComparison (hF : F.IsIsing) (hc : c.elt ≠ 1) (h : Function.Injective φ)
    (hω : AssocCellNatural Λ.hom ω) : ∃ (r : ComparisonCochain c)
      (σ : relabel F φ hφ ⟶ relabel F φ hφ) (m : ∀ A B, χApp Λ.hom A B ≫
        σ.app ((tensorAssociator P x).tensorObj A B) ≅
          (tensorAssociator P y).tensorHom (σ.app A) (σ.app B) ≫ χApp (S := tensorAssociator P x)
            (S' := tensorAssociator P y) (comparison P φ hφ r).hom A B),
      (∀ k l, x.twist k l + r.twist (k * l) = y.twist (φ k) (φ l) + (r.twist l + r.twist k)) ∧
      (∀ A, Bicategory.IsEquivalence (σ.app A)) ∧
      ∀ {A B A' B' : FermionDelooping F c} (f : A ⟶ A') (g : B ⟶ B'),
        Bicategory.SquareComm (Bicategory.pasteNat (χNat Λ.hom f g)
            (σ.naturality ((tensorAssociator P x).tensorHom f g)))
          (Bicategory.pasteNat ((tensorAssociator P y).tensorNat (σ.naturality f) (σ.naturality g))
            (χNat (comparison P φ hφ r).hom f g)) (m A B).hom (m A' B').hom := by
  have hΛ := isEquivalence_sourceTrans_app h Λ.hom
    (FurtherTheory.isEquivalence_app (θ := Λ.hom) ⟨_, ⟨Λ.unit⟩, ⟨Λ.counit⟩⟩)
  obtain ⟨Λ', ⟨η⟩, ⟨ε⟩⟩ := Pseudofunctor.StrongTrans.isEquivalence_of_app _ hΛ
  obtain ⟨s, t, hs, ht, hst, hxy⟩ := exists_comparisonSigns P
    (Λ := .mkOfAdjointifyCounit η ε) hF hc (sourceCell_natural P h hω)
  have e₁ (k l : K) : s k + s (k * l) + s (k * l) = s k + 0 := by
    rw [add_assoc, CharTwo.add_self_eq_zero]
  have e₂ (k l : K) : t k + (s (k * l) + s l) + s (k * l) = s l + t k := by
    linear_combination CharTwo.add_self_eq_zero (s (k * l))
  obtain ⟨i, hi, hi₀⟩ := exists_position F hc
  let σ := signTrans P hs hi
  have hσ := isEquivalence_signTrans_app P hs hi
  let θ : tensorPair F c ⟶ (tensor (F.steps c)).comp (Pseudofunctor.id _) :=
    sourceTrans h Λ.hom ≫ preWhisker (tensor (F.steps c)) σ
  have hθ (X) : Bicategory.IsEquivalence (θ.app X) := (hΛ X).comp (hσ _)
  choose q hq using fun X => exists_iso_line hF hc (hθ X) rfl
  let r : ComparisonCochain c :=
    { twist := t
      charge k l := q (point F k, point F l) + t k * i l
      twist_shift := ht
      charge_shift e e' k l := by
        rw [c.mk_shift, c.mk_shift, ht, hi]
        ring }
  have hr (γ δ : K ⧸ c.subgroup) : r.charge (point F γ).elt (point F δ).elt =
      q (point F γ, point F δ) := by
    have h (γ : K ⧸ c.subgroup) : ((point F γ).elt : K ⧸ c.subgroup) = γ := cls_point (F := F) γ
    simp only [r, h, hi₀, mul_zero, add_zero]
  let χ := comparison P (MonoidHom.id K) rfl r
  let θ' : tensorPair F c ⟶ (tensor (F.steps c)).comp (Pseudofunctor.id _) :=
    postWhisker (Checks.MonoidalBicategory.prodTransformation σ σ) (tensor (F.steps c)) ≫ χ.hom
  obtain ⟨m, hm⟩ := exists_isoFamily_of_tensorSigns hF hc (θ := θ) (θ' := θ')
    (tensorSigns_comp_signTrans P hs hi hst)
    (tensorSigns_signTrans_comp P hs hi hc (tensorSigns_comparison P r)) e₁ e₂ fun γ δ =>
      ⟨homIso ((hq _).some ≪≫ (F.mul (zero_add _)).symm ≪≫
        ((F.mul (show s (point F γ).elt * i (point F γ).elt +
          s (point F δ).elt * i (point F δ).elt = 0 by simp [hi₀])).symm ⊗ᵢ
            eqToIso (congrArg F.line (hr γ δ).symm)))⟩
  let σ' : relabel F φ hφ ⟶ relabel F φ hφ := relabelTrans σ
  let n (A B : FermionDelooping F c) : χApp Λ.hom A B ≫
      σ'.app ((tensorAssociator P x).tensorObj A B) ≅
        (tensorAssociator P y).tensorHom (σ'.app A) (σ'.app B) ≫
          χApp (comparison P φ hφ r).hom A B :=
    ⟨(m (A, B)).hom, (m (A, B)).inv, (m (A, B)).hom_inv_id, (m (A, B)).inv_hom_id⟩
  refine ⟨r, σ', n, hxy, fun A => Bicategory.isEquivalence_map (relabel F φ hφ) (hσ A),
    fun f g => (squareComm_comparison_iff P σ' f g n).2 ?_⟩
  have e := (squareComm_comparison_iff P (J := Pseudofunctor.id _) (x := x) (y := x)
    (Λ := sourceTrans h Λ.hom) (Λ' := χ.hom) σ f g fun A B => m (A, B)).1 (hm (f ×ₘ g))
  exact e

end FurtherProofs.EmergentFermions.FermionDelooping
