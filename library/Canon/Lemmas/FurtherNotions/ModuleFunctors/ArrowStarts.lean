import Canon.Lemmas.InfinityCat.LeftClasses.Sequence
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows

/-!
# Starts of coCartesian arrows of a module

Let `(s, r)` be a module over a symmetric monoidal infinity-category `q`.  Over edges of marked sets
that send no point to the marked one, families of coCartesian arrows with the same images in `q` and
with equivalent ends have equivalent starts: by the Segal condition an arrow is determined by its
image in `q` and its end.

## Main results

* `FurtherNotions.areNaturallyEquivalentOver_start`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherNotions

variable {V M W K : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **Families of coCartesian arrows of a module** over edges that send no point to the marked one,
with the same images in `q` and with equivalent ends, have equivalent starts. -/
theorem areNaturallyEquivalentOver_start [Quasicategory W] (h : IsCommutativeModule q s r)
    {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
    (hg : ∀ (w : W _⦋0⦌) (m n : ℕ) (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n),
      ihomEdge (g.app _ w) = (nerve.edgeMk f).edge → ∀ i, f i ≠ MarkedPos.marked ())
    (τ : K ⟶ W) {σ₁ σ₂ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M}
    (hs₁ : σ₁ ≫ (ihom (Δ[1] : SSet.{u})).map s = τ ≫ g)
    (hs₂ : σ₂ ≫ (ihom (Δ[1] : SSet.{u})).map s = τ ≫ g)
    (hr : σ₁ ≫ (ihom (Δ[1] : SSet.{u})).map r = σ₂ ≫ (ihom (Δ[1] : SSet.{u})).map r)
    (hc₁ : ∀ x : K _⦋0⦌, IsCoCartesianEdge s (ihomEdge (σ₁.app _ x)))
    (hc₂ : ∀ x : K _⦋0⦌, IsCoCartesianEdge s (ihomEdge (σ₂.app _ x)))
    (hm : AreNaturallyEquivalentOver (pullback.lift r s h.comp_eq) (σ₁ ≫ arrowEnd M 1)
      (σ₂ ≫ arrowEnd M 1)) :
    AreNaturallyEquivalentOver (pullback.lift r s h.comp_eq) (σ₁ ≫ arrowEnd M 0)
      (σ₂ ≫ arrowEnd M 0) := by
  have := hm.innerFibration
  obtain ⟨μ, μ₀, μ₁, μp, hμ⟩ := hm.exists_invertibleTransformation
  have := LeftClass.mono_coprod_desc_ends K
  have hlift : ∀ σ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M,
      (∀ x : K _⦋0⦌, IsCoCartesianEdge s (ihomEdge (σ.app _ x))) →
        ∃ σ' : K ⟶ (coCartesianArrows s : SSet.{u}), σ' ≫ (coCartesianArrows s).ι = σ := fun σ hσ =>
    ⟨Subcomplex.lift σ (range_le_fullSubcomplex _ hσ), Subcomplex.lift_ι _ _⟩
  obtain ⟨σ₁', h₁⟩ := hlift σ₁ hc₁
  obtain ⟨σ₂', h₂⟩ := hlift σ₂ hc₂
  have hμs : μ ≫ s = (fst K Δ[1] ≫ τ) ≫ g ≫ arrowEnd _ 1 := by
    have e := congrArg (· ≫ pullback.snd _ _) μp
    simp only [Category.assoc, pullback.lift_snd] at e
    rw [e, ← map_arrowEnd, reassoc_of% hs₁, Category.assoc]
  have hμr : μ ≫ r = (fst K Δ[1] ≫ σ₁ ≫ (ihom (Δ[1] : SSet.{u})).map r) ≫ arrowEnd _ 1 := by
    have e := congrArg (· ≫ pullback.fst _ _) μp
    simp only [Category.assoc, pullback.lift_fst] at e
    rw [e, ← map_arrowEnd, Category.assoc, Category.assoc]
  obtain ⟨σ, hσ, hσs, hσr, hσm, hσc⟩ := h.exists_arrows hg
    (coprod.desc (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) SSet.ι₁) (fst _ _ ≫ τ)
    (fst _ _ ≫ σ₁ ≫ (ihom (Δ[1] : SSet.{u})).map r) μ
    (coprod.desc σ₁' σ₂' ≫ (coCartesianArrows s).ι)
    (by rw [Category.assoc, Category.assoc, ← Functor.map_comp, h.comp_eq, Functor.map_comp,
      reassoc_of% hs₁, Category.assoc])
    (fun x => by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, ihomEdge_ihomMap]
      exact h.isCoCartesianEdge_map _ (hc₁ _))
    hμs hμr
    (by ext1 <;> simp [h₁, h₂, hs₁, hs₂])
    (by ext1 <;> simp [h₁, h₂, hr])
    (by ext1 <;> simp [h₁, h₂, μ₀, μ₁])
    (fun x => (vertex_mem_fullSubcomplex_iff _).1 ((coprod.desc σ₁' σ₂').app _ x).2)
  have e₀ : ι₀ ≫ σ = σ₁ := by
    rw [← coprod.inl_desc_assoc (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) SSet.ι₁ σ, hσ, coprod.inl_desc_assoc, h₁]
  have e₁ : ι₁ ≫ σ = σ₂ := by
    rw [← coprod.inr_desc_assoc (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) SSet.ι₁ σ, hσ, coprod.inr_desc_assoc, h₂]
  have hpr : (σ ≫ arrowEnd M 0) ≫ r = fst _ _ ≫ (σ₁ ≫ arrowEnd M 0) ≫ r := by
    simp only [Category.assoc]
    rw [← map_arrowEnd, reassoc_of% hσr]
  have hps : (σ ≫ arrowEnd M 0) ≫ s = fst _ _ ≫ (σ₁ ≫ arrowEnd M 0) ≫ s := by
    simp only [Category.assoc]
    rw [← map_arrowEnd, reassoc_of% hσs, reassoc_of% hs₁]
  have : Quasicategory M := h.isIsofibration.1
  have : Quasicategory (NMarked.{u} Unit) :=
    inferInstanceAs (Quasicategory (nerve (MarkedFin.{u} Unit)))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hs := h.isCoCartesianFibration.1
  refine areNaturallyEquivalentOver_of_transformation (σ ≫ arrowEnd M 0)
    (by rw [← Category.assoc, e₀]) (by rw [← Category.assoc, e₁])
    (pullback.hom_ext (by simpa only [Category.assoc, pullback.lift_fst] using hpr)
      (by simpa only [Category.assoc, pullback.lift_snd] using hps)) fun k =>
    (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.invStruct_of_degenerate
      (h.isCoCartesianEdge_start hg (lift (SSet.const k) (𝟙 _) ≫ fst _ _ ≫ τ)
        (lift (SSet.const k) (𝟙 _) ≫ σ) (by rw [Category.assoc, hσs]; simp only [Category.assoc])
        (fun x => hσc _) ?_ ?_) (app_component_eq hps k))
  · have e := component_fst_comp ((σ₁ ≫ arrowEnd M 0) ≫ r) k
    rw [← hpr] at e
    simp only [Category.assoc] at e ⊢
    rw [e]
    exact isCoCartesianEdge_σ h.isSymmetricMonoidal.isCoCartesianFibration.1 _
  · rw [Category.assoc, hσm]
    exact isCoCartesianEdge_of_isInvertibleEdge hs (Edge.mk' _)
      ((isInvertibleEdge_iff_edge _).1 (hμ k))

end FurtherNotions
