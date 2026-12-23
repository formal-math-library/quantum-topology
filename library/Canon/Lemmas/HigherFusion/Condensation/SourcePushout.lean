import Canon.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Coherent transformations out of pushouts of diagrams

Homotopy coherent natural transformations out of a pushout of diagrams of simplicial sets form
the pullback of those out of the pieces, because products of simplicial sets preserve pushouts.
Into a diagram of Kan complexes, along a levelwise monomorphism this square is moreover a
homotopy pullback square, as restriction along the monomorphism is a Kan fibration.

## Main results

* `HigherFusion.coherentNat.isPullback_precomp`
* `HigherFusion.coherentNat.isHomotopyPullback_precomp`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

universe u

namespace HigherFusion

variable {D : Type} [SmallCategory D] {S T Q P : D ⥤ SSet.{u}} {α : S ⟶ T} {π : S ⟶ Q}
  {β : T ⟶ P} {γ : Q ⟶ P} {G : D ⥤ SSet.{u}}

/-- The product with a fixed simplicial set on the right preserves pushouts of the values of
diagrams. -/
theorem isPushout_app_whiskerRight (h : IsPushout α π β γ) (d : D) (A : SSet.{u}) :
    IsPushout (α.app d ▷ A) (π.app d ▷ A) (β.app d ▷ A) (γ.app d ▷ A) := by
  have : (tensorRight A : SSet.{u} ⥤ SSet.{u}).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight A)
  exact (h.app d).map (tensorRight A)

/-- Coherent families on the two pieces of a pushout that agree on the common part are the
restrictions of exactly one coherent family on the pushout. -/
theorem CoherentFamily.existsUnique_of_isPushout (h : IsPushout α π β γ) {K : SSet.{u}}
    {φ : CoherentFamily T G K} (hφ : φ.IsCoherent) {ψ : CoherentFamily Q G K} (hψ : ψ.IsCoherent)
    (w : φ.precomp α = ψ.precomp π) :
    ∃! χ : CoherentFamily P G K, χ.IsCoherent ∧ χ.precomp β = φ ∧ χ.precomp γ = ψ := by
  have hpo : ∀ (m : ℕ) (σ : ComposableArrows D m), IsPushout (α.app σ.left ▷ (Δ[m] ⊗ K))
      (π.app σ.left ▷ _) (β.app σ.left ▷ _) (γ.app σ.left ▷ _) :=
    fun m σ => isPushout_app_whiskerRight h _ _
  let χ : CoherentFamily P G K := fun m σ =>
    (hpo m σ).desc (φ m σ) (ψ m σ) (congrFun (congrFun w m) σ)
  have hβ : χ.precomp β = φ := funext fun m => funext fun σ => (hpo m σ).inl_desc _ _ _
  have hγ : χ.precomp γ = ψ := funext fun m => funext fun σ => (hpo m σ).inr_desc _ _ _
  refine ⟨χ, ⟨fun k m θ σ => ?_, hβ, hγ⟩, fun χ' hχ' => funext fun m => funext fun σ => ?_⟩
  · refine (isPushout_app_whiskerRight h σ.left (Δ[k] ⊗ K)).hom_ext ?_ ?_
    · erw [← MonoidalCategory.comp_whiskerRight_assoc, ← β.naturality,
        MonoidalCategory.comp_whiskerRight_assoc, ← whisker_exchange_assoc]
      rw [← hβ] at hφ
      have := hφ k m θ σ
      simp only [CoherentFamily.precomp] at this
      erw [Category.assoc] at this
      exact this
    · erw [← MonoidalCategory.comp_whiskerRight_assoc, ← γ.naturality,
        MonoidalCategory.comp_whiskerRight_assoc, ← whisker_exchange_assoc]
      rw [← hγ] at hψ
      have := hψ k m θ σ
      simp only [CoherentFamily.precomp] at this
      erw [Category.assoc] at this
      exact this
  · obtain ⟨-, h₁, h₂⟩ := hχ'
    refine (hpo m σ).hom_ext ?_ ?_
    · exact (congrFun (congrFun h₁ m) σ).trans (congrFun (congrFun hβ m) σ).symm
    · exact (congrFun (congrFun h₂ m) σ).trans (congrFun (congrFun hγ m) σ).symm

namespace coherentNat

/-- Coherent transformations out of a pushout are the pullback of those out of its pieces. -/
theorem isPullback_precomp (h : IsPushout α π β γ) :
    IsPullback (coherentNat.precomp β G) (coherentNat.precomp γ G)
      (coherentNat.precomp α G) (coherentNat.precomp π G) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext χ
    refine Subtype.ext ?_
    change (χ.1.precomp β).precomp α = (χ.1.precomp γ).precomp π
    rw [← CoherentFamily.precomp_comp, ← CoherentFamily.precomp_comp, h.w]
  · rintro χ χ' ⟨e₁, e₂⟩
    refine Subtype.ext ((CoherentFamily.existsUnique_of_isPushout h (χ.2.precomp β) (χ.2.precomp γ)
      ?_).unique ⟨χ.2, rfl, rfl⟩
      ⟨χ'.2, (congrArg Subtype.val e₁).symm, (congrArg Subtype.val e₂).symm⟩)
    rw [← CoherentFamily.precomp_comp, ← CoherentFamily.precomp_comp, h.w]
  · intro φ ψ e
    obtain ⟨χ, ⟨hχ, hβ, hγ⟩, -⟩ :=
      CoherentFamily.existsUnique_of_isPushout h φ.2 ψ.2 (congrArg Subtype.val e)
    exact ⟨⟨χ, hχ⟩, Subtype.ext hβ, Subtype.ext hγ⟩

/-- Into a diagram of Kan complexes, coherent transformations out of a pushout along a levelwise
monomorphism are the homotopy pullback of those out of its pieces. -/
theorem isHomotopyPullback_precomp (h : IsPushout α π β γ) [∀ d, Mono (α.app d)]
    (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    IsHomotopyPullback (coherentNat.precomp β G) (coherentNat.precomp γ G)
      (coherentNat.precomp α G) (coherentNat.precomp π G) := by
  have := HigherCat.coherentNat.fibration_precomp_of_mono (G := G) α hG
  have := HigherCat.coherentNat.kanComplex_of_kanComplex (F := T) hG
  have := HigherCat.coherentNat.kanComplex_of_kanComplex (F := Q) hG
  have := HigherCat.coherentNat.kanComplex_of_kanComplex (F := S) hG
  exact .of_isWeakEquivalence_lift (isPullback_precomp (G := G) h).w
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_precomp (G := G) h))

end coherentNat

end HigherFusion
