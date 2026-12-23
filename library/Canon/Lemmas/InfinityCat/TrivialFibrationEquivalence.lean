import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.RightFibrationSpheres

/-!
# Trivial fibrations of quasicategories are equivalences

A map of quasicategories with the right lifting property against all boundary inclusions has a
section, and the homotopy to the identity can be taken over the target. Its components lie over
degenerate edges, so they are invertible, the map being a right fibration.

## Main results

* `InfinityCat.isEquivalence_of_trivialFibration`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  MorphismProperty modelCategoryQuillen

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A map with the lifting property against all boundary inclusions has a section and a homotopy
over the target from the composite to the identity. -/
theorem exists_section_homotopy_over (f : X ⟶ Y)
    (hf : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f) :
    ∃ (g : Y ⟶ X) (H : X ⊗ Δ[1] ⟶ X), g ≫ f = 𝟙 Y ∧ ι₀ ≫ H = 𝟙 X ∧ ι₁ ≫ H = f ≫ g ∧
      H ≫ f = fst X Δ[1] ≫ f := by
  have hmono : (monomorphisms SSet.{u}).rlp f := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hf n
  have hemp₀ : IsEmpty (((⊥ : Y.Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun x ↦ x.2.elim⟩
  obtain ⟨e⟩ := nonempty_hom_of_isEmpty (X := ((⊥ : Y.Subcomplex) : SSet.{u})) X
  have sq₀ : CommSq e (⊥ : Y.Subcomplex).ι f (𝟙 Y) := ⟨hom_ext_of_isEmpty_vertex _ _⟩
  have := hmono _ (monomorphisms.infer_property (⊥ : Y.Subcomplex).ι)
  let g := sq₀.lift
  have hg : g ≫ f = 𝟙 Y := sq₀.fac_right
  let W₀ : (X ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₀ : X ⟶ X ⊗ Δ[1])
  let W₁ : (X ⊗ Δ[1]).Subcomplex := Subcomplex.range (ι₁ : X ⟶ X ⊗ Δ[1])
  have bsq : Subcomplex.BicartSq (W₀ ⊓ W₁) W₀ W₁ (W₀ ⊔ W₁) := ⟨rfl, rfl⟩
  have hemp : IsEmpty (((W₀ ⊓ W₁ : (X ⊗ Δ[1]).Subcomplex) : SSet.{u}) _⦋0⦌) := by
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨w, ⟨x, hx⟩, ⟨y, hy⟩⟩ := w
    have h01 : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm 1 :=
      (congrArg Prod.snd ((ι₀_app_zero x).symm.trans (hx.trans
        (hy.symm.trans (ι₁_app_zero y)))))
    exact absurd (stdSimplex.obj₀Equiv.symm.injective h01) (by decide)
  let θ : ((W₀ ⊔ W₁ : (X ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ X :=
    bsq.isPushout.desc (W₀.ι ≫ fst _ _) (W₁.ι ≫ fst _ _ ≫ f ≫ g)
      (hom_ext_of_isEmpty_vertex _ _)
  have hθ₀ : Subcomplex.homOfLE bsq.le₂₄ ≫ θ = W₀.ι ≫ fst _ _ := bsq.isPushout.inl_desc _ _ _
  have hθ₁ : Subcomplex.homOfLE bsq.le₃₄ ≫ θ = W₁.ι ≫ fst _ _ ≫ f ≫ g :=
    bsq.isPushout.inr_desc _ _ _
  have sq₁ : CommSq θ (W₀ ⊔ W₁ : (X ⊗ Δ[1]).Subcomplex).ι f (fst _ _ ≫ f) := ⟨by
    apply bsq.isPushout.hom_ext
    · rw [reassoc_of% hθ₀]
      rfl
    · rw [reassoc_of% hθ₁, hg, Category.comp_id]
      rfl⟩
  have := hmono _ (monomorphisms.infer_property (W₀ ⊔ W₁ : (X ⊗ Δ[1]).Subcomplex).ι)
  have e₀ : (ι₀ : X ⟶ X ⊗ Δ[1]) = (Subcomplex.toRange ι₀ ≫ Subcomplex.homOfLE bsq.le₂₄) ≫
      (W₀ ⊔ W₁ : (X ⊗ Δ[1]).Subcomplex).ι := rfl
  have e₁ : (ι₁ : X ⟶ X ⊗ Δ[1]) = (Subcomplex.toRange ι₁ ≫ Subcomplex.homOfLE bsq.le₃₄) ≫
      (W₀ ⊔ W₁ : (X ⊗ Δ[1]).Subcomplex).ι := rfl
  refine ⟨g, sq₁.lift, hg, ?_, ?_, sq₁.fac_right⟩
  · rw [e₀, Category.assoc, sq₁.fac_left, Category.assoc, hθ₀]
    change ι₀ ≫ fst _ _ = _
    rw [ι₀_fst]
  · rw [e₁, Category.assoc, sq₁.fac_left, Category.assoc, hθ₁]
    change ι₁ ≫ fst _ _ ≫ f ≫ g = _
    rw [ι₁_fst_assoc]

/-- A map with the lifting property against all boundary inclusions is a right fibration. -/
theorem isRightFibration_of_trivialFibration (f : X ⟶ Y)
    (hf : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f) :
    IsRightFibration f := by
  intro n i _ σ₀ τ w
  have hmono : (monomorphisms SSet.{u}).rlp f := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hf n
  have := hmono _ (monomorphisms.infer_property Λ[n + 1, i].ι)
  have sq : CommSq σ₀ Λ[n + 1, i].ι f τ := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- **A trivial fibration of quasicategories is an equivalence.** -/
theorem isEquivalence_of_trivialFibration [Quasicategory X] [Quasicategory Y] (f : X ⟶ Y)
    (hf : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f) :
    IsEquivalence f := by
  obtain ⟨g, H, hg, h₀, h₁, hH⟩ := exists_section_homotopy_over f hf
  refine ⟨inferInstance, inferInstance, g, ⟨H, h₀, h₁, fun x => ?_⟩,
    fst Y Δ[1], by rw [ι₀_fst, hg], ι₁_fst _, fun y => ?_⟩
  · have he : f.app _ (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H)) =
        Y.σ 0 (f.app _ x) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_fst_assoc, const_comp,
        ← SSet.yonedaEquiv.apply_symm_apply (Y.σ 0 (f.app _ x)),
        ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const]
    obtain ⟨I⟩ := (isRightFibration_of_trivialFibration f hf).invStruct_of_degenerate
      (Edge.mk' (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))) he
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · refine isInvertibleEdge_of_edge_eq (f := Edge.id y) ?_ (isInvertibleEdge_id y)
    rw [lift_fst]
    change Y.σ 0 y = SSet.yonedaEquiv (SSet.const y)
    rw [← SSet.yonedaEquiv.apply_symm_apply (Y.σ 0 y),
      ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero, comp_const]

end InfinityCat
