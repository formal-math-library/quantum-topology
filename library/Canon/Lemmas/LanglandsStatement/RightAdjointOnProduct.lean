import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects

/-!
# Right adjoints on values in a product

Let `D` be the product of `D₁` and `D₂`.  On the values of a functor to `D` whose second components
are final, a right adjoint of a functor to `D` is one of its first component.

## Main results

* `InfinityCat.exists_homotopy_of_isStronglyFinal`: homotopies to a map with final values extend.
* `LanglandsStatement.isRightAdjointOn_of_isStronglyFinal`: right adjoints in a product.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat

/-- A homotopy from `f₀` to a map `f₁` with strongly final values, given on a simplicial subset,
extends. -/
theorem exists_homotopy_of_isStronglyFinal {Z D : SSet.{u}} (A : Z.Subcomplex) {f₀ f₁ : Z ⟶ D}
    (hf : ∀ z : Z _⦋0⦌, IsStronglyFinal (f₁.app _ z)) (H : (A : SSet.{u}) ⊗ Δ[1] ⟶ D)
    (h₀ : ι₀ ≫ H = A.ι ≫ f₀) (h₁ : ι₁ ≫ H = A.ι ≫ f₁) :
    ∃ K : Z ⊗ Δ[1] ⟶ D, ι₀ ≫ K = f₀ ∧ ι₁ ≫ K = f₁ ∧ (A.ι ▷ Δ[1]) ≫ K = H := by
  obtain ⟨f, hf₀, hf₁, hfA⟩ := exists_glueEnds A H f₀ f₁ h₀ h₁
  let W : (Z ⊗ Δ[1]).Subcomplex := A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hend (d : SimplexCategoryᵒᵖ) (z : Z.obj d) (i : Fin 2) : (z, endSimplex d i) ∈ W.obj d :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨K, hK⟩ := exists_extension_of_isStronglyFinal W
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    fun m b _ hb => by
      have hb' : b.2 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m + 1⦌) := fun h =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      refine Eq.mpr (congrArg IsStronglyFinal (hf₁ _ _ ?_)) (hf _)
      exact SSet.stdSimplex.ext _ _ fun _ => last_of_notMem_boundary b.2 hb'
  refine ⟨K, ?_, ?_, ?_⟩
  · ext d z
    exact (congrArg (fun φ => φ.app d ⟨(z, endSimplex d 0), hend d z 0⟩) hK).trans (hf₀ d _ rfl)
  · ext d z
    exact (congrArg (fun φ => φ.app d ⟨(z, endSimplex d 1), hend d z 1⟩) hK).trans (hf₁ d _ rfl)
  · ext d ⟨z, t⟩
    exact (congrArg (fun φ => φ.app d ⟨(z.1, t),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr z.2)⟩) hK).trans (hfA d _ z.2)

end InfinityCat

namespace LanglandsStatement

/-- **Right adjoints in a product**: on values with a final second component a right adjoint of the
first component is a right adjoint. -/
theorem isRightAdjointOn_of_isStronglyFinal {X C D D₁ D₂ : SSet.{u}} [Quasicategory C]
    [Quasicategory D] [Quasicategory D₁] {π : C ⟶ D} (G₁ : D ⟶ D₁) (G₂ : D ⟶ D₂)
    [IsIso (lift G₁ G₂)] {T : X ⟶ D} {R : X ⟶ C}
    (hT : ∀ x : X _⦋0⦌, IsStronglyFinal ((T ≫ G₂).app _ x))
    (h : IsRightAdjointOn (π ≫ G₁) (T ≫ G₁) R) : IsRightAdjointOn π T R := by
  obtain ⟨ε₁, h₀, h₁, hv⟩ := h
  let φ : D ⟶ D₁ ⊗ D₂ := lift G₁ G₂
  have hφ₁ : inv φ ≫ G₁ = fst _ _ := by rw [IsIso.inv_comp_eq, lift_fst]
  have hφ₂ : inv φ ≫ G₂ = snd _ _ := by rw [IsIso.inv_comp_eq, lift_snd]
  have hext {W : SSet.{u}} {f g : W ⟶ D} (e₁ : f ≫ G₁ = g ≫ G₁) (e₂ : f ≫ G₂ = g ≫ G₂) : f = g := by
    rw [← cancel_mono φ, comp_lift, comp_lift, e₁, e₂]
  obtain ⟨ε₂, k₀, k₁, -⟩ := exists_homotopy_of_isStronglyFinal (⊥ : X.Subcomplex)
    (f₀ := R ≫ π ≫ G₂) hT (fst _ _ ≫ Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  let ε : X ⊗ Δ[1] ⟶ D := lift ε₁ ε₂ ≫ inv φ
  have e₁ : ε ≫ G₁ = ε₁ := by rw [Category.assoc, hφ₁, lift_fst]
  have e₂ : ε ≫ G₂ = ε₂ := by rw [Category.assoc, hφ₂, lift_snd]
  have hε₀ : ι₀ ≫ ε = R ≫ π := hext (by rw [Category.assoc, e₁, h₀, Category.assoc])
    (by rw [Category.assoc, e₂, k₀, Category.assoc])
  have hε₁ : ι₁ ≫ ε = T := hext (by rw [Category.assoc, e₁, h₁]) (by rw [Category.assoc, e₂, k₁])
  refine ⟨ε, hε₀, hε₁, fun x => ?_⟩
  obtain ⟨v₁, hfin, hb, hh⟩ := hv x
  let m : Δ[0] ⟶ overObjects π (T.app _ x) := overObjects.mk (SSet.const (R.app _ x))
    ((SSet.const x ▷ Δ[1]) ≫ ε) (by rw [ι₀_comp_assoc, hε₀, ← Category.assoc, const_comp])
    (by rw [ι₁_comp_assoc, hε₁, const_comp])
  have hm : SSet.yonedaEquiv.symm (SSet.yonedaEquiv m) = m := Equiv.symm_apply_apply _ _
  refine ⟨SSet.yonedaEquiv m, ?_, ?_, ?_⟩
  · have := quasicategory_overObjects π (T.app _ x)
    have := quasicategory_overObjects (π ≫ G₁) ((T ≫ G₁).app _ x)
    refine (isStronglyFinal_iff_isHomTerminal _).1 fun n σ hσ => ?_
    let σ₁ : (∂Δ[n + 1] : SSet.{u}) ⟶ overObjects (π ≫ G₁) ((T ≫ G₁).app _ x) :=
      overObjects.mk (σ ≫ overObjects.base π _) (overObjects.homotopy σ ≫ G₁)
        (by rw [← Category.assoc, overObjects.ι₀_homotopy, Category.assoc])
        (by rw [← Category.assoc, overObjects.ι₁_homotopy, const_comp]; rfl)
    have hσ₁ : SSet.yonedaEquiv.symm (σ₁.app _ (boundaryVertex n (Fin.last (n + 1)))) =
        SSet.yonedaEquiv.symm v₁ := by
      have hl : SSet.yonedaEquiv.symm (boundaryVertex n (Fin.last (n + 1))) ≫ σ = m := by
        rw [SSet.yonedaEquiv_symm_comp, hσ, hm]
      rw [← SSet.yonedaEquiv_symm_comp]
      refine overObjects.hom_ext ?_ ?_
      · rw [Category.assoc, overObjects.mk_base, ← Category.assoc, hl, overObjects.mk_base,
          SSet.yonedaEquiv_symm_comp, hb, SSet.yonedaEquiv_symm_zero]
      · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, ← Category.assoc,
          ← overObjects.homotopy_comp, hl, overObjects.homotopy_mk, Category.assoc, e₁, hh]
    obtain ⟨τ, hτ⟩ := (isStronglyFinal_iff_isHomTerminal v₁).2 hfin n σ₁
      (SSet.yonedaEquiv.symm.injective hσ₁)
    have hτb : ∂Δ[n + 1].ι ≫ τ ≫ overObjects.base _ _ = σ ≫ overObjects.base _ _ := by
      rw [← Category.assoc, hτ, overObjects.mk_base]
    obtain ⟨K, hK₀, hK₁, hK⟩ := exists_homotopy_of_isStronglyFinal
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
      (f₀ := (τ ≫ overObjects.base _ _) ≫ π ≫ G₂) (f₁ := SSet.const ((T ≫ G₂).app _ x))
      (fun z => by rw [SSet.const_app_vertex]; exact hT x) (overObjects.homotopy σ ≫ G₂)
      (by rw [← Category.assoc, overObjects.ι₀_homotopy, ← hτb]; simp only [Category.assoc])
      (by rw [← Category.assoc, overObjects.ι₁_homotopy, const_comp, comp_const]; rfl)
    let H : Δ[n + 1] ⊗ Δ[1] ⟶ D := lift (overObjects.homotopy τ) K ≫ inv φ
    have hH₁ : H ≫ G₁ = overObjects.homotopy τ := by rw [Category.assoc, hφ₁, lift_fst]
    have hH₂ : H ≫ G₂ = K := by rw [Category.assoc, hφ₂, lift_snd]
    refine ⟨overObjects.mk (τ ≫ overObjects.base _ _) H
      (hext (by simp only [Category.assoc, hH₁, overObjects.ι₀_homotopy])
        (by simp only [Category.assoc, hH₂, hK₀]))
      (hext (by rw [Category.assoc, hH₁, overObjects.ι₁_homotopy, const_comp]; rfl)
        (by rw [Category.assoc, hH₂, hK₁, const_comp]; rfl)), overObjects.hom_ext ?_ ?_⟩
    · rw [Category.assoc, overObjects.mk_base, hτb]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
      refine hext ?_ ?_
      · rw [Category.assoc, hH₁, ← overObjects.homotopy_comp, hτ, overObjects.homotopy_mk]
      · rw [Category.assoc, hH₂, hK]
  · rw [← SSet.yonedaEquiv_comp, overObjects.mk_base, ← SSet.yonedaEquiv_symm_zero,
      Equiv.apply_symm_apply]
  · rw [hm, overObjects.homotopy_mk]

end LanglandsStatement

end
