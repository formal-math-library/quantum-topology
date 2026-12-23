import Canon.Lemmas.KTheory.AlgebraTransfer

/-!
# Morita invariance of the group of classes

If the algebras consist of all endomorphisms of a graded vector bundle `W`, the tensor product with
`W` is an isomorphism of the groups of classes.
-/

noncomputable section

open Bundle Topology TensorProduct KTheory

namespace Supplements.AlgebraClasses

variable {τ : EquivariantTwist} {A : AlgebraTwist τ}

/-- A graded bundle is its direct sum with the zero bundle. -/
theorem isDirectSum_zero (F : GradedTwistedBundle τ (.trivial τ)) :
    F.IsDirectSum F (BandFrame.zeroGraded τ) := by
  obtain ⟨s, hs, h⟩ := (TwistedBundle.IsIsoMap.refl F.toTwistedBundle).exists_sumMap_zero
  refine isDirectSum_iff.2 ⟨s, hs, fun x v => ?_⟩
  simp only [h]
  exact Prod.ext rfl (Subsingleton.elim (α := (BandFrame.zero τ).twisted.bundle.E x) _ _)

variable [Subsingleton τ.sym] {W : GradedTwistedBundle τ A}
  (hW : ∀ x, Function.Bijective (W.moduleStructure.smul x))

include hW

/-- The class of a tensor product depends on the second factor only. -/
theorem mk_eq_of_isTensor {P P' : GradedTwistedBundle τ A} {F : GradedTwistedBundle τ (.trivial τ)}
    {m m'} (hm : IsTensor W F P m) (hm' : IsTensor W F P' m') :
    ModuleClasses.mk P = ModuleClasses.mk P' := by
  obtain ⟨Z, n, hn⟩ := exists_isTensor W (BandFrame.zeroGraded τ)
  have h := ModuleClasses.mk_of_isDirectSum
    ((hm.isDirectSum_iff hW hm' hn).2 (isDirectSum_zero F))
  have h' := ModuleClasses.mk_of_isDirectSum
    ((hm'.isDirectSum_iff hW hm' hn).2 (isDirectSum_zero F))
  rw [h, left_eq_add.1 h', add_zero]

/-- The class of the second factor depends on the tensor product only. -/
theorem mk_eq_of_isTensor' {P : GradedTwistedBundle τ A} {F F' : GradedTwistedBundle τ (.trivial τ)}
    {m m'} (hm : IsTensor W F P m) (hm' : IsTensor W F' P m') :
    ModuleClasses.mk F = ModuleClasses.mk F' := by
  obtain ⟨Z, n, hn⟩ := exists_isTensor W (BandFrame.zeroGraded τ)
  rw [ModuleClasses.mk_of_isDirectSum ((hm.isDirectSum_iff hW hm' hn).1
    ((hm'.isDirectSum_iff hW hm' hn).2 (isDirectSum_zero F'))), ModuleClasses.mk_zeroGraded,
    add_zero]

/-- **Morita invariance**: if the algebras are the endomorphisms of a graded vector bundle `W`, the
tensor product with `W` identifies the classes of graded vector bundles with those of graded bundles
twisted by the algebras. -/
theorem exists_equiv_of_isTensor : ∃ e : ModuleClasses τ ≃+ ModuleClasses τ A,
    ∀ F P m, IsTensor W F P m → e (ModuleClasses.mk F) = ModuleClasses.mk P := by
  choose T n hT using exists_isTensor W
  choose S k hS using exists_isTensor_module hW
  let Φ : ModuleClasses τ →+ ModuleClasses τ A := ModuleClasses.liftHom
    (fun F => ModuleClasses.mk (T F))
    (fun F F₁ F₂ h => ModuleClasses.mk_of_isDirectSum
      (((hT F).isDirectSum_iff hW (hT F₁) (hT F₂)).2 h))
    fun F h => ModuleClasses.mk_of_hasOddInvolution (((hT F).hasOddInvolution_iff hW).2 h)
  let Ψ : ModuleClasses τ A →+ ModuleClasses τ := ModuleClasses.liftHom
    (fun P => ModuleClasses.mk (S P))
    (fun P P₁ P₂ h => ModuleClasses.mk_of_isDirectSum
      (((hS P).isDirectSum_iff hW (hS P₁) (hS P₂)).1 h))
    fun P h => ModuleClasses.mk_of_hasOddInvolution (((hS P).hasOddInvolution_iff hW).1 h)
  have h₁ : Ψ.comp Φ = .id _ := ModuleClasses.hom_ext fun F => by
    simpa [Φ, Ψ] using mk_eq_of_isTensor' hW (hS (T F)) (hT F)
  have h₂ : Φ.comp Ψ = .id _ := ModuleClasses.hom_ext fun P => by
    simpa [Φ, Ψ] using mk_eq_of_isTensor hW (hT (S P)) (hS P)
  refine ⟨Φ.toAddEquiv Ψ h₁ h₂, fun F P m hm => ?_⟩
  have h : Φ (ModuleClasses.mk F) = ModuleClasses.mk (T F) := ModuleClasses.liftHom_mk _ _ _ F
  exact h.trans (mk_eq_of_isTensor hW (hT F) hm)

end Supplements.AlgebraClasses
