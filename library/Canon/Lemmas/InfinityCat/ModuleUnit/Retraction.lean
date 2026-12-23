import Canon.Lemmas.InfinityCat.ModuleUnit.RetractionSquare

/-!
# The domain retracts coherently to the unit sections

A unit section after the start of the edges of a section of the lifts of pairs goes to the
identity of the domain of bilinear functors by coCartesian edges over the promoted point going
back to the first marked one.

## Main results

* `InfinityCat.IsUnitSection.exists_retraction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

namespace IsUnitSection

/-- The retraction to the unit sections, as coCartesian edges. -/
theorem exists_retraction (h : IsCommutativeModule q s r) {i : M ⟶ selfDomain q s r}
    (hi : IsUnitSection i) {σ : selfDomain q s r ⟶ promotedLifts s}
    (hσ : σ ≫ promotedLifts.toDomain h = 𝟙 _) :
    ∃ η : selfDomain q s r ⊗ Δ[1] ⟶ selfDomain q s r,
      η ≫ selfDomain.toBase q s r =
        selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy MarkedFin.promotedToFirst ∧
      η ≫ selfDomain.sndVar q s r = σ ▷ Δ[1] ≫ promotedLifts.homotopy s ∧
      ι₀ ≫ η = (σ ≫ ι₀ ≫ promotedLifts.homotopy s) ≫ i ∧
      ι₁ ≫ η = 𝟙 _ ∧
      ∀ k : (selfDomain q s r) _⦋0⦌, IsCoCartesianEdge (selfDomain.toBase q s r)
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ η)) := by
  obtain ⟨hi₁, hi₂, l, hl, hi₃⟩ := hi
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨E, hEq, hE₀, hE₁, hEend, hEc, hEstart⟩ := hl.exists_retractionSquare h hσ
  let B := selfDomain q s r
  let b : B ⟶ NMarked.{u} (Fin 2) := selfDomain.toBase q s r
  let P : B ⊗ Δ[1] ⟶ NMarked.{u} (Fin 2) := b ▷ Δ[1] ≫ nerveHomotopy MarkedFin.promotedToFirst
  let L : B ⟶ M := σ ≫ ι₀ ≫ promotedLifts.homotopy s
  let Λ : B ⊗ Δ[1] ⟶ M := σ ▷ Δ[1] ≫ promotedLifts.homotopy s
  have hb : σ ≫ promotedLifts.toBase s = b := IsSelfAction.section_toBase hσ
  have hEq' : E ≫ q = (P ≫ NMarked.relabel NMarked.keepFst) ▷ Δ[1] ≫
      nerveHomotopy MarkedFin.forgetMarked :=
    hEq.trans (congrArg (fun φ => φ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetMarked)
      (Category.assoc _ _ _).symm)
  let η₁ : B ⊗ Δ[1] ⟶ selfModule q :=
    TransformationArrows.mk E (P ≫ NMarked.relabel NMarked.keepFst) hEq' hEc
  have hη₁ : η₁ ▷ Δ[1] ≫ selfModule.homotopy q = E := TransformationArrows.mk_homotopy _ _ _ _
  have hη₁b : η₁ ≫ selfModule.toBase q = P ≫ NMarked.relabel NMarked.keepFst :=
    TransformationArrows.mk_toBase _ _ _ _
  have hη₁r : η₁ ≫ selfModule.toAlgebra q = Λ ≫ r := by
    rw [← selfModule.ι₁_homotopy, ← ι₁_comp_assoc, hη₁, hEend, Category.assoc]
  have hΛs : Λ ≫ s = P ≫ NMarked.relabel NMarked.keepSnd := by
    simp only [Λ, P, Category.assoc, promotedLifts.homotopy_comp]
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    rw [hb]
    exact congrArg (b ▷ Δ[1] ≫ ·) NMarked.promotedToFirst_keepSnd.symm
  let o : B ⊗ Δ[1] ⟶ pullback (selfModule.toBase q) (NMarked.relabel NMarked.keepFst) :=
    pullback.lift η₁ P hη₁b
  have hw : Λ ≫ h.toAlgebraOver = o ≫ selfDomain.algebraOfFirst q := by
    apply pullback.hom_ext
    · simp only [selfDomain.algebraOfFirst, o, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, hη₁r]
    · simp only [selfDomain.algebraOfFirst, o, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, hΛs]
  let η := (selfDomain.isPullback h).lift Λ o hw
  have hηo : η ≫ selfDomain.fstOver q s r = o := (selfDomain.isPullback h).lift_snd _ _ hw
  have hη₂ : η ≫ selfDomain.sndVar q s r = Λ := (selfDomain.isPullback h).lift_fst _ _ hw
  have hηb : η ≫ b = P :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) hηo)).trans
      (pullback.lift_snd _ _ _)
  have hηf : η ≫ selfDomain.fstVar q s r = η₁ :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) hηo)).trans
      (pullback.lift_fst _ _ _)
  have hext : ∀ {φ ψ : B ⟶ B}, φ ≫ selfDomain.sndVar q s r = ψ ≫ selfDomain.sndVar q s r →
      φ ≫ b = ψ ≫ b →
      (φ ≫ selfDomain.fstVar q s r) ▷ Δ[1] ≫ selfModule.homotopy q =
        (ψ ≫ selfDomain.fstVar q s r) ▷ Δ[1] ≫ selfModule.homotopy q → φ = ψ := by
    intro φ ψ h₁ h₂ h₃
    have hf : (φ ≫ selfDomain.fstVar q s r) ≫ selfModule.toBase q =
        (ψ ≫ selfDomain.fstVar q s r) ≫ selfModule.toBase q := by
      have e := bilinearDomain.fstVar_comp (selfModule.toBase q) (selfModule.toAlgebra q) s r
      rw [Category.assoc, Category.assoc]
      exact (congrArg (φ ≫ ·) e).trans (((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))).trans (congrArg (ψ ≫ ·) e).symm)
    refine (selfDomain.isPullback h).hom_ext h₁ (pullback.hom_ext ?_ ?_)
    · exact (Category.assoc _ _ _).trans ((TransformationArrows.hom_ext h₃ hf).trans
        (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)
  refine ⟨η, hηb, hη₂, hext ?_ ?_ ?_, hext ?_ ?_ ?_, fun k => ?_⟩
  · rw [Category.assoc, hη₂, Category.assoc, hi₂, Category.comp_id, ι₀_comp_assoc]
  · rw [Category.assoc, hηb, Category.assoc]
    refine ((ι₀_comp_assoc _ _).trans (congrArg (b ≫ ·)
      (ι₀_nerveHomotopy MarkedFin.promotedToFirst))).trans (Eq.symm ?_)
    refine (congrArg (L ≫ ·) hi₁).trans ?_
    have hLs : L ≫ s = b ≫ nerveMap MarkedFin.promote := by
      simp only [L, Category.assoc, promotedLifts.homotopy_comp]
      refine (congrArg (σ ≫ ·) ((ι₀_comp_assoc _ _).trans
        (congrArg (_ ≫ ·) (ι₀_nerveHomotopy MarkedFin.forgetPromoted)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hb)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hLs).trans (Category.assoc _ _ _))
  · rw [Category.assoc, hηf, comp_whiskerRight_assoc, hη₁]
    refine hE₀.trans ?_
    rw [← hi₃, ← comp_whiskerRight_assoc]
    simp only [Category.assoc]
  · rw [Category.assoc, hη₂, Category.id_comp, ι₁_comp_assoc]
    exact IsSelfAction.section_sndVar hσ
  · rw [Category.assoc, hηb, Category.id_comp]
    exact (ι₁_comp_assoc _ _).trans ((congrArg (b ≫ ·)
      (ι₁_nerveHomotopy MarkedFin.promotedToFirst)).trans (Category.comp_id b))
  · rw [Category.assoc, hηf, comp_whiskerRight_assoc, hη₁, Category.id_comp]
    refine hE₁.trans ?_
    rw [← promotedLifts.toSelf_homotopy h, ← comp_whiskerRight_assoc σ,
      ← promotedLifts.toDomain_fstVar h, reassoc_of% hσ]
  · refine selfDomain.isCoCartesianEdge h ?_ ?_
    · rw [selfModule.isCoCartesianEdge_toBase_iff hq]
      have e : lift (SSet.const k) (𝟙 Δ[1]) ≫ η ≫ selfDomain.fstVar q s r ≫
          selfModule.arrow q ≫ arrowEnd V 0 = lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₀ ≫ E := by
        rw [← hη₁, ι₀_comp_assoc, ← hηf, Category.assoc]
        exact congrArg (fun z => lift (SSet.const k) (𝟙 Δ[1]) ≫ η ≫ selfDomain.fstVar q s r ≫ z)
          (TransformationArrows.ι₀_homotopy q MarkedFin.forgetMarked).symm
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]
      exact (congrArg (fun φ => IsCoCartesianEdge q (SSet.yonedaEquiv φ)) e).mpr (hEstart k)
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hη₂]
      simp only [Λ, lift_whiskerRight_assoc, const_comp]
      exact TransformationArrows.isCoCartesianEdge_homotopy s _ _

end IsUnitSection

end InfinityCat
