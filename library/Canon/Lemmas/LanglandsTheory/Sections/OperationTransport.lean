import Canon.Lemmas.InfinityCat.ArrowFamily
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso

/-!
# Transports along operations that the spaces cannot see

Let `f` be a map of operations along which families of points lift from their ends, so that the
spaces over its source and its target carry the same points.  A map of these spaces with paths
over `f`, constant in the base, then has a homotopy inverse over the base, and pullback of
sections along it is an equivalence.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main results

* `LanglandsTheory.Sections.exists_transport_inverse`: the homotopy inverse.
* `LanglandsTheory.Sections.isEquivalence_sectionsFunctor_transport`, `descends_transport`:
  pullback and restriction of sections along a transport are equivalences.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {B E : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}}

/-- Pullbacks along the two ends of a homotopy over the base are isomorphic. -/
theorem nonempty_sectionsFunctor_iso [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
    {K K' : SSet.{w}} {a : K ⟶ B} {a' : K' ⟶ B} (r : K' ⊗ Δ[1] ⟶ K)
    (hr : r ≫ a = fst _ _ ≫ a') {f g : K' ⟶ K} (hf : ι₀ ≫ r = f) (hg : ι₁ ≫ r = g)
    (ef : f ≫ a = a') (eg : g ≫ a = a') :
    Nonempty (sectionsFunctor p f ef ≅ sectionsFunctor p g eg) := by
  have := isEquivalence_sectionsFunctor_fst hp a'
  have h₀ := (sectionsFunctor_comp p r hr ι₀ (ι₀_fst_assoc (X := K') a')).trans
    (sectionsFunctor_congr p hf _ ef)
  have h₁ := (sectionsFunctor_comp p r hr ι₁ (ι₁_fst_assoc (X := K') a')).trans
    (sectionsFunctor_congr p hg _ eg)
  exact ⟨factorsIso _ (sectionsFunctor p r hr) (sectionsFunctor_fst_ends p a') h₀ h₁⟩

/-- Pullback along the identity is the identity functor. -/
theorem sectionsFunctor_id {K : SSet.{w}} (a : K ⟶ B) :
    sectionsFunctor p (𝟙 K) (Category.id_comp a) = 𝟭 (SectionsHo p a) :=
  (congrArg (fun r => SSet.Truncated.mapHomotopyCategory ((truncation 2).map r))
    (sectionsPullback_id p)).trans (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}

/-- The edge of a map of operations. -/
abbrev operationEdge {ρ ρ' : Operation π} (f : ρ ⟶ ρ') :
    (Δ[1] : SSet.{w}) ⟶ nerve (Operation π) :=
  SSet.yonedaEquiv.symm (nerve.edgeMk f).edge

/-- The cylinder of a constant family of arrows is the edge of its arrow. -/
theorem nerveArrowCylinder_const {Z : SSet.{w}} (v : (nerve (Arrow (Operation π))) _⦋0⦌) :
    nerveArrowCylinder (SSet.const v : Z ⟶ nerve (Arrow (Operation π))) =
      snd _ _ ≫ operationEdge (nerveEquiv v).hom := by
  refine cylinder_hom_ext ?_ ?_ fun z => ?_
  · rw [ι₀_nerveArrowCylinder, SSet.const_comp, ← Category.assoc, ι₀_snd]
    erw [SSet.const_comp]
    rw [yonedaEquiv_symm_app_zero, (nerve.edgeMk (nerveEquiv v).hom).src_eq]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · rw [ι₁_nerveArrowCylinder, SSet.const_comp, ← Category.assoc, ι₁_snd]
    erw [SSet.const_comp]
    rw [yonedaEquiv_symm_app_one, (nerve.edgeMk (nerveEquiv v).hom).tgt_eq]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · refine (arrowCylinder_component _ z).trans ?_
    rw [SSet.const_app]
    change _ = (operationEdge (nerveEquiv v).hom).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    rfl

/-- The same, for the point of an arrow. -/
theorem nerveArrowCylinder_const_arrow {Z : SSet.{w}} {ρ ρ' : Operation π} (f : ρ ⟶ ρ') :
    nerveArrowCylinder (SSet.const (nerveEquiv.symm (Arrow.mk f)) :
      Z ⟶ nerve (Arrow (Operation π))) = snd _ _ ≫ operationEdge f := by
  refine (nerveArrowCylinder_const (nerveEquiv.symm (Arrow.mk f))).trans ?_
  have key : ∀ b : Arrow (Operation π), b = Arrow.mk f →
      snd Z (Δ[1] : SSet.{w}) ≫ operationEdge b.hom = snd _ _ ≫ operationEdge f := by
    rintro b rfl
    rfl
  exact key _ (Equiv.apply_symm_apply _ _)

/-- The edge of an identity is constant. -/
theorem snd_operationEdge_id {Z : SSet.{w}} (ρ : Operation π) :
    snd Z (Δ[1] : SSet.{w}) ≫ operationEdge (𝟙 ρ) = SSet.const (nerveEquiv.symm ρ) := by
  have hid : operationEdge (𝟙 ρ) = SSet.const (nerveEquiv.symm ρ) := by
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [hid]
  exact SSet.comp_const _ _

/-- Maps out of a cylinder on the image of a map are determined on the cylinder on its source. -/
theorem range_cylinder_ext {K M T : SSet.{w}} (i : K ⟶ M)
    {F G : (Subcomplex.range i : SSet.{w}) ⊗ Δ[1] ⟶ T}
    (h : Subfunctor.toRange i ▷ Δ[1] ≫ F = Subfunctor.toRange i ▷ Δ[1] ≫ G) : F = G := by
  ext d ⟨⟨_, x, rfl⟩, t⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) ((x, t) : (K ⊗ (Δ[1] : SSet.{w})).obj d)

/-- Two paths over one map of operations with one start, constant in the base, have homotopic
ends. -/
theorem exists_homotopy_ends {K : SSet.{w}} (a : K ⟶ B) {ρ ρ' : Operation π} (f : ρ ⟶ ρ')
    (hW : leftFibrations (lift ω β)) (P P' : K ⊗ Δ[1] ⟶ W)
    (hP : P ≫ ω = snd _ _ ≫ operationEdge f) (hP' : P' ≫ ω = snd _ _ ≫ operationEdge f)
    (hPβ : P ≫ β = fst _ _ ≫ a) (hP'β : P' ≫ β = fst _ _ ≫ a) (h₀ : ι₀ ≫ P = ι₀ ≫ P')
    (t t' : K ⟶ operationPoints ω ρ') (ht : ι₁ ≫ P = t ≫ pullback.snd _ _)
    (ht' : ι₁ ≫ P' = t' ≫ pullback.snd _ _) :
    ∃ r : K ⊗ Δ[1] ⟶ operationPoints ω ρ',
      ι₀ ≫ r = t ∧ ι₁ ≫ r = t' ∧ r ≫ operationPoints.base ω β ρ' = fst _ _ ≫ a := by
  let G : K ⊗ Δ[2] ⟶ nerve (Operation π) ⊗ B :=
    lift (snd _ _ ≫ stdSimplex.σ 1 ≫ operationEdge f) (fst _ _ ≫ a)
  have e₂ : stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{w}) :=
    stdSimplex.{w}.δ_comp_σ_succ (i := 1)
  have e₁ : stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{w}) :=
    stdSimplex.{w}.δ_comp_σ_self (i := 1)
  obtain ⟨L, hL, hL₂, hL₁⟩ := hW.exists_triangle_lift₀ G P P' (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [G, Category.assoc, lift_fst, hP, whiskerLeft_snd_assoc, reassoc_of% e₂]
      · simp only [G, Category.assoc, lift_snd, hPβ, whiskerLeft_fst_assoc]) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [G, Category.assoc, lift_fst, hP', whiskerLeft_snd_assoc, reassoc_of% e₁]
      · simp only [G, Category.assoc, lift_snd, hP'β, whiskerLeft_fst_assoc]) h₀
  have hLω : L ≫ ω = snd _ _ ≫ stdSimplex.σ 1 ≫ operationEdge f := by
    simpa only [G, Category.assoc, lift_fst] using hL =≫ fst _ _
  have hLβ : L ≫ β = fst _ _ ≫ a := by
    simpa only [G, Category.assoc, lift_snd] using hL =≫ snd _ _
  have hend : (K ◁ stdSimplex.δ 0 ≫ L) ≫ ω = SSet.const (nerveEquiv.symm ρ') := by
    have e₀ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2) :
          (Δ[1] : SSet.{w}) _⦋0⦌) := by decide
    rw [Category.assoc, hLω, whiskerLeft_snd_assoc, reassoc_of% e₀, SSet.const_comp,
      yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
    exact SSet.comp_const _ _
  let r : K ⊗ Δ[1] ⟶ operationPoints ω ρ' :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (K ◁ stdSimplex.δ 0 ≫ L)
      ((SSet.comp_const _ _).trans hend.symm)
  refine ⟨r, pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_,
    pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_snd, ← ht, ← hL₂]
    simp only [ι₀_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · rw [Category.assoc, pullback.lift_snd, ← ht', ← hL₁]
    simp only [ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · refine (pullback.lift_snd_assoc _ _ _ β).trans ?_
    rw [Category.assoc, hLβ, whiskerLeft_fst_assoc]

/-- A transport over an operation along which points lift from their ends has a map back, with
a homotopy from the identity and paths to the points at the end. -/
theorem exists_transport_back {ρ ρ' : Operation π} (f : ρ ⟶ ρ')
    (hlift : ∀ ⦃C : SSet.{w}⦄ (θ : C ⟶ nerve (Arrow (Operation π))),
      (∀ c : C _⦋0⦌, nerveEquiv (θ.app _ c) = Arrow.mk (𝟙 ρ) ∨
        nerveEquiv (θ.app _ c) = Arrow.mk f) →
      ∀ (A : C.Subcomplex) (w : C ⟶ W), w ≫ ω = θ ≫ nerveMap Arrow.rightFunc →
        A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ A.ι ≫ w ≫ ω →
          ∃ l : C ⊗ Δ[1] ⟶ W, ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
            l ≫ ω = nerveArrowCylinder θ ∧ l ≫ β = fst _ _ ≫ w ≫ β)
    (h : operationPoints ω ρ ⟶ operationPoints ω ρ')
    (H : operationPoints ω ρ ⊗ Δ[1] ⟶ W) (hH : H ≫ ω = snd _ _ ≫ operationEdge f)
    (hHβ : H ≫ β = fst _ _ ≫ operationPoints.base ω β ρ)
    (hH₀ : ι₀ ≫ H = pullback.snd _ _) (hH₁ : ι₁ ≫ H = h ≫ pullback.snd _ _) :
    ∃ (g : operationPoints ω ρ' ⟶ operationPoints ω ρ)
      (r : operationPoints ω ρ ⊗ Δ[1] ⟶ operationPoints ω ρ)
      (G : operationPoints ω ρ' ⊗ Δ[1] ⟶ W),
      g ≫ operationPoints.base ω β ρ = operationPoints.base ω β ρ' ∧
      ι₀ ≫ r = 𝟙 _ ∧ ι₁ ≫ r = h ≫ g ∧
      r ≫ operationPoints.base ω β ρ = fst _ _ ≫ operationPoints.base ω β ρ ∧
      ι₀ ≫ G = g ≫ pullback.snd _ _ ∧ ι₁ ≫ G = pullback.snd _ _ ∧
      G ≫ ω = snd _ _ ≫ operationEdge f ∧
      G ≫ β = fst _ _ ≫ operationPoints.base ω β ρ' := by
  -- the mapping cylinder of `h` over the arrows from the identity of `ρ` to `f`
  let inl : operationPoints ω ρ ⊗ Δ[1] ⟶ pushout (ι₁ : operationPoints ω ρ ⟶ _) h :=
    pushout.inl _ _
  let inr : operationPoints ω ρ' ⟶ pushout (ι₁ : operationPoints ω ρ ⟶ _) h := pushout.inr _ _
  have hsq : ι₁ ≫ inl = h ≫ inr := pushout.condition
  let u : Arrow.mk (𝟙 ρ) ⟶ Arrow.mk f := Arrow.homMk (𝟙 ρ) f rfl
  let w : pushout (ι₁ : operationPoints ω ρ ⟶ _) h ⟶ W :=
    pushout.desc H (pullback.snd _ _) hH₁
  let θ : pushout (ι₁ : operationPoints ω ρ ⟶ _) h ⟶ nerve (Arrow (Operation π)) :=
    pushout.desc (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk u).edge)
      (SSet.const (nerveEquiv.symm (Arrow.mk f))) (by
        rw [← Category.assoc, ι₁_snd]
        erw [SSet.const_comp])
  have hθ : ∀ c : (pushout (ι₁ : operationPoints ω ρ ⟶ _) h) _⦋0⦌,
      nerveEquiv (θ.app _ c) = Arrow.mk (𝟙 ρ) ∨
      nerveEquiv (θ.app _ c) = Arrow.mk f := by
    intro c
    rcases Limits.Types.eq_or_eq_of_isPushout
      ((IsPushout.of_hasPushout (ι₁ : operationPoints ω ρ ⟶ _) h).map
        ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋0⦌))) c with ⟨⟨x, t⟩, rfl⟩ | ⟨x, rfl⟩
    · have e : θ.app _ (inl.app _ ((x, t) : (operationPoints ω ρ ⊗ (Δ[1] : SSet.{w})) _⦋0⦌)) =
          (SSet.yonedaEquiv.symm (nerve.edgeMk u).edge).app _ t :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inl_desc (f := (ι₁ :
          operationPoints ω ρ ⟶ _)) (g := h) _ _ _) (op ⦋0⦌)) ((x, t) :
            (operationPoints ω ρ ⊗ (Δ[1] : SSet.{w})) _⦋0⦌)
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i
      · refine Or.inl ((congrArg nerveEquiv e).trans ?_)
        erw [yonedaEquiv_symm_app_zero, (nerve.edgeMk u).src_eq]
        exact Equiv.apply_symm_apply _ _
      · refine Or.inr ((congrArg nerveEquiv e).trans ?_)
        erw [yonedaEquiv_symm_app_one, (nerve.edgeMk u).tgt_eq]
        exact Equiv.apply_symm_apply _ _
    · refine Or.inr ((congrArg nerveEquiv (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pushout.inr_desc (f := (ι₁ : operationPoints ω ρ ⟶ _)) (g := h)
          _ _ _) (op ⦋0⦌)) x)).trans ?_)
      exact Equiv.apply_symm_apply _ _
  have hwω : w ≫ ω = θ ≫ nerveMap Arrow.rightFunc := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, hH, Category.assoc]
      refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, ← pullback.condition]
      exact (SSet.comp_const _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
        (SSet.const_comp _ _).symm)
  let i : operationPoints ω ρ ⟶ pushout (ι₁ : operationPoints ω ρ ⟶ _) h := ι₀ ≫ inl
  have hiθ : i ≫ θ = SSet.const (nerveEquiv.symm (Arrow.mk (𝟙 ρ))) := by
    rw [Category.assoc, pushout.inl_desc, ← Category.assoc, ι₀_snd]
    erw [SSet.const_comp]
    rw [yonedaEquiv_symm_app_zero, (nerve.edgeMk u).src_eq]
  have hiw : i ≫ w = pullback.snd _ _ := by rw [Category.assoc, pushout.inl_desc, hH₀]
  -- the lift from the end, constant at the start
  obtain ⟨l, hl₁, hlA, hlω, hlβ⟩ := hlift θ hθ (Subcomplex.range i) w hwω (by
    have key : i ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ i ≫ w ≫ ω := by
      rw [← comp_whiskerRight_assoc, hiθ, reassoc_of% hiw, ← pullback.condition]
      refine (nerveArrowCylinder_const_arrow (𝟙 ρ)).trans ((snd_operationEdge_id ρ).trans ?_)
      exact (SSet.comp_const _ _).symm.trans (congrArg (fst _ _ ≫ ·) (SSet.comp_const _ _).symm)
    refine range_cylinder_ext i ?_
    rw [← comp_whiskerRight_assoc, Subfunctor.toRange_ι, key, whiskerRight_fst_assoc,
      Subfunctor.toRange_ι_assoc])
  have hlω₀ : (ι₀ ≫ l) ≫ ω = SSet.const (nerveEquiv.symm ρ) := by
    rw [Category.assoc, hlω, ι₀_nerveArrowCylinder]
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, Category.assoc]
      refine Eq.trans (congrArg (snd _ _ ≫ ·) (a₂ := SSet.const (nerveEquiv.symm ρ)) ?_)
        ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [pushout.inr_desc_assoc]
      exact (SSet.const_comp _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
        (SSet.comp_const _ _).symm)
  let g₀ : pushout (ι₁ : operationPoints ω ρ ⟶ _) h ⟶ operationPoints ω ρ :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₀ ≫ l)
      ((SSet.comp_const _ _).trans hlω₀.symm)
  have hg₀ : g₀ ≫ operationPoints.base ω β ρ = w ≫ β := by
    rw [pullback.lift_snd_assoc, Category.assoc, hlβ, ι₀_fst_assoc]
  have hig : i ≫ g₀ = 𝟙 _ := by
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Subfunctor.toRange_ι i,
      Category.assoc, ← ι₀_comp_assoc, hlA, ι₀_fst_assoc, Subfunctor.toRange_ι_assoc, hiw]
  let g : operationPoints ω ρ' ⟶ operationPoints ω ρ := inr ≫ g₀
  have hg : g ≫ operationPoints.base ω β ρ = operationPoints.base ω β ρ' := by
    rw [Category.assoc, hg₀, pushout.inr_desc_assoc]
  have hinl : (inl ≫ g₀) ≫ operationPoints.base ω β ρ =
      fst _ _ ≫ operationPoints.base ω β ρ := by
    rw [Category.assoc, hg₀, pushout.inl_desc_assoc, hHβ]
  refine ⟨g, inl ≫ g₀, inr ▷ Δ[1] ≫ l, hg, ?_, ?_, hinl, ?_, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans hig
  · rw [← Category.assoc, hsq, Category.assoc]
  · rw [ι₀_comp_assoc, Category.assoc, pullback.lift_snd]
  · rw [ι₁_comp_assoc, hl₁, pushout.inr_desc]
  · rw [Category.assoc, hlω, ← comp_whiskerRight_assoc, pushout.inr_desc]
    exact nerveArrowCylinder_const_arrow f
  · rw [Category.assoc, hlβ, whiskerRight_fst_assoc, pushout.inr_desc_assoc]

/-- **A transport over an operation that the spaces cannot see has a homotopy inverse** over the
base. -/
theorem exists_transport_inverse (hW : leftFibrations (lift ω β)) {ρ ρ' : Operation π}
    (f : ρ ⟶ ρ')
    (hlift : ∀ ⦃C : SSet.{w}⦄ (θ : C ⟶ nerve (Arrow (Operation π))),
      (∀ c : C _⦋0⦌, nerveEquiv (θ.app _ c) = Arrow.mk (𝟙 ρ) ∨
        nerveEquiv (θ.app _ c) = Arrow.mk f) →
      ∀ (A : C.Subcomplex) (w : C ⟶ W), w ≫ ω = θ ≫ nerveMap Arrow.rightFunc →
        A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ A.ι ≫ w ≫ ω →
          ∃ l : C ⊗ Δ[1] ⟶ W, ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
            l ≫ ω = nerveArrowCylinder θ ∧ l ≫ β = fst _ _ ≫ w ≫ β)
    (h : operationPoints ω ρ ⟶ operationPoints ω ρ')
    (H : operationPoints ω ρ ⊗ Δ[1] ⟶ W) (hH : H ≫ ω = snd _ _ ≫ operationEdge f)
    (hHβ : H ≫ β = fst _ _ ≫ operationPoints.base ω β ρ)
    (hH₀ : ι₀ ≫ H = pullback.snd _ _) (hH₁ : ι₁ ≫ H = h ≫ pullback.snd _ _) :
    ∃ (g : operationPoints ω ρ' ⟶ operationPoints ω ρ)
      (r : operationPoints ω ρ ⊗ Δ[1] ⟶ operationPoints ω ρ)
      (r' : operationPoints ω ρ' ⊗ Δ[1] ⟶ operationPoints ω ρ'),
      g ≫ operationPoints.base ω β ρ = operationPoints.base ω β ρ' ∧
      (ι₀ ≫ r = 𝟙 _ ∧ ι₁ ≫ r = h ≫ g ∧
        r ≫ operationPoints.base ω β ρ = fst _ _ ≫ operationPoints.base ω β ρ) ∧
      (ι₀ ≫ r' = g ≫ h ∧ ι₁ ≫ r' = 𝟙 _ ∧
        r' ≫ operationPoints.base ω β ρ' = fst _ _ ≫ operationPoints.base ω β ρ') := by
  obtain ⟨g, r, G, hg, hr₀, hr₁, hr, hG₀, hG₁, hGω, hGβ⟩ :=
    exists_transport_back f hlift h H hH hHβ hH₀ hH₁
  obtain ⟨r', hr₀', hr₁', hr'⟩ := exists_homotopy_ends (operationPoints.base ω β ρ') f hW
    (g ▷ Δ[1] ≫ H) G (by rw [Category.assoc, hH, whiskerRight_snd_assoc]) hGω
    (by rw [Category.assoc, hHβ, whiskerRight_fst_assoc, hg]) hGβ
    (by rw [ι₀_comp_assoc, hH₀, hG₀])
    (g ≫ h) (𝟙 _) (by rw [ι₁_comp_assoc, hH₁, Category.assoc])
    (by rw [hG₁, Category.id_comp])
  exact ⟨g, r, r', hg, ⟨hr₀, hr₁, hr⟩, hr₀', hr₁', hr'⟩

/-- **Pullback along a transport over an operation that the spaces cannot see is an
equivalence.** -/
theorem isEquivalence_sectionsFunctor_transport [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β)) {ρ ρ' : Operation π}
    (f : ρ ⟶ ρ')
    (hlift : ∀ ⦃C : SSet.{w}⦄ (θ : C ⟶ nerve (Arrow (Operation π))),
      (∀ c : C _⦋0⦌, nerveEquiv (θ.app _ c) = Arrow.mk (𝟙 ρ) ∨
        nerveEquiv (θ.app _ c) = Arrow.mk f) →
      ∀ (A : C.Subcomplex) (w : C ⟶ W), w ≫ ω = θ ≫ nerveMap Arrow.rightFunc →
        A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ A.ι ≫ w ≫ ω →
          ∃ l : C ⊗ Δ[1] ⟶ W, ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
            l ≫ ω = nerveArrowCylinder θ ∧ l ≫ β = fst _ _ ≫ w ≫ β)
    (h : operationPoints ω ρ ⟶ operationPoints ω ρ')
    (hh : h ≫ operationPoints.base ω β ρ' = operationPoints.base ω β ρ)
    (H : operationPoints ω ρ ⊗ Δ[1] ⟶ W) (hH : H ≫ ω = snd _ _ ≫ operationEdge f)
    (hHβ : H ≫ β = fst _ _ ≫ operationPoints.base ω β ρ)
    (hH₀ : ι₀ ≫ H = pullback.snd _ _) (hH₁ : ι₁ ≫ H = h ≫ pullback.snd _ _) :
    (sectionsFunctor p h hh).IsEquivalence := by
  obtain ⟨g, r, r', hg, ⟨hr₀, hr₁, hr⟩, hr₀', hr₁', hr'⟩ :=
    exists_transport_inverse hW f hlift h H hH hHβ hH₀ hH₁
  obtain ⟨e₁⟩ := nonempty_sectionsFunctor_iso hp r' hr' hr₀' hr₁'
    (by rw [Category.assoc, hh, hg]) (Category.id_comp _)
  obtain ⟨e₀⟩ := nonempty_sectionsFunctor_iso hp r hr hr₀ hr₁
    (Category.id_comp _) (by rw [Category.assoc, hg, hh])
  exact (CategoryTheory.Equivalence.mk (sectionsFunctor p h hh) (sectionsFunctor p g hg)
    ((eqToIso (sectionsFunctor_id _).symm) ≪≫ e₁.symm ≪≫
      eqToIso (sectionsFunctor_comp p h hh g hg).symm)
    (eqToIso (sectionsFunctor_comp p g hg h hh) ≪≫ e₀.symm ≪≫
      eqToIso (sectionsFunctor_id _))).isEquivalence_functor

/-- **CoCartesian sections descend along a transport over an operation that the spaces cannot
see**, over any map out of the base. -/
theorem descends_transport {X S : SSet.{w}} [Quasicategory S] {q : X ⟶ S} (hq : InnerFibration q)
    (v : B ⟶ S) (hW : leftFibrations (lift ω β)) {ρ ρ' : Operation π} (f : ρ ⟶ ρ')
    (hlift : ∀ ⦃C : SSet.{w}⦄ (θ : C ⟶ nerve (Arrow (Operation π))),
      (∀ c : C _⦋0⦌, nerveEquiv (θ.app _ c) = Arrow.mk (𝟙 ρ) ∨
        nerveEquiv (θ.app _ c) = Arrow.mk f) →
      ∀ (A : C.Subcomplex) (w : C ⟶ W), w ≫ ω = θ ≫ nerveMap Arrow.rightFunc →
        A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ A.ι ≫ w ≫ ω →
          ∃ l : C ⊗ Δ[1] ⟶ W, ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
            l ≫ ω = nerveArrowCylinder θ ∧ l ≫ β = fst _ _ ≫ w ≫ β)
    (h : operationPoints ω ρ ⟶ operationPoints ω ρ')
    (hh : h ≫ operationPoints.base ω β ρ' = operationPoints.base ω β ρ)
    (H : operationPoints ω ρ ⊗ Δ[1] ⟶ W) (hH : H ≫ ω = snd _ _ ≫ operationEdge f)
    (hHβ : H ≫ β = fst _ _ ≫ operationPoints.base ω β ρ)
    (hH₀ : ι₀ ≫ H = pullback.snd _ _) (hH₁ : ι₁ ≫ H = h ≫ pullback.snd _ _) :
    MarkedPair.Descends q (operationPoints.base ω β ρ' ≫ v) h := by
  obtain ⟨g, r, r', hg, ⟨hr₀, hr₁, hr⟩, hr₀', hr₁', hr'⟩ :=
    exists_transport_inverse hW f hlift h H hH hHβ hH₀ hH₁
  have hhv : h ≫ operationPoints.base ω β ρ' ≫ v = operationPoints.base ω β ρ ≫ v := by
    rw [← Category.assoc, hh]
  have hgv : g ≫ operationPoints.base ω β ρ ≫ v = operationPoints.base ω β ρ' ≫ v := by
    rw [← Category.assoc, hg]
  have := MarkedPair.quasicategory_sectionsOver hq (operationPoints.base ω β ρ ≫ v)
  have := MarkedPair.quasicategory_sectionsOver hq (operationPoints.base ω β ρ' ≫ v)
  refine (MarkedPair.descends_iff_isEquivalence hhv).2 ⟨inferInstance, inferInstance,
    MarkedPair.restriction q g hgv, ?_, ?_⟩
  · rw [MarkedPair.restriction_comp]
    have e := MarkedPair.areNaturallyEquivalent_restriction hq r'
      (u := operationPoints.base ω β ρ' ≫ v) (by rw [← Category.assoc, hr', Category.assoc]) hr₀' hr₁'
      (by rw [Category.assoc, hhv, hgv]) (Category.id_comp _)
    rw [MarkedPair.restriction_id] at e
    exact e.symm
  · rw [MarkedPair.restriction_comp hgv hhv]
    have e := MarkedPair.areNaturallyEquivalent_restriction hq r
      (u := operationPoints.base ω β ρ ≫ v) (by rw [← Category.assoc, hr, Category.assoc]) hr₀ hr₁
      (Category.id_comp _) (by rw [Category.assoc, hgv, hhv])
    rw [MarkedPair.restriction_id] at e
    exact e.symm

end LanglandsTheory.Sections

end
