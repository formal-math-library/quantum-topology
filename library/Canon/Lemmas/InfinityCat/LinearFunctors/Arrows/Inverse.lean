import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.Extended

/-!
# The functor on the cylinder given by a functor of its coCartesian arrows

Every point of the cylinder is the start of an arrow that leads to the end.  So a functor of the
coCartesian arrows, extended to all these arrows, gives a functor on the cylinder.  Restriction to
the coCartesian arrows, followed by this construction, is equivalent to the identity.

## Main results

* `InfinityCat.coCartesianArrowsOver.exists_inverse`: the construction.
* `InfinityCat.coCartesianArrowsOver.areNaturallyEquivalent_comp_inverse`: restriction followed by
  it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat.coCartesianArrowsOver

variable {D : Type u} [Category.{0} D] {X Y W : SSet.{u}} {p : X ⟶ nerve D} {p' : Y ⟶ nerve D}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)} {ψ : last p g ⟶ last p' g}
  {h : Δ[1] ⊗ coCartesianArrowsOver p g ⟶ toEnd p g} {σ : cylinder p g ⟶ toEnd p g}
  {F : Δ[1] ⊗ (toEnd p g ⊗ (arrowFunctors p p' g ψ : SSet.{u})) ⟶ Y}

/-- The values of an extended family at the starts of arrows out of the points of the cylinder. -/
theorem extendsLast_section {K : SSet.{u}} {φ : last p g ⟶ Y} {F : Δ[1] ⊗ (toEnd p g ⊗ K) ⟶ Y}
    (hσ : σ ≫ start _ _ = 𝟙 _) (hF : ExtendsLast p' φ (Δ[1] ◁ fst _ _ ≫ toEndPoint p g) F) :
    ExtendsLast p' φ (fst _ _)
      (σ ▷ K ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F) := by
  have h := hF.precomp (σ ▷ K ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _))
  rwa [Category.assoc, lift_const_toEndPoint, whiskerRight_fst_assoc, hσ, Category.comp_id,
    Category.assoc] at h

/-- **The inverse of restriction.** -/
theorem exists_inverse [Quasicategory W] (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p')
    (hψ : ∀ e, IsCoCartesianEdge (pullback.snd p (g ≫ arrowEnd _ 1)) e →
      IsCoCartesianEdge (pullback.snd p' (g ≫ arrowEnd _ 1)) (ψ.app _ e))
    (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g) (hσ : σ ≫ start _ _ = 𝟙 _)
    (hF : ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ fst _ _ ≫ toEndPoint p g) F)
    (hFa : Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ▷ _ ≫ F =
      uncurry (uncurry (arrowFunctors p p' g ψ).ι ≫ arrow p' g)) :
    ∃ Ψ : (arrowFunctors p p' g ψ : SSet.{u}) ⟶ cylinderFunctors p p' g ψ,
      uncurry (Ψ ≫ (cylinderFunctors p p' g ψ).ι) =
        σ ▷ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F := by
  have hE := extendsLast_section hσ hF
  refine exists_family_sectionsExtending _ hE.comp_eq (hE.comp_eq_of_last (whiskerRight_fst _ _))
    fun b e he => ?_
  refine (congrArg (fun z => IsCoCartesianEdge p' ((σ ▷ _ ≫
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F).app _ z))
      (lift_id_const_app_one b e)).mpr (isCoCartesianEdge_extended_start hp hp' hψ hh hF hFa
        (x := σ.app _ e) ?_ ?_)
  · exact (congrArg (IsCoCartesianEdge _) (congrArg (fun χ => χ.app _ e) hσ)).mpr he
  · rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact (sectionsWith_vertex (P := PreservesArrows p p' g) b).2

/-- A constant component of a transformation is invertible. -/
theorem isInvertibleEdge_of_eq_const {C : SSet.{u}} {e : Δ[1] ⟶ C} {c : C _⦋0⦌}
    (h : e = SSet.const c) : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv e)) :=
  isInvertibleEdge_of_edge_eq (f := Edge.id c)
    ((yonedaEquiv_const_edge c).symm.trans (congrArg SSet.yonedaEquiv h.symm))
    (isInvertibleEdge_id c)

/-- **Restriction followed by its inverse.** -/
theorem areNaturallyEquivalent_comp_inverse (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g) (hσ : σ ≫ start _ _ = 𝟙 _)
    (hF : ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ fst _ _ ≫ toEndPoint p g) F)
    (hFa : Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ▷ _ ≫ F =
      uncurry (uncurry (arrowFunctors p p' g ψ).ι ≫ arrow p' g))
    {R : (cylinderFunctors p p' g ψ : SSet.{u}) ⟶ arrowFunctors p p' g ψ}
    (hR : uncurry (uncurry (R ≫ (arrowFunctors p p' g ψ).ι) ≫ arrow p' g) =
      (α_ _ _ _).inv ≫ evaluation p g ▷ _ ≫ uncurry (cylinderFunctors p p' g ψ).ι)
    {Ψ : (arrowFunctors p p' g ψ : SSet.{u}) ⟶ cylinderFunctors p p' g ψ}
    (hΨ : uncurry (Ψ ≫ (cylinderFunctors p p' g ψ).ι) =
      σ ▷ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F) :
    AreNaturallyEquivalent (R ≫ Ψ) (𝟙 _) := by
  have := hp'.1
  let M := cylinderFunctors p p' g ψ
  let F₀ : Δ[1] ⊗ (toEnd p g ⊗ (M : SSet.{u})) ⟶ Y := Δ[1] ◁ toEnd p g ◁ R ≫ F
  let F₁ : Δ[1] ⊗ (toEnd p g ⊗ (M : SSet.{u})) ⟶ Y :=
    (α_ _ _ _).inv ≫ toEndPoint p g ▷ _ ≫ uncurry M.ι
  have hφ : (ψ ≫ pullback.fst _ _) ≫ p' = pullback.fst _ _ ≫ p := by
    rw [Category.assoc, pullback.condition, reassoc_of% hψ, pullback.condition]
  obtain ⟨N, hN, hN₀, hN₁, hNc⟩ := exists_homotopy_of_level_zero hp hφ (fst (toEnd p g) _)
    (F₀ := F₀) (F₁ := F₁) (hF.precomp (Δ[1] ◁ toEnd p g ◁ R))
    ((extendsLast_sectionsExtending (𝟙 (M : SSet.{u}))).precomp
      ((α_ _ _ _).inv ≫ toEndPoint p g ▷ _)) (by
      have key : Δ[1] ◁ coCartesianArrowsOver p g ◁ R ≫
          Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ▷ _ ≫ F =
            (α_ _ _ _).inv ≫ evaluation p g ▷ _ ≫ uncurry M.ι := by
        rw [hFa, ← hR, MonoidalClosed.uncurry_natural_left R, Category.assoc]
        exact (MonoidalClosed.uncurry_natural_left _ _).symm
      ext d ⟨s, ⟨x, m⟩, hx⟩
      induction d using Opposite.rec with | op d => ?_
      induction d using SimplexCategory.rec with | _ n => ?_
      obtain ⟨t, rfl⟩ := exists_shift_zero_eq hp hh x (app_of_mem_fibre hx)
      refine (congrArg (fun χ => χ.app _ (s, (t, m))) key).trans ?_
      exact congrArg (fun e => (uncurry M.ι).app _ (e, m))
        (congrArg (fun χ => χ.app _ (s, t)) (shift_zero_toEndPoint hh)).symm)
  let Θ := (σ ▷ (M : SSet.{u})) ▷ Δ[1] ≫
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ N
  have hΘ : ExtendsLast p' (ψ ≫ pullback.fst _ _) (fst _ _ ≫ fst _ _) Θ := by
    have h₁ := hN.precomp ((σ ▷ (M : SSet.{u})) ▷ Δ[1] ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _))
    rwa [Category.assoc, lift_const_toEndPoint, Category.assoc (fst _ _), whiskerRight_fst_assoc,
      whiskerRight_fst_assoc, hσ, Category.comp_id, Category.assoc] at h₁
  have hΘj (j : Fin 2) : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Θ =
      σ ▷ (M : SSet.{u}) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        Δ[1] ◁ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ N := rfl
  refine areNaturallyEquivalent_sectionsExtending (F := ![R ≫ Ψ, 𝟙 _]) (by
    rw [hφ, lastInclusion, pullback.lift_fst_assoc]) Θ (fun j => ?_) hΘ.comp_eq
      ((hΘ.comp_eq_of_last (l := fst _ _ ≫ fst _ _) rfl).trans (Category.assoc _ _ _)) fun k => ?_
  · rw [hΘj]
    fin_cases j
    · refine (congrArg (fun χ => σ ▷ (M : SSet.{u}) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ χ) hN₀).trans ?_
      exact ((MonoidalClosed.uncurry_natural_left R (Ψ ≫ M.ι)).trans
        (congrArg (cylinder p g ◁ R ≫ ·) hΨ)).symm
    · refine (congrArg (fun χ => σ ▷ (M : SSet.{u}) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ χ) hN₁).trans ?_
      have h₁ := (lift_const_toEndPoint σ 0).trans hσ
      exact (congrArg (fun χ => χ ▷ (M : SSet.{u}) ≫ uncurry M.ι) h₁).trans (by
        rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
        rfl)
  · obtain ⟨e, m⟩ := k
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective ((σ ≫ toEndLevel p g).app _ e)
    fin_cases j
    · let z : (fibre (fst (toEnd p g) (M : SSet.{u}) ≫ toEndLevel p g)
          (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) _⦋0⦌ :=
        ⟨(σ.app _ e, m), (vertex_mem_fibre_iff _ _ _).2 hj.symm⟩
      have h₁ := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (lift (SSet.const z) (𝟙 Δ[1])) ≫ ·) hNc
      simp only [lift_whiskerLeft_assoc, lift_whiskerRight, const_comp, lift_fst_assoc] at h₁
      have h₂ : lift (SSet.const (show (cylinder p g ⊗ (M : SSet.{u}) : SSet.{u}) _⦋0⦌ from (e, m)))
          (𝟙 Δ[1]) ≫ Θ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
            (lift (SSet.const z.1) (𝟙 Δ[1])) ≫ N := by
        change lift _ _ ≫ (σ ▷ (M : SSet.{u})) ▷ Δ[1] ≫ _ ≫ N = _
        rw [lift_whiskerRight_assoc, const_comp, comp_lift_assoc, comp_const, Category.comp_id]
        rfl
      exact isInvertibleEdge_of_eq_const (h₂.trans (h₁.trans (const_comp
        (show (Δ[1] ⊗ (toEnd p g ⊗ (M : SSet.{u})) : SSet.{u}) _⦋0⦌ from
          (stdSimplex.obj₀Equiv.symm 0, z.1)) F₀)))
    · have h₁ : σ ≫ toEndLevel p g = pullback.snd _ _ ≫ fst _ _ := by
        rw [toEndLevel, ← toEnd_start_snd, Category.assoc, ← Category.assoc σ, hσ, Category.id_comp]
      obtain ⟨l, hl⟩ := exists_last (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← h₁, ← hj]
        exact (yonedaEquiv_const _).symm))
      have h₂ : lift (SSet.const (show (cylinder p g ⊗ (M : SSet.{u}) : SSet.{u}) _⦋0⦌ from (e, m)))
          (𝟙 Δ[1]) ≫ Θ = SSet.const (SSet.yonedaEquiv l) ≫ ψ ≫ pullback.fst _ _ := by
        refine hΘ.comp_eq_of_last ?_
        rw [lift_fst_assoc, const_comp, const_comp, ← SSet.yonedaEquiv_comp, hl,
          Equiv.apply_symm_apply]
        rfl
      exact isInvertibleEdge_of_eq_const (h₂.trans (const_comp _ _))

end InfinityCat.coCartesianArrowsOver
