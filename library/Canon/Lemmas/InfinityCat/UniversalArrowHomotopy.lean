import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal

/-!
# Universal arrows along natural equivalences

A universal arrow to a functor, followed by the component of a natural equivalence, is a universal
arrow to the other end of the equivalence: a triangle of the arrow, the component and the composite
is an edge of the quasicategory of invertible arrows, and both evaluations of that quasicategory
are fully faithful.

## Main results

* `InfinityCat.IsUniversalArrow.comp_component`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]

/-- A universal arrow to a functor, followed by the component of a natural equivalence, is a
universal arrow to the other end of the equivalence. -/
theorem IsUniversalArrow.comp_component {G G' : D ⟶ C} {h : D ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ h = G)
    (h₁ : ι₁ ≫ h = G') (hh : IsInvertibleTransformation h) {c : C _⦋0⦌} {d : D _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) {e' : Edge c (G'.app _ d)}
    (s : Edge.CompStruct e (MapEdge.component h h₀ h₁ d) e') : IsUniversalArrow G' e' := by
  let W : SSet.{u} := invertibleArrows C
  have : Quasicategory W := quasicategory_fullSubcomplex _
  let H : D ⟶ W := invertibleArrows.ofCylinder h hh
  let ev : Fin 2 → (W ⟶ C) := invertibleArrows.ev C
  have hev : ∀ i, IsFullyFaithful (ev i) := fun i =>
    (isEquivalence_of_trivialFibration _ fun n => invertibleArrows.trivialFibrations_ev i _
      (MorphismProperty.monomorphisms.infer_property _)).isFullyFaithful_mapSpace
  obtain rfl : G = H ≫ ev 0 := h₀.symm.trans (invertibleArrows.ofCylinder_ev_zero h hh).symm
  obtain rfl : G' = H ≫ ev 1 := h₁.symm.trans (invertibleArrows.ofCylinder_ev_one h hh).symm
  -- the square of the triangle
  let τ : Δ[2] ⟶ C := SSet.yonedaEquiv.symm s.simplex
  let g : Δ[1] ⊗ Δ[1] ⟶ C := (β_ _ _).hom ≫ MapSpace.collapse ≫ τ
  have hτ : ∀ (i : Fin 3) (v : C _⦋1⦌), C.δ i s.simplex = v →
      SSet.stdSimplex.δ i ≫ τ = SSet.yonedaEquiv.symm v := fun i v hv =>
    SSet.yonedaEquiv.injective ((yonedaEquiv_δ_comp i τ).trans
      ((congrArg (C.δ i) (SSet.yonedaEquiv.apply_symm_apply _)).trans
        (hv.trans (SSet.yonedaEquiv.apply_symm_apply _).symm)))
  have side : ∀ (j : Fin 3) (ψ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]),
      ψ ≫ (β_ _ _).hom ≫ MapSpace.collapse = SSet.stdSimplex.δ j → ∀ v : C _⦋1⦌,
        C.δ j s.simplex = v → ψ ≫ g = SSet.yonedaEquiv.symm v := fun j ψ hψ v hv =>
    ((Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) (Category.assoc _ _ _))).symm.trans
      ((congrArg (· ≫ τ) hψ).trans (hτ j v hv))
  have g₀ : ι₀ ≫ g = SSet.yonedaEquiv.symm e.edge := side 2 _ (by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t =>
      SSet.stdSimplex.ext _ _ fun i => ?_
    exact (by decide : ∀ a : Fin 2, (if a = 0 then (0 : Fin 3) else (0 : Fin 2).succ) =
          (2 : Fin 3).succAbove a) _) _ s.d₂
  have g₁ : ι₁ ≫ g = SSet.yonedaEquiv.symm e'.edge := side 1 _ (by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t =>
      SSet.stdSimplex.ext _ _ fun i => ?_
    exact (by decide : ∀ a : Fin 2, (if a = 0 then (0 : Fin 3) else (1 : Fin 2).succ) =
          (1 : Fin 3).succAbove a) _) _ s.d₁
  have g₃ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ g =
      lift (SSet.const d) (𝟙 _) ≫ h := (side 0 _ (by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t =>
      SSet.stdSimplex.ext _ _ fun i => ?_
    rfl) _ s.d₀).trans (SSet.yonedaEquiv.symm_apply_apply _)
  have g₂ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ g = SSet.const c := by
    have h₂ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ g =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ ι₀ ≫ g := by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => ?_
      exact congrArg (τ.app m) (SSet.stdSimplex.ext _ _ fun i => rfl)
    rw [h₂, g₀, const_comp]
    exact congrArg SSet.const ((yonedaEquiv_symm_app_zero _).trans e.src_eq)
  have hg : IsInvertibleTransformation g := fun t => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine isInvertibleEdge_of_edge_eq (f := Edge.id c) ?_ (isInvertibleEdge_id _)
      refine Eq.trans ?_ (congrArg SSet.yonedaEquiv g₂).symm
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op c) (Subsingleton.elim _ _)
    · exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv g₃).symm (hh d)
  let k : Δ[1] ⟶ W := invertibleArrows.ofCylinder g hg
  have hk : k.app _ (stdSimplex.obj₀Equiv.symm 1) = H.app _ d := by
    have key : ∀ {T : SSet.{u}} (f : T ⊗ Δ[1] ⟶ C) (hf : IsInvertibleTransformation f) (t : T _⦋0⦌),
        homOfVertex ((invertibleArrows.ofCylinder f hf).app _ t).1 =
          lift (SSet.const t) (𝟙 _) ≫ f := fun f hf t =>
      (invertibleArrows.homOfVertex_app (invertibleArrows.ofCylinder f hf ≫ (invertibleArrows C).ι)
        t).trans (congrArg (lift (SSet.const t) (𝟙 _) ≫ ·)
          (invertibleArrows.uncurry_ofCylinder f hf))
    refine Subtype.ext ((diagramVertex_homOfVertex_eq _).symm.trans
      ((congrArg _ ?_).trans (diagramVertex_homOfVertex_eq _)))
    exact (key g hg _).trans (g₃.trans (key h hh d).symm)
  let e₂ : Edge (k.app _ (stdSimplex.obj₀Equiv.symm 0)) (H.app _ d) :=
    Edge.mk (SSet.yonedaEquiv k) (yonedaEquiv_symm_app_zero _ |>.symm.trans (by simp))
      ((yonedaEquiv_symm_app_one _).symm.trans (by simpa using hk))
  have hk₀ : k ≫ ev 0 = SSet.yonedaEquiv.symm e.edge :=
    (invertibleArrows.ofCylinder_ev_zero g hg).trans g₀
  have hk₁ : k ≫ ev 1 = SSet.yonedaEquiv.symm e'.edge :=
    (invertibleArrows.ofCylinder_ev_one g hg).trans g₁
  have hc : ∀ {i : Fin 2} {x : C _⦋0⦌} {f : Edge c x}, k ≫ ev i = SSet.yonedaEquiv.symm f.edge →
      (ev i).app _ (k.app _ (stdSimplex.obj₀Equiv.symm 0)) = c ∧ (e₂.map (ev i)).edge = f.edge :=
    fun {i x f} hf => ⟨(congrArg (fun φ : Δ[1] ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm 0))
      hf).trans ((yonedaEquiv_symm_app_zero _).trans f.src_eq),
        (SSet.yonedaEquiv_comp k (ev i)).symm.trans
          ((congrArg SSet.yonedaEquiv hf).trans (SSet.yonedaEquiv.apply_symm_apply _))⟩
  have hu : IsUniversalArrow H e₂ := IsUniversalArrow.of_map_fullyFaithful (hev 0)
    (he.of_endpoints_eq (hc hk₀).1.symm rfl _ (hc hk₀).2)
  exact (LanglandsSpectral.isUniversalArrow_map_fullyFaithful hu (hev 1)).of_endpoints_eq
    (hc hk₁).1 rfl _ (hc hk₁).2.symm

end InfinityCat
