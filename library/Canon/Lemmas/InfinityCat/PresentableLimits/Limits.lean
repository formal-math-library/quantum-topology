import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall

/-!
# Presentable infinity-categories have small limits

For a small `K` the constant-diagram functor of a presentable `C` preserves colimits, which are
computed pointwise, so the comma category over a diagram `p : K ⟶ C` has a final object: a cone
over `p` that is final among such cones (Lurie, *Higher topos theory*, Corollary 5.5.2.4).

## Main results

* `InfinityCat.exists_isLimitOfDiagram_of_overObjects`: a final object over a diagram is a limit
  cone.
* `InfinityCat.IsPresentable.hasSmallLimits`: presentable infinity-categories have small limits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {K C : SSet.{u}}

/-- The functor to constant diagrams preserves colimit cocones. -/
theorem preservesColimitsOfShape_constDiagrams [Quasicategory C] (L : SSet.{u}) :
    PreservesColimitsOfShape L (curry (snd K C)) := by
  intro h x hh
  refine isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hh.choose) fun k => ?_
  have hk : curry (snd K C) ≫ SSet.evalAt C k = 𝟙 C := by
    rw [comp_evalAt, uncurry_curry, lift_snd]
  have hx : (SSet.evalAt C k).app _ ((curry (snd K C)).app _ x) = x :=
    congrArg (fun φ : C ⟶ C => φ.app _ x) hk
  rw [Category.assoc, hk, Category.comp_id, hx]
  exact hh

variable [Quasicategory C]

/-- A final object of the constant-diagram functor over a diagram gives a limit of it. -/
theorem exists_isLimitOfDiagram_of_overObjects (p : K ⟶ C)
    (u : (overObjects (curry (snd K C)) (SSet.diagramVertex p)) _⦋0⦌) (hu : IsStronglyFinal u) :
    ∃ c : SSet.ConeOver p, SSet.IsLimitOfDiagram p c := by
  have hp : ∀ Z : SSet.{u}, uncurry (SSet.const (SSet.diagramVertex p) : Z ⟶ (ihom K).obj C) =
      fst K Z ≫ p := fun Z => by
    have : (SSet.const (SSet.diagramVertex p) : Z ⟶ (ihom K).obj C) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ curry (fst K Δ[0] ≫ p) := by
      rw [const_comp, SSet.diagramVertex]
      refine congrArg SSet.const ?_
      rfl
    rw [this, uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]
  let cone : ∀ {Z : SSet.{u}}, (Z ⟶ overObjects (curry (snd K C)) (SSet.diagramVertex p)) →
      ((K ⊗ Z) ⊗ Δ[1] ⟶ C) := fun {Z} f =>
    (α_ K Z Δ[1]).hom ≫ uncurry (overObjects.homotopy f)
  let fu : Δ[0] ⟶ overObjects (curry (snd K C)) (SSet.diagramVertex p) := SSet.yonedaEquiv.symm u
  let x : C _⦋0⦌ := (overObjects.base (curry (snd K C)) (SSet.diagramVertex p)).app _ u
  have cone₀ : ∀ {Z : SSet.{u}} (f : Z ⟶ overObjects (curry (snd K C)) (SSet.diagramVertex p)),
      ι₀ ≫ cone f = snd K Z ≫ f ≫ overObjects.base _ _ := fun {Z} f => by
    have h := congrArg uncurry (overObjects.ι₀_homotopy f)
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, whiskerLeft_snd] at h
    rw [← h]
    ext d ⟨k, z⟩
    rfl
  have cone₁ : ∀ {Z : SSet.{u}} (f : Z ⟶ overObjects (curry (snd K C)) (SSet.diagramVertex p)),
      ι₁ ≫ cone f = fst K Z ≫ p := fun {Z} f => by
    have h := congrArg uncurry (overObjects.ι₁_homotopy f)
    rw [uncurry_natural_left, hp] at h
    rw [← h]
    ext d ⟨k, z⟩
    rfl
  let h : K ⊗ Δ[1] ⟶ C :=
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫ cone fu
  have hfu : cone fu = fst K Δ[0] ▷ Δ[1] ≫ h := by
    have e : fst K (Δ[0] : SSet.{u}) ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← comp_whiskerRight_assoc, e, id_whiskerRight, Category.id_comp]
  have hx : fu ≫ overObjects.base _ _ = SSet.const x := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
  obtain ⟨c, hc, hcx⟩ := exists_coneCylinder_eq (p := p) h x
    (by rw [ι₀_comp_assoc, cone₀, lift_snd_assoc, hx, comp_const])
    (by rw [ι₁_comp_assoc, cone₁, lift_fst_assoc, Category.id_comp])
  refine ⟨c, (isLimitCone_iff_isFinalCone c).2 fun n G e h₀ h₁ hG he => ?_⟩
  rw [hc] at hG
  rw [hcx] at he
  rw [ι₁_coneCylinder] at h₁
  let R : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C := curry ((α_ K _ Δ[1]).inv ≫ G)
  let f : (∂Δ[n + 1] : SSet.{u}) ⟶ overObjects (curry (snd K C)) (SSet.diagramVertex p) :=
    overObjects.mk e R
      (by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
          whiskerLeft_snd, ← h₀]
        ext d ⟨k, z⟩
        rfl)
      (by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, hp, ← h₁]
        ext d ⟨k, z⟩
        rfl)
  have hlast : f.app _ (boundaryVertex n (Fin.last (n + 1))) = u := by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [show SSet.yonedaEquiv.symm (f.app _ (boundaryVertex n (Fin.last (n + 1)))) =
      SSet.const (boundaryVertex n (Fin.last (n + 1))) ≫ f by
        rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp]]
    refine overObjects.hom_ext ?_ (uncurry_injective ?_)
    · rw [Category.assoc, overObjects.mk_base, hx, const_comp, he]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, uncurry_natural_left,
        uncurry_curry, ← cancel_epi (α_ K Δ[0] Δ[1]).hom]
      refine Eq.trans ?_ hfu.symm
      rw [← hG, ← comp_whiskerRight_assoc]
      ext d ⟨⟨k, z⟩, t⟩
      exact congrArg (fun b => G.app d ((k, b), t))
        (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app d z)
          (rfl : SSet.const (boundaryVertex.{u} n (Fin.last (n + 1))) = _))
  obtain ⟨τ, hτ⟩ := hu n f hlast
  refine ⟨cone τ, τ ≫ overObjects.base _ _, ?_, ?_, cone₀ τ, ?_⟩
  · have h := congrArg (fun q => (α_ K _ Δ[1]).hom ≫ uncurry (overObjects.homotopy q)) hτ
    simp only [overObjects.homotopy_comp, f, overObjects.homotopy_mk, R, uncurry_natural_left,
      uncurry_curry, Iso.hom_inv_id_assoc] at h
    exact h
  · rw [← Category.assoc, hτ, overObjects.mk_base]
  · rw [ι₁_coneCylinder]
    exact cone₁ τ

/-- **A presentable infinity-category has all small limits.** -/
theorem IsPresentable.hasSmallLimits (hC : IsPresentable.{w} C) : HasSmallLimits.{w} C := by
  intro K hK p
  have : Quasicategory ((ihom K).obj C) := inferInstance
  obtain ⟨u, hu⟩ := exists_isStronglyFinal_overObjects hC
    (hasSmallFillers_of_locallySmall (exists_small_homSpace_functors hK hC.2.1)) (curry (snd K C))
    (fun L _ => preservesColimitsOfShape_constDiagrams L) (SSet.diagramVertex p)
  exact exists_isLimitOfDiagram_of_overObjects p u hu

end InfinityCat
