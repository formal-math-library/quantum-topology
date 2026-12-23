import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# The ends of a family of coCartesian arrows

For a coCartesian fibration `p : X ⟶ S` and a family `g : W ⟶ S^Δ[1]` of arrows of the base, a
coCartesian arrow of `X` over a value of `g` has an end in the base change of `p` along the ends
of `g`.  The map to the ends is an isofibration.

## Main results

* `InfinityCat.coCartesianArrowsOver.innerFibration_of_isPullback`
* `InfinityCat.coCartesianArrowsOver.isIsofibration_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat.coCartesianArrowsOver

variable {X S W Y : SSet.{u}} {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}
  {a : Y ⟶ X} {b : Y ⟶ W} {t : coCartesianArrowsOver p g ⟶ Y}

/-- The map to the ends is an inner fibration. -/
theorem innerFibration_of_isPullback (hp : InnerFibration p)
    (sq : IsPullback a b p (g ≫ arrowEnd S 1)) (hta : t ≫ a = finish p g)
    (htb : t ≫ b = proj p g) : InnerFibration t := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {u v} sq' => ?_⟩
  let A := (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex)
  have hb : u ≫ proj p g = A.ι ≫ v ≫ b := by rw [← htb, reassoc_of% sq'.w]
  have ha : u ≫ finish p g = A.ι ≫ v ≫ a := by rw [← hta, reassoc_of% sq'.w]
  obtain ⟨l, hl, hl₁, hlp⟩ := exists_lift_arrows_inner (q := p) A
    (innerAnodyneExtensions.horn_ι h0 hn) (uncurry (u ≫ arrow p g)) (v ≫ a)
    (uncurry ((v ≫ b) ≫ g))
    (by rw [lift_const_uncurry, Category.assoc, ← ha])
    (by rw [← uncurry_natural_right, Category.assoc, arrow_map, ← Category.assoc, hb,
      Category.assoc, uncurry_natural_left])
    (by rw [lift_const_uncurry, Category.assoc, Category.assoc, sq.w, Category.assoc])
  obtain ⟨σ, hσ, hσl⟩ := exists_lift (p := p) (g := g) (v ≫ b) l hlp fun x => by
    obtain ⟨x', rfl⟩ : ∃ x' : (A : SSet.{u}) _⦋0⦌, x'.1 = x :=
      ⟨⟨x, by simp [A, horn_obj_zero]⟩, rfl⟩
    have h := isCoCartesianEdge_arrow (u.app _ x')
    rw [← NatTrans.comp_app_apply, ihomEdge_app, ← hl] at h
    refine (congrArg (fun z => IsCoCartesianEdge p (SSet.yonedaEquiv z)) ?_).mp h
    rw [lift_whiskerLeft_assoc, const_comp]
    rfl
  refine ⟨⟨⟨σ, pullback.hom_ext ?_ ?_, sq.hom_ext ?_ ?_⟩⟩⟩
  · rw [← cancel_mono (coCartesianArrows p).ι]
    simp only [Category.assoc]
    refine (congrArg (A.ι ≫ ·) hσl).trans ?_
    rw [← curry_natural_left, hl, curry_uncurry]
  · rw [Category.assoc]
    exact (congrArg (A.ι ≫ ·) hσ).trans hb.symm
  · rw [Category.assoc, hta, ← Category.assoc, hσl, curry_arrowEnd, hl₁]
  · rw [Category.assoc, htb, hσ]

/-- **The ends form an isofibration.** -/
theorem isIsofibration_of_isPullback [Quasicategory S] [Quasicategory W]
    (hp : IsCoCartesianFibration p) (sq : IsPullback a b p (g ≫ arrowEnd S 1))
    (hta : t ≫ a = finish p g) (htb : t ≫ b = proj p g) : IsIsofibration t := by
  have hX := isCoCartesianFibration_proj (g := g) hp
  have := hp.1
  have := hX.1
  have hb := (hp.of_isPullback sq).1
  refine ⟨quasicategory_of_innerFibration (proj p g), quasicategory_of_innerFibration b,
    innerFibration_of_isPullback hp.1 sq hta htb, fun x y f ⟨I⟩ => ?_⟩
  -- the arrow at the start, the edge of parameters and the edges out of its two ends
  let c : Δ[1] ⟶ X := SSet.yonedaEquiv.symm (ihomEdge ((arrow p g).app _ x))
  let γ : Δ[1] ⟶ W := SSet.yonedaEquiv.symm (b.app _ f.edge)
  have hγ : W.δ 1 (b.app _ f.edge) = (proj p g).app _ x := by
    rw [← δ_naturality_apply, f.src_eq, ← htb, NatTrans.comp_app_apply]
  have hγi : W.IsInvertibleEdge (b.app _ f.edge) := ⟨(I.map b).ofEq rfl⟩
  obtain ⟨α, hα₁, hα₂, hα⟩ := hp.2 ((start p g).app _ x) ((g ≫ arrowEnd S 0).app _ (b.app _ f.edge))
    (by rw [← δ_naturality_apply, hγ, ← NatTrans.comp_app_apply, ← start_comp,
      NatTrans.comp_app_apply])
  let e : (Δ[1] : SSet.{u}) _⦋0⦌ → X _⦋1⦌ := fun k =>
    ![α, a.app _ f.edge] (stdSimplex.obj₀Equiv k)
  have he : ∀ k, IsCoCartesianEdge p (e k) := fun k => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    simp only [e, Equiv.apply_symm_apply]
    fin_cases j
    · exact hα
    · exact isCoCartesianEdge_of_isInvertibleEdge hp.1 (f.map a) ⟨(I.map a).ofEq rfl⟩
  let sw : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hsw : ∀ j : Fin 2, lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ sw =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) := fun j => by
    rw [comp_lift, lift_snd, lift_fst]
  have hsw' : ∀ j : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫ sw =
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := fun j => by
    rw [comp_lift, lift_snd, lift_fst]
  have hγ₀ : γ.app _ (stdSimplex.obj₀Equiv.symm 0) = (proj p g).app _ x := by
    rw [yonedaEquiv_symm_app_zero, hγ]
  have hγg : ∀ j : Fin 2, SSet.yonedaEquiv (γ ≫ g ≫ arrowEnd S j) =
      (g ≫ arrowEnd S j).app _ (b.app _ f.edge) := fun j => by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  obtain ⟨l, hlp, hl₀, hle⟩ := Monadicity.exists_lift_homotopy_of_components (p := p) c
    (sw ≫ uncurry (γ ≫ g))
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, reassoc_of% hsw' 0, ← ihomEdge_app,
        ← ihomEdge_ihomMap]
      exact congrArg ihomEdge ((ConcreteCategory.congr_hom (NatTrans.congr_app arrow_map _) x).trans
        (congrArg (g.app _) hγ₀.symm))))
    e (fun k => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      simp only [e, Equiv.apply_symm_apply]
      have hc : c.app _ (stdSimplex.obj₀Equiv.symm j) = (arrow p g ≫ arrowEnd X j).app _ x := by
        fin_cases j
        · exact (yonedaEquiv_symm_app_zero _).trans (ihomEdge_δ_one_eq _)
        · exact (yonedaEquiv_symm_app_one _).trans (ihomEdge_δ_zero_eq _)
      rw [hc]
      fin_cases j
      · exact hα₁
      · change X.δ 1 (a.app _ f.edge) = (finish p g).app _ x
        rw [← δ_naturality_apply, f.src_eq, ← hta, NatTrans.comp_app_apply])
    (fun k => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      simp only [e, Equiv.apply_symm_apply]
      rw [reassoc_of% hsw j, lift_const_uncurry, Category.assoc, hγg]
      fin_cases j
      · exact hα₂
      · exact congrArg (fun φ => φ.app _ f.edge) sq.w)
    he
  -- the edge of arrows
  have hl : ∀ j : Fin 2, curry (sw ≫ l) ≫ arrowEnd X j =
      SSet.yonedaEquiv.symm (![α, a.app _ f.edge] j) := fun j => by
    refine SSet.yonedaEquiv.injective ?_
    rw [curry_arrowEnd, reassoc_of% hsw' j, hle, Equiv.apply_symm_apply]
    simp only [e, Equiv.apply_symm_apply]
  obtain ⟨σ, hσ, hσl⟩ := exists_lift (p := p) (g := g) γ (sw ≫ l) (by
      rw [Category.assoc, hlp, ← Category.assoc, show sw ≫ sw = 𝟙 _ by
        rw [comp_lift, lift_snd, lift_fst, lift_fst_snd], Category.id_comp]) (fun v => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    rw [reassoc_of% hsw j]
    have h₀ : IsCoCartesianEdge p (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ l)) := by
      rw [hl₀, Equiv.apply_symm_apply]
      exact isCoCartesianEdge_arrow x
    fin_cases j
    · exact h₀
    · exact isCoCartesianEdge_square hp.1 l h₀ (by rw [hle]; exact he _) (by rw [hle]; exact he _))
  have hes : (coCartesianArrowsOver p g).δ 1 (SSet.yonedaEquiv σ) = x := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Subtype.ext ?_) ?_
    · refine ihomEdge_injective ?_
      change ihomEdge ((arrow p g).app _ _) = _
      rw [δ_one_yonedaEquiv, ← NatTrans.comp_app_apply, hσl, ihomEdge_app, uncurry_curry,
        reassoc_of% hsw 0, hl₀, Equiv.apply_symm_apply]
      rfl
    · change (proj p g).app _ _ = (proj p g).app _ x
      rw [δ_one_yonedaEquiv, ← NatTrans.comp_app_apply, hσ, hγ₀]
  have hst : t.app _ (SSet.yonedaEquiv σ) = f.edge := by
    refine app_ext_of_isPullback sq ?_ ?_
    · rw [← NatTrans.comp_app_apply, hta, ← SSet.yonedaEquiv_comp, finish, ← Category.assoc, hσl,
        hl, Equiv.apply_symm_apply]
      rfl
    · rw [← NatTrans.comp_app_apply, htb, ← SSet.yonedaEquiv_comp, hσ, Equiv.apply_symm_apply]
  have hco : IsCoCartesianEdge (proj p g) (SSet.yonedaEquiv σ) := by
    refine isCoCartesianEdge_proj_of_start hp ?_
    rw [← SSet.yonedaEquiv_comp, start, ← Category.assoc, hσl, hl, Equiv.apply_symm_apply]
    exact hα
  obtain ⟨J⟩ := hco.isInvertibleEdge_of_base hX.1 (Edge.mk _ hes rfl) (by
    change W.IsInvertibleEdge ((proj p g).app _ (SSet.yonedaEquiv σ))
    rw [← htb, NatTrans.comp_app_apply, hst]
    exact hγi)
  exact ⟨_, Edge.mk _ hes rfl, ⟨J.ofEq rfl⟩, hst⟩

end InfinityCat.coCartesianArrowsOver
