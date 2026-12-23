import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackColimit
import Canon.Lemmas.InfinityCat.CommaFinal

/-!
# Colimits of arrows out of the values of a functor

Evaluation of arrows at their source is an isofibration, so in the arrows out of the values of a
functor `F : C ⟶ D` that preserves colimits of a shape these colimits are computed in `C` and in
`D` (Lurie, *Higher topos theory*, Proposition 5.4.4.3 and Lemma 5.4.5.5).

## Main results

* `InfinityCat.isIsofibration_arrowEnd_zero`
* `InfinityCat.arrowsFrom.exists_isColimitCocone`
* `InfinityCat.arrowsFrom.preservesColimitsOfShape_base`,
  `InfinityCat.arrowsFrom.preservesColimitsOfShape_π`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {C D K : SSet.{u}}

/-- Evaluation of an arrow at an end is evaluation at a vertex. -/
theorem arrowEnd_eq_evalAt (D : SSet.{u}) (i : Fin 2) :
    arrowEnd D i = SSet.evalAt D (SSet.stdSimplex.obj₀Equiv.symm i) :=
  rfl

/-- The end of a family of arrows. -/
theorem comp_arrowEnd_eq {Z : SSet.{u}} (f : Z ⟶ (ihom Δ[1]).obj D) (i : Fin 2) :
    f ≫ arrowEnd D i = lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 Z) ≫ uncurry f := by
  rw [arrowEnd_eq_evalAt, comp_evalAt]

/-- Evaluation of arrows at their source is an isofibration. -/
theorem isIsofibration_arrowEnd_zero (D : SSet.{u}) [Quasicategory D] :
    IsIsofibration (arrowEnd D 0) := by
  have := HomInitial.quasicategory_point.{u}
  have : InnerFibration (SSet.stdSimplex.isTerminalObj₀.from D) :=
    (quasicategory_iff_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  refine ⟨inferInstance, inferInstance, ⟨?_⟩, fun x y e he => ?_⟩
  · intro A T j hj
    constructor
    intro f w sq
    obtain ⟨i, h0, hn⟩ := hj
    obtain ⟨a, ha, ha', -⟩ := exists_desc_unionProd (p := SSet.stdSimplex.isTerminalObj₀.from D)
      Λ[_, i] 0 horn_one_zero_ι (uncurry f) w (SSet.stdSimplex.isTerminalObj₀.from _)
      (by rw [← comp_arrowEnd_eq, sq.w]) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have := innerAnodyneExtensions_unionProd_ι (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) Λ[_, i]
      (innerAnodyneExtensions.horn_ι h0 hn) _
      (mem_innerFibrations (SSet.stdSimplex.isTerminalObj₀.from D))
    have sq' : CommSq a ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).unionProd Λ[_, i]).ι
        (SSet.stdSimplex.isTerminalObj₀.from D) (SSet.stdSimplex.isTerminalObj₀.from _) :=
      ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    refine ⟨⟨⟨curry sq'.lift, ?_, ?_⟩⟩⟩
    · rw [← curry_natural_left, ← Subcomplex.unionProd.ι₁_ι_assoc, sq'.fac_left, ha, curry_uncurry]
    · rw [comp_arrowEnd_eq, uncurry_curry]
      have e := lift (SSet.const hornZeroVertex) (𝟙 _) ≫= ha'
      rw [lift_snd_assoc, Category.id_comp, ← sq'.fac_left] at e
      refine Eq.trans ?_ e
      ext d z
      rfl
  · let α : (Δ[1] : SSet.{u}) ⟶ D :=
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ uncurry (SSet.yonedaEquiv.symm x)
    have hα : ∀ i, (arrowEnd D i).app _ x = α.app _ (SSet.stdSimplex.obj₀Equiv.symm i) := fun i => by
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv x, ← SSet.yonedaEquiv_comp, comp_arrowEnd_eq,
        SSet.yonedaEquiv_comp]
      simp only [α, NatTrans.comp_app_apply]
      exact congrArg ((uncurry (SSet.yonedaEquiv.symm x)).app _)
        (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
          (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
    obtain ⟨l, -, hl₀, hle, hlc⟩ := exists_lift_arrow_square
      (q := SSet.stdSimplex.isTerminalObj₀.from D) α (SSet.stdSimplex.isTerminalObj₀.from _)
      (SSet.yonedaEquiv.symm e.edge) (SSet.const (α.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((yonedaEquiv_symm_app_zero e.edge).trans (e.src_eq.trans (hα 0)))
      (const_app_zero _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by
        rw [Equiv.apply_symm_apply]
        obtain ⟨I⟩ := he
        exact ⟨I.ofEq rfl⟩)
    let l' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D := (β_ _ _).hom ≫ l
    have hx : (SSet.stdSimplex.δ 1 ≫ curry l' : Δ[0] ⟶ _) = SSet.yonedaEquiv.symm x := by
      rw [← curry_natural_left, curry_eq_iff]
      refine Eq.trans ?_ (b := fst Δ[1] Δ[0] ≫ α) ?_
      · rw [← hl₀]
        ext d ⟨t, o⟩
        refine congrArg (l.app d) (Prod.ext (SSet.stdSimplex.ext _ _ fun j => ?_) rfl)
        exact (show ∀ c : Fin 1, (1 : Fin 2).succAbove c = 0 by decide) _
      · ext d ⟨t, o⟩
        exact congrArg (fun o' => (uncurry (SSet.yonedaEquiv.symm x)).app d (t, o'))
          (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    let E : Edge x ((curry l').app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
      Edge.mk (SSet.yonedaEquiv (curry l'))
        ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (by
          rw [hx, Equiv.apply_symm_apply]))
        ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (by
          rw [SSet.yonedaEquiv_comp]
          exact congrArg ((curry l').app _) (SSet.stdSimplex.ext _ _ fun j => by
            obtain rfl := Subsingleton.elim (α := Fin 1) j 0
            rfl)))
    have hE : ((ihom Δ[1]).obj D).IsInvertibleEdge E.edge := by
      refine isInvertibleEdge_curry_of_components l' fun k => ?_
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · have : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫ l' =
            SSet.yonedaEquiv.symm e.edge := by
          rw [← hle]
          simp only [l', ← Category.assoc]
          exact congrArg (· ≫ l) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
        rw [this, Equiv.apply_symm_apply]
        obtain ⟨I⟩ := he
        exact ⟨I.ofEq rfl⟩
      · have : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ l' =
            SSet.const (α.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
          rw [← hlc]
          simp only [l', ← Category.assoc]
          exact congrArg (· ≫ l) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
        rw [this]
        exact ⟨(Edge.InvStruct.invStructId _).ofEq (congrArg
          (fun θ => D.map (Quiver.Hom.op θ) (α.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)))
          (Subsingleton.elim (SimplexCategory.σ 0) ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0)))⟩
    obtain ⟨I⟩ := hE
    refine ⟨_, E, ⟨I.ofEq rfl⟩, ?_⟩
    change (arrowEnd D 0).app _ (SSet.yonedaEquiv (curry l')) = e.edge
    rw [← SSet.yonedaEquiv_comp, comp_arrowEnd_eq, uncurry_curry]
    refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (Equiv.apply_symm_apply _ _)
    rw [← hle]
    simp only [l', ← Category.assoc]
    exact congrArg (· ≫ l) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

namespace arrowsFrom

variable {F : C ⟶ D} [Quasicategory D]

/-- A diagram in the arrows out of the values of a functor preserving colimits of its shape has a
colimit, computed in the source and in the target. -/
theorem exists_isColimitCocone (hF : PreservesColimitsOfShape K F)
    (hC : HasColimitsOfShape K C) (hD : HasColimitsOfShape K D) (q : K ⟶ arrowsFrom F) :
    ∃ (h : K ⊗ Δ[1] ⟶ arrowsFrom F) (x : (arrowsFrom F) _⦋0⦌), ι₀ ≫ h = q ∧
      IsColimitCocone h x ∧ IsColimitCocone (h ≫ base F) ((base F).app _ x) ∧
      IsColimitCocone (h ≫ π F) ((π F).app _ x) := by
  let q₂ := q ≫ pullback.snd F (arrowEnd D 0)
  have hex : ∀ (r : K ⟶ (ihom (Δ[1] : SSet.{u})).obj D) (k : (Δ[1] : SSet.{u}) _⦋0⦌),
      ∃ (c : K ⊗ Δ[1] ⟶ D) (y : D _⦋0⦌), ι₀ ≫ c = r ≫ SSet.evalAt D k ∧ IsColimitCocone c y :=
    fun r k => hD _
  obtain ⟨h₁, x₁, hp₁, hh₁⟩ := hC (q ≫ base F)
  obtain ⟨h₂, x₂, hp₂, hh₂, hev⟩ := exists_isColimitCocone_evalAt q₂ (hex q₂)
  have hev₀ : IsColimitCocone (h₂ ≫ arrowEnd D 0) ((arrowEnd D 0).app _ x₂) := by
    rw [arrowEnd_eq_evalAt]
    exact hev _
  obtain ⟨h, x, hhq, hh, hha, hxa, hhb⟩ := exists_isColimitCocone_pullback
    (isIsofibration_arrowEnd_zero D) (IsPullback.of_hasPullback F (arrowEnd D 0)) q hp₁ hh₁
    (hF _ _ hh₁) hp₂ hh₂ hev₀
  refine ⟨h, x, hhq, hh, ?_, ?_⟩
  · rw [base, hha, hxa]
    exact hh₁
  · have := hhb.evalAt (fun k => hD _) (SSet.stdSimplex.obj₀Equiv.symm 1)
    rw [← arrowEnd_eq_evalAt, Category.assoc] at this
    exact this

/-- The projection to the source preserves colimits of shapes that the functor preserves. -/
theorem preservesColimitsOfShape_base [Quasicategory C] (hF : PreservesColimitsOfShape K F)
    (hC : HasColimitsOfShape K C) (hD : HasColimitsOfShape K D) :
    PreservesColimitsOfShape K (base F) :=
  preservesColimitsOfShape_of_exists (base F) fun q =>
    let ⟨h, x, hq, hh, hb, _⟩ := exists_isColimitCocone hF hC hD q
    ⟨h, x, hq, hh, hb⟩

/-- The projection to the target preserves colimits of shapes that the functor preserves. -/
theorem preservesColimitsOfShape_π (hF : PreservesColimitsOfShape K F)
    (hC : HasColimitsOfShape K C) (hD : HasColimitsOfShape K D) :
    PreservesColimitsOfShape K (π F) :=
  preservesColimitsOfShape_of_exists (π F) fun q =>
    let ⟨h, x, hq, hh, _, hp⟩ := exists_isColimitCocone hF hC hD q
    ⟨h, x, hq, hh, hp⟩

end arrowsFrom

end InfinityCat
