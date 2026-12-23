import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.LocallyCoCartesian
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Triangles of edges that fill horns over their images

In an inner fibration over the nerve of a category, in a triangle over an arrow followed by an
identity, the long edge fills horns over its image if the other two do, and the last edge does if
the two edges out of the first vertex do: over the interval the three edges become coCartesian.

## Main results

* `LanglandsTheory.fillsHornsOverEdge_app_of_isPullback`: pushing along any base change.
* `LanglandsTheory.fillsHornsOverEdge_long`, `LanglandsTheory.fillsHornsOverEdge_second`: the two
  cases of a triangle.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

noncomputable section

namespace LanglandsTheory

variable {X X' S S' : SSet.{u}} {p : X ⟶ S} {p' : X' ⟶ S'} {t : X' ⟶ X} {a : S' ⟶ S}

/-- Filling horns over the image passes from a base change to the edge below. -/
theorem fillsHornsOverEdge_app_of_isPullback (sq : IsPullback t p' p a) {e : X' _⦋1⦌}
    (h : FillsHornsOverEdge p' e) : FillsHornsOverEdge p (t.app _ e) := by
  intro n σ₀ hσ₀ hd
  have hbase : SSet.yonedaEquiv.symm (p.app _ (t.app _ e)) =
      SSet.yonedaEquiv.symm (p'.app _ e) ≫ a := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e)
  let σ₁ := sq.lift σ₀ (Λ[n + 2, 0].ι ≫ stdSimplex.map (collapseFirst n) ≫
      SSet.yonedaEquiv.symm (p'.app _ e))
    (by rw [hσ₀, hbase]; simp only [Category.assoc])
  have h₁ : σ₁ ≫ p' = _ := sq.lift_snd _ _ _
  obtain ⟨τ, hτ, hτp⟩ := h n σ₁ h₁ (app_ext_of_isPullback sq
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ _) _) _).trans hd) (by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) _).trans ?_
      change (SSet.yonedaEquiv.symm (p'.app _ e)).app _
        ((stdSimplex.map (collapseFirst n)).app _ (hornInitialEdge n).1) = _
      rw [show (stdSimplex.map (collapseFirst n)).app _ (hornInitialEdge.{u} n).1 =
        SSet.yonedaEquiv (𝟙 Δ[1]) from CoCartesianCancel.edge_ext rfl rfl]
      exact yonedaEquiv_symm_app_id _))
  exact ⟨τ ≫ t, by rw [← Category.assoc, hτ]; exact sq.lift_fst _ _ _,
    by rw [Category.assoc, sq.w, ← Category.assoc, hτp, hbase, Category.assoc]⟩

/-- Filling horns over the image passes to any base change. -/
theorem fillsHornsOverEdge_of_isPullback_app (sq : IsPullback t p' p a) {e : X' _⦋1⦌}
    (h : FillsHornsOverEdge p (t.app _ e)) : FillsHornsOverEdge p' e := by
  intro n σ₀ hσ₀ hd
  have hbase : SSet.yonedaEquiv.symm (p.app _ (t.app _ e)) =
      SSet.yonedaEquiv.symm (p'.app _ e) ≫ a := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) e)
  obtain ⟨τ, hτ, hτp⟩ := h n (σ₀ ≫ t)
    (by rw [Category.assoc, sq.w, ← Category.assoc, hσ₀, hbase]; simp only [Category.assoc])
    (congrArg (t.app _) hd)
  refine ⟨sq.lift τ (stdSimplex.map (collapseFirst n) ≫ SSet.yonedaEquiv.symm (p'.app _ e))
    (by rw [hτp, hbase, Category.assoc]), sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hτ]
  · rw [Category.assoc, sq.lift_snd, hσ₀]

/-- Over the interval, an edge with image ending at the end is coCartesian when it fills horns
over its image. -/
theorem isCoCartesianEdge_of_fills_interval {q : X ⟶ Δ[1]} {e : X _⦋1⦌}
    (h : FillsHornsOverEdge q e) (h1 : (stdSimplex.objEquiv (q.app _ e)).toOrderHom 1 = 1) :
    IsCoCartesianEdge q e := by
  intro n σ₀ τ hσ₀ hd
  obtain ⟨φ, rfl⟩ : ∃ φ : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋1⦌, stdSimplex.map φ = τ :=
    stdSimplex.map_surjective τ
  have hv : ∀ i : Fin 2, φ.toOrderHom (![0, 1] i) =
      (stdSimplex.objEquiv (q.app _ e)).toOrderHom i := fun i => by
    rw [← hd]
    refine Eq.trans ?_ (congrArg (fun x : (Δ[1] : SSet.{u}) _⦋1⦌ =>
      (stdSimplex.objEquiv x).toOrderHom i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n))).symm
    fin_cases i <;> rfl
  have hτ : stdSimplex.map φ =
      stdSimplex.map (collapseFirst n) ≫ SSet.yonedaEquiv.symm (q.app _ e) := by
    ext j y
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    change φ.toOrderHom (stdSimplex.asOrderHom y k) = (stdSimplex.objEquiv (q.app _ e)).toOrderHom
      (if stdSimplex.asOrderHom y k = 0 then (0 : Fin 2) else 1)
    split_ifs with h0
    · rw [h0, ← hv 0]
      rfl
    · rw [h1]
      refine le_antisymm (Fin.le_last _) (le_trans (le_of_eq (h1.symm.trans (hv 1).symm)) ?_)
      exact φ.toOrderHom.monotone (Fin.one_le_of_ne_zero h0)
  rw [hτ] at hσ₀ ⊢
  exact h n σ₀ hσ₀ hd

variable {D : Type u} [Category.{0} D] {p : X ⟶ nerve D}

/-- A triangle over an arrow followed by an identity lifts to the base change along the arrow,
over the degenerate triangle of the interval. -/
theorem exists_triangle_over_interval (s : X _⦋2⦌)
    (hs : p.app _ s = (nerve D).σ 1 (p.app _ (X.δ 1 s))) :
    ∃ s' : (pullback p (SSet.yonedaEquiv.symm (p.app _ (X.δ 1 s)))) _⦋2⦌,
      (pullback.fst p _).app _ s' = s ∧
        (pullback.snd p _).app _ s' = (Δ[1] : SSet.{u}).σ 1 (SSet.yonedaEquiv (𝟙 _)) :=
  exists_app_of_isPullback (IsPullback.of_hasPullback _ _) s _ (by
    rw [σ_naturality_apply]
    exact hs.trans (congrArg _ (yonedaEquiv_symm_app_id _).symm))

/-- An edge of a lifted triangle is coCartesian over the interval when the edge below it fills
horns over its image. -/
theorem isCoCartesianEdge_triangle_face {f : (nerve D) _⦋1⦌} {s : X _⦋2⦌}
    {s' : (pullback p (SSet.yonedaEquiv.symm f)) _⦋2⦌}
    (h₁ : (pullback.fst p _).app _ s' = s)
    (h₂ : (pullback.snd p _).app _ s' = (Δ[1] : SSet.{u}).σ 1 (SSet.yonedaEquiv (𝟙 _)))
    (i : Fin 3) (h : FillsHornsOverEdge p (X.δ i s)) :
    IsCoCartesianEdge (pullback.snd p (SSet.yonedaEquiv.symm f))
      ((pullback p (SSet.yonedaEquiv.symm f)).δ i s') := by
  refine isCoCartesianEdge_of_fills_interval
    (fillsHornsOverEdge_of_isPullback_app (IsPullback.of_hasPullback _ _) ?_) ?_
  · rwa [δ_naturality_apply, h₁]
  · rw [δ_naturality_apply, h₂]
    fin_cases i <;> rfl

/-- The long edge of a triangle over an arrow followed by an identity fills horns over its image
when the other two edges do. -/
theorem fillsHornsOverEdge_long (hp : InnerFibration p) (s : X _⦋2⦌)
    (hs : p.app _ s = (nerve D).σ 1 (p.app _ (X.δ 1 s))) (h₂ : FillsHornsOverEdge p (X.δ 2 s))
    (h₀ : FillsHornsOverEdge p (X.δ 0 s)) : FillsHornsOverEdge p (X.δ 1 s) := by
  obtain ⟨s', hs₁, hs₂⟩ := exists_triangle_over_interval s hs
  have : Quasicategory (Δ[1] : SSet.{u}) := ChainColimit.quasicategory_stdSimplex 1
  have hq : InnerFibration (pullback.snd p (SSet.yonedaEquiv.symm (p.app _ (X.δ 1 s)))) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hp.mem⟩
  have := fillsHornsOverEdge_app_of_isPullback (IsPullback.of_hasPullback _ _)
    ((IsCoCartesianEdge.long_of_triangle hq s' (isCoCartesianEdge_triangle_face hs₁ hs₂ 2 h₂)
      (isCoCartesianEdge_triangle_face hs₁ hs₂ 0 h₀)).fillsHornsOverEdge)
  rwa [δ_naturality_apply, hs₁] at this

/-- The last edge of a triangle over an arrow followed by an identity fills horns over its image
when the two edges out of the first vertex do. -/
theorem fillsHornsOverEdge_second (hp : InnerFibration p) (s : X _⦋2⦌)
    (hs : p.app _ s = (nerve D).σ 1 (p.app _ (X.δ 1 s))) (h₂ : FillsHornsOverEdge p (X.δ 2 s))
    (h₁ : FillsHornsOverEdge p (X.δ 1 s)) : FillsHornsOverEdge p (X.δ 0 s) := by
  obtain ⟨s', hs₁, hs₂⟩ := exists_triangle_over_interval s hs
  have : Quasicategory (Δ[1] : SSet.{u}) := ChainColimit.quasicategory_stdSimplex 1
  have hq : InnerFibration (pullback.snd p (SSet.yonedaEquiv.symm (p.app _ (X.δ 1 s)))) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hp.mem⟩
  have := fillsHornsOverEdge_app_of_isPullback (IsPullback.of_hasPullback _ _)
    ((IsCoCartesianEdge.second_of_triangle hq s' (isCoCartesianEdge_triangle_face hs₁ hs₂ 2 h₂)
      (isCoCartesianEdge_triangle_face hs₁ hs₂ 1 h₁)).fillsHornsOverEdge)
  rwa [δ_naturality_apply, hs₁] at this

/-- Two edges with one source over one arrow, the first filling horns over its image, differ by
an edge over an identity. -/
theorem exists_triangle_of_fills (e f : X _⦋1⦌) (hsrc : X.δ 1 f = X.δ 1 e)
    (hpf : p.app _ f = p.app _ e) (he : FillsHornsOverEdge p e) :
    ∃ s : X _⦋2⦌, X.δ 2 s = e ∧ X.δ 1 s = f ∧ p.app _ s = (nerve D).σ 1 (p.app _ e) := by
  let a := SSet.yonedaEquiv.symm (p.app _ e)
  have sq := IsPullback.of_hasPullback p a
  obtain ⟨e', he₁, he₂⟩ := exists_app_of_isPullback sq e (SSet.yonedaEquiv (𝟙 Δ[1]))
    (yonedaEquiv_symm_app_id _).symm
  obtain ⟨f', hf₁, hf₂⟩ := exists_app_of_isPullback sq f (SSet.yonedaEquiv (𝟙 Δ[1]))
    (hpf.trans (yonedaEquiv_symm_app_id _).symm)
  have hc : IsCoCartesianEdge (pullback.snd p a) e' :=
    isCoCartesianEdge_of_fills_interval (fillsHornsOverEdge_of_isPullback_app sq (he₁.symm ▸ he))
      (by rw [he₂]; rfl)
  obtain ⟨s, hs₂, hs₁, hs⟩ := hc.exists_two_simplex f' (app_ext_of_isPullback sq
      (by rw [δ_naturality_apply, δ_naturality_apply, hf₁, he₁, hsrc])
      (by rw [δ_naturality_apply, δ_naturality_apply, hf₂, he₂]))
    ((Δ[1] : SSet.{u}).σ 1 (SSet.yonedaEquiv (𝟙 _)))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans he₂.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) _).trans hf₂.symm)
  refine ⟨(pullback.fst p a).app _ s, by rw [← δ_naturality_apply, hs₂, he₁],
    by rw [← δ_naturality_apply, hs₁, hf₁], ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) s).trans ?_
  refine (congrArg (a.app _) hs).trans ((σ_naturality_apply a 1 _).trans ?_)
  exact congrArg _ (yonedaEquiv_symm_app_id _)

end LanglandsTheory
