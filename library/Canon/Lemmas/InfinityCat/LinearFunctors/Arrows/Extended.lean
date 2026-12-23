import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.Restriction

/-!
# The edges of an extended family

A family of functors between coCartesian arrows, extended to the points of all arrows that lead to
the end of the cylinder, sends these arrows to coCartesian edges.  On their starts it preserves
coCartesian edges.

## Main results

* `InfinityCat.coCartesianArrowsOver.isCoCartesianEdge_extended`
* `InfinityCat.coCartesianArrowsOver.isCoCartesianEdge_extended_start`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open LanglandsTheory.Hecke (verticalEdge product_triangle_faces σ_δ_verticalEdge)

noncomputable section

namespace InfinityCat.coCartesianArrowsOver

/-- In a family of coCartesian edges the edge of starts is coCartesian if the edge of ends is and
the last edge of the family lies over a degenerate edge. -/
theorem isCoCartesianEdge_start_of_finish {S Y Z : SSet.{u}} [Quasicategory S] {q : Y ⟶ S}
    (hq : IsCoCartesianFibration q) (F : Δ[1] ⊗ Z ⟶ Y) (z : Z _⦋1⦌)
    (hF : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ F)))
    {s : S _⦋0⦌} (hs : q.app _ (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (Z.δ 0 z)) ≫ F)) =
      S.σ 0 s)
    (h : IsCoCartesianEdge q
      ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ F).app _ z)) :
    IsCoCartesianEdge q
      ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ F).app _ z) := by
  have hv (x : Z _⦋0⦌) : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ F) =
      F.app _ (verticalEdge, Z.σ 0 x) :=
    congrArg (F.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (yonedaEquiv_const_edge x))
  obtain ⟨⟨a₂, a₁, a₀⟩, ⟨b₂, b₁, b₀⟩⟩ :=
    product_triangle_faces (verticalEdge : (Δ[1] : SSet.{u}) _⦋1⦌) z
  rw [σ_δ_verticalEdge.2] at a₀
  rw [σ_δ_verticalEdge.1] at b₂
  -- the diagonal is coCartesian
  have hd : IsCoCartesianEdge q (F.app _ (verticalEdge, z)) := by
    refine (congrArg (IsCoCartesianEdge q) ((δ_naturality_apply F 1 _).symm.trans
      (congrArg _ a₁))).mp (Straightening.isCoCartesianEdge_long hq _ ?_ ?_)
    · exact (congrArg (IsCoCartesianEdge q) ((δ_naturality_apply F 2 _).symm.trans
        ((congrArg _ a₂).trans (hv _).symm))).mpr (hF _)
    · exact (congrArg (IsCoCartesianEdge q) ((δ_naturality_apply F 0 _).symm.trans
        (congrArg _ a₀))).mpr h
  have e₀ := (δ_naturality_apply F 0 _).symm.trans ((congrArg _ b₀).trans (hv _).symm)
  refine (congrArg (IsCoCartesianEdge q) ((δ_naturality_apply F 2 _).symm.trans
    (congrArg _ b₂))).mp (Straightening.isCoCartesianEdge_first_of_quasicategory hq.1 _ (s := s)
      ((congrArg _ e₀).trans hs) ((congrArg (IsCoCartesianEdge q) e₀).mpr (hF _)) ?_)
  exact (congrArg (IsCoCartesianEdge q) ((δ_naturality_apply F 1 _).symm.trans
    (congrArg _ b₁))).mpr hd

section

variable {X S W : SSet.{u}} {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}
  {h : Δ[1] ⊗ coCartesianArrowsOver p g ⟶ toEnd p g}

/-- The arrows that lead to the end and start at the level `0` are the coCartesian arrows. -/
theorem exists_shift_zero_eq (hp : IsCoCartesianFibration p)
    (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g) {n : ℕ} (x : toEnd p g _⦋n⦌)
    (hx : (toEndLevel p g).app _ x =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : toEnd p g ⟶ Δ[1]).app _ x) :
    ∃ t, (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h).app _ t = x := by
  obtain ⟨t, ht⟩ := exists_of_toEnd hp (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx))
  refine ⟨SSet.yonedaEquiv t, ?_⟩
  rw [← SSet.yonedaEquiv_comp, ← Equiv.eq_symm_apply]
  refine hom_ext_toEnd ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, shift_zero_toEndPoint hh, ht]

end

section

variable {D : Type u} [Category.{0} D] {X Y W K : SSet.{u}} {p : X ⟶ nerve D} {p' : Y ⟶ nerve D}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)} {ψ : last p g ⟶ last p' g}
  {h : Δ[1] ⊗ coCartesianArrowsOver p g ⟶ toEnd p g}
  {a : coCartesianArrowsOver p g ⊗ K ⟶ coCartesianArrowsOver p' g} {F : Δ[1] ⊗ (toEnd p g ⊗ K) ⟶ Y}

/-- An extended family consists of coCartesian edges. -/
theorem isCoCartesianEdge_extended (hp : IsCoCartesianFibration p) (hp' : IsCoCartesianFibration p')
    (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g)
    (hF : ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ fst _ _ ≫ toEndPoint p g) F)
    (hFa : Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ▷ K ≫ F =
      uncurry (a ≫ arrow p' g)) (x : (toEnd p g ⊗ K : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge p' (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ F)) := by
  obtain ⟨x, k⟩ := x
  obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective ((toEndLevel p g).app _ x)
  fin_cases j
  · obtain ⟨t, rfl⟩ := exists_shift_zero_eq hp hh x (hj.symm.trans (const_app_vertex _ _).symm)
    have h₁ := ihomEdge_app (a ≫ arrow p' g)
      (show (coCartesianArrowsOver p g ⊗ K : SSet.{u}) _⦋0⦌ from (t, k))
    rw [← hFa, lift_whiskerLeft_assoc, const_comp] at h₁
    exact (congrArg (IsCoCartesianEdge p') h₁).mp (isCoCartesianEdge_arrow (a.app _ (t, k)))
  · obtain ⟨l, w, hl, -, ⟨I⟩⟩ := exists_invertible_of_level hp x hj.symm
    have h₁ := hF.comp_eq_of_last (k := lift (𝟙 Δ[1]) (SSet.const
      (show (toEnd p g ⊗ K : SSet.{u}) _⦋0⦌ from (x, k)))) (l := l) hl.symm
    exact (congrArg (fun χ => IsCoCartesianEdge p' (SSet.yonedaEquiv χ)) h₁).mpr
      (isCoCartesianEdge_of_isInvertibleEdge hp'.1 ((Edge.mk' (SSet.yonedaEquiv l)).map
        (ψ ≫ pullback.fst _ _)) ⟨(I.map _).ofEq rfl⟩)

/-- The starts of an extended family preserve coCartesian edges. -/
theorem isCoCartesianEdge_extended_start [Quasicategory W] (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p')
    (hψ : ∀ e, IsCoCartesianEdge (pullback.snd p (g ≫ arrowEnd _ 1)) e →
      IsCoCartesianEdge (pullback.snd p' (g ≫ arrowEnd _ 1)) (ψ.app _ e))
    (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g)
    (hF : ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ fst _ _ ≫ toEndPoint p g) F)
    (hFa : Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ▷ K ≫ F =
      uncurry (a ≫ arrow p' g)) {x : toEnd p g _⦋1⦌}
    (hx : IsCoCartesianEdge (pullback.snd p (uncurry g)) ((start _ _).app _ x)) {k : K _⦋0⦌}
    (hk : PreservesArrows p p' g (lift (𝟙 _) (SSet.const k) ≫ a)) :
    IsCoCartesianEdge p' ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F).app _
      (x, K.σ 0 k)) := by
  obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective
    ((toEndLevel p g).app _ ((toEnd p g).δ 0 x))
  fin_cases j
  · have hl := congrArg (fun t => (stdSimplex.objEquiv t).toOrderHom 0)
      (hj.trans (δ_naturality_apply (toEndLevel p g) 0 x))
    obtain ⟨t, rfl⟩ := exists_shift_zero_eq hp hh x (Straightening.eq_ι₀_snd x hl.symm)
    have h₁ : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ≫ start _ _ ≫
        pullback.fst _ _ = start p g := by
      rw [← Category.assoc, ← lift_const_toEndPoint, shift_zero_toEndPoint hh, Category.assoc,
        lift_zero_evaluation_fst]
    have h₂ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ▷ K ≫ F =
          a ≫ start p' g := by
      rw [hFa, lift_const_uncurry, Category.assoc]
    rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (IsPullback.of_hasPullback p (uncurry g))] at hx
    have ht := isCoCartesianEdge_proj_of_start hp (g := g) (e := t)
      ((congrArg (IsCoCartesianEdge p) (congrArg (fun χ => χ.app _ t) h₁)).mp hx)
    have ha := (isCoCartesianEdge_proj_iff hp' _).1 (hk t ht)
    refine (congrArg (IsCoCartesianEdge p')
      (congrArg (fun χ => χ.app _ (t, K.σ 0 k)) h₂)).mpr ?_
    exact (congrArg (fun z => IsCoCartesianEdge p' ((a ≫ start p' g).app _ z))
      (lift_id_const_app_one k t)).mp ha
  · have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
    have := quasicategory_tensorObj (Δ[1] : SSet.{u}) W
    obtain ⟨l, w, hl, hlw, -⟩ := exists_invertible_of_level hp ((toEnd p g).δ 0 x) hj.symm
    refine isCoCartesianEdge_start_of_finish hp' F _ (isCoCartesianEdge_extended hp hp' hh hF hFa)
      (s := (g ≫ arrowEnd _ 1).app _ w) ?_ ?_
    · have h₁ := congrArg (fun χ => SSet.yonedaEquiv (χ ≫ pullback.fst _ _ ≫ p)) hl
      simp only [Category.assoc, lastInclusion, pullback.lift_fst_assoc] at h₁
      rw [pullback.condition, ← Category.assoc, hlw, const_comp, yonedaEquiv_const_edge] at h₁
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hF.comp_eq, h₁]
      rfl
    · obtain ⟨l', hl'⟩ := exists_toEnd_finish (fst (toEnd p g) K)
      have h₁ := hF.comp_eq_of_last hl'.symm
      rw [h₁]
      refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp'
        (IsPullback.of_hasPullback p' (g ≫ arrowEnd _ 1)) (ψ.app _ (l'.app _ (x, K.σ 0 k)))).2
          (hψ _ (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_))
      have hE := hp.of_isPullback (IsPullback.of_hasPullback p (uncurry g))
      have h₂ := isCoCartesianEdge_finish hE hx
      rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
        (IsPullback.of_hasPullback p (uncurry g))] at h₂
      rw [lift_const_toEndPoint] at hl'
      have h₃ := congrArg (· ≫ pullback.fst _ _) hl'
      simp only [lastInclusion, Category.assoc, pullback.lift_fst] at h₃
      refine (congrArg (IsCoCartesianEdge p) (congrArg (fun χ => χ.app _ (x, K.σ 0 k)) h₃)).mpr ?_
      exact h₂

end

end InfinityCat.coCartesianArrowsOver
