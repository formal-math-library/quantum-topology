import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Finish
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.Families

/-!
# Transformations of families of coCartesian arrows with given ends

Let `ψ` be a map between the ends of the cylinders of two coCartesian fibrations `X` and `Y`.  For a
family of coCartesian arrows of `X`, a transformation of the arrows of `Y` with ends given by `ψ` is
an equivalence over these ends as soon as it is invertible at their starts.

## Main results

* `InfinityCat.coCartesianArrowsOver.extendsLast_of_target`: the points of such a family.
* `InfinityCat.coCartesianArrowsOver.exists_equivalence_of_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat.coCartesianArrowsOver

variable {X Y S W K : SSet.{u}} {p : X ⟶ S} {p' : Y ⟶ S}
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S} {ψ : last p g ⟶ last p' g}

/-- The ends of the coCartesian arrows form an inner fibration. -/
theorem innerFibration_target (hp : IsCoCartesianFibration p) : InnerFibration (target p g) :=
  innerFibration_of_isPullback hp.1 (IsPullback.of_hasPullback _ _) (target_fst _ _)
    (target_snd _ _)

/-- The last points of the coCartesian arrows are their ends. -/
theorem lift_one_evaluation : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
    evaluation p g = target p g ≫ lastInclusion p g := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, evaluation_fst, lastInclusion_fst, target_fst,
      lift_const_uncurry]
  · rw [Category.assoc, Category.assoc, evaluation_snd, lastInclusion_snd, ← Category.assoc,
      target_snd, lift_whiskerLeft, Category.id_comp, comp_lift, comp_const, Category.comp_id]

/-- The arrows lie over the parameters of their ends. -/
theorem proj_eq_of_target (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    {t : K ⟶ coCartesianArrowsOver p g} {a : K ⟶ coCartesianArrowsOver p' g}
    (h : a ≫ target p' g = t ≫ target p g ≫ ψ) : a ≫ proj p' g = t ≫ proj p g := by
  rw [← target_snd, ← Category.assoc, h, Category.assoc, Category.assoc, hψ, target_snd]

/-- The points of a family of coCartesian arrows with ends given by `ψ`. -/
theorem extendsLast_of_target (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    {t : K ⟶ coCartesianArrowsOver p g} {a : K ⟶ coCartesianArrowsOver p' g}
    (h : a ≫ target p' g = t ≫ target p g ≫ ψ) :
    ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ t ≫ evaluation p g)
      (uncurry (a ≫ arrow p' g)) where
  comp_eq := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, arrow_map, ← Category.assoc,
      proj_eq_of_target hψ h, MonoidalClosed.uncurry_natural_left, pullback.condition,
      Category.assoc, evaluation_snd_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  app_eq {d} x l hx := by
    obtain ⟨s, k⟩ := x
    have hs : s = (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app d k := by
      have h₁ := congrArg ((pullback.snd p (uncurry g) ≫ fst _ _).app d) hx
      have h₂ : evaluation p g ≫ pullback.snd _ _ ≫ fst _ _ = fst _ _ := by
        rw [evaluation_snd_assoc, whiskerLeft_fst]
      exact ((congrArg (fun φ => φ.app d (s, t.app d k)) h₂).symm.trans h₁).trans
        (congrArg (fun φ => φ.app d l) lastInclusion_level)
    subst hs
    have hl : (t ≫ target p g).app d k = l :=
      CategoryTheory.injective_of_mono ((lastInclusion p g).app d)
        ((congrArg (fun φ => φ.app d (t.app d k)) lift_one_evaluation).symm.trans hx)
    have ha : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ uncurry (a ≫ arrow p' g) =
        (t ≫ target p g) ≫ ψ ≫ pullback.fst _ _ := by
      rw [lift_const_uncurry]
      simpa only [Category.assoc, target_fst] using congrArg (· ≫ pullback.fst _ _) h
    rw [← hl]
    exact congrArg (fun φ => φ.app d k) ha

/-- A family of coCartesian edges that is given by `ψ` at the end is a family of coCartesian arrows
with ends given by `ψ`. -/
theorem exists_of_extendsLast (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    (t : K ⟶ coCartesianArrowsOver p g) {l : Δ[1] ⊗ K ⟶ Y}
    (hl : ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ t ≫ evaluation p g) l)
    (hco : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p' (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l))) :
    ∃ a : K ⟶ coCartesianArrowsOver p' g, uncurry (a ≫ arrow p' g) = l ∧
      a ≫ target p' g = t ≫ target p g ≫ ψ := by
  obtain ⟨a, ha, hal⟩ := exists_lift (p := p') (g := g) (t ≫ proj p g) l (by
    rw [hl.comp_eq, pullback.condition, Category.assoc, evaluation_snd_assoc,
      Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]) hco
  refine ⟨a, by rw [hal, MonoidalClosed.uncurry_curry], pullback.hom_ext ?_ ?_⟩
  · have h₁ := hl.comp_eq_of_last (k := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _))
      (l := t ≫ target p g) (by
        rw [Category.assoc, ← lift_one_evaluation, lift_whiskerLeft_assoc, Category.id_comp,
          comp_lift_assoc, comp_const, Category.comp_id])
    rw [Category.assoc, target_fst, ← Category.assoc, hal, curry_arrowEnd, h₁]
    simp only [Category.assoc]
  · rw [Category.assoc, target_snd, ha]
    simp only [Category.assoc, hψ, target_snd]

/-- **Transformations with constant ends.**  A transformation of families of coCartesian arrows with
ends given by `ψ` is an equivalence over the ends if it is invertible at the starts. -/
theorem exists_equivalence_of_transformation [Quasicategory S] [Quasicategory W]
    (hp' : IsCoCartesianFibration p') (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    {t : K ⟶ coCartesianArrowsOver p g} {a : K ⟶ coCartesianArrowsOver p' g}
    (h : a ≫ target p' g = t ≫ target p g ≫ ψ) {N : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ Y}
    (hN : ExtendsLast p' (ψ ≫ pullback.fst _ _) (Δ[1] ◁ (fst _ _ ≫ t) ≫ evaluation p g) N)
    (h₀ : Δ[1] ◁ ι₀ ≫ N = uncurry (a ≫ arrow p' g))
    (hi : IsInvertibleTransformation
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (K ⊗ Δ[1])) ≫ N)) :
    ∃ b : K ⟶ coCartesianArrowsOver p' g, uncurry (b ≫ arrow p' g) = Δ[1] ◁ ι₁ ≫ N ∧
      AreNaturallyEquivalentOver (target p' g) a b := by
  have hNp : N ≫ p' = uncurry ((fst _ _ ≫ a ≫ proj p' g) ≫ g) := by
    rw [hN.comp_eq, pullback.condition, Category.assoc, evaluation_snd_assoc,
      proj_eq_of_target hψ h, MonoidalClosed.uncurry_natural_left]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hstart : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (K ⊗ Δ[1])) ≫ N) ≫ p' =
      fst _ _ ≫ (a ≫ proj p' g) ≫ g ≫ arrowEnd S 0 := by
    rw [Category.assoc, hNp, lift_const_uncurry]
    simp only [Category.assoc]
  have hs (k : K _⦋0⦌) : IsCoCartesianEdge p' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (K ⊗ Δ[1])) ≫ N)) :=
    Straightening.isCoCartesianEdge_of_vertical_invertible hp' _ (hi k)
      (s := ((a ≫ proj p' g) ≫ g ≫ arrowEnd S 0).app _ k) (by
        rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, hstart]
        exact component_fst_comp _ _)
  -- the components are coCartesian
  obtain ⟨Θ, hΘN, hΘ⟩ := exists_of_extendsLast hψ _ hN (fun ⟨k, v⟩ => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hH := Straightening.isCoCartesianEdge_iff_of_verticalHomotopy hp'
      (lift (fst _ _) (lift (SSet.const k) (snd _ _)) ≫ N : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Y)
      (lift (𝟙 Δ[1]) (SSet.const k) ≫ uncurry ((a ≫ proj p' g) ≫ g)) (by
        rw [Category.assoc, hNp, Category.assoc (fst K Δ[1]), MonoidalClosed.uncurry_natural_left]
        rfl) (fun v => by
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        fin_cases i
        · exact hs k
        · have hend : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (K ⊗ Δ[1])) ≫ N =
              (fst _ _ ≫ t ≫ target p g) ≫ ψ ≫ pullback.fst _ _ := hN.comp_eq_of_last (by
            rw [lift_whiskerLeft_assoc, Category.id_comp, Category.assoc, Category.assoc,
              ← lift_one_evaluation, comp_lift_assoc, comp_const, Category.comp_id,
              comp_lift_assoc, comp_const])
          refine (congrArg (fun φ => IsCoCartesianEdge p' (SSet.yonedaEquiv φ))
            (congrArg (lift (SSet.const k) (𝟙 Δ[1]) ≫ ·) hend)).mpr ?_
          rw [Category.assoc (fst _ _), lift_fst_assoc, const_comp, yonedaEquiv_const_edge]
          exact Straightening.isCoCartesianEdge_degenerateEdge hp' _) (SSet.yonedaEquiv (𝟙 Δ[1]))
    have h₀' : IsCoCartesianEdge p' (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const
        (show (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌ from (k, stdSimplex.obj₀Equiv.symm 0))) ≫ N)) := by
      have := isCoCartesianEdge_arrow (a.app _ k)
      rw [← NatTrans.comp_app_apply, ihomEdge_app, ← h₀] at this
      exact this
    fin_cases j
    · exact h₀'
    · exact hH.1 h₀')
  have hΘN' (j : Fin 2) : uncurry ((lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Θ) ≫
      arrow p' g) = Δ[1] ◁ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ N := by
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hΘN]
  have hΘp : Θ ≫ proj p' g = fst _ _ ≫ a ≫ proj p' g := by
    rw [proj_eq_of_target hψ hΘ, proj_eq_of_target hψ h, Category.assoc]
  have := innerFibration_target (g := g) hp'
  refine ⟨ι₁ ≫ Θ, hΘN' 1, areNaturallyEquivalentOver_of_transformation Θ
    (hom_ext (by rw [Category.assoc, hΘp, ι₀_fst_assoc]) ((hΘN' 0).trans h₀)) rfl
    (by rw [hΘ, h, Category.assoc]) fun k => ?_⟩
  have hst : Θ ≫ start p' g =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (K ⊗ Δ[1])) ≫ N := by
    rw [← hΘN, lift_const_uncurry, Category.assoc]
  have hP := (isCoCartesianFibration_proj (g := g) hp').1
  obtain ⟨I⟩ := (isCoCartesianEdge_proj_of_start hp' (g := g)
    (e := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Θ)) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hst]
      exact hs k)).invStruct_of_degenerate (s := (a ≫ proj p' g).app _ k) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hΘp]
      exact component_fst_comp _ _)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat.coCartesianArrowsOver
