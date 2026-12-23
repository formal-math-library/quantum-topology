import Canon.Lemmas.FusionFieldTheory.Powers.HoPullbackFibration
import Canon.Lemmas.HigherCat.ConnectedFibreProduct

/-!
# Connected loops of fibres

The loops of a fibre of a Kan fibration are the fibre of the induced map of loops over the
constant loop.  They are connected when the loops of the base have connected loops at the
constant one and every loop of the total complex over a null-homotopic one is null-homotopic.

## Main results

* `HigherCat.isPullback_pathsMap`: loops of a fibre as a fibre of loops.
* `HigherCat.subsingleton_π₀_loops_fibre`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {F E C : SSet.{u}}

/-- **Loops of a fibre.** Maps into the paths of a fibre product are pairs of maps into paths. -/
theorem isPullback_pathsMap {i : F ⟶ E} {t : F ⟶ (Δ[0] : SSet.{u})} {p : E ⟶ C} {c : Δ[0] ⟶ C}
    (sq : IsPullback i t p c) {z z' : Δ[0] ⟶ F} {x x' : Δ[0] ⟶ E} (hx : z ≫ i = x)
    (hx' : z' ≫ i = x') (hc : x ≫ p = c) (hc' : x' ≫ p = c) :
    IsPullback (hoPullback.map (f := z) (g := z') (f' := x) (g' := x') (𝟙 _) (𝟙 _) i
        (hx.trans (Category.id_comp x).symm) (hx'.trans (Category.id_comp x').symm))
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (hoPullback.map (f := x) (g := x') (f' := c) (g' := c) (𝟙 _) (𝟙 _) p
        (hc.trans (Category.id_comp c).symm) (hc'.trans (Category.id_comp c).symm))
      (hoPullback.mk (𝟙 _) (𝟙 _) (c ≫ pathSpace.const C)
        (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp])) := by
  have sqI := sq.map (ihom (Δ[1] : SSet.{u}))
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => hoPullback.mk
    (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _)
    (sqI.lift (s.fst ≫ hoPullback.path x x')
      (s.snd ≫ pathSpace.const (Δ[0] : SSet.{u})) ?_) ?_ ?_) ?_ ?_ ?_⟩⟩
  · refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp only [Category.assoc, hoPullback.map_path, hoPullback.mk_path, hoPullback.map_path_assoc]
    rw [← Functor.map_comp, sq.w, Functor.map_comp, ← pathSpace.const_map]
    simp only [← Category.assoc]
    exact congrArg (· ≫ _) (uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  · have e := congrArg (fun f => f ≫ hoPullback.path c c) s.condition
    simp only [Category.assoc, hoPullback.map_path, hoPullback.mk_path] at e
    simp only [Category.assoc, e, pathSpace.const_map]
  · refine sq.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, hx, ← pathSpace.map_ev, sqI.lift_fst_assoc,
      ← hoPullback.condition₀]
    simp only [← Category.assoc]
    exact congrArg (· ≫ x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · refine sq.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, hx', ← pathSpace.map_ev, sqI.lift_fst_assoc,
      ← hoPullback.condition₁]
    simp only [← Category.assoc]
    exact congrArg (· ≫ x') (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · intro s
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp only [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, sqI.lift_fst]
  · intro s
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro s m h₁ h₂
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (sqI.hom_ext ?_ ?_)
    · rw [hoPullback.mk_path, sqI.lift_fst, ← h₁]
      simp only [Category.assoc, hoPullback.map_path]
    · exact uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Over a point, the second factor of a point of a homotopy fibre product lies in the component of
the point. -/
theorem mapπ₀_snd_eq {X Y : SSet.{u}} [SSet.KanComplex Y] (ℓ : Δ[0] ⟶ Y) (q : X ⟶ Y)
    (v : (hoPullback ℓ q) _⦋0⦌) :
    SSet.mapπ₀ q (SSet.π₀.mk ((hoPullback.snd ℓ q).app _ v)) = SSet.π₀.mk (SSet.yonedaEquiv ℓ) := by
  let V : Δ[0] ⟶ hoPullback ℓ q := SSet.const v
  let W : Δ[0] ⟶ hoPullback ℓ (V ≫ hoPullback.snd ℓ q ≫ q) := hoPullback.mk (𝟙 _) (𝟙 _)
    (V ≫ hoPullback.path ℓ q)
    (by rw [Category.assoc, ← hoPullback.condition₀, ← Category.assoc]
        exact congrArg (· ≫ ℓ) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    (by rw [Category.assoc, ← hoPullback.condition₁, Category.id_comp])
  have h := π₀_mk_eq_of_hoPullback (SSet.yonedaEquiv W)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  exact h.symm

/-- **Connected loops of fibres.** The loops at a point of a fibre of a Kan fibration are connected
when the loops of the base have connected loops at the constant one and all loops of the total
complex whose images are null-homotopic have one component. -/
theorem subsingleton_π₀_loops_fibre [SSet.KanComplex F] [SSet.KanComplex E] [SSet.KanComplex C]
    {i : F ⟶ E} {t : F ⟶ (Δ[0] : SSet.{u})} {p : E ⟶ C} [Fibration p] {c : Δ[0] ⟶ C}
    (sq : IsPullback i t p c) {z : Δ[0] ⟶ F} {x : Δ[0] ⟶ E} (hx : z ≫ i = x) (hc : x ≫ p = c)
    (ℓ : Δ[0] ⟶ hoPullback c c) (hℓ : ℓ ≫ hoPullback.path c c = c ≫ pathSpace.const C)
    (hC : Subsingleton (SSet.π₀ (hoPullback ℓ ℓ)))
    (hker : ∀ v v' : (hoPullback x x) _⦋0⦌,
      SSet.mapπ₀ (hoPullback.map (f := x) (g := x) (f' := c) (g' := c) (𝟙 _) (𝟙 _) p
        (hc.trans (Category.id_comp c).symm) (hc.trans (Category.id_comp c).symm))
          (SSet.π₀.mk v) = SSet.π₀.mk (SSet.yonedaEquiv ℓ) →
      SSet.mapπ₀ (hoPullback.map (f := x) (g := x) (f' := c) (g' := c) (𝟙 _) (𝟙 _) p
        (hc.trans (Category.id_comp c).symm) (hc.trans (Category.id_comp c).symm))
          (SSet.π₀.mk v') = SSet.π₀.mk (SSet.yonedaEquiv ℓ) →
      SSet.π₀.mk v = SSet.π₀.mk v') :
    Subsingleton (SSet.π₀ (hoPullback z z)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback z z
  have := kanComplex_hoPullback x x
  have := kanComplex_hoPullback c c
  have hfib := FusionFieldTheory.fibration_hoPullback_map (f := x) (g := x) (f' := c) (g' := c) (𝟙 Δ[0]) (𝟙 Δ[0]) p
    (hc.trans (Category.id_comp c).symm) (hc.trans (Category.id_comp c).symm)
  obtain rfl : ℓ = hoPullback.mk (𝟙 _) (𝟙 _) (c ≫ pathSpace.const C)
      (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp]) :=
    hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (hℓ.trans (hoPullback.mk_path _ _ _ _ _).symm)
  have w := isWeakEquivalence_hoPullback_lift_of_isPullback (isPullback_pathsMap sq hx hx hc hc)
  have := subsingleton_π₀_stdSimplex_zero.{u}
  refine @Function.Injective.subsingleton _ _ _ w.bijective_mapπ₀.1
    (subsingleton_π₀_hoPullback_of_snd _ _ (fun v v' => hker _ _ ?_ ?_) fun y => ?_)
  · exact mapπ₀_snd_eq _ _ v
  · exact mapπ₀_snd_eq _ _ v'
  · rw [SSet.stdSimplex.isTerminalObj₀.hom_ext y (𝟙 _), Category.id_comp]
    exact hC

end HigherCat
