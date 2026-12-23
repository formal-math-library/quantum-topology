import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgePushout
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.PointedPullback

/-!
# Base points along a square

The square contracts onto its corner `(0, 0)`, which is therefore left anodyne, and the objects
under a terminal object form a left fibration over the quasicategory.  So a base point of the
value of a square at `(0, 0)` extends to base points of the whole square.  The square of pointed
objects is a pullback square when the given one is, and a corner of it is a zero object when the
corner below it is terminal (Lurie, *Higher algebra*, Remark 1.4.2.24).

## Main results

* `InfinityCat.leftAnodyne_squareCorner`: the corner `(0, 0)` is left anodyne in the square.
* `InfinityCat.exists_pointedSquare_lift`: base points extend along a square.
* `InfinityCat.exists_pointedSquare_of_isPullbackSquare`: the lift of a loop square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- The corner `(0, 0)` is left anodyne in the square. -/
theorem leftAnodyne_squareCorner :
    leftAnodyne
      (SSet.const (unitSquareVertex 0 0) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
  have : Mono (SSet.const (unitSquareVertex 0 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  let H : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ minMap) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minMap)
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _) H (fst _ _) ?_ ?_ ?_
  · ext d a <;> exact SSet.stdSimplex.ext _ _ fun l => min_eq_right (Fin.zero_le _)
  · ext d a <;> exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last _)
  · ext d a <;> exact (SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.zero_le _)).symm

variable {C : SSet.{u}}

/-- **A base point of the first corner of a square extends to base points of the square.** -/
theorem exists_pointedSquare_lift [Quasicategory C] (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (x : (pointedObjectCategory C : SSet.{u}) _⦋0⦌)
    (hx : (pointedObjectCategory.forget C).app _ x = s.app _ (unitSquareVertex 0 0)) :
    ∃ s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (pointedObjectCategory C : SSet.{u}),
      s' ≫ pointedObjectCategory.forget C = s ∧ s'.app _ (unitSquareVertex 0 0) = x := by
  let j : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := SSet.const (unitSquareVertex 0 0)
  let e : (Δ[1] : SSet.{u}) ⟶ C := homOfVertex x.1
  let t : C _⦋0⦌ := e.app _ (stdSimplex.obj₀Equiv.symm 0)
  have ht : IsHomTerminal C t := (mem_pointedObjectCategory_iff _).1 x.2
  have h₀ : ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ e = SSet.const t := by
    rw [← Category.assoc, ι₀_snd, SSet.const_comp]
  have h₁ : ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ e = j ≫ s := by
    rw [← Category.assoc, ι₁_snd, SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const ((evalAt_app_eq_homOfVertex_app x.1 _).symm.trans hx)
  have sq : CommSq (altSliceUnder.mk (snd (Δ[0] : SSet.{u}) Δ[1] ≫ e) h₀) j
      (altSlice.forget (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) s :=
    ⟨(altSliceUnder.mk_forget _ _).trans h₁⟩
  have := leftAnodyne_squareCorner _ (altSlice.leftFibrations_forget
    (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C))
  obtain ⟨G, hG, hGe⟩ := altSliceUnder.exists_mk_eq sq.lift
  have hG₁ : ι₁ ≫ G = s := by
    rw [← altSliceUnder.mk_forget G hG, hGe, sq.fac_right]
  let g := curry (lift (snd (Δ[1] : SSet.{u}) _) (fst _ _) ≫ G)
  have hg : ∀ k : (Δ[1] : SSet.{u}) _⦋0⦌,
      g ≫ evalAt C k = lift (𝟙 _) (SSet.const k) ≫ G := fun k => by
    rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
      show lift (SSet.const k) g = lift (SSet.const k) (𝟙 _) ≫ ((Δ[1] : SSet.{u}) ◁ g) by
        rw [lift_whiskerLeft, Category.id_comp],
      Category.assoc, whiskerLeft_curry_ihom_ev_app, ← Category.assoc, comp_lift, lift_fst,
      lift_snd]
  have hmem : ∀ z, g.app _ z ∈ {f : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ |
      IsHomTerminal C ((homOfVertex f).app _ (stdSimplex.obj₀Equiv.symm 0))} := fun z => by
    have h : (homOfVertex (g.app _ z)).app _ (stdSimplex.obj₀Equiv.symm 0) = t := by
      rw [← evalAt_app_eq_homOfVertex_app]
      exact (congrArg (fun φ : _ ⟶ C => φ.app _ z) ((hg _).trans hG)).trans (const_app_vertex t z)
    exact (congrArg (IsHomTerminal C) h).mpr ht
  refine ⟨Subcomplex.lift g (range_le_fullSubcomplex g hmem), ?_, Subtype.ext ?_⟩
  · refine Eq.trans ?_ ((hg (stdSimplex.obj₀Equiv.symm 1)).trans hG₁)
    rfl
  · change g.app _ (unitSquareVertex 0 0) = x.1
    have hG₀ : lift (SSet.const (unitSquareVertex 0 0)) (𝟙 Δ[1]) ≫ G = e := by
      have hl : altSliceUnder.mk (j ▷ Δ[1] ≫ G) (by rw [ι₀_comp_assoc, hG, SSet.comp_const]) =
          altSliceUnder.mk (snd (Δ[0] : SSet.{u}) Δ[1] ≫ e) h₀ := by
        rw [← altSliceUnder.comp_mk j G hG, hGe, sq.fac_left]
      have := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ altSliceUnder t =>
        altSliceUnder.edge (φ.app _ (stdSimplex.obj₀Equiv.symm 0))) hl
      simp only [altSliceUnder.edge_mk] at this
      rw [lift_whiskerRight_assoc, lift_snd_assoc, Category.id_comp, SSet.const_comp,
        const_app_vertex] at this
      exact this
    rw [← diagramVertex_homOfVertex_eq (g.app _ _), ← diagramVertex_homOfVertex_eq x.1]
    refine congrArg diagramVertex (Eq.trans ?_ hG₀)
    rw [homOfVertex, show SSet.yonedaEquiv.symm (g.app _ (unitSquareVertex 0 0)) = j ≫ g by
        rw [yonedaEquiv_symm_zero, SSet.const_comp],
      uncurry_natural_left, uncurry_curry, lift_whiskerLeft_assoc, ← Category.assoc, comp_lift,
      lift_snd, lift_fst, SSet.comp_const]

/-- A pullback square with terminal corners at `(1, 0)` and `(0, 1)` lifts, from a base point at
`(0, 0)`, to a pullback square of pointed objects with zero objects at these two corners. -/
theorem exists_pointedSquare_of_isPullbackSquare [Quasicategory C]
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hs : IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s))
    (h₁₀ : IsHomTerminal C (s.app _ (unitSquareVertex 1 0)))
    (h₀₁ : IsHomTerminal C (s.app _ (unitSquareVertex 0 1)))
    (x : (pointedObjectCategory C : SSet.{u}) _⦋0⦌)
    (hx : (pointedObjectCategory.forget C).app _ x = s.app _ (unitSquareVertex 0 0)) :
    ∃ s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (pointedObjectCategory C : SSet.{u}),
      IsPullbackSquare ((unitSquareTriangle 0 1).map s') ((unitSquareTriangle 1 0).map s') ∧
        IsZeroVertex _ (s'.app _ (unitSquareVertex 1 0)) ∧
        IsZeroVertex _ (s'.app _ (unitSquareVertex 0 1)) ∧
        s'.app _ (unitSquareVertex 0 0) = x ∧
        (pointedObjectCategory.forget C).app _ (s'.app _ (unitSquareVertex 1 1)) =
          s.app _ (unitSquareVertex 1 1) := by
  obtain ⟨s', hs', hs'₀⟩ := exists_pointedSquare_lift s x hx
  have : Quasicategory (pointedObjectCategory C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have hv : ∀ v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌,
      (pointedObjectCategory.forget C).app _ (s'.app _ v) = s.app _ v := fun v =>
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app _ v) hs'
  refine ⟨s', ?_, (isZeroVertex_pointedObject_iff _).2 ((congrArg (IsHomTerminal C) (hv _)).mpr h₁₀),
    (isZeroVertex_pointedObject_iff _).2 ((congrArg (IsHomTerminal C) (hv _)).mpr h₀₁), hs'₀,
    hv _⟩
  rw [isPullbackSquare_iff_isFinalCone]
  refine isFinalCone_pointedObject_of_forget ?_
  rw [Category.assoc, hs', hv]
  exact (isPullbackSquare_iff_isFinalCone s).1 hs

end InfinityCat

end
