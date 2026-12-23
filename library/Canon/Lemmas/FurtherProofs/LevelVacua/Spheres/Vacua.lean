/-
The vacua of a sphere with one or two marked points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Spheres.Vacua
import Canon.Lemmas.FurtherProofs.LevelVacua.GenusZero.OnePoint
import Canon.Lemmas.FurtherProofs.LevelVacua.GenusZero.TwoPoint
import Canon.Lemmas.FurtherProofs.LevelVacua.Pointed
import Canon.Lemmas.FurtherProofs.LevelVacua.PointedPropagation

/-!
# The vacua of spheres with one or two marked points

On a connected surface of genus zero the vacua of a pointed curve with one marked point form a
line when its weight is zero and vanish otherwise; with two marked points they form a line when
the weights are dual and vanish otherwise.  Further points do not matter, by propagation.

## Main results

* `LevelVacua.finrank_vacua_markedSphere_one`: one marked point on the sphere.
* `LevelVacua.finrank_vacua_markedSphere_two`: two marked points on the sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open BordismB CFT Function Module
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)

namespace LevelVacua

variable (D : LevelData)

variable {S : MarkedSurface} {m : ℕ}

/-- On a connected surface with a marked point the vacua of a pointed curve have the dimension of
those at the marked points alone. -/
theorem finrank_vacua_eq_keepPoints (c : PointedCurve S m) (l : S.points → D.Label)
    [ConnectedSpace c.complexStructure.Curve] (p : S.points) :
    finrank ℂ (vacua D c l) = finrank ℂ (vacua D
      (c.keepPoints ⟨Fin.elim0, fun k => k.elim0⟩ fun x => ⟨Sum.inl p,
        (PreconnectedSpace.connectedComponent_eq_univ (X := c.complexStructure.Curve) x).symm ▸
          Set.mem_univ _⟩) l) :=
  (exists_vacua_equiv_isPropagation D (c.isExtension_keepPoints _ _) (l := l)).choose.finrank_eq

/-- **One marked point in genus zero.**  The vacua form a line when its weight is zero and vanish
otherwise. -/
theorem finrank_vacua_of_points_unique (c : PointedCurve S m) (l : S.points → D.Label)
    [ConnectedSpace c.complexStructure.Curve] (h : Surface.IsOfType c.complexStructure.Curve 0 0 0)
    (p : S.points) (hp : ∀ z : S.points, z = p) :
    (l p = LabelSet.one → finrank ℂ (vacua D c l) = 1) ∧
      (l p ≠ LabelSet.one → finrank ℂ (vacua D c l) = 0) := by
  rw [finrank_vacua_eq_keepPoints D c l p]
  generalize hc : c.keepPoints _ _ = c₀
  have : ConnectedSpace c₀.complexStructure.Curve := by subst hc; assumption
  have hX : RiemannSurface.holomorphicOneForms c₀.complexStructure.Curve = ⊥ := by
    subst hc
    exact c.complexStructure.holomorphicOneForms_eq_bot_of_isOfType h
  let : Unique (PointIndex S 0) :=
    { default := Sum.inl p
      uniq := fun
        | Sum.inl z => congrArg Sum.inl (hp z)
        | Sum.inr k => k.elim0 }
  rw [vacua_eq_conformalBlocks D c₀ l]
  let := Classical.decEq (PointIndex S 0)
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · obtain ⟨e, -⟩ := exists_equiv_of_unique D hX c₀.insertion (pointWeight D l)
      (congrArg Subtype.val h0)
    rw [e.finrank_eq, finrank_self]
  · rw [eq_bot_of_unique D hX c₀.insertion (pointWeight D l) fun h => hne (Subtype.ext h),
      finrank_bot]

/-- **Two marked points in genus zero.**  The vacua form a line when the weights are dual and
vanish otherwise. -/
theorem finrank_vacua_of_points_two (c : PointedCurve S m) (l : S.points → D.Label)
    [ConnectedSpace c.complexStructure.Curve] (h : Surface.IsOfType c.complexStructure.Curve 0 0 0)
    (p q : S.points) (hpq : p ≠ q) (hp : ∀ z : S.points, z = p ∨ z = q) :
    (l p = LabelSet.dual (l q) → finrank ℂ (vacua D c l) = 1) ∧
      (l p ≠ LabelSet.dual (l q) → finrank ℂ (vacua D c l) = 0) := by
  rw [finrank_vacua_eq_keepPoints D c l p]
  generalize hc : c.keepPoints _ _ = c₀
  have : ConnectedSpace c₀.complexStructure.Curve := by subst hc; assumption
  have hX : RiemannSurface.holomorphicOneForms c₀.complexStructure.Curve = ⊥ := by
    subst hc
    exact c.complexStructure.holomorphicOneForms_eq_bot_of_isOfType h
  let f : Option Unit → PointIndex S 0 := fun o => o.elim (Sum.inl p) fun _ => Sum.inl q
  have hf : Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (_ | _) (_ | _) h' <;> simp_all [f]
    · rintro (z | k)
      · rcases hp z with rfl | rfl
        exacts [⟨none, rfl⟩, ⟨some (), rfl⟩]
      · exact k.elim0
  let e := Equiv.ofBijective f hf
  have : Nonempty (PointIndex S 0) := ⟨Sum.inl p⟩
  let := Classical.decEq (PointIndex S 0)
  rw [vacua_eq_conformalBlocks D c₀ l]
  obtain ⟨E, -⟩ := exists_conformalBlocks_equiv_reindex (fun i => D.rep (pointWeight D l i)) e
    c₀.insertion
  rw [← E.finrank_eq]
  refine ⟨fun heq => ?_, fun hne => ?_⟩
  · obtain ⟨E'⟩ := nonempty_equiv_of_two D hX (c₀.insertion.reindex e)
      (fun k => pointWeight D l (e k)) heq
    rw [E'.finrank_eq, finrank_self]
  · rw [eq_bot_of_two D hX (c₀.insertion.reindex e)
      (fun k => pointWeight D l (e k)) hne, finrank_bot]

variable {P : Finset (BordismB.ClosedOrientedManifold.sphere 2).carrier}
  {r : ∀ x : P, Module.RaySpace
    (TangentSpace (𝓡 2) (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier))}

/-- **MF4 for the vacua.**  On the sphere with one marked point the vacua form a line for the
trivial label and vanish for the others. -/
theorem finrank_vacua_markedSphere_one (l : P → D.Label) (x : P) (hx : ∀ z : P, z = x)
    (c : PointedCurve (MarkedSurface.markedSphere P r) m) :
    (l x = LabelSet.one → finrank ℂ (vacua D c l) = 1) ∧
      (l x ≠ LabelSet.one → finrank ℂ (vacua D c l) = 0) :=
  have := connectedSpace_markedSphere c
  finrank_vacua_of_points_unique D c l (isOfType_markedSphere c) x hx

/-- **MF5 for the vacua.**  On the sphere with two marked points the vacua form a line for dual
labels and vanish otherwise. -/
theorem finrank_vacua_markedSphere_two (l : P → D.Label) (x y : P) (hxy : x ≠ y)
    (h : ∀ z : P, z = x ∨ z = y) (c : PointedCurve (MarkedSurface.markedSphere P r) m) :
    (l x = LabelSet.dual (l y) → finrank ℂ (vacua D c l) = 1) ∧
      (l x ≠ LabelSet.dual (l y) → finrank ℂ (vacua D c l) = 0) :=
  have := connectedSpace_markedSphere c
  finrank_vacua_of_points_two D c l (isOfType_markedSphere c) x y hxy h

end LevelVacua

end
