/-
The levels of the closed four-manifold of a triangle of surgeries.
-/
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Refilling
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Circuit

/-!
# The levels of the closed four-manifold of a triangle of surgeries

The closed four-manifold of a tube in a 3-manifold `Y` has a function to the circle.  Over each of
three arcs of the circle it is the product of the arc with a filling of the exterior of the tube:
over the first arc with `Y`, over the two others with the manifolds of the triangle of surgeries.

## Main definitions

* `FurtherProofs.InstantonKnot.IsFilling`: the fillings of the exterior of a tube.
* `FurtherProofs.InstantonKnot.Circuit.levelMap`: the coordinates over an arc.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_level`: the products.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Manifold
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y Y' Y'' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [TopologicalSpace Y''] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'']
  {τ : Circle × ℂ → Y} {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'}

theorem iterate_turn_snd_ne_zero (k : ℕ) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    (turn^[k] q).2 ≠ 0 := by
  induction k with
  | zero => exact hq
  | succ k hk =>
    rw [Function.iterate_succ_apply']
    exact turn_snd_ne_zero_iff.2 hk

/-- By the partial map `ψ` the manifold `Y'` is the filling of the exterior of `τ` which comes after
`k` turns, with the solid torus `τ'`. -/
structure IsFilling (k : ℕ) (τ : Circle × ℂ → Y) (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞)
    (τ' : Circle × ℂ → Y') : Prop where
  right : IsTube τ'
  source_eq : ψ.source = (range fun a => τ (a, 0))ᶜ
  target_eq : ψ.target = (range fun a => τ' (a, 0))ᶜ
  apply_tube (q : Circle × ℂ) : q.2 ≠ 0 → ψ (τ q) = τ' (turn^[k] q)

theorem IsRefilling.isFilling (h : IsRefilling τ ψ τ') : IsFilling 1 τ ψ τ' :=
  ⟨h.right, h.source_eq, h.target_eq, h.apply_tube⟩

/-- The next filling. -/
theorem IsFilling.trans {k : ℕ} (h : IsFilling k τ ψ τ')
    {ψ' : PartialDiffeomorph (𝓡 3) (𝓡 3) Y' Y'' ∞} {τ'' : Circle × ℂ → Y''}
    (h' : IsRefilling τ' ψ' τ'') : IsFilling (k + 1) τ (ψ.trans ψ') τ'' where
  right := h'.right
  source_eq := by
    refine Eq.trans (inter_eq_left.2 fun y hy => ?_) h.source_eq
    exact h'.source_eq.trans h.target_eq.symm ▸ ψ.map_source hy
  target_eq := by
    refine Eq.trans (inter_eq_left.2 fun y hy => ?_) h'.target_eq
    exact h.target_eq.trans h'.source_eq.symm ▸ ψ'.map_target hy
  apply_tube q hq := by
    rw [Function.iterate_succ_apply']
    exact (congrArg ψ' (h.apply_tube q hq)).trans
      (h'.apply_tube _ (iterate_turn_snd_ne_zero k hq))

/-- The manifold itself is the first filling. -/
theorem IsTube.exists_isFilling [T2Space Y] (hτ : IsTube τ) :
    ∃ ψ, IsFilling 0 τ ψ τ ∧ ∀ y, ψ y = y := by
  have : Nonempty Y := ⟨τ 1⟩
  obtain ⟨ψ, h1, h2, h3⟩ := exists_partialDiffeomorph_of_injOn (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
    (f := id) (U := hτ.exterior) (fun y _ => (Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph y)
    (injOn_id _) hτ.exterior.isOpen
  exact ⟨ψ, ⟨hτ, h1, h2.trans (image_id _), fun q _ => congrFun h3 _⟩, fun y => congrFun h3 y⟩

namespace Circuit

theorem isOpen_arc (k : Fin 3) : IsOpen (arc k) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The number of turns from the tube about one line to that about another. -/
theorem tube_eq_iterate (k : Fin 3) {p : ProjectivePlane} (hp : imbalance p ≠ 0)
    (hp' : (tube 0 p).2 ≠ 0) : tube k p = turn^[k] (tube 0 p) := by
  have h := share_ne_zero_of_tube_ne_zero hp'
  fin_cases k
  · rfl
  · exact (turn_tube 0 h hp).symm
  · exact ((congrArg turn (turn_tube 0 h hp)).trans (turn_tube 1 h hp)).symm

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (hτ : IsTube τ) {k : Fin 3}

/-- The coordinates over the arc of a line. -/
def levelMap (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞) (τ' : Circle × ℂ → Y') (k : Fin 3) :
    Circuit hτ → Circle × Y' :=
  (gluing hτ).desc (fun p => (angle p, τ' (tube k p)))
    fun y => (((toOuter hτ).symm y).1, ψ ((toOuter hτ).symm y).2)

theorem levelMap_plane (p : planePart) :
    levelMap hτ ψ τ' k (plane hτ p) = (angle p, τ' (tube k p)) := rfl

variable (h : IsFilling k τ ψ τ')
include h

theorem levelMap_outer (x : Circle × hτ.exterior) :
    levelMap hτ ψ τ' k (outer hτ x) = (x.1, ψ x.2) := by
  refine ((gluing hτ).desc_inr (fun p hp => ?_) _).trans ?_
  · obtain ⟨hU, -, hσ, -⟩ := gluing_spec hτ
    obtain ⟨q, rfl⟩ := hU.le hp
    have h1 : (tube 0 (toPlane q : ProjectivePlane)).2 ≠ 0 := range_toPlane.le (mem_range_self q)
    rw [hσ, overlapToOuter, (toOuter hτ).symm_apply_apply, angle_toPlane,
      tube_eq_iterate k (toPlane q).2 h1, tube_toPlane]
    exact Prod.ext rfl (h.apply_tube _ q.2).symm
  · rw [(toOuter hτ).symm_apply_apply]

theorem levelMap_fst (x : Circuit hτ) : (levelMap hτ ψ τ' k x).1 = height hτ x := by
  obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := exists_plane_or_outer hτ x
  · rfl
  · rw [levelMap_outer hτ h, height_outer]

/-- **Over the arc of a line the closed manifold is a product with the filling.** -/
theorem exists_level : ∃ Φ : PartialDiffeomorph (𝓡 4) ((𝓡 1).prod (𝓡 3)) (Circuit hτ)
    (Circle × Y') ∞, (∀ x, Φ x = levelMap hτ ψ τ' k x) ∧ Φ.source = height hτ ⁻¹' arc k ∧
      Φ.target = arc k ×ˢ univ := by
  have hc (p : ProjectivePlane) (hp : imbalance p ≠ 0) (hk : angle p ∈ arc k) :
      p ∈ (chart k).source := by
    rw [chart_source]
    exact ⟨(share_ne_zero_of_angle_mem hp hk).1, (share_ne_zero_of_angle_mem hp hk).2, hp⟩
  have hψ (y : hτ.exterior) : (y : Y) ∈ ψ.source := h.source_eq ▸ y.2
  have hr := (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
  have hl (x : Circuit hτ) (hx : x ∈ height hτ ⁻¹' arc k) :
      IsLocalDiffeomorphAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ (levelMap hτ ψ τ' k) x := by
    obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := exists_plane_or_outer hτ x
    · have h1 := ((isLocalDiffeomorph_subtype_val planePart p).comp _ _
        ((chart k).isLocalDiffeomorphAt _ _ _ (hc p p.2 hx))).comp _ _
          ((hr.prodMap h.right.isLocalDiffeomorph) _)
      refine isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_plane hτ p) h1
        (Eventually.of_forall fun p => ?_)
      rw [levelMap_plane]
      exact (congrArg (Prod.map id τ') (chart_apply k p)).symm
    · have h1 := ((hr.prodMap (isLocalDiffeomorph_subtype_val hτ.exterior)) y).comp _ _
        ((hr y.1).prodMap (ψ.isLocalDiffeomorphAt _ _ _ (hψ y.2)))
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_outer hτ y) h1
        (Eventually.of_forall fun y => levelMap_outer hτ h y)
  have ho (p : planePart) (y : Circle × hτ.exterior)
      (hpy : levelMap hτ ψ τ' k (plane hτ p) = levelMap hτ ψ τ' k (outer hτ y)) :
      plane hτ p = outer hτ y := by
    rw [levelMap_plane, levelMap_outer hτ h] at hpy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpy
    have h3 : (tube k (p : ProjectivePlane)).2 ≠ 0 := fun h3 =>
      (h.target_eq ▸ ψ.map_source (hψ y.2) : ψ y.2 ∈ (range fun a => τ' (a, 0))ᶜ)
        ⟨(tube k (p : ProjectivePlane)).1, by rw [← h2, ← h3]⟩
    have h4 : (tube 0 (p : ProjectivePlane)).2 ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_tube] at h3 ⊢
      exact h3
    refine (plane_eq_outer_iff hτ).2 ⟨h4, h1, ψ.injOn (h.source_eq ▸
      (hτ.tube_mem_exterior_iff.2 h4 : _ ∈ hτ.exterior)) (hψ y.2) ?_⟩
    rw [h.apply_tube _ h4, ← h2, tube_eq_iterate k p.2 h4]
  have hi : InjOn (levelMap hτ ψ τ' k) (height hτ ⁻¹' arc k) := by
    intro x hx x' hx' hxx'
    obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := exists_plane_or_outer hτ x <;>
      obtain ⟨p', rfl⟩ | ⟨y', rfl⟩ := exists_plane_or_outer hτ x'
    · rw [levelMap_plane, levelMap_plane] at hxx'
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxx'
      refine congrArg _ (Subtype.ext ((chart k).injOn (hc p p.2 hx) (hc p' p'.2 hx') ?_))
      rw [chart_apply, chart_apply, h1, h.right.injective h2]
    · exact ho p y' hxx'
    · exact (ho p' y hxx'.symm).symm
    · rw [levelMap_outer hτ h, levelMap_outer hτ h] at hxx'
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxx'
      exact congrArg _ (Prod.ext h1 (Subtype.ext (ψ.injOn (hψ y.2) (hψ y'.2) h2)))
  have : Nonempty (Circuit hτ) := ⟨plane hτ (toPlane (Classical.arbitrary _))⟩
  obtain ⟨Φ, h1, h2, h3⟩ := exists_partialDiffeomorph_of_injOn (I := 𝓡 4)
    (J := (𝓡 1).prod (𝓡 3)) (n := ∞) (U := height hτ ⁻¹' arc k) hl hi
    ((isOpen_arc k).preimage (contMDiff_height hτ).continuous)
  refine ⟨Φ, fun x => congrFun h3 x, h1, h2.trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, trivial⟩
    obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := exists_plane_or_outer hτ x
    · exact hx
    · rw [levelMap_outer hτ h]
      rwa [mem_preimage, height_outer] at hx
  · rintro ⟨z, y'⟩ ⟨hz, -⟩
    by_cases hy' : y' ∈ ψ.target
    · have h4 := ψ.map_target hy'
      refine ⟨outer hτ (z, ⟨ψ.symm y', (h.source_eq ▸ h4 :)⟩), ?_, ?_⟩
      · rw [mem_preimage, height_outer]
        exact hz
      · rw [levelMap_outer hτ h]
        exact Prod.ext rfl (ψ.right_inv hy')
    · rw [h.target_eq, mem_compl_iff, not_not] at hy'
      obtain ⟨a, rfl⟩ := hy'
      have h4 : (z, (a, (0 : ℂ))) ∈ (chart k).target := by
        rw [chart_target]
        exact Or.inr hz
      have h5 := (chart k).map_target h4
      have h6 := (chart_apply k _).symm.trans ((chart k).right_inv h4)
      obtain ⟨h7, h8⟩ := Prod.mk.inj h6
      rw [chart_source] at h5
      refine ⟨plane hτ ⟨(chart k).symm (z, (a, 0)), h5.2.2⟩, ?_, ?_⟩
      · exact (h7 ▸ hz :)
      · rw [levelMap_plane]
        exact Prod.ext h7 (congrArg τ' h8)

end Circuit

end FurtherProofs.InstantonKnot
