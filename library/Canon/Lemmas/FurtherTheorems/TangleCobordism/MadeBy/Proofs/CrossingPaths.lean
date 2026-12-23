/-
The crossings of the diagrams of a family of links move without meeting.
-/
import Canon.Bridge.Proofs.Knot.Movie.Isotopy
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Moving

/-!
# The paths of the crossings in an isotopy of the plane

In a family of links that all have diagrams, the two points of the link over a crossing move along
the components, and different crossings never meet.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsCrossingPath`: the parameters of the two points over a crossing.

## Main results

* `FurtherTheorems.TangleCobordism.IsCrossingPath.eq_of_meet`: different points over crossings never
  meet.
-/

open scoped Manifold ContDiff
open Set Diagram Knot

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n}

/-- Along the family `Φ` the points over the crossing of the dart `d` of the frame `F` have the
parameters `u` on the strand of `d` and `v` on the strand of the next dart. -/
structure IsCrossingPath (F : Frame X)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n) (d : X.1.Dart)
    (u v : ℝ → ℝ) : Prop where
  /-- The first parameter is continuous. -/
  continuousOn : ContinuousOn u (Icc 0 1)
  /-- The second parameter is continuous. -/
  continuousOn' : ContinuousOn v (Icc 0 1)
  /-- The first parameter begins at the place of `d`. -/
  apply_zero : u 0 = F.par d
  /-- The second parameter begins at the place of the next dart. -/
  apply_zero' : v 0 = F.par (X.1.rot d)
  /-- At every time the two points have the same projection. -/
  vertProj_eq : ∀ t ∈ Icc (0 : ℝ) 1,
    vertProj (Φ t (F.comp d) (u t)) = vertProj (Φ t (F.comp (X.1.rot d)) (v t))
  /-- At every time the two points are different. -/
  not_sameParam : ∀ t ∈ Icc (0 : ℝ) 1, ¬ SameParam (F.comp d) (F.comp (X.1.rot d)) (u t) (v t)

/-- The value of a link at equal parameters. -/
theorem link_apply_eq {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n} {s t : ℝ}
    (h : circlePoint i s = circlePoint j t) : L i s = L j t := by
  obtain ⟨rfl, k, hk⟩ := circlePoint_eq_iff.1 h
  exact L.apply_eq_of_angle_eq i (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, by linarith⟩)

/-- At most two strands of a drawn link lie over a point of the plane, so a crossing is determined
by its place. -/
theorem injective_place {D : Canon.LinkDiagram} {L : Canon.Link} (V : D.Drawing L) :
    Function.Injective V.crossingPoint := by
  intro c c' h
  have hI x := ((V.mem_range (V.strand x)).1 ⟨x, rfl⟩).1
  rcases V.generic.double _ _ _ (hI (c, true)) (hI (c, false)) (hI (c', true)) (V.meets c) h with
    h | h | h <;> simpa using V.injective h

namespace IsCrossingPath

variable {d d' : X.1.Dart} {u v u' v' : ℝ → ℝ} (hu : IsCrossingPath F Φ d u v)
  (hu' : IsCrossingPath F Φ d' u' v')
include hu

/-- The point over the crossing stays over the crossing of the moving diagram. -/
theorem crossingPoint_eq (h : IsTrace F G E Φ e)
    {W : ∀ t : ℝ, (X.1.toLinkDiagram X.2).Drawing (Φ (projIcc (0 : ℝ) 1 zero_le_one t)).toPeriodOne}
    (hWc : ∀ c, Continuous fun t => (W t).crossingPoint c)
    (hW₀ : ∀ c, (W 0).crossingPoint c = F.toDrawing.crossingPoint c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (W t).crossingPoint d.1 =
      (Φ t (F.comp d) (u t) 0, Φ t (F.comp d) (u t) 1) := by
  have hcont : ∀ k : Fin 3, ContinuousOn (fun t => Φ t (F.comp d) (u t) k) (Icc 0 1) := fun k =>
    (contDiff_euclidean.1 (h.1 _) k).continuous.comp_continuousOn
      (continuousOn_id.prodMk hu.continuousOn)
  refine eq_of_moving (P := fun c t => (W t).crossingPoint c)
    (q := fun t => (Φ t (F.comp d) (u t) 0, Φ t (F.comp d) (u t) 1))
    (fun c => (hWc c).continuousOn) ((hcont 0).prodMk (hcont 1))
    (fun t _ => injective_place (W t))
    (fun t ht => IsTrace.exists_crossingPoint_eq ht (hu.vertProj_eq t ht) (hu.not_sameParam t ht))
    ?_ ht
  refine (hW₀ d.1).trans ((F.crossingPoint_toDrawing d).trans ?_)
  rw [← F.shadow_dartParam]
  simp only [hu.apply_zero, h.2.1]
  simp [Canon.Link.shadow, Frame.dartParam, mul_div_cancel₀ _ Real.two_pi_pos.ne']

variable (h : IsTrace F G E Φ e)
  (hgen : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t))
include h hgen

/-- The two points over a crossing never meet, whatever their paths. -/
theorem ne_of_rot {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w w' : ℝ → ℝ}
    (hw : IsCrossingPath F Φ (X.1.rot d) w w') :
    circlePoint (F.comp d) (u t) ≠ circlePoint (F.comp (X.1.rot d)) (w t) := by
  obtain ⟨W, hWc, hW₀, -⟩ := h.exists_drawingPath hgen
  let P (b : Bool) (t : ℝ) : CirclePoint F.n :=
    cond b (circlePoint (F.comp d) (u t)) (circlePoint (F.comp (X.1.rot d)) (v t))
  have hP : ∀ t ∈ Icc (0 : ℝ) 1, P true t ≠ P false t := fun t ht hp =>
    hu.not_sameParam t ht (circlePoint_eq_iff.1 hp)
  have key := eq_of_moving (P := P) (q := fun t => circlePoint (F.comp (X.1.rot d)) (w t))
    (j := false) (t := t) ?_ (continuousOn_circlePoint _ hw.continuousOn) ?_ ?_ ?_ ht
  · exact fun h1 => hP t ht (h1.trans key.symm)
  · rintro (_ | _)
    · exact continuousOn_circlePoint _ hu.continuousOn'
    · exact continuousOn_circlePoint _ hu.continuousOn
  · rintro t ht (_ | _) (_ | _) hp
    · rfl
    · exact absurd hp.symm (hP t ht)
    · exact absurd hp (hP t ht)
    · rfl
  · intro t ht
    obtain ⟨D, hD, -⟩ := hgen t ht
    have h1 := (hu.crossingPoint_eq h hWc hW₀ ht).symm.trans (hw.crossingPoint_eq h hWc hW₀ ht)
    have h2 := vertProj_eq_iff.2 h1
    have h3 := hu.vertProj_eq t ht
    rw [← hD, ← hD] at h2 h3
    rcases D.no_triple h3.symm h2 with h4 | h4 | h4
    · exact absurd (circlePoint_eq_iff.2 h4).symm (hP t ht)
    · exact ⟨true, circlePoint_eq_iff.2 h4⟩
    · exact ⟨false, circlePoint_eq_iff.2 h4⟩
  · show circlePoint _ _ = circlePoint _ _
    rw [hu.apply_zero', hw.apply_zero]

include hu'

/-- Different points over crossings, told by the darts along which the link leaves the crossings,
never meet. -/
theorem eq_of_meet (hd : X.2.out d = true) (hd' : X.2.out d' = true) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : circlePoint (F.comp d) (u t) = circlePoint (F.comp d') (u' t)) : d = d' := by
  obtain ⟨W, hWc, hW₀, -⟩ := h.exists_drawingPath hgen
  have h1 : d.1 = d'.1 := injective_place (W t) (by
    rw [hu.crossingPoint_eq h hWc hW₀ ht, hu'.crossingPoint_eq h hWc hW₀ ht, link_apply_eq _ hm])
  have key : ∀ (f : ZMod 4 → Bool), (∀ i, f (i + 2) = !f i) → ∀ i j, f i = true → f j = true →
      i = j ∨ j = i + 1 ∨ i = j + 1 := by decide
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  obtain rfl : c = c' := h1
  rcases key (fun i => X.2.out (c, i)) (fun i => X.2.out_opp (c, i)) i j hd hd' with rfl | rfl | rfl
  · rfl
  · exact absurd hm (hu.ne_of_rot h hgen ht hu')
  · exact absurd hm.symm (hu'.ne_of_rot h hgen ht hu)

end IsCrossingPath

end FurtherTheorems.TangleCobordism
