/-
Switched diagrams drawn on links with the same shadow.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Agree
import Canon.Lemmas.FloerLinks.TraceMatching.FreeArcs

/-!
# Drawing the other link of one shadow

If two parametrized links project alike and a diagram is drawn on the first, then the second is
drawn, by the same placement, by the diagram switched where the orders of the two heights differ.

## Main results

* `FurtherProofs.LasagnaBraid.draws_switchAt`: the switched diagram draws the other link.
* `FurtherProofs.LasagnaBraid.exists_draws_switchAt`: some switched diagram does.
-/

noncomputable section

open GlFoam FoamCat Set
open scoped Manifold ContDiff

namespace FurtherProofs.LasagnaBraid

variable {n : ℕ} {D : DrawnDiagram}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- Switching keeps the free points. -/
theorem freeSupport_switchAt (P : Finset (Fin D.numCrossings)) :
    FloerLinks.TraceMatching.freeSupport (switchAt D P) =
      FloerLinks.TraceMatching.freeSupport D :=
  Set.ext fun p => and_congr_right fun _ =>
    forall_congr' fun c => not_congr (isCrossPoint_switchAt P c p)

/-- Parameters with one point on a link have one point on every link. -/
theorem apply_eq_of_apply_eq
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    {s t : ℝ} (e : Diagram.SameParam i j s t) : K i s = K j t := by
  obtain ⟨rfl, l, hl⟩ := e
  rw [show s = t + l * (2 * Real.pi) by linarith]
  exact (K.periodic i).int_mul l t

/-- Two points of a link over one point of the plane differ in height exactly if their parameters
differ. -/
theorem height_ne (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} {s t : ℝ} (e : planeProj (K i s) = planeProj (K j t))
    (hne : ¬ Diagram.SameParam i j s t) : K i s 2 ≠ K j t 2 := fun hz => hne (K.injective (by
  obtain ⟨h₀, h₁⟩ := Prod.mk.inj e
  ext k
  fin_cases k
  exacts [h₀, h₁, hz]))

/-- Equal vertical projections in the two ways of writing them. -/
theorem vertProj_eq_iff (x y : EuclideanSpace ℝ (Fin 3)) :
    Diagram.vertProj x = Diagram.vertProj y ↔ planeProj x = planeProj y := by
  constructor <;> intro e
  · exact Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e)
  · obtain ⟨h₀, h₁⟩ := Prod.mk.inj e
    simp only [Diagram.vertProj, h₀, h₁]

/-- A link with the shadow of one in regular projection has a regular projection. -/
theorem exists_isProjectionOf_of_shadow {Q : Diagram.PlaneDiagram n} (hQ : Q.IsProjectionOf L)
    (hproj : ∀ i s, planeProj (L' i s) = planeProj (L i s)) :
    ∃ Q' : Diagram.PlaneDiagram n, Q'.IsProjectionOf L' := by
  have hval : ∀ i s, Q i s = Diagram.vertProj (L' i s) := fun i s =>
    (hQ.1 i s).trans ((vertProj_eq_iff _ _).2 (hproj i s).symm)
  have hplane : ∀ {i j s t}, Q i s = Q j t → planeProj (L' i s) = planeProj (L' j t) :=
    fun e => (vertProj_eq_iff _ _).1 ((hval _ _).symm.trans (e.trans (hval _ _)))
  have hsame : ∀ {i j : Fin n} {s t : ℝ}, Diagram.SameParam i j s t → Q i s = Q j t :=
    fun e => by rw [hval, hval, apply_eq_of_apply_eq L' e]
  let over : Fin n → ℝ → Prop := fun i s =>
    ∃ j t, Q i s = Q j t ∧ ¬ Diagram.SameParam i j s t ∧ L' j t 2 < L' i s 2
  have hper : ∀ (i : Fin n) (s : ℝ), over i (s + 2 * Real.pi) ↔ over i s := fun i s => by
    have h₂ : ∀ j t, Diagram.SameParam i j (s + 2 * Real.pi) t ↔ Diagram.SameParam i j s t := by
      refine fun j t => and_congr_right fun _ => ⟨fun ⟨l, hl⟩ => ⟨l - 1, ?_⟩, fun ⟨l, hl⟩ =>
        ⟨l + 1, ?_⟩⟩ <;> push_cast <;> linarith
    simp only [over, Q.periodic i s, h₂, L'.periodic i s]
  have hover : ∀ i j s t, Q i s = Q j t → ¬ Diagram.SameParam i j s t →
      (over i s ↔ L' j t 2 < L' i s 2) := by
    refine fun i j s t e hne => ⟨?_, fun hlt => ⟨j, t, e, hne, hlt⟩⟩
    rintro ⟨k, r, e', hne', hlt⟩
    rcases Q.no_triple e.symm e' with ⟨h₁, l, hl⟩ | h₁ | h₁
    · exact absurd ⟨h₁.symm, -l, by push_cast; linarith⟩ hne
    · exact absurd h₁ hne'
    · rwa [apply_eq_of_apply_eq L' h₁]
  refine ⟨{ Q with
    IsOver := over
    isOver_periodic' := hper
    isOver_crossing' := fun i s ⟨j, t, e, hne, _⟩ => ⟨j, t, e, hne⟩
    isOver_xor' := fun i j s t e hne => ?_ }, hval, hover⟩
  have hne' : ¬ Diagram.SameParam j i t s := fun ⟨h₁, l, hl⟩ =>
    hne ⟨h₁.symm, -l, by push_cast; linarith⟩
  rw [hover i j s t e hne, hover j i t s e.symm hne', not_lt]
  exact (Ne.le_iff_lt (height_ne L' (hplane e) hne).symm).symm

/-- Over a crossing there are only the two points of its branches. -/
theorem eq_or_eq_of_double {Q : Diagram.PlaneDiagram n} (hQ : Q.IsProjectionOf L)
    {i j k : Fin n} {s t r : ℝ} (hij : planeProj (L i s) = planeProj (L j t))
    (hjk : planeProj (L j t) = planeProj (L k r)) (hne : L i s ≠ L j t) :
    Diagram.SameParam i k s r ∨ Diagram.SameParam j k t r := by
  have e : ∀ {i j s t}, planeProj (L i s) = planeProj (L j t) → Q i s = Q j t := fun e => by
    rw [hQ.1, hQ.1]
    exact (vertProj_eq_iff _ _).2 e
  rcases Q.no_triple (e hij) (e hjk) with h₁ | h₁ | h₁
  exacts [absurd (apply_eq_of_apply_eq L h₁) hne, Or.inr h₁, Or.inl h₁]

/-- **The switched diagram draws the other link** of one shadow, switched where the orders of
heights differ. -/
theorem draws_switchAt (hD : Draws D L h) (hproj : ∀ i s, planeProj (L' i s) = planeProj (L i s))
    {P : Finset (Fin D.numCrossings)}
    (hP : ∀ c p i s j t, Placement.IsCrossPoint D c p → planeProj (L i s) = h p →
      planeProj (L j t) = h p → L i s 2 < L j t 2 → (L' j t 2 < L' i s 2 ↔ c ∈ P)) :
    Draws (switchAt D P) L' h := by
  obtain ⟨hiso, ⟨Q, hQ⟩, comp, u, hu, hjoin, hall, hover⟩ := hD
  refine ⟨hiso, exists_isProjectionOf_of_shadow hQ hproj, comp, u,
    fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => (hproj _ _).trans ((hu e).2.2 s hs)⟩,
    fun e e' he => apply_eq_of_apply_eq L' (L.injective (hjoin e e' he)),
    fun i θ => ?_, fun (c : Fin D.numCrossings) s hs s' hs' e => ?_⟩
  · obtain ⟨g, s, hs, hg⟩ := hall i θ
    exact ⟨g, s, hs, apply_eq_of_apply_eq L' (L.injective hg)⟩
  by_cases hc : c ∈ P
  · rw [(switchAt_of_mem hc).1, (switchAt_of_mem hc).2] at e ⊢
    have hlt := hover c s' hs' s hs e.symm
    refine (hP c _ _ _ _ _ ⟨?_, ?_⟩ ((hu _).2.2 s hs) (((hu _).2.2 s' hs').trans
      (congrArg h e.symm)) hlt).2 hc
    · rw [segment_eq_image_lineMap]
      exact ⟨s', hs', e.symm⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨s, hs, rfl⟩
  · rw [(switchAt_of_notMem hc).1, (switchAt_of_notMem hc).2] at e ⊢
    have hlt := hover c s hs s' hs' e
    have hproj' : planeProj (L' (comp (D.underEdge c)) (u (D.underEdge c) s')) =
        planeProj (L' (comp (D.overEdge c)) (u (D.overEdge c) s)) := by
      rw [hproj, hproj, (hu _).2.2 s' hs', (hu _).2.2 s hs]
      exact congrArg h e.symm
    refine lt_of_le_of_ne (not_lt.1 fun hlt' => hc ((hP c _ _ _ _ _ ⟨?_, ?_⟩
      (((hu _).2.2 s' hs').trans (congrArg h e.symm)) ((hu _).2.2 s hs) hlt).1 hlt'))
      (height_ne L' hproj' fun e' => hlt.ne (congrArg
        (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (apply_eq_of_apply_eq L e')))
    · rw [segment_eq_image_lineMap]
      exact ⟨s, hs, rfl⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨s', hs', e.symm⟩

/-- **Some switched diagram draws the other link** of one shadow. -/
theorem exists_draws_switchAt (hD : Draws D L h)
    (hproj : ∀ i s, planeProj (L' i s) = planeProj (L i s)) :
    ∃ P : Finset (Fin D.numCrossings), Draws (switchAt D P) L' h := by
  classical
  obtain ⟨Q, hQ⟩ := hD.2.1
  refine ⟨Finset.univ.filter fun c => ∃ p i s j t, Placement.IsCrossPoint D c p ∧
    planeProj (L i s) = h p ∧ planeProj (L j t) = h p ∧ L i s 2 < L j t 2 ∧ L' j t 2 < L' i s 2,
    draws_switchAt hD hproj fun c p i s j t hp hi hj hlt => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h' => ⟨p, i, s, j, t, hp, hi, hj, hlt, h'⟩, ?_⟩
  rintro ⟨p', i', s', j', t', hp', hi', hj', hlt', h'⟩
  obtain rfl := Placement.crossPoint_unique hp hp'
  have hne : L i s ≠ L j t := fun e => hlt.ne (congrArg (fun x => x 2) e)
  have h₁ := eq_or_eq_of_double hQ (hi.trans hj.symm) (hj.trans hi'.symm) hne
  have h₂ := eq_or_eq_of_double hQ (hi.trans hj.symm) (hj.trans hj'.symm) hne
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · rw [← apply_eq_of_apply_eq L h₁, ← apply_eq_of_apply_eq L h₂] at hlt'
    exact absurd hlt' (lt_irrefl _)
  · rwa [apply_eq_of_apply_eq L' h₁, apply_eq_of_apply_eq L' h₂]
  · rw [← apply_eq_of_apply_eq L h₁, ← apply_eq_of_apply_eq L h₂] at hlt'
    exact absurd hlt' hlt.not_gt
  · rw [← apply_eq_of_apply_eq L h₁, ← apply_eq_of_apply_eq L h₂] at hlt'
    exact absurd hlt' (lt_irrefl _)

end FurtherProofs.LasagnaBraid

end
