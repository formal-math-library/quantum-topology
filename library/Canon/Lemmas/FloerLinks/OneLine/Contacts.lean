/-
Where the piece of a foam touches its walls.
-/
import Canon.Lemmas.FloerLinks.OneLine.Twins

/-!
# Contacts of piece and walls

A point common to a triangle of the piece and one of the walls is over an edge along which sides of
both lie: the link of a vertex of a foam is connected.

* `FloerLinks.OneLine.exists_mixed_sides`: the edge.
-/

namespace FloerLinks.OneLine

open GlFoam GlFoam.Triangulation FoamCat Set

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}

/-- A point of a triangle of the piece and of one of the walls is over an upright edge with sides
of both. -/
theorem exists_mixed_sides (hW : HasWalls U W) (hU : StrictConvex ℝ U)
    {t t' : Fin W.numTriangles} (ht : IsLocal U W t) (ht' : ¬ IsLocal U W t')
    {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ (range (W.vertex t)))
    (hx' : x ∈ convexHull ℝ (range (W.vertex t'))) :
    ∃ s z : W.toFoam.Side, IsLocal U W s.1 ∧ ¬ IsLocal U W z.1 ∧
      edge W.vertex z = edge W.vertex s ∧ x.1 = (tail W.vertex z).1 := by
  have hedge : ∀ (t₁ t₂ : Fin W.numTriangles), IsLocal U W t₁ → ¬ IsLocal U W t₂ →
      ∀ u v : (ℝ × ℝ) × ℝ, u ≠ v → u ∈ range (W.vertex t₁) → v ∈ range (W.vertex t₁) →
      u ∈ range (W.vertex t₂) → v ∈ range (W.vertex t₂) → u.1 = v.1 ∧ ∃ s z : W.toFoam.Side,
        IsLocal U W s.1 ∧ ¬ IsLocal U W z.1 ∧ edge W.vertex z = edge W.vertex s ∧
          u.1 = (tail W.vertex z).1 := by
    intro t₁ t₂ h₁ h₂ u v huv hu₁ hv₁ hu₂ hv₂
    obtain ⟨i, rfl⟩ := hu₁
    obtain ⟨j, rfl⟩ := hv₁
    obtain ⟨k, hk⟩ := exists_edge_eq (W := W) (t := t₁) (show i ≠ j from fun h => huv (by rw [h]))
    obtain ⟨i', hi⟩ := hu₂
    obtain ⟨j', hj⟩ := hv₂
    obtain ⟨k', hk'⟩ := exists_edge_eq (W := W) (t := t₂)
      (show i' ≠ j' from fun h => huv (by rw [← hi, ← hj, h]))
    have he : edge W.vertex (t₂, k') = edge W.vertex (t₁, k) := by rw [hk, hk', hi, hj]
    have hzU : (tail W.vertex (t₂, k')).1 ∈ U ∧ (head W.vertex (t₂, k')).1 ∈ U := by
      rcases Foam.ends_of_edge_eq (F := W.toFoam) he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
        rw [e₁, e₂] <;> exact ⟨h₁ _, h₁ _⟩
    obtain ⟨hb, -, -⟩ := wall_upright hW hU (x := (t₂, k')) h₂ hzU.1 hzU.2
    have hall : ∀ w ∈ edge W.vertex (t₂, k'), w.1 = (tail W.vertex (t₂, k')).1 := fun w hw => by
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      exacts [rfl, hb]
    rw [hk', hi, hj] at hall
    have hp := hall _ (Sym2.mem_mk_left _ _)
    exact ⟨hp.trans (hall _ (Sym2.mem_mk_right _ _)).symm, _, _, h₁, h₂, he, hp⟩
  have hc := W.embedded.2.2.1 t t' ⟨hx, hx'⟩
  simp only [image_id] at hc
  by_cases htwo : ∃ u v, u ≠ v ∧ u ∈ range (W.vertex t) ∩ range (W.vertex t') ∧
      v ∈ range (W.vertex t) ∩ range (W.vertex t')
  · obtain ⟨u, v, huv, hu, hv⟩ := htwo
    obtain ⟨-, s, z, hs, hz, he, hus⟩ := hedge t t' ht ht' u v huv hu.1 hv.1 hu.2 hv.2
    have hsub : range (W.vertex t) ∩ range (W.vertex t') ⊆ Prod.fst ⁻¹' {u.1} := fun w hw => by
      by_cases hwu : w = u
      · exact congrArg Prod.fst hwu
      · exact (hedge t t' ht ht' w u hwu hw.1 hu.1 hw.2 hu.2).1
    have hxu : x.1 = u.1 := convexHull_min hsub
      ((convex_singleton u.1).linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) hc
    exact ⟨s, z, hs, hz, he, hxu.trans hus⟩
  · push Not at htwo
    obtain ⟨v, hv⟩ := convexHull_nonempty_iff.1 ⟨x, hc⟩
    have hxv : x = v := by
      have := convexHull_min (fun w hw => ?_) (convex_singleton v) hc
      · exact this
      · by_contra hne
        exact htwo w v hne hw hv
    subst hxv
    obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩ := hv
    have other : ∀ (t₁ : Fin W.numTriangles) (j : Fin 3), W.vertex t₁ j = x →
        W.vertex t₁ (j + 1) ∈ neighbours W.vertex x := fun t₁ j hj => by
      obtain ⟨k, hk⟩ := exists_edge_eq (W := W) (t := t₁) (show j ≠ j + 1 by omega)
      exact ⟨(t₁, k), by rw [hk, hj]⟩
    let S : Set (neighbours W.vertex x) := {w | ∃ t₁, IsLocal U W t₁ ∧
      x ∈ range (W.vertex t₁) ∧ (w : (ℝ × ℝ) × ℝ) ∈ range (W.vertex t₁)}
    have conn : (linkGraph W.vertex x).Connected := by
      rcases W.link x (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, hi⟩) with h | h
      exacts [h.1, h.1.connected]
    have fin : ∀ (w : neighbours W.vertex x), w ∈ S → ∀ t₂, ¬ IsLocal U W t₂ →
        x ∈ range (W.vertex t₂) → (w : (ℝ × ℝ) × ℝ) ∈ range (W.vertex t₂) →
        ∃ s z : W.toFoam.Side, IsLocal U W s.1 ∧ ¬ IsLocal U W z.1 ∧
          edge W.vertex z = edge W.vertex s ∧ x.1 = (tail W.vertex z).1 := by
      rintro w ⟨t₁, h₁, hx₁, hw₁⟩ t₂ h₂ hx₂ hw₂
      have hne : x ≠ (w : (ℝ × ℝ) × ℝ) := by
        obtain ⟨s, hs⟩ := w.2
        intro h
        rw [← h] at hs
        rcases Sym2.eq_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩ <;>
          exact Foam.tail_ne_head s (a.trans b.symm)
      exact (hedge t₁ t₂ h₁ h₂ x w hne hx₁ hw₁ hx₂ hw₂).2
    let a : neighbours W.vertex x := ⟨_, other t i hi⟩
    let b : neighbours W.vertex x := ⟨_, other t' i' hi'⟩
    by_cases hbS : b ∈ S
    · exact fin b hbS t' ht' ⟨i', hi'⟩ ⟨_, rfl⟩
    · obtain ⟨walk⟩ := conn a b
      obtain ⟨d, -, hd₁, hd₂⟩ := walk.exists_boundary_dart S ⟨t, ht, ⟨i, hi⟩, ⟨_, rfl⟩⟩ hbS
      obtain ⟨-, t₂, hx₂, hw₂, hw₂'⟩ := d.adj
      exact fin _ hd₁ t₂ (fun h => hd₂ ⟨t₂, h, hx₂, hw₂'⟩) hx₂ hw₂

end FloerLinks.OneLine
