import Canon.Lemmas.LatticeConjectures.Modular.HexagonWord

/-!
# Functions constant along the chords of a curve

A function of the points that is constant along the chords and across the sides is constant on
each curve. Within a vertex every point is reached from a point on the middle of a leg by chords
and changes of sheet at the corners, as every curve starts in a middle.

## Main results

* `LatticeConjectures.Modular.vertex_induction`: every point of a vertex is reached from middles.
* `LatticeConjectures.Modular.eq_start_of_invariant`: a function invariant along a curve is
  constant on it.
-/

open CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P}

/-- What holds at the middles of the legs of a vertex and is kept by the chords and by the changes
of sheet at the corners holds at every point of the vertex. -/
theorem vertex_induction {v : V} {Q : Γ.SidePoint L.mid L.corner → Prop}
    (hmid : ∀ x, Γ.vert x.1 = v → x.2.1 = false → Q x)
    (hchord : ∀ x, Γ.vert x.1 = v → Q x → Q (L.chord x))
    (hcorner : ∀ x, Γ.vert x.1 = v → x.2.1 = true → Q x → Q (joinPoint x))
    (x : Γ.SidePoint L.mid L.corner) (hx : Γ.vert x.1 = v) : Q x := by
  have hit : ∀ p n, Γ.vert ((fun y => joinPoint (L.chord y))^[n] (L.start p)).1 = v →
      Q ((fun y => joinPoint (L.chord y))^[n] (L.start p)) := by
    intro p n
    induction n with
    | zero => exact fun h => hmid _ h (L.start_mid p)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize (fun y => joinPoint (L.chord y))^[n] (L.start p) = y at ih ⊢
      intro h
      have hy := L.chord_vert y
      rcases hc : L.chord y with ⟨d, _ | _, top, i⟩
      · rw [hc] at h
        exact hmid _ h rfl
      · rw [hc] at h hy
        have hv : Γ.vert d = v := h
        exact hcorner _ hv rfl (hc ▸ hchord y (hy.symm.trans hv) (ih (hy.symm.trans hv)))
  obtain ⟨p, n, hn | hn⟩ := (L.cover x).exists
  · rw [← hn] at hx ⊢
    exact hit p n hx
  · have hn' := congrArg L.chord hn
    rw [L.chord_chord] at hn'
    rw [← hn', L.chord_vert] at hx
    rw [← hn']
    exact hchord _ hx (hit p n hx)

/-- A function invariant along the chords and across the sides of the points of a curve takes one
value on the curve. -/
theorem eq_start_of_invariant {β : Type*} {f : Γ.SidePoint L.mid L.corner → β} {p : P}
    (hchord : ∀ x, pointCurve L x = p → f (L.chord x) = f x)
    (hjoin : ∀ x, pointCurve L x = p → f (joinPoint x) = f x)
    {x : Γ.SidePoint L.mid L.corner} (hx : pointCurve L x = p) : f x = f (L.start p) := by
  have hit : ∀ n, pointCurve L ((joinPoint ∘ L.chord)^[n] (L.start p)) = p ∧
      f ((joinPoint ∘ L.chord)^[n] (L.start p)) = f (L.start p) := by
    intro n
    induction n with
    | zero => exact ⟨eq_pointCurve (Or.inl ⟨0, rfl⟩), rfl⟩
    | succ n ih =>
      refine ⟨eq_pointCurve (Or.inl ⟨n + 1, rfl⟩), ?_⟩
      rw [Function.iterate_succ_apply', Function.comp_apply,
        hjoin _ (by rw [pointCurve_chord]; exact ih.1), hchord _ ih.1]
      exact ih.2
  rcases entersAt_pointCurve x with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [hx] at hn
    rw [← hn]
    exact (hit n).2
  · rw [hx] at hn
    rw [← hchord x hx, ← hn]
    exact (hit n).2

end LatticeConjectures.Modular
