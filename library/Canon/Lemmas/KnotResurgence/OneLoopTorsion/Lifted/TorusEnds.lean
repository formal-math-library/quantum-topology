/-
The flag at an end of an edge that carries the disc of the edge.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SpineChains

/-!
# Flags at the ends of edges

At each end of an edge, a vertex of the cusp triangulation, exactly one flag bounds a non-zero
multiple of the disc of the edge: the one at the second side of the face where the cycle of the
edge closes up.  Its multiple is `1` or `-1`.

* `TuraevViro.GluedTetrahedra.endCoeff`: the multiple at one end.
* `TuraevViro.GluedTetrahedra.exists_endFlag`: there is exactly one flag and its multiple is a sign.
-/

noncomputable section

open Function Equiv
open scoped Classical

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (h : T.IsOrientedIdeal)

/-- The corner at which the edge of a flag ends. -/
def flagCorner (z : T.LiftedFlag x₀) : T.Corner :=
  ⟨(z.1, z.2.1 0, z.2.1 1), z.2.1.injective.ne (by decide)⟩

/-- The multiple of the disc that a flag bounds, for flags at one end of an edge. -/
def endCoeff (v : T.CuspVertex) (z : T.LiftedFlag x₀) : ℤ :=
  if T.vertexAt (flagCorner z) = v then flagCoeff h z else 0

include h in
/-- The two ends of an edge are different. -/
theorem vertexAt_reverse_ne (s : T.Wedge) :
    T.vertexAt (Wedge.corner T (Wedge.reverse T s)) ≠ T.vertexAt (Wedge.corner T s) := by
  intro e
  rcases em ((nextWedgePerm h).SameCycle s (Wedge.reverse T s)) with hc | hc
  · exact not_sameCycle_reverse h s hc
  · exact hc (sameCycle_of_vertexAt_eq h e.symm)

/-- **At an end of an edge one flag bounds the disc, once.** -/
theorem exists_endFlag (v : T.CuspVertex) :
    ∃ (t : T.Tet) (π : Perm (Fin 4)) (k : ℤ), (k = 1 ∨ k = -1) ∧
      T.vertexAt ⟨(t, π 0, π 1), π.injective.ne (by decide)⟩ = v ∧
        ∀ z : T.LiftedFlag x₀, endCoeff h v z = if z.1 = t ∧ z.2.1 = π then k else 0 := by
  set e := CuspVertex.edge T v with he
  set u : ℕ → T.Wedge := fun i => (nextWedge h)^[i] (repWedge e) with hu
  obtain ⟨l, hl⟩ : ∃ l, edgeLength h e = l + 1 :=
    ⟨edgeLength h e - 1, by have := edgeLength_pos h e; omega⟩
  have hV : ∀ i, T.vertexAt (Wedge.corner T (u i)) = T.vertexAt (Wedge.corner T (repWedge e)) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show u (i + 1) = nextWedge h (u i) from iterate_succ_apply' _ i _,
        vertexAt_nextWedge h, ih]
  have hopp : ∀ i j, T.vertexAt (Wedge.corner T (Wedge.reverse T (u i))) ≠
      T.vertexAt (Wedge.corner T (u j)) := fun i j => by
    rw [hV j, ← hV i]
    exact vertexAt_reverse_ne h _
  -- the multiple of a flag at the wedge in place `i`
  have hcoeff : ∀ (z : T.LiftedFlag x₀) (i : ℕ), i < edgeLength h e → z.1 = (u i).1 →
      (z.2.1 0 = (u i).2.1 0 ∧ z.2.1 1 = (u i).2.1 1 ∨
        z.2.1 0 = (u i).2.1 1 ∧ z.2.1 1 = (u i).2.1 0) →
      flagCoeff h z = if (T.side.symm (z.1, z.2.1 3)).2 then
        if (u i).2.1 2 = z.2.1 3 then (if i + 1 = edgeLength h e then -1 else 0)
        else (if i = 0 then 1 else 0) else 0 := by
    intro z i hi ht hπ
    obtain ⟨a, b, c⟩ := flagWedge_spec (T := T) z.1 z.2.1
    have hor := Wedge.eq_or_reverse (s := u i) (u := flagWedge z.1 z.2.1) (a.trans ht)
      (by rw [b, c]; exact hπ)
    obtain ⟨hed, hp, hw⟩ := place_eq h (s := flagWedge z.1 z.2.1) hi (by
      rcases hor with e' | e'
      · exact Or.inl e'.symm
      · exact Or.inr (by rw [e', Wedge.reverse_reverse]))
    simp only [flagCoeff, flagFace, hed, hp, hw]
    rfl
  have hwrap : (T.side.symm ((u 0).1, (u 0).2.1 3)).2 =
      !(T.side.symm ((u l).1, (u l).2.1 2)).2 := by
    obtain ⟨f, b, hf⟩ := T.exists_side_eq ((u l).1, (u l).2.1 2)
    have h3 := nextWedge_three h (u l)
    rw [show nextWedge h (u l) = u 0 by
      rw [hu]; show nextWedge h ((nextWedge h)^[l] _) = _
      rw [← iterate_succ_apply' (nextWedge h) l, Nat.succ_eq_add_one, ← hl, iterate_edgeLength]
      rfl, show (u l).1 = (T.side (f, b)).1 by rw [hf],
      show (u l).2.1 2 = (T.side (f, b)).2 by rw [hf]] at h3
    rw [← hf]
    cases b
    · rw [T.neighbourSide_side_false] at h3
      rw [h3, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    · rw [T.neighbourSide_side_true] at h3
      rw [h3, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
  -- the place and the side of the flag
  obtain ⟨i₀, b₀, k, hk, hb0, hb1, hi₀, hside, hk₀, hval⟩ : ∃ (i₀ : ℕ) (b₀ : Fin 4) (k : ℤ),
      (k = 1 ∨ k = -1) ∧ b₀ ≠ (u i₀).2.1 0 ∧ b₀ ≠ (u i₀).2.1 1 ∧ i₀ < edgeLength h e ∧
        (T.side.symm ((u i₀).1, b₀)).2 = true ∧
          (if (u i₀).2.1 2 = b₀ then (if i₀ + 1 = edgeLength h e then (-1 : ℤ) else 0)
            else (if i₀ = 0 then 1 else 0)) = k ∧
          ∀ i b, i < edgeLength h e → b ≠ (u i).2.1 0 → b ≠ (u i).2.1 1 →
            (T.side.symm ((u i).1, b)).2 = true →
            (if (u i).2.1 2 = b then (if i + 1 = edgeLength h e then (-1 : ℤ) else 0)
              else (if i = 0 then 1 else 0)) ≠ 0 → i = i₀ ∧ b = b₀ := by
    have key : ∀ (σ : Perm (Fin 4)) (b : Fin 4), b ≠ σ 0 → b ≠ σ 1 → σ 2 ≠ b → b = σ 3 := by
      decide
    cases hbx : (T.side.symm ((u l).1, (u l).2.1 2)).2
    · refine ⟨0, (u 0).2.1 3, 1, Or.inl rfl, (u 0).2.1.injective.ne (by decide),
        (u 0).2.1.injective.ne (by decide), by omega, by rw [hwrap, hbx]; rfl,
        by rw [if_neg ((u 0).2.1.injective.ne (by decide)), if_pos rfl],
        fun i b hi h0 h1 hs hne => ?_⟩
      by_cases h2 : (u i).2.1 2 = b
      · rw [if_pos h2] at hne
        obtain rfl : i = l := by
          by_contra hil
          exact hne (if_neg (by omega))
        rw [← h2, hbx] at hs
        exact Bool.noConfusion hs
      · rw [if_neg h2] at hne
        obtain rfl : i = 0 := by
          by_contra hi0
          exact hne (if_neg hi0)
        exact ⟨rfl, key _ b h0 h1 h2⟩
    · refine ⟨l, (u l).2.1 2, -1, Or.inr rfl, (u l).2.1.injective.ne (by decide),
        (u l).2.1.injective.ne (by decide), by omega, hbx, by rw [if_pos rfl, if_pos hl.symm],
        fun i b hi h0 h1 hs hne => ?_⟩
      by_cases h2 : (u i).2.1 2 = b
      · rw [if_pos h2] at hne
        obtain rfl : i = l := by
          by_contra hil
          exact hne (if_neg (by omega))
        exact ⟨rfl, h2.symm⟩
      · rw [if_neg h2] at hne
        obtain rfl : i = 0 := by
          by_contra hi0
          exact hne (if_neg hi0)
        rw [key _ b h0 h1 h2, hwrap, hbx] at hs
        exact Bool.noConfusion hs
  -- the end
  obtain ⟨s, hs, hsv⟩ : ∃ s, (s = u i₀ ∨ s = Wedge.reverse T (u i₀)) ∧
      T.vertexAt (Wedge.corner T s) = v := by
    have hedge : CuspVertex.edge T (T.vertexAt (Wedge.corner T (u i₀))) = CuspVertex.edge T v := by
      rw [← Wedge.edgeClass_eq, ← he]
      exact edgeClass_iterate h e i₀
    rcases CuspVertex.eq_or_opposite hedge with hv | hv
    · exact ⟨_, Or.inl rfl, hv.symm⟩
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [hv]
      refine congrArg T.vertexAt (Subtype.ext ?_)
      simp [Wedge.corner, Wedge.reverse, Perm.mul_apply,
        show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 1 = 1 by decide,
        show swap (0 : Fin 4) 1 0 = 1 by decide, show swap (0 : Fin 4) 1 1 = 0 by decide]
  have hs01 : s.1 = (u i₀).1 ∧ (s.2.1 0 = (u i₀).2.1 0 ∧ s.2.1 1 = (u i₀).2.1 1 ∨
      s.2.1 0 = (u i₀).2.1 1 ∧ s.2.1 1 = (u i₀).2.1 0) := by
    rcases hs with rfl | rfl
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inr (by simp [Wedge.reverse, Perm.mul_apply, swap_apply_def])⟩
  obtain ⟨π, hπ0, hπ1, hπ3⟩ := (by decide +kernel : ∀ (σ : Perm (Fin 4)) (b : Fin 4),
    b ≠ σ 0 → b ≠ σ 1 → ∃ π : Perm (Fin 4), π 0 = σ 0 ∧ π 1 = σ 1 ∧ π 3 = b) s.2.1 b₀
    (by rcases hs01.2 with ⟨e0, -⟩ | ⟨e0, -⟩ <;> rw [e0] <;> assumption)
    (by rcases hs01.2 with ⟨-, e1⟩ | ⟨-, e1⟩ <;> rw [e1] <;> assumption)
  refine ⟨s.1, π, k, hk, ?_, fun z => ?_⟩
  · rw [← hsv]
    exact congrArg T.vertexAt (Subtype.ext (by simp [Wedge.corner, hπ0, hπ1]))
  by_cases hz : z.1 = s.1 ∧ z.2.1 = π
  · rw [if_pos hz, endCoeff, if_pos, hcoeff z i₀ hi₀ (hz.1.trans hs01.1) (by
      rw [hz.2, hπ0, hπ1]; exact hs01.2), hz.2, hπ3, hz.1, hs01.1, hside, if_pos rfl]
    · exact hk₀
    · rw [← hsv]
      exact congrArg T.vertexAt (Subtype.ext (by simp [flagCorner, Wedge.corner, hz, hπ0, hπ1]))
  · rw [if_neg hz, endCoeff]
    split_ifs with hv
    · by_contra hne
      set w := flagWedge z.1 z.2.1 with hwdef
      obtain ⟨a, b, c⟩ := flagWedge_spec (T := T) z.1 z.2.1
      have hcw : T.vertexAt (Wedge.corner T w) = v := by
        rw [← hv]
        exact congrArg T.vertexAt (Subtype.ext (by simp [flagCorner, Wedge.corner, w, a, b, c]))
      have hwe : Wedge.edgeClass T w = e := by rw [Wedge.edgeClass_eq, hcw]
      obtain ⟨i, hi, hor⟩ := exists_iterate_eq h w
      rw [hwe] at hi hor
      have h01 : z.1 = (u i).1 ∧ (z.2.1 0 = (u i).2.1 0 ∧ z.2.1 1 = (u i).2.1 1 ∨
          z.2.1 0 = (u i).2.1 1 ∧ z.2.1 1 = (u i).2.1 0) := by
        rcases hor with e' | e' <;> simp only [hu, e']
        · exact ⟨a.symm, Or.inl ⟨b.symm, c.symm⟩⟩
        · exact ⟨a.symm, Or.inr
            (by simp [Wedge.reverse, Perm.mul_apply, swap_apply_def, w, b, c])⟩
      rw [hcoeff z i hi h01.1 h01.2] at hne
      by_cases hsd : (T.side.symm (z.1, z.2.1 3)).2 = true
      swap; · exact hne (if_neg hsd)
      rw [if_pos hsd] at hne
      have hb : z.2.1 3 ≠ (u i).2.1 0 ∧ z.2.1 3 ≠ (u i).2.1 1 := by
        rcases h01.2 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
          exact ⟨by first | (rw [← e0]; exact z.2.1.injective.ne (by decide))
                          | (rw [← e1]; exact z.2.1.injective.ne (by decide)),
            by first | (rw [← e1]; exact z.2.1.injective.ne (by decide))
                     | (rw [← e0]; exact z.2.1.injective.ne (by decide))⟩
      obtain ⟨rfl, h3⟩ := hval i (z.2.1 3) hi hb.1 hb.2 (by rw [← h01.1]; exact hsd) hne
      have hsw : s.2.1 0 = z.2.1 0 ∧ s.2.1 1 = z.2.1 1 := by
        have hsame : s = w := by
          rcases hs with rfl | rfl <;> rcases hor with e' | e'
          · exact e'
          · exact absurd (hcw.trans hsv.symm) (by
              rw [← Wedge.reverse_reverse (T := T) w, ← e']; exact hopp _ _)
          · exact absurd (hsv.trans hcw.symm) (by rw [← e']; exact hopp _ _)
          · show Wedge.reverse T (u i) = w
            rw [show u i = Wedge.reverse T w from e', Wedge.reverse_reverse]
        rw [hsame]
        exact ⟨b, c⟩
      refine hz ⟨h01.1.trans hs01.1.symm, (by decide +kernel : ∀ σ σ' : Perm (Fin 4),
        σ 0 = σ' 0 → σ 1 = σ' 1 → σ 3 = σ' 3 → σ = σ') _ _ ?_ ?_ ?_⟩
      · rw [hπ0, hsw.1]
      · rw [hπ1, hsw.2]
      · rw [hπ3, h3]
    · rfl

end TuraevViro.GluedTetrahedra

end
