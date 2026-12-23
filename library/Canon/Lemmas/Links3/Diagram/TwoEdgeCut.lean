/-
The arcs of a diagram code after a cut across two arcs are planar.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.PieceRestrict
import Canon.Lemmas.StandardForms.TuraevGenusZero.CutFlows

/-!
# Closing up the two sides of a two-edge cut

Let exactly two arcs of a diagram code join the crossings with `S c = false` to those with
`S c = true`, and let `p` and `q` be the outer ends of these arcs.  When the two outer ends are
joined to each other, and the two inner ends as well (`Diagram.detach`), the arcs are again those of
a diagram on the sphere.

* `Published3.TwoEdgeCutLemmas.isPlanarPairing_detach`: the arcs closed up are planar.
* `Published3.TwoEdgeCutLemmas.isPlanarPairing_of_side`: so are those between the crossings of one
  side, with any numbering of these crossings.
-/

open Diagram StandardForms.TuraevGenusZero

namespace Published3.TwoEdgeCutLemmas

section Detach

variable {α : Type*} [DecidableEq α] {e : α → α} {a b : α}

/-- The first of two detached points is joined to the second. -/
theorem detach_fst (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hab : a ≠ b) :
    detach e a b a = b := by
  rw [detach, Equiv.swap_apply_left, he, Equiv.swap_apply_of_ne_of_ne hab.symm (hne b).symm]

/-- The second of two detached points is joined to the first. -/
theorem detach_snd (hne : ∀ d, e d ≠ d) (hab : a ≠ b) : detach e a b b = a := by
  rw [detach, Equiv.swap_apply_of_ne_of_ne hab.symm (hne b).symm, Equiv.swap_apply_right]

/-- The former partner of the first detached point is joined to that of the second. -/
theorem detach_edge_fst (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hab : a ≠ b) :
    detach e a b (e a) = e b := by
  have h : e a ≠ e b := fun h => hab (by rw [← he a, h, he])
  rw [detach, Equiv.swap_apply_of_ne_of_ne (hne a) h, he, Equiv.swap_apply_left]

/-- The former partner of the second detached point is joined to that of the first. -/
theorem detach_edge_snd (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hab : a ≠ b) :
    detach e a b (e b) = e a := by
  have h : e a ≠ e b := fun h => hab (by rw [← he a, h, he])
  rw [detach, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hne a) h]

/-- All other points keep their partners. -/
theorem detach_of_ne (he : ∀ d, e (e d) = d) {d : α} (h₁ : d ≠ a) (h₂ : d ≠ b) (h₃ : d ≠ e a)
    (h₄ : d ≠ e b) : detach e a b d = e d := by
  have h : ∀ {x}, d ≠ e x → e d ≠ x := fun h h' => h (by rw [← h', he])
  have h' : ∀ {x}, d ≠ x → e d ≠ e x := fun h h' => h (by rw [← he d, h', he])
  rw [detach, Equiv.swap_apply_of_ne_of_ne h₁ h₄, Equiv.swap_apply_of_ne_of_ne (h h₃) (h' h₂)]

end Detach

variable {D : PD} {S : D.Crossing → Bool} {p q : D.Dart}

/-- A dart that is no end of an arc of the cut lies on the same side as the other end of its arc. -/
theorem side_edge_of_ne (h : IsTwoCut D S p q) {d : D.Dart} (h₁ : d ≠ p) (h₂ : d ≠ q)
    (h₃ : d ≠ D.edge p) (h₄ : d ≠ D.edge q) : S (D.edge d).1 = S d.1 := by
  cases hd : S d.1 <;> cases he : S (D.edge d).1
  · rfl
  · exact ((h.boundary d hd he).elim h₁ h₂).elim
  · rcases h.boundary (D.edge d) he (by rw [D.edge_edge]; exact hd) with e | e
    · exact (h₃ (by rw [← e, D.edge_edge])).elim
    · exact (h₄ (by rw [← e, D.edge_edge])).elim
  · rfl

/-- The arcs closed up join darts on one side. -/
theorem side_detach (h : IsTwoCut D S p q) (d : D.Dart) : S (detach D.edge p q d).1 = S d.1 := by
  by_cases h₁ : d = p
  · rw [h₁, detach_fst D.edge_edge D.edge_ne h.ne, h.outside_left, h.outside_right]
  by_cases h₂ : d = q
  · rw [h₂, detach_snd D.edge_ne h.ne, h.outside_left, h.outside_right]
  by_cases h₃ : d = D.edge p
  · rw [h₃, detach_edge_fst D.edge_edge D.edge_ne h.ne, h.inside_left, h.inside_right]
  by_cases h₄ : d = D.edge q
  · rw [h₄, detach_edge_snd D.edge_edge D.edge_ne h.ne, h.inside_left, h.inside_right]
  rw [detach_of_ne D.edge_edge h₁ h₂ h₃ h₄, side_edge_of_ne h h₁ h₂ h₃ h₄]

/-- Following an arc closed up twice returns to its first end. -/
theorem detach_detach (p q d : D.Dart) : detach D.edge p q (detach D.edge p q d) = d := by
  simp [detach, D.edge_edge]

/-- The two ends of an arc closed up are different. -/
theorem detach_ne (p q d : D.Dart) : detach D.edge p q d ≠ d := fun e => by
  rw [detach, Equiv.swap_apply_eq_iff] at e
  exact D.edge_ne _ e

/-- The potential of a flow on one side of the cut: `z` is a flow for the arcs closed up, and `g` is
a potential of a flow of the code that agrees with `z` on the side `b`. -/
theorem exists_potential (h : IsTwoCut D S p q) (z : D.Dart → ℤ)
    (hz : ∀ d, z (detach D.edge p q d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) (b : Bool) :
    ∃ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) ∧
      ∀ d, S d.1 = b → (z d : ℚ) = g d - g (D.edge d) := by
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨t, ht⟩ : ∃ t, t = componentFlow o p := ⟨_, rfl⟩
  have hte : ∀ d, t (D.edge d) = -t d := by rw [ht]; exact componentFlow_edge o p
  have htc : ∀ c, ∑ i : ZMod 4, t (c, i) = 0 := by rw [ht]; exact sum_componentFlow o p
  have htp : t p * t p = 1 := by
    simp only [ht, componentFlow, if_true]
    cases o.out p <;> simp
  have htq : t q = -t p := by rw [ht]; exact h.componentFlow_right o
  have hzq : z q = -z p := by rw [← hz p, detach_fst D.edge_edge D.edge_ne h.ne]
  have hzq' : z (D.edge q) = -z (D.edge p) := by
    rw [← hz (D.edge p), detach_edge_fst D.edge_edge D.edge_ne h.ne]
  -- the flow along the strand through the cut that continues `z`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = if b then -z (D.edge p) * t p else z p * t p := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : D.Dart → ℤ, z' = fun d => if S d.1 = b then z d else m * t d :=
    ⟨_, rfl⟩
  have hcut : ∀ d, d = p ∨ d = q → z' (D.edge d) = -z' d := by
    rintro d (rfl | rfl)
    · cases b
      · simp only [hz', h.outside_left, h.inside_left, hm, hte]
        simp only [Bool.true_eq_false, if_false, if_true, Bool.false_eq_true]
        linear_combination (-z d) * htp
      · simp only [hz', h.outside_left, h.inside_left, hm]
        simp only [if_true, Bool.false_eq_true, if_false]
        linear_combination (-z (D.edge d)) * htp
    · cases b
      · simp only [hz', h.outside_right, h.inside_right, hm, hte, htq, hzq]
        simp only [Bool.true_eq_false, if_false, if_true, Bool.false_eq_true]
        linear_combination (z p) * htp
      · simp only [hz', h.outside_right, h.inside_right, hm, htq, hzq']
        simp only [if_true, Bool.false_eq_true, if_false]
        linear_combination (z (D.edge p)) * htp
  obtain ⟨g, hg, hgz⟩ := exists_flow_potential D.edge D.edge_edge D.edge_ne
    ((isPlanarPairing_iff D.edge_edge).1 D.planar.out) z'
    (fun d => by
      by_cases h₁ : d = p
      · exact hcut d (Or.inl h₁)
      by_cases h₂ : d = q
      · exact hcut d (Or.inr h₂)
      by_cases h₃ : d = D.edge p
      · have := hcut p (Or.inl rfl)
        rw [h₃, D.edge_edge]
        omega
      by_cases h₄ : d = D.edge q
      · have := hcut q (Or.inr rfl)
        rw [h₄, D.edge_edge]
        omega
      have hs := side_edge_of_ne h h₁ h₂ h₃ h₄
      have hd := hz d
      rw [detach_of_ne D.edge_edge h₁ h₂ h₃ h₄] at hd
      simp only [hz', hs, hd, hte]
      split_ifs <;> ring)
    (fun c => by
      by_cases hS : S c = b
      · simpa [hz', hS] using hc c
      · simp only [hz', hS, if_false, ← Finset.mul_sum, htc, mul_zero])
  exact ⟨g, hg, fun d hd => by rw [← hgz d, hz']; simp [hd]⟩

/-- **The two sides of a two-edge cut can be closed up in the plane**: the arcs satisfy Euler's
formula for the sphere. -/
theorem isPlanarPairing_detach (h : IsTwoCut D S p q) :
    IsPlanarPairing (detach D.edge p q) := by
  refine ⟨detach_detach p q, faceCount_eq_of_flows _ _ (detach_ne p q) fun z hz hc => ?_⟩
  choose g hg hgz using exists_potential h z hz hc
  have hr : ∀ b d, g b (D.rot d) = g b (D.edge d) := fun b d => by
    have := hg b (D.edge d)
    rwa [D.edge_edge] at this
  have hl : ∀ b, g b p = g b (D.edge q) := fun b => h.potential_left (hg b)
  have hr' : ∀ b, g b q = g b (D.edge p) := fun b => h.potential_right (hg b)
  have hs : ∀ d, S (detach D.edge p q d).1 = S d.1 := side_detach h
  refine ⟨fun d => g (S d.1) d, fun d => ?_, fun d => ?_⟩
  · show g (S (detach D.edge p q d).1) (D.rot (detach D.edge p q d)) = g (S d.1) d
    rw [hs, hr]
    by_cases h₁ : d = p
    · rw [h₁, detach_fst D.edge_edge D.edge_ne h.ne, ← hl]
    by_cases h₂ : d = q
    · rw [h₂, detach_snd D.edge_ne h.ne, ← hr']
    by_cases h₃ : d = D.edge p
    · rw [h₃, detach_edge_fst D.edge_edge D.edge_ne h.ne, D.edge_edge, hr']
    by_cases h₄ : d = D.edge q
    · rw [h₄, detach_edge_snd D.edge_edge D.edge_ne h.ne, D.edge_edge, hl]
    rw [detach_of_ne D.edge_edge h₁ h₂ h₃ h₄, D.edge_edge]
  · show (z d : ℚ) = g (S d.1) d - g (S (detach D.edge p q d).1) (detach D.edge p q d)
    rw [hs, hgz _ d rfl]
    congr 1
    by_cases h₁ : d = p
    · rw [h₁, detach_fst D.edge_edge D.edge_ne h.ne, ← hr']
    by_cases h₂ : d = q
    · rw [h₂, detach_snd D.edge_ne h.ne, ← hl]
    by_cases h₃ : d = D.edge p
    · rw [h₃, detach_edge_fst D.edge_edge D.edge_ne h.ne, D.edge_edge, hl]
    by_cases h₄ : d = D.edge q
    · rw [h₄, detach_edge_snd D.edge_edge D.edge_ne h.ne, D.edge_edge, hr']
    rw [detach_of_ne D.edge_edge h₁ h₂ h₃ h₄]

/-- **Each side of a two-edge cut, closed up, is planar**: arcs `edge` on numbers of crossings that
correspond to the arcs closed up satisfy Euler's formula for the sphere. -/
theorem isPlanarPairing_of_side (h : IsTwoCut D S p q) {k : ℕ} {e : Fin k → D.Crossing}
    (he : Function.Injective e) (edge : Fin k × ZMod 4 → Fin k × ZMod 4)
    (hedge : ∀ d, (e (edge d).1, (edge d).2) = detach D.edge p q (e d.1, d.2)) :
    IsPlanarPairing edge := by
  let D' : PD :=
    { D with
      edge := detach D.edge p q
      edge_edge := detach_detach p q
      edge_ne := detach_ne p q
      planar := ⟨isPlanarPairing_detach h⟩ }
  let e' : Fin k ↪ D'.Crossing := ⟨e, he⟩
  have he' : ∀ j i, ∃ j', e' j' = (D'.edge (e' j, i)).1 := fun j i =>
    ⟨(edge (j, i)).1, congrArg Prod.fst (hedge (j, i))⟩
  have hE : edge = D'.restrictEdge e' he' := funext fun d =>
    D'.restrictDart_injective e' ((hedge d).trans (D'.restrictDart_restrictEdge e' he' d).symm)
  rw [hE]
  exact D'.isPlanarPairing_restrictEdge e' he'

end Published3.TwoEdgeCutLemmas
