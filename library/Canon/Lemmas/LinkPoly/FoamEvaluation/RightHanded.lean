/-
Triangulations in space whose cyclic orders follow the right-hand rule.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHandSides
import Mathlib.Tactic.Linarith

/-!
# The right-hand rule at bindings

The laws of a foam that concern only the bindings, together with the right-hand rule, already fix
every turn: seen from an end `v` of a binding with other end `w` it is the right-hand one about
`w - v`.  This is needed to show the link laws of foams constructed in space.

* `GlFoam.Triangulation.IsOrdered`, `GlFoam.Triangulation.IsRightHanded`: the laws at bindings.
* `GlFoam.Triangulation.IsOrdered.turnsTo_iff`: the turn at a binding.
-/

namespace GlFoam

/-- The right-hand order is one of cyclically ordered triples. -/
theorem RightHandOrder.rotate {d u v w : (ℝ × ℝ) × ℝ} (h : RightHandOrder d u v w) :
    RightHandOrder d v w u := by
  unfold RightHandOrder at *
  tauto

/-- Turning the direction round reverses the order, wherever on the line one stands. -/
theorem RightHandOrder.reverse {d u v w : (ℝ × ℝ) × ℝ} (h : RightHandOrder d u v w) :
    RightHandOrder (-d) (u - d) (w - d) (v - d) := by
  have key : ∀ a b, det3 (-d) (a - d) (b - d) = det3 d b a := by
    intro a b
    simp only [det3, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    ring
  unfold RightHandOrder at *
  rw [key, key, key]
  tauto

namespace Triangulation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {next : Fin T × Fin 3 → Fin T × Fin 3}

/-- The laws of a foam at bindings, and the cyclic orders there are those of the right-hand rule
for the points `apex`, one for every side, in place of the third corners. -/
structure IsOrdered (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)
    (apex : Fin T × Fin 3 → (ℝ × ℝ) × ℝ) (next : Fin T × Fin 3 → Fin T × Fin 3) : Prop where
  vertex_injective : ∀ t, Function.Injective (vertex t)
  prev_of_binding : ∀ s, IsBinding vertex s →
    edge vertex (next s) = edge vertex s ∧ next s ≠ s ∧ next (next (next s)) = s
  exists_thick : ∀ s, IsBinding vertex s →
    IsThick vertex next s ∨ IsThick vertex next (next s) ∨ IsThick vertex next (next (next s))
  order : ∀ s, IsThick vertex next s →
    RightHandOrder (tail vertex s - head vertex s) (apex s - head vertex s)
      (apex (next s) - head vertex s) (apex (next (next s)) - head vertex s)

/-- The laws of a foam at bindings and the right-hand rule there. -/
abbrev IsRightHanded (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)
    (next : Fin T × Fin 3 → Fin T × Fin 3) : Prop :=
  IsOrdered vertex (fun s => vertex s.1 (s.2 + 2)) next

namespace IsOrdered

variable {apex : Fin T × Fin 3 → (ℝ × ℝ) × ℝ} (h : IsOrdered vertex apex next)

include h

/-- A dart is determined by its side and its point. -/
theorem dart_eq {d e : (Fin T × Fin 3) × Bool} (hs : e.1 = d.1)
    (hp : dartPoint vertex e = dartPoint vertex d) : e = d :=
  dart_unique h.vertex_injective (by rw [hs]) hp (by rw [hs])

/-- The thick side at a binding and the thin ones after it. -/
theorem exists_thick_side {s : Fin T × Fin 3} (hb : IsBinding vertex s) :
    ∃ a b c, IsThick vertex next a ∧ next a = b ∧ next b = c ∧ next c = a ∧ b ≠ a ∧ c ≠ b ∧
      c ≠ a ∧ (∀ x, edge vertex x = edge vertex s ↔ x = a ∨ x = b ∨ x = c) ∧
      tail vertex b = head vertex a ∧ head vertex b = tail vertex a ∧
      tail vertex c = head vertex a ∧ head vertex c = tail vertex a := by
  classical
  have hb' : ∀ x, edge vertex x = edge vertex s → IsBinding vertex x := by
    intro x hx
    unfold IsBinding sidesAlong at *
    rwa [hx]
  obtain ⟨e1, -, -⟩ := h.prev_of_binding s hb
  obtain ⟨a, ha, hea⟩ : ∃ a, IsThick vertex next a ∧ edge vertex a = edge vertex s := by
    rcases h.exists_thick s hb with hd | hd | hd
    · exact ⟨_, hd, rfl⟩
    · exact ⟨_, hd, e1⟩
    · exact ⟨_, hd, ((h.prev_of_binding _ (hb' _ e1)).1).trans e1⟩
  obtain ⟨f1, n1, f3⟩ := h.prev_of_binding a ha.1
  obtain ⟨f2, n2, -⟩ := h.prev_of_binding _ (hb' _ (f1.trans hea))
  have n3 : next (next a) ≠ a := fun e => n1 (by rw [e] at f3; exact f3)
  have hends : ∀ x, edge vertex x = edge vertex a → tail vertex x ≠ tail vertex a →
      tail vertex x = head vertex a ∧ head vertex x = tail vertex a := fun x hx hne =>
    (Sym2.eq_iff.1 hx).resolve_left fun e => hne e.1
  obtain ⟨g1, g2⟩ := hends _ f1 ha.2.1
  obtain ⟨g3, g4⟩ := hends _ (f2.trans f1) ha.2.2
  refine ⟨a, next a, next (next a), ha, rfl, rfl, f3, n1, n2, n3, fun x => ?_, g1, g2, g3, g4⟩
  have hall : sidesAlong vertex a = {a, next a, next (next a)} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp [sidesAlong]
      · simp [sidesAlong, f1]
      · simp [sidesAlong, f2, f1]
    · rw [Finset.card_insert_of_notMem (by simp [n1.symm, n3.symm]),
        Finset.card_pair n2.symm, show (sidesAlong vertex a).card = 3 from ha.1]
  have hx : x ∈ sidesAlong vertex a ↔ edge vertex x = edge vertex s := by
    simp [sidesAlong, hea]
  rw [← hx, hall]
  simp

/-- At a binding the turn at `v` is the right-hand one about the vector to the other end `w`: if
three darts there are met in this order, the first turns to the second and to no other. -/
theorem turnsTo_iff {d d₁ d₂ y : (Fin T × Fin 3) × Bool} {v w : (ℝ × ℝ) × ℝ}
    (hd : dartPoint vertex d = v) (hd₁ : dartPoint vertex d₁ = v)
    (he : edge vertex d.1 = s(v, w)) (he₁ : edge vertex d₁.1 = s(v, w))
    (he₂ : edge vertex d₂.1 = s(v, w)) (n1 : d₁.1 ≠ d.1) (n2 : d₂.1 ≠ d.1) (n3 : d₂.1 ≠ d₁.1)
    (hb : IsBinding vertex d.1)
    (ho : RightHandOrder (w - v) (apex d.1 - v) (apex d₁.1 - v) (apex d₂.1 - v)) :
    TurnsTo vertex next d y ↔ y = d₁ := by
  classical
  obtain ⟨a, b, c, hth, hab, hbc, hca, m1, m2, m3, hall, g1, g2, g3, g4⟩ := h.exists_thick_side hb
  have horder := h.order a hth
  rw [hab, hbc] at horder
  have hbt : ¬ IsThick vertex next b := fun e => e.2.1 (by rw [hbc, g3, g1])
  have hct : ¬ IsThick vertex next c := fun e => e.2.2 (by rw [hca, hab, g1, g3])
  have hta : tail vertex a ≠ head vertex a := fun e =>
    absurd (h.vertex_injective a.1 e) (by omega)
  have hends : (v = head vertex a ∧ w = tail vertex a) ∨
      (v = tail vertex a ∧ w = head vertex a) := by
    have := ((hall a).2 (Or.inl rfl)).trans he
    rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩
    · exact Or.inl ⟨h2.symm, h1.symm⟩
  have hflag : (d.2 = true ↔ ¬ IsThick vertex next d.1) ↔ v = head vertex a := by
    unfold dartPoint at hd
    rcases (hall d.1).1 rfl with hm | hm | hm <;> rw [hm] at hd ⊢ <;>
      rcases Bool.eq_false_or_eq_true d.2 with hb2 | hb2 <;> simp_all
  obtain ⟨x, hx, hturn⟩ : ∃ x, edge vertex x = edge vertex d.1 ∧
      (∀ z, TurnsTo vertex next d z ↔ z.1 = x ∧ dartPoint vertex z = v) ∧
      ∃ x₂, edge vertex x₂ = edge vertex d.1 ∧ x ≠ d.1 ∧ x₂ ≠ d.1 ∧ x₂ ≠ x ∧
        RightHandOrder (w - v) (apex d.1 - v) (apex x - v) (apex x₂ - v) := by
    rcases hends with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · have hf := hflag.2 hv
      have hz : ∀ z, TurnsTo vertex next d z ↔ z.1 = next d.1 ∧ dartPoint vertex z = v := by
        intro z
        refine ⟨fun hz => ?_, fun hz => ⟨hz.2.trans hd.symm,
          by rw [hz.1]; exact (h.prev_of_binding _ hb).1, fun _ => Or.inl ⟨hz.1, hf⟩,
          fun e => absurd hb e⟩⟩
        rcases hz.2.2.1 hb with ⟨z1, -⟩ | ⟨-, z2⟩
        · exact ⟨z1, hz.1.trans hd⟩
        · cases hb2 : d.2 <;> simp_all
      refine ⟨next d.1, (h.prev_of_binding _ hb).1, hz, ?_⟩
      rcases (hall d.1).1 rfl with hm | hm | hm <;> rw [hm]
      · rw [hab]
        exact ⟨c, (hall c).2 (by simp) |>.trans (by rw [hm]), m1, m3, m2,
          by rw [hv, hw]; exact horder⟩
      · rw [hbc]
        exact ⟨a, (hall a).2 (by simp) |>.trans (by rw [hm]), m2, m1.symm, m3.symm,
          by rw [hv, hw]; exact horder.rotate⟩
      · rw [hca]
        exact ⟨b, (hall b).2 (by simp) |>.trans (by rw [hm]), m3.symm, m2.symm, m1,
          by rw [hv, hw]; exact horder.rotate.rotate⟩
    · have hf : ¬ (d.2 = true ↔ ¬ IsThick vertex next d.1) := fun e =>
        hta (hv.symm.trans (hflag.1 e))
      have hb1 : IsBinding vertex (next d.1) := by
        have e1 := (h.prev_of_binding _ hb).1
        unfold IsBinding sidesAlong at *
        rwa [e1]
      have e2 : edge vertex (next (next d.1)) = edge vertex d.1 :=
        (h.prev_of_binding _ hb1).1.trans (h.prev_of_binding _ hb).1
      have hf2 : (d.2 = true ↔ IsThick vertex next d.1) := by cases hb2 : d.2 <;> simp_all
      have hz : ∀ z, TurnsTo vertex next d z ↔
          z.1 = next (next d.1) ∧ dartPoint vertex z = v := by
        intro z
        refine ⟨fun hz => ?_, fun hz => ⟨hz.2.trans hd.symm, by rw [hz.1, e2],
          fun _ => Or.inr ⟨hz.1, hf2⟩, fun e => absurd hb e⟩⟩
        rcases hz.2.2.1 hb with ⟨-, z2⟩ | ⟨z1, -⟩
        · exact absurd z2 hf
        · exact ⟨z1, hz.1.trans hd⟩
      have hrev := horder.reverse
      have h0 : w - v = -(tail vertex a - head vertex a) := by rw [hv, hw, neg_sub]
      have hsub : ∀ x : (ℝ × ℝ) × ℝ,
          x - head vertex a - (tail vertex a - head vertex a) = x - v := fun x => by
        rw [hv, sub_sub_sub_cancel_right]
      rw [hsub, hsub, hsub, ← h0] at hrev
      refine ⟨next (next d.1), e2, hz, ?_⟩
      rcases (hall d.1).1 rfl with hm | hm | hm <;> rw [hm]
      · rw [hab, hbc]
        exact ⟨b, (hall b).2 (by simp) |>.trans (by rw [hm]), m3, m1, m2.symm, hrev⟩
      · rw [hbc, hca]
        exact ⟨c, (hall c).2 (by simp) |>.trans (by rw [hm]), m1.symm, m2, m3, hrev.rotate.rotate⟩
      · rw [hca, hab]
        exact ⟨a, (hall a).2 (by simp) |>.trans (by rw [hm]), m2.symm, m3.symm, m1.symm,
          hrev.rotate⟩
  obtain ⟨hz, x₂, hx₂, k1, k2, k3, hox⟩ := hturn
  have hthree : ∀ u, edge vertex u = edge vertex d.1 → u = d.1 ∨ u = x ∨ u = x₂ := by
    intro u hu
    have hc : (sidesAlong vertex d.1) = {d.1, x, x₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl | rfl <;> simp [sidesAlong, hx, hx₂]
      · rw [Finset.card_insert_of_notMem (by simp [k1.symm, k2.symm]),
          Finset.card_pair k3.symm, show (sidesAlong vertex d.1).card = 3 from hb]
    have := (show u ∈ sidesAlong vertex d.1 by simp [sidesAlong, hu])
    rw [hc] at this
    simpa using this
  have hx1 : d₁.1 = x := by
    rcases hthree d₁.1 (he₁.trans he.symm) with e | e | e
    · exact absurd e n1
    · exact e
    · rcases hthree d₂.1 (he₂.trans he.symm) with e' | e' | e'
      · exact absurd e' n2
      · rw [e, e'] at ho
        exact absurd ho (not_rightHandOrder_swap hox)
      · exact absurd (e'.trans e.symm) n3
  rw [hz, ← hx1]
  exact ⟨fun hy => h.dart_eq hy.1 (hy.2.trans hd₁.symm), fun hy => by rw [hy]; exact ⟨rfl, hd₁⟩⟩

end IsOrdered

end Triangulation

end GlFoam
