/-
Lemmas only: arrow edges after pushes and the squares pushed at them.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.DeadSides
import Canon.Lemmas.FloerLinks.Detection.Forest.Plan
import Canon.Lemmas.FloerLinks.Detection.Tongue.Schedule

/-!
# Arrow edges and pushes

In a sampled chain an edge off the curve has at most one square besides its lowest pair, of level
at least `2`, and an edge of the curve has two squares.  So once a forest is pushed an arrow edge at
which neither of its two squares was pushed has every square alone with its sign there among them
(`FloerLinks.Detection.PushForest.IsReached.eq_or_eq_of_isAloneAt`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} [DecidableEq ι] {sq : ι → Square} {a b : TongueState ι} {F : PushForest sq a}
  {x y z : ι} {u v : Vertex}

/-- Squares that are not pushed keep their signs on an edge. -/
theorem PushForest.IsReached.edgeSign_of_notMem (hb : F.IsReached F.pushed b)
    (hx : x ∉ F.pushed) : edgeSign sq b.τ x u v = edgeSign sq a.τ x u v := by
  rw [edgeSign, edgeSign, hb.2.2.1, if_neg hx]

/-- **A square alone with its sign is one of two unpushed squares at an arrow edge.** -/
theorem PushForest.IsReached.eq_or_eq_of_isAloneAt (hb : F.IsReached F.pushed b)
    (h : IsArrowEdge sq b x y u v) (hx : x ∉ F.pushed) (hy : y ∉ F.pushed)
    (hz : IsAloneAt sq a.τ z u v) : z = x ∨ z = y := by
  obtain ⟨-, -, -, hxe, hye⟩ := h
  rw [hb.edgeSign_of_notMem hx] at hxe hye
  rw [hb.edgeSign_of_notMem hy] at hye
  rcases edgeSign_cases (sq := sq) (τ := a.τ) z u v with e | e | e
  · exact absurd e hz.1
  all_goals
    rcases edgeSign_cases (sq := sq) (τ := a.τ) x u v with e' | e' | e'
    · exact absurd e' hxe
    all_goals first
      | exact .inl (hz.2 x (by omega)).symm
      | exact .inr (hz.2 y (by omega)).symm

variable [Fintype ι] {lo hi : Vertex}

end FloerLinks.Detection
