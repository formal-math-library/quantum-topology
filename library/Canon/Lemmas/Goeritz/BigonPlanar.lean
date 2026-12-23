/-
A planar code with a bigon whose two outer corners lie in one face falls apart when the bigon is
removed.
-/
import Canon.Lemmas.Goeritz.Form
import Canon.Lemmas.Diagram.CrossingPotential

/-!
# Bigons in planar codes

Let two arcs of a planar code bound a face with two sides, between the crossings of the darts
`a` and `b`, and suppose that the two corners opposite to this face at the two crossings lie in
one face.  Then a closed curve through the bigon, the two crossings and that face separates the
two strands of the bigon: pulling the strands apart disconnects the code.  In terms of functions
on the darts, `Goeritz.exists_separating_of_isPlanar` produces a function that is constant on the
faces of the code with the two crossings erased, is not seen by its corner form, and separates the
two faces into which the outer face splits.
-/

namespace Goeritz

open Diagram

/-- **Separation at a bigon.**  In a planar code let the arcs leaving at the darts after `a` and
after `b` end at `b` and at `a`, so that they bound a face with two sides, and let every function
that is constant around the faces take the same value at the two corners `rot (opp a)` and
`rot (opp b)` opposite to that face.  Then there is a function `χ` on the darts which is constant
around the faces of the code with the crossings of `a` and `b` erased, takes equal values at
opposite corners of every other crossing, and whose values at `rot (opp a)` and `rot (opp b)`
differ by one. -/
theorem exists_separating_of_isPlanar {D : PD} (hp : D.IsPlanar) {a b : D.Dart}
    (hab : a.1 ≠ b.1) (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = a)
    (hface : ∀ u : D.Dart → ℝ, (∀ d, u (D.rot (D.edge d)) = u d) →
      u (D.rot (D.opp a)) = u (D.rot (D.opp b))) :
    ∃ χ : D.Dart → ℝ,
      (∀ v, χ (D.rot (D.edge (if v.1 ∈ [a.1, b.1] then D.rot v else v))) = χ v) ∧
      (∀ v, v.1 ∉ [a.1, b.1] → χ (D.opp v) = χ v) ∧
      χ (D.rot (D.opp a)) - χ (D.rot (D.opp b)) = -1 := by
  classical
  -- indicator functions of darts
  let ind : D.Dart → D.Dart → ℝ := fun x v => if v = x then 1 else 0
  have ind_rot : ∀ x v, ind (D.rot x) (D.rot v) = ind x v := by
    intro x v
    show (if D.rot v = D.rot x then (1 : ℝ) else 0) = if v = x then 1 else 0
    have : D.rot v = D.rot x ↔ v = x := D.rotPerm.injective.eq_iff
    rw [if_congr this rfl rfl]
  have ind_edge : ∀ x v, ind x (D.edge v) = ind (D.edge x) v := by
    intro x v
    show (if D.edge v = x then (1 : ℝ) else 0) = if v = D.edge x then 1 else 0
    have : D.edge v = x ↔ v = D.edge x :=
      ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
    rw [if_congr this rfl rfl]
  have ind_ne : ∀ x v : D.Dart, v.1 ≠ x.1 → ind x v = 0 := by
    intro x v h
    exact if_neg fun h' => h (by rw [h'])
  have ind_self : ∀ x, ind x x = 1 := fun x => if_pos rfl
  have sum_ind : ∀ (u : D.Dart → ℝ) (x : D.Dart), ∑ d, u d * ind x d = u x := by
    intro u x
    simp only [ind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hb : D.edge b = D.rot a := by rw [← h1, D.edge_edge]
  have ha : D.edge a = D.rot b := by rw [← h2, D.edge_edge]
  -- the closed walk of faces around the two crossings
  let z : D.Dart → ℝ := fun v => ind (D.rot a) v - ind b v + ind (D.opp a) v
    - ind (D.edge (D.opp a)) v - ind (D.opp b) v + ind (D.edge (D.opp b)) v + ind a v
    - ind (D.rot b) v
  have hz : ∀ d, z (D.edge d) = -z d := by
    intro d
    show ind (D.rot a) (D.edge d) - ind b (D.edge d) + ind (D.opp a) (D.edge d)
      - ind (D.edge (D.opp a)) (D.edge d) - ind (D.opp b) (D.edge d)
      + ind (D.edge (D.opp b)) (D.edge d) + ind a (D.edge d) - ind (D.rot b) (D.edge d) =
      -(ind (D.rot a) d - ind b d + ind (D.opp a) d - ind (D.edge (D.opp a)) d
        - ind (D.opp b) d + ind (D.edge (D.opp b)) d + ind a d - ind (D.rot b) d)
    simp only [ind_edge, h1, h2, ha, hb, D.edge_edge]
    ring
  have hc : ∀ u : D.Dart → ℝ, (∀ d, u (D.rot (D.edge d)) = u d) → ∑ d, u d * z d = 0 := by
    intro u hu
    have e1 : u b = u (D.opp a) := by rw [← hu b, hb, D.rot_rot]
    have e2 : u (D.rot a) = u (D.rot b) := by rw [← hu (D.rot a), h1]
    have e3 : u a = u (D.opp b) := by rw [← hu a, ha, D.rot_rot]
    have e4 : u (D.edge (D.opp a)) = u (D.rot (D.opp a)) := by
      rw [← hu (D.edge (D.opp a)), D.edge_edge]
    have e5 : u (D.edge (D.opp b)) = u (D.rot (D.opp b)) := by
      rw [← hu (D.edge (D.opp b)), D.edge_edge]
    have e6 := hface u hu
    simp only [z, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ind]
    rw [e1, e2, e3, e4, e5, e6]
    ring
  obtain ⟨χ, hχrot, hχ⟩ := hp.exists_crossing_potential z hz hc
  have hχopp : ∀ d, χ (D.opp d) = χ d := fun d => by rw [← D.rot_rot, hχrot, hχrot]
  have hχedge : ∀ d, χ (D.edge d) = χ d - z d := fun d => by rw [hχ d]; ring
  -- the correction at the two crossings
  let corr : D.Dart → ℝ := fun v => ind (D.rot b) v + ind (D.rot (D.opp b)) v - ind (D.rot a) v
    - ind (D.rot (D.opp a)) v
  have hcorr : ∀ w, corr (D.rot (D.edge w)) = ind (D.rot a) w + ind (D.edge (D.opp b)) w
      - ind (D.rot b) w - ind (D.edge (D.opp a)) w := by
    intro w
    show ind (D.rot b) (D.rot (D.edge w)) + ind (D.rot (D.opp b)) (D.rot (D.edge w))
      - ind (D.rot a) (D.rot (D.edge w)) - ind (D.rot (D.opp a)) (D.rot (D.edge w)) = _
    simp only [ind_rot, ind_edge, ha, hb]
  have hrr : ∀ x : D.Dart, D.rot (D.rot (D.opp x)) = x := fun x => by rw [D.rot_rot, D.opp_opp]
  refine ⟨fun v => χ v + corr v, fun v => ?_, fun v hv => ?_, ?_⟩
  · by_cases hv : v.1 ∈ [a.1, b.1]
    · rw [if_pos hv]
      show χ (D.rot (D.edge (D.rot v))) + corr (D.rot (D.edge (D.rot v))) = χ v + corr v
      rw [hχrot, hχedge, hχrot, hcorr]
      show χ v - (ind (D.rot a) (D.rot v) - ind b (D.rot v) + ind (D.opp a) (D.rot v)
        - ind (D.edge (D.opp a)) (D.rot v) - ind (D.opp b) (D.rot v)
        + ind (D.edge (D.opp b)) (D.rot v) + ind a (D.rot v) - ind (D.rot b) (D.rot v))
        + (ind (D.rot a) (D.rot v) + ind (D.edge (D.opp b)) (D.rot v) - ind (D.rot b) (D.rot v)
          - ind (D.edge (D.opp a)) (D.rot v)) =
        χ v + (ind (D.rot b) v + ind (D.rot (D.opp b)) v - ind (D.rot a) v
          - ind (D.rot (D.opp a)) v)
      have k1 : ind b (D.rot v) = ind (D.rot (D.opp b)) v := by
        rw [← ind_rot (D.rot (D.opp b)) v, hrr]
      have k2 : ind (D.opp a) (D.rot v) = ind (D.rot a) v := by
        rw [← ind_rot (D.rot a) v, D.rot_rot]
      have k3 : ind (D.opp b) (D.rot v) = ind (D.rot b) v := by
        rw [← ind_rot (D.rot b) v, D.rot_rot]
      have k4 : ind a (D.rot v) = ind (D.rot (D.opp a)) v := by
        rw [← ind_rot (D.rot (D.opp a)) v, hrr]
      rw [k1, k2, k3, k4]
      ring
    · rw [if_neg hv]
      have hva : v.1 ≠ a.1 := fun h => hv (by simp [h])
      have hvb : v.1 ≠ b.1 := fun h => hv (by simp [h])
      show χ (D.rot (D.edge v)) + corr (D.rot (D.edge v)) = χ v + corr v
      rw [hχrot, hχedge, hcorr]
      show χ v - (ind (D.rot a) v - ind b v + ind (D.opp a) v - ind (D.edge (D.opp a)) v
        - ind (D.opp b) v + ind (D.edge (D.opp b)) v + ind a v - ind (D.rot b) v)
        + (ind (D.rot a) v + ind (D.edge (D.opp b)) v - ind (D.rot b) v
          - ind (D.edge (D.opp a)) v) =
        χ v + (ind (D.rot b) v + ind (D.rot (D.opp b)) v - ind (D.rot a) v
          - ind (D.rot (D.opp a)) v)
      rw [ind_ne (D.rot a) v hva, ind_ne b v hvb, ind_ne (D.opp a) v hva, ind_ne (D.opp b) v hvb,
        ind_ne a v hva, ind_ne (D.rot b) v hvb, ind_ne (D.rot (D.opp b)) v hvb,
        ind_ne (D.rot (D.opp a)) v hva]
      ring
  · have hva : v.1 ≠ a.1 := fun h => hv (by simp [h])
    have hvb : v.1 ≠ b.1 := fun h => hv (by simp [h])
    show χ (D.opp v) + (ind (D.rot b) (D.opp v) + ind (D.rot (D.opp b)) (D.opp v)
      - ind (D.rot a) (D.opp v) - ind (D.rot (D.opp a)) (D.opp v)) =
      χ v + (ind (D.rot b) v + ind (D.rot (D.opp b)) v - ind (D.rot a) v
        - ind (D.rot (D.opp a)) v)
    rw [hχopp, ind_ne (D.rot b) (D.opp v) hvb, ind_ne (D.rot (D.opp b)) (D.opp v) hvb,
      ind_ne (D.rot a) (D.opp v) hva, ind_ne (D.rot (D.opp a)) (D.opp v) hva,
      ind_ne (D.rot b) v hvb, ind_ne (D.rot (D.opp b)) v hvb, ind_ne (D.rot a) v hva,
      ind_ne (D.rot (D.opp a)) v hva]
  · have hne : ∀ x y : D.Dart, x.1 ≠ y.1 → ind x y = 0 := fun x y h => ind_ne x y (Ne.symm h)
    have hrot4 : ∀ i : ZMod 4, i + 1 ≠ i ∧ i + 1 ≠ i + 2 ∧ i + 2 + 1 ≠ i + 1 := by decide
    have hne1 : D.rot (D.opp a) ≠ D.rot a := fun h =>
      (hrot4 a.2).2.2 (congrArg Prod.snd h)
    have hne2 : D.rot (D.opp b) ≠ D.rot b := fun h =>
      (hrot4 b.2).2.2 (congrArg Prod.snd h)
    have hab' : b.1 ≠ a.1 := Ne.symm hab
    -- the values of the potential at the two crossings differ by one
    have hχab : χ a - χ b = 1 := by
      have h := hχ (D.rot a)
      rw [h1, hχrot] at h
      rw [← h]
      show ind (D.rot a) (D.rot a) - ind b (D.rot a) + ind (D.opp a) (D.rot a)
        - ind (D.edge (D.opp a)) (D.rot a) - ind (D.opp b) (D.rot a)
        + ind (D.edge (D.opp b)) (D.rot a) + ind a (D.rot a) - ind (D.rot b) (D.rot a) = 1
      rw [← ind_edge (D.opp a) (D.rot a), ← ind_edge (D.opp b) (D.rot a), h1, ind_self,
        ind_ne b (D.rot a) hab, ind_ne (D.opp a) b hab', ind_ne (D.opp b) (D.rot a) hab,
        ind_ne (D.rot b) (D.rot a) hab]
      have k1 : ind (D.opp a) (D.rot a) = 0 := if_neg fun h =>
        (hrot4 a.2).2.1 (congrArg Prod.snd h)
      have k2 : ind (D.opp b) b = 0 := if_neg fun h => D.opp_ne b h.symm
      have k3 : ind a (D.rot a) = 0 := if_neg fun h =>
        (hrot4 a.2).1 (congrArg Prod.snd h)
      rw [k1, k2, k3]
      ring
    show χ (D.rot (D.opp a)) + (ind (D.rot b) (D.rot (D.opp a))
      + ind (D.rot (D.opp b)) (D.rot (D.opp a)) - ind (D.rot a) (D.rot (D.opp a))
      - ind (D.rot (D.opp a)) (D.rot (D.opp a)))
      - (χ (D.rot (D.opp b)) + (ind (D.rot b) (D.rot (D.opp b))
        + ind (D.rot (D.opp b)) (D.rot (D.opp b)) - ind (D.rot a) (D.rot (D.opp b))
        - ind (D.rot (D.opp a)) (D.rot (D.opp b)))) = -1
    rw [hχrot, hχopp, hχrot, hχopp, ind_self, ind_self, ind_ne (D.rot b) (D.rot (D.opp a)) hab,
      ind_ne (D.rot (D.opp b)) (D.rot (D.opp a)) hab, ind_ne (D.rot a) (D.rot (D.opp b)) hab',
      ind_ne (D.rot (D.opp a)) (D.rot (D.opp b)) hab']
    have k5 : ind (D.rot a) (D.rot (D.opp a)) = 0 := if_neg hne1
    have k6 : ind (D.rot b) (D.rot (D.opp b)) = 0 := if_neg hne2
    rw [k5, k6]
    linarith

end Goeritz
