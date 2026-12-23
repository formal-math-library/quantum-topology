/-
The cut determinant of a connected alternating planar code and its Seifert circles.
-/
import Canon.Diagram.Circle
import Canon.Diagram.Reduced
import Canon.Diagram.SeifertResolution
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Knot.CrowellMurasugi.Code
import Canon.Lemmas.Knot.CrowellMurasugi.Crowell

/-!
# The cut determinant of a connected alternating code

The Seifert circles of the state of an oriented code are the circles of its Seifert resolution
(`Knot.CrowellMurasugi.card_seifertCycle_succPerm`).  Hence, for a connected alternating planar
code with `c ≥ 1` crossings and `s` Seifert circles, the cut determinant has alternating
coefficients on an interval of length `c - s + 1`
(`Knot.CrowellMurasugi.exists_coeff_det_cutMatrix_code`).
-/

open Diagram Diagram.PD LinkPoly.Descent

namespace Knot.CrowellMurasugi

variable {D : PD} (o : D.Orientation)

/-- The oriented smoothing turns every strand. -/
theorem out_smooth_seifertResolution' (d : D.Dart) :
    o.out (D.smooth (D.seifertResolution o) d) = !o.out d := by
  obtain ⟨c, i⟩ := d
  rcases D.sign_eq_one_or o c with h | h
  · have hs : D.seifertResolution o c = false := by simp [seifertResolution, h]
    rw [show D.smooth (D.seifertResolution o) (c, i) = D.smooth (fun _ => false) (c, i) by
      simp [PD.smooth, hs]]
    exact (D.sign_eq_one_iff o c).1 h i
  · have hs : D.seifertResolution o c = true := by simp [seifertResolution, h]
    rw [show D.smooth (D.seifertResolution o) (c, i) = D.smooth (fun _ => true) (c, i) by
      simp [PD.smooth, hs]]
    exact (D.sign_eq_neg_one_iff o c).1 h i

/-- The oriented smoothing leaves along the opposite of the other arriving dart. -/
theorem smooth_seifertResolution_eq (d : D.Dart) :
    D.smooth (D.seifertResolution o) d = D.opp (partner o d) := by
  have hopp : D.smooth (D.seifertResolution o) d ≠ D.opp d := by
    obtain ⟨c, i⟩ := d
    have key : ∀ i : ZMod 4, i + 1 ≠ i + 2 ∧ i - 1 ≠ i + 2 := by decide
    unfold PD.smooth PD.opp
    split_ifs <;> intro h
    · exact (key i).1 (congrArg Prod.snd h)
    · exact (key i).2 (congrArg Prod.snd h)
  rcases eq_or_eq_partner o (d := d) (w := D.opp (D.smooth (D.seifertResolution o) d))
      (by unfold PD.smooth PD.opp; split_ifs <;> rfl)
      (by rw [o.out_opp, out_smooth_seifertResolution', Bool.not_not]) with h | h
  · exact absurd ((D.opp_opp _).symm.trans (congrArg D.opp h)) hopp
  · exact (D.opp_opp _).symm.trans (congrArg D.opp h)

/-- The next visit along a Seifert circle arrives at the far end of the arc by which the smoothed
curve leaves. -/
theorem arrival_succ_univ (v : D.Crossing × Bool) :
    arrival o (succ (succPerm o) Finset.univ v) =
      D.edge (D.smooth (D.seifertResolution o) (arrival o v)) := by
  rw [← walk_arrival, walk_of_mem o (Finset.mem_univ _), nextPass_apply,
    smooth_seifertResolution_eq]

/-- Every crossing of a code without loops is reached along strands and across crossings. -/
theorem eqvGen_succPerm (hconn : D.IsConnected) (hne : 0 < D.numCrossings)
    (v w : D.Crossing × Bool) :
    Relation.EqvGen (fun a b => b = succPerm o a ∨ b.1 = a.1) v w := by
  set R : D.Crossing × Bool → D.Crossing × Bool → Prop :=
    fun a b => b = succPerm o a ∨ b.1 = a.1 with hR
  have hsame : ∀ a b : D.Crossing × Bool, b.1 = a.1 → Relation.EqvGen R a b :=
    fun a b h => .rel _ _ (Or.inr h)
  -- the two ends of an arc
  have harc : ∀ d : D.Dart, Relation.EqvGen R (toVisit o d) (toVisit o (D.edge d)) := by
    have hout : ∀ d : D.Dart, o.out d = true →
        Relation.EqvGen R (toVisit o d) (toVisit o (D.edge d)) := by
      intro d hd
      have hin : o.out (D.opp d) = false := by rw [o.out_opp, hd]; rfl
      refine .trans _ (toVisit o (D.opp d)) _ (hsame _ _ rfl) (.rel _ _ (Or.inl ?_))
      apply arrival_injective o
      rw [arrival_succPerm, arrival_toVisit o hin, nextPass_apply, D.opp_opp,
        arrival_toVisit o (by rw [o.out_edge, hd]; rfl)]
    intro d
    cases hd : o.out d
    · have := hout (D.edge d) (by rw [o.out_edge, hd]; rfl)
      rw [D.edge_edge] at this
      exact this.symm
    · exact hout d hd
  rcases hconn with ⟨h0, -⟩ | ⟨-, hG⟩
  · omega
  obtain ⟨p⟩ := hG.preconnected v.1 w.1
  suffices key : ∀ a b, (SimpleGraph.fromRel fun c c' : D.Crossing =>
      ∃ i, (D.edge (c, i)).1 = c').Walk a b → ∀ s t, Relation.EqvGen R (a, s) (b, t) from
    key _ _ p v.2 w.2
  intro a b q
  induction q with
  | nil => exact fun s t => hsame _ _ rfl
  | @cons a b c hab q ih =>
    intro s t
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := ((SimpleGraph.fromRel_adj _ _ _).1 hab).2
    · exact .trans _ _ _ (.trans _ _ _ (hsame (a, s) (toVisit o (a, i)) rfl)
        (.trans _ _ _ (harc (a, i)) (hsame _ (b, s) hi.symm))) (ih s t)
    · exact .trans _ _ _ (.trans _ _ _ (hsame (a, s) (toVisit o (D.edge (b, i))) hi)
        (.trans _ _ _ (harc (b, i)).symm (hsame _ (b, s) rfl))) (ih s t)

/-- **The Seifert circles of the state of a code are those of its Seifert resolution.** -/
theorem card_seifertCycle_succPerm (hloops : D.loops = 0) :
    Nat.card (SeifertCycle (succPerm o)) = Fintype.card (D.Circle (D.seifertResolution o)) := by
  set s := D.seifertResolution o with hs
  let f : SeifertCycle (succPerm o) → D.Circle s := Quotient.lift
    (fun v => D.dartCircle s (arrival o v)) (by
      intro v w h
      obtain ⟨n, hn⟩ :=
        (h : (succ (succPerm o) Finset.univ).SameCycle v w).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hn
      show D.dartCircle s (arrival o v) = D.dartCircle s (arrival o w)
      rw [← hn]
      clear hn h
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', arrival_succ_univ, D.dartCircle_edge,
          D.dartCircle_smooth, ← ih])
  -- the visit with which a dart shares its circle
  let G : D.Dart → SeifertCycle (succPerm o) := fun d =>
    Quotient.mk _ (toVisit o (if o.out d = true then D.edge d else d))
  have hGin : ∀ d, o.out d = false → G (D.smooth s d) = G d := by
    intro d hd
    have h1 := arrival_succ_univ o (toVisit o d)
    rw [arrival_toVisit o hd] at h1
    simp only [G, hs, out_smooth_seifertResolution', hd, Bool.not_false, if_true,
      Bool.false_eq_true, if_false]
    rw [← h1, toVisit_arrival]
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have hG : ∀ d e, StateCircles.circleSetoid D.edge (D.smooth s) d e → G d = G e := by
    intro d e h
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · simp only [G, o.out_edge, D.edge_edge]
        cases o.out a <;> simp
      · cases ha : o.out a
        · exact (hGin a ha).symm
        · have h2 := hGin (D.smooth s a) (by rw [hs, out_smooth_seifertResolution', ha]; rfl)
          rwa [D.smooth_involutive s a] at h2
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ h1 h2 => exact h1.trans h2
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | h v => ?_
    induction b using Quotient.inductionOn with
    | h w => ?_
    intro h
    have h' := hG _ _ ((D.dartCircle_eq_iff_circleSetoid s _ _).1 h)
    simp only [G, out_arrival, Bool.false_eq_true, if_false, toVisit_arrival] at h'
    exact h'
  · intro K
    rcases D.exists_eq_dartCircle_or_eq_loopCircle s K with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · cases hd : o.out d
      · exact ⟨Quotient.mk _ (toVisit o d), congrArg (D.dartCircle s) (arrival_toVisit o hd)⟩
      · refine ⟨Quotient.mk _ (toVisit o (D.edge d)), ?_⟩
        show D.dartCircle s (arrival o (toVisit o (D.edge d))) = _
        rw [arrival_toVisit o (by rw [o.out_edge, hd]; rfl), D.dartCircle_edge]
    · exact absurd l.2 (by omega)

open LaurentPolynomial in
/-- **The cut determinant of an alternating code.**  For a connected alternating planar code with
`c ≥ 1` crossings and `s` Seifert circles, with the edge into a lower visit cut, it has
alternating coefficients on an interval of length `c - s + 1` and vanishes outside it. -/
theorem exists_coeff_det_cutMatrix_code (halt : D.IsAlternating) (hP : D.IsPlanar)
    (hconn : D.IsConnected) (hne : 0 < D.numCrossings) {t : (LaurentPolynomial ℤ)ˣ}
    (ht : (t : LaurentPolynomial ℤ) = T 1) (y₀ : D.Crossing) :
    let P : LaurentPolynomial ℤ :=
      (cutMatrix t (y₀, !upperNorth o y₀) (succPerm o) ∅ (upperNorth o)).det
    ∃ (a : ℤ) (d : ℕ),
      d + Fintype.card (D.Circle (D.seifertResolution o)) = D.numCrossings + 1 ∧
      P.coeff a ≠ 0 ∧ P.coeff (a + d) ≠ 0 ∧
      (∀ k : ℤ, k < a ∨ a + d < k → P.coeff k = 0) ∧
      ∀ i : ℕ, i < d → P.coeff (a + i) * P.coeff (a + i + 1) < 0 := by
  intro P
  have hloops : D.loops = 0 := by
    rcases hconn with ⟨h0, -⟩ | ⟨h, -⟩
    · omega
    · exact h
  obtain ⟨a, d, hd, h⟩ := exists_coeff_det_cutMatrix (upper_succPerm_iff o halt)
    (isFlat_succPerm o hP) (eqvGen_succPerm o hconn hne) ht y₀
  refine ⟨a, d, ?_, h⟩
  rwa [card_seifertCycle_succPerm o hloops, Fintype.card_fin] at hd

end Knot.CrowellMurasugi
