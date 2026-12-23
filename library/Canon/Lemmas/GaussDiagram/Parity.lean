/-
Gauss's parity condition for plane diagrams.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.GaussDiagram.ReadOff

/-!
# Gauss's parity condition

A component of a plane diagram that leaves a crossing and comes back to it along the other branch
passes, on its way, through an even number of other crossing points: counted with the return, the
number of arcs that it runs through is odd (`Diagram.PlaneDiagram.odd_of_return`).  This is the
condition found by Gauss for a cyclic word to be the word of a closed plane curve.  For a Gauss
diagram of a plane diagram it says that the walk along a circle from one end of an arrow to the
other end of the same arrow takes an odd number of steps
(`Diagram.PlaneDiagram.HasGaussDiagram.odd_of_next_pow_eq`).

The proof reads the statement off the code of the diagram.  The code is planar
(`Diagram.PD.Presents.isPlanar`), so its darts have a checkerboard colouring
(`Diagram.PD.IsPlanar.exists_checkerboard`): the colour changes along every arc and under a
quarter turn at a crossing, and it is the same at the two ends of a strand through a crossing.
Walking along the component changes the colour once for every arc, and the two branches through a
crossing leave it with different colours.

The lemmas on markings place the darts of a code on the curves of the diagram:

* `Diagram.PD.IsMarking.exists_out_dart`: over every parameter point of a crossing there is a
  dart along which the curve leaves the crossing;
* `Diagram.PD.IsMarking.next_dart`: the arc that leaves a crossing along a dart ends at the next
  crossing point of the curve;
* `Diagram.PD.IsMarking.eq_rot_or_of_not_sameParam`: two darts over the two parameter points of a
  crossing differ by a quarter turn.
-/

open Set

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

namespace IsMarking

/-- Every dart at a crossing of the code sits over the point of the plane where the dart `0` of
the crossing sits. -/
theorem apply_eq_apply_zero (h : P.IsMarking o D comp par) (d : P.Dart) :
    D (comp d) (par d) = D (comp (d.1, 0)) (par (d.1, 0)) := by
  obtain ⟨c, i⟩ := d
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 0 + 2 ∨ i = 1 + 2 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · rfl
  · exact (h.apply_eq c).symm
  · have h1 : comp (c, 0 + 2) = comp (c, 0) := h.comp_opp (c, 0)
    have h2 : par (c, 0 + 2) = par (c, 0) := h.par_opp (c, 0)
    rw [h1, h2]
  · have h1 : comp (c, 1 + 2) = comp (c, 1) := h.comp_opp (c, 1)
    have h2 : par (c, 1 + 2) = par (c, 1) := h.par_opp (c, 1)
    rw [h1, h2]
    exact (h.apply_eq c).symm

/-- Every dart sits over a crossing of the diagram. -/
theorem apply_mem_crossings (h : P.IsMarking o D comp par) (d : P.Dart) :
    D (comp d) (par d) ∈ D.crossings := by
  rw [h.apply_eq_apply_zero d]
  exact h.bijOn.mapsTo (mem_univ d.1)

/-- Two darts over the two parameter points of one crossing of the diagram lie at the same
crossing of the code, a quarter turn apart. -/
theorem eq_rot_or_of_not_sameParam (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (he : D (comp d) (par d) = D (comp d') (par d'))
    (hne : ¬ SameParam (comp d) (comp d') (par d) (par d')) :
    d' = P.rot d ∨ d' = P.rot (P.opp d) := by
  have hc : d.1 = d'.1 := h.bijOn.injOn (mem_univ d.1) (mem_univ d'.1) (by
    show D (comp (d.1, 0)) (par (d.1, 0)) = D (comp (d'.1, 0)) (par (d'.1, 0))
    rw [← h.apply_eq_apply_zero, ← h.apply_eq_apply_zero, he])
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  obtain rfl : c = c' := hc
  have key : ∀ i j : ZMod 4, j = i ∨ j = i + 2 ∨ j = i + 1 ∨ j = i + 2 + 1 := by decide
  rcases key i j with rfl | rfl | rfl | rfl
  · exact absurd ⟨rfl, 0, by simp⟩ hne
  · have h1 : comp (c, i + 2) = comp (c, i) := h.comp_opp (c, i)
    have h2 : par (c, i + 2) = par (c, i) := h.par_opp (c, i)
    exact absurd ⟨h1.symm, 0, by rw [h2]; simp⟩ hne
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Over every parameter point of a crossing of the diagram there is a dart along which the curve
leaves the crossing. -/
theorem exists_out_dart (h : P.IsMarking o D comp par) {i : Fin k} {s : ℝ}
    (hs : D i s ∈ D.crossings) :
    ∃ d, comp d = i ∧ (∃ z : ℤ, par d - s = z * (2 * Real.pi)) ∧ o.out d = true := by
  obtain ⟨c, -, hc⟩ := h.bijOn.surjOn hs
  have hd : ∃ d : P.Dart, SameParam i (comp d) s (par d) := by
    rcases D.sameParam_or_sameParam (h.apply_eq c) hc.symm (h.not_sameParam c) with h0 | h1
    · exact ⟨_, h0⟩
    · exact ⟨_, h1⟩
  obtain ⟨d, hi, z, hz⟩ := hd
  have hz' : par d - s = (-z : ℤ) * (2 * Real.pi) := by push_cast; linarith
  by_cases hout : o.out d = true
  · exact ⟨d, hi.symm, ⟨-z, hz'⟩, hout⟩
  · refine ⟨P.opp d, (h.comp_opp d).trans hi.symm, ⟨-z, by rw [h.par_opp]; exact hz'⟩, ?_⟩
    rw [o.out_opp]
    simpa using hout

/-- The arc along which the curve leaves a crossing ends at the next crossing point of the curve:
if the curve leaves along the dart `d` and `u` is the first parameter after that of `d` at which
it meets a crossing, then the arc of `d` ends over `u`, and the curve leaves that crossing along
the opposite dart. -/
theorem next_dart (h : P.IsMarking o D comp par) {d : P.Dart} (hd : o.out d = true) {u : ℝ}
    (hu : par d < u) (hcu : D (comp d) u ∈ D.crossings)
    (hfree : ∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) :
    comp (P.opp (P.edge d)) = comp d ∧
      (∃ z : ℤ, par (P.opp (P.edge d)) - u = z * (2 * Real.pi)) ∧
      o.out (P.opp (P.edge d)) = true := by
  obtain ⟨δ, hδ, hsame, hδfree⟩ := h.2.2.2.2.2.1 d hd
  have hmem : D (comp d) (par d + δ) ∈ D.crossings := by
    rw [← D.apply_eq_of_sameParam hsame]
    exact h.apply_mem_crossings (P.edge d)
  have hu' : u = par d + δ := by
    rcases lt_trichotomy u (par d + δ) with hlt | heq | hgt
    · have h1 := hδfree (u - par d) ⟨by linarith, by linarith⟩
      rw [add_sub_cancel] at h1
      exact absurd hcu h1
    · exact heq
    · exact absurd hmem (hfree _ ⟨by linarith, hgt⟩)
  obtain ⟨hcomp, z, hz⟩ := hsame
  refine ⟨(h.comp_opp _).trans hcomp, ⟨z, by rw [h.par_opp, hu']; exact hz⟩, ?_⟩
  rw [o.out_opp, o.out_edge, hd]
  rfl

end IsMarking

end PD

namespace PlaneDiagram

variable {k : ℕ}

/-- **Gauss's parity condition.** Let the `i`-th component of a plane diagram meet crossings at
the parameters `x 0 < x 1 < ⋯ < x m` and at no parameter in between, and let it pass at `x 0` and
at `x m` through the same crossing along its two branches.  Then `m` is odd: between the two
passages the component runs through an even number of other crossing points. -/
theorem odd_of_return (D : PlaneDiagram k) (i : Fin k) (x : ℕ → ℝ) (m : ℕ)
    (hmono : ∀ j < m, x j < x (j + 1))
    (hfree : ∀ j < m, ∀ θ ∈ Ioo (x j) (x (j + 1)), D i θ ∉ D.crossings)
    (hcross : ∀ j ≤ m, D i (x j) ∈ D.crossings)
    (hret : D i (x 0) = D i (x m)) (hne : ¬ SameParam i i (x 0) (x m)) : Odd m := by
  obtain ⟨P, o, comp, par, h⟩ := PD.exists_presents D
  obtain ⟨χ, h1, h2⟩ := (PD.IsMarking.isPlanar h).exists_checkerboard
  obtain ⟨d0, hd0c, ⟨z0, hz0⟩, hd0o⟩ := h.exists_out_dart (hcross 0 (Nat.zero_le _))
  have walk : ∀ j, j ≤ m → ∃ d, comp d = i ∧ (∃ z : ℤ, par d - x j = z * (2 * Real.pi)) ∧
      o.out d = true ∧ (χ d = χ d0 ↔ Even j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨d0, hd0c, ⟨z0, hz0⟩, hd0o, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨d, hdc, ⟨z, hz⟩, hdo, hχ⟩ := ih (by omega)
      have hlt : j < m := by omega
      have hper : ∀ t : ℝ, D i (t + z * (2 * Real.pi)) = D i t := (D.periodic i).int_mul z
      have hA := h.next_dart hdo (u := x (j + 1) + z * (2 * Real.pi))
        (by linarith [hmono j hlt]) (by rw [hdc, hper]; exact hcross (j + 1) hj) (by
          intro θ hθ
          rw [hdc]
          have e : D i θ = D i (θ - z * (2 * Real.pi)) := by
            rw [← hper (θ - z * (2 * Real.pi)), sub_add_cancel]
          rw [e]
          exact hfree j hlt _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      obtain ⟨hc', ⟨z', hz'⟩, ho'⟩ := hA
      refine ⟨P.opp (P.edge d), hc'.trans hdc, ⟨z' + z, by push_cast; linarith⟩, ho', ?_⟩
      rw [P.checkerboard_opp h1 h2, h2, Nat.even_add_one, ← hχ]
      cases χ d <;> cases χ d0 <;> simp
  obtain ⟨d, hdc, ⟨z, hz⟩, -, hχ⟩ := walk m le_rfl
  have he : D (comp d0) (par d0) = D (comp d) (par d) := by
    rw [hd0c, hdc, D.apply_eq_of_sameParam (i := i) (j := i) ⟨rfl, z0, hz0⟩,
      D.apply_eq_of_sameParam (i := i) (j := i) ⟨rfl, z, hz⟩, hret]
  have hns : ¬ SameParam (comp d0) (comp d) (par d0) (par d) := by
    rintro ⟨-, w, hw⟩
    exact hne ⟨rfl, w - z0 + z, by push_cast; linarith⟩
  have hχ' : χ d = !χ d0 := by
    rcases h.eq_rot_or_of_not_sameParam he hns with rfl | rfl
    · exact P.checkerboard_rot h1 h2 d0
    · rw [P.checkerboard_rot h1 h2, P.checkerboard_opp h1 h2]
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have h3 := hχ.2 hodd
  rw [hχ'] at h3
  cases hb : χ d0 <;> simp [hb] at h3

/-- **Gauss's parity condition for Gauss diagrams.** In a Gauss diagram of a plane diagram, the
walk along a circle from one end of an arrow to the other end of the same arrow takes an odd
number of steps: an even number of arrow ends lies between the two ends of an arrow. -/
theorem HasGaussDiagram.odd_of_next_pow_eq {n : ℕ} {D : PlaneDiagram n} {G : GaussDiagramB n}
    (hG : D.HasGaussDiagram G) (a : Fin G.arrows) (b : Bool) (m : ℕ)
    (hm : (G.next ^ m) (a, b) = (a, !b)) : Odd m := by
  classical
  obtain ⟨ends, θ, hc, hsort, hθ, harrow, hall⟩ := hG
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem : ∀ e i, e ∈ G.circle i ↔ e ∈ ends i := fun e i => by rw [hc i, Cycle.mem_coe_iff]
  choose comp hcomp using G.mem_iff
  have hcomp' : ∀ e, e ∈ ends (comp e) := fun e => (hmem e _).1 ((hcomp e _).2 rfl)
  have hcomp_eq : ∀ e i, e ∈ ends i → i = comp e := fun e i h => (hcomp e i).1 ((hmem e i).2 h)
  have hA : ∀ a, D (comp (a, false)) (θ (a, false)) = D (comp (a, true)) (θ (a, true)) ∧
      D.IsOver (comp (a, false)) (θ (a, false)) ∧ ¬ D.IsOver (comp (a, true)) (θ (a, true)) :=
    fun a => (harrow a _ _ (hcomp' _) (hcomp' _)).1
  have hne : ∀ a, ¬ SameParam (comp (a, false)) (comp (a, true)) (θ (a, false)) (θ (a, true)) :=
    fun a => D.not_sameParam_of_over (hA a).2.1 (hA a).2.2
  -- every arrow end sits over a crossing
  have hY : ∀ e, D (comp e) (θ e) ∈ D.crossings := by
    rintro ⟨a, b⟩
    cases b
    · exact D.mem_crossings (hA a).1 (hne a)
    · exact D.mem_crossings (hA a).1.symm fun h => hne a h.symm
  -- every parameter of a crossing is the parameter of an arrow end, up to periods
  have hX : ∀ i s, D i s ∈ D.crossings →
      ∃ e ∈ ends i, ∃ z : ℤ, s = θ e + z * (2 * Real.pi) := by
    intro i s hs
    obtain ⟨i', j', s', t', h1, h2, h3⟩ := D.mem_crossings_iff.1 hs
    have hjt : ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t := by
      by_cases hs' : SameParam i i' s s'
      · exact ⟨j', t', h2.symm, fun h => h3 (hs'.symm.trans h)⟩
      · exact ⟨i', s', h1.symm, hs'⟩
    obtain ⟨j, t, hst, hnst⟩ := hjt
    have hs0 := toIcoMod_mem_Ico' hpi s
    have ht0 := toIcoMod_mem_Ico' hpi t
    have hzs : s - toIcoMod hpi 0 s = toIcoDiv hpi 0 s * (2 * Real.pi) := by
      have := toIcoMod_add_toIcoDiv_zsmul hpi 0 s
      rw [zsmul_eq_mul] at this
      linarith
    have hzt : t - toIcoMod hpi 0 t = toIcoDiv hpi 0 t * (2 * Real.pi) := by
      have := toIcoMod_add_toIcoDiv_zsmul hpi 0 t
      rw [zsmul_eq_mul] at this
      linarith
    have hss : SameParam i i s (toIcoMod hpi 0 s) := ⟨rfl, _, hzs⟩
    have htt : SameParam j j t (toIcoMod hpi 0 t) := ⟨rfl, _, hzt⟩
    have hD0 : D i (toIcoMod hpi 0 s) = D j (toIcoMod hpi 0 t) := by
      rw [← D.apply_eq_of_sameParam hss, ← D.apply_eq_of_sameParam htt, hst]
    have hn0 : ¬ SameParam i j (toIcoMod hpi 0 s) (toIcoMod hpi 0 t) :=
      fun h => hnst (hss.trans (h.trans htt.symm))
    by_cases ho : D.IsOver i (toIcoMod hpi 0 s)
    · have hu : ¬ D.IsOver j (toIcoMod hpi 0 t) := (D.isOver_xor hD0 hn0).1 ho
      obtain ⟨a', ha1, -, e1, -⟩ :=
        hall i _ j _ hs0.1 hs0.2 ht0.1 ht0.2 ⟨hD0, ho, hu⟩
      exact ⟨(a', false), ha1, toIcoDiv hpi 0 s, by rw [e1]; linarith⟩
    · have ho' : D.IsOver j (toIcoMod hpi 0 t) := by
        by_contra h
        exact ho ((D.isOver_xor hD0 hn0).2 h)
      obtain ⟨a', -, ha2, -, e2⟩ :=
        hall j _ i _ ht0.1 ht0.2 hs0.1 hs0.2 ⟨hD0.symm, ho', ho⟩
      exact ⟨(a', true), ha2, toIcoDiv hpi 0 s, by rw [e2]; linarith⟩
  -- the two ends of the arrow `a` sit over one crossing, on its two branches
  have hwalk : ∃ e : ℕ → Fin G.arrows × Bool, e 0 = (a, b) ∧ e m = (a, !b) ∧
      ∀ j, e (j + 1) = G.next (e j) :=
    ⟨fun j => (G.next ^ j) (a, b), rfl, hm, fun j => by
      show (G.next ^ (j + 1)) (a, b) = G.next ((G.next ^ j) (a, b))
      rw [pow_succ', Equiv.Perm.mul_apply]⟩
  obtain ⟨e, he0, hem, hes⟩ := hwalk
  have he_mem : ∀ j, e j ∈ ends (comp (a, b)) := by
    intro j
    induction j with
    | zero => rw [he0]; exact hcomp' _
    | succ j ih =>
      rw [hes, G.next_eq_list_next hc ih]
      exact List.next_mem _ _ _
  have hi' : comp (a, !b) = comp (a, b) := (hcomp_eq _ _ (hem ▸ he_mem m)).symm
  have hret : D (comp (a, b)) (θ (a, b)) = D (comp (a, b)) (θ (a, !b)) := by
    have h1 := (hA a).1
    cases b
    · simp only [Bool.not_false] at hi' ⊢
      rw [hi'] at h1
      exact h1
    · simp only [Bool.not_true] at hi' ⊢
      rw [hi'] at h1
      exact h1.symm
  have hns : ¬ SameParam (comp (a, b)) (comp (a, b)) (θ (a, b)) (θ (a, !b)) := by
    have h1 := hne a
    cases b
    · simp only [Bool.not_false] at hi' ⊢
      rw [hi'] at h1
      exact h1
    · simp only [Bool.not_true] at hi' ⊢
      rw [hi'] at h1
      exact fun h => h1 h.symm
  -- the walk along the circle, with the parameters of its steps
  choose kf hkf using fun (x : Fin G.arrows × Bool) (hx : x ∈ ends (comp (a, b))) =>
    GaussDiagramB.exists_next_window (hsort (comp (a, b))) (fun e _ => hθ e) hx
  have hK : ∃ K : ℕ → ℤ, K 0 = 0 ∧ ∀ j, K (j + 1) = K j + kf (e j) (he_mem j) :=
    ⟨fun j => Nat.rec 0 (fun j Kj => Kj + kf (e j) (he_mem j)) j, rfl, fun _ => rfl⟩
  obtain ⟨K, hK0, hKs⟩ := hK
  have hnext : ∀ j, e (j + 1) = (ends (comp (a, b))).next (e j) (he_mem j) := fun j => by
    rw [hes, G.next_eq_list_next hc (he_mem j)]
  have hper : ∀ (z : ℤ) (t : ℝ), D (comp (a, b)) (t + z * (2 * Real.pi)) = D (comp (a, b)) t :=
    fun z => (D.periodic _).int_mul z
  refine D.odd_of_return (comp (a, b)) (fun j => θ (e j) + K j * (2 * Real.pi)) m ?_ ?_ ?_ ?_ ?_
  · intro j _
    show θ (e j) + K j * (2 * Real.pi) < θ (e (j + 1)) + K (j + 1) * (2 * Real.pi)
    have h1 := (hkf _ (he_mem j)).1
    rw [hnext j, hKs j]
    push_cast
    linarith
  · intro j _ u hu hcu
    have hu1 : θ (e j) + K j * (2 * Real.pi) < u := hu.1
    have hu2 : u < θ (e (j + 1)) + K (j + 1) * (2 * Real.pi) := hu.2
    rw [hnext j, hKs j] at hu2
    obtain ⟨c, hcl, z, rfl⟩ := hX _ _ hcu
    refine (hkf _ (he_mem j)).2.2 c hcl (z - K j) ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast at hu2 ⊢
      linarith
  · intro j _
    show D (comp (a, b)) (θ (e j) + K j * (2 * Real.pi)) ∈ D.crossings
    rw [hper]
    have := hY (e j)
    rwa [← hcomp_eq _ _ (he_mem j)] at this
  · show D (comp (a, b)) (θ (e 0) + K 0 * (2 * Real.pi)) =
      D (comp (a, b)) (θ (e m) + K m * (2 * Real.pi))
    rw [hper, hper, he0, hem]
    exact hret
  · rintro ⟨-, w, hw⟩
    have hw' : θ (e 0) + K 0 * (2 * Real.pi) - (θ (e m) + K m * (2 * Real.pi)) =
        w * (2 * Real.pi) := hw
    rw [he0, hem, hK0] at hw'
    exact hns ⟨rfl, w + K m, by push_cast at hw' ⊢; linarith⟩

end PlaneDiagram

end Diagram
