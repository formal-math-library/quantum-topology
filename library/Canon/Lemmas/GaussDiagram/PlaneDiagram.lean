/-
Every plane diagram has a Gauss diagram, whose arrows are the crossings of the diagram; mirror
image and reverse.
-/
import Canon.Lemmas.Diagram.OverlappingCircles
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.ProjectionCrossings
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.GaussDiagram.Crossings
import Canon.Lemmas.GaussDiagram.Symmetry
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# The Gauss diagram of a plane diagram: existence, arrows and crossings  A crossing of a plane diagram `D` is recorded by the parameter point
`(i, s)` of its overcrossing branch and the parameter point `(j, t)` of its undercrossing branch:
`D i s = D j t`, `D.IsOver i s` and `¬ D.IsOver j t`.

* `Diagram.PlaneDiagram.finite_overUnderPairs`: these pairs, with parameters in `[0, 2π)`, are
  finitely many.
* `Diagram.PlaneDiagram.exists_gaussDiagram`: a plane diagram has a Gauss diagram, for any rule
  `pos` that gives the crossings their signs.
* `Diagram.PlaneDiagram.exists_bijOn_crossings_of_gaussDiagram`: the arrows of a Gauss diagram of
  `D`, with the local writhe as the rule of signs, correspond bijectively to the crossings of `D`,
  and the sign of an arrow is the local writhe of its crossing.
* `Diagram.PlaneDiagram.arrows_eq_crossingNumber_and_writhe_eq`: such a Gauss diagram has
  `D.crossingNumber` arrows and writhe `D.writhe`.
* `Diagram.PlaneDiagram.sum_sign_eq_sum_sign_of_gaussDiagram`: between two circles of such a Gauss
  diagram, the signs of the arrows in the two directions have the same sum, the linking number of
  the two curves.
* `Diagram.PlaneDiagram.gaussDiagram_mirror`, `Diagram.PlaneDiagram.gaussDiagram_reverse`: the
  mirror image of the diagram has the mirrored Gauss diagram, every arrow reversed and every sign
  changed, and the reverse of the diagram has the reversed Gauss diagram, every circle run through
  in the opposite direction.
* `Diagram.PlaneDiagram.eq_iff_of_overlapping`, `Diagram.PlaneDiagram.cross_iff_of_overlapping`:
  for a diagram on the two unit circles with centres `(0, 0)` and `(1, 0)`, the pairs of
  parameters in one period over a common point, and those of them that are the overcrossing and
  the undercrossing branch of a crossing.
-/

open Set Function

namespace Diagram.PlaneDiagram

variable {n : ℕ}

/-- Two parameters in `[0, 2π)` that are the same point of a circle are equal. -/
theorem eq_of_sameParam_of_mem_Ico {i j : Fin n} {s t : ℝ} (h : SameParam i j s t)
    (hs : s ∈ Ico 0 (2 * Real.pi)) (ht : t ∈ Ico 0 (2 * Real.pi)) : i = j ∧ s = t := by
  obtain ⟨hij, k, hk⟩ := h
  refine ⟨hij, ?_⟩
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  rw [hk0] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- The crossings of a plane diagram, each recorded by the parameter point of its overcrossing
branch and that of its undercrossing branch, both parameters in `[0, 2π)`, form a finite set. -/
theorem finite_overUnderPairs (D : PlaneDiagram n) :
    {c : (Fin n × ℝ) × (Fin n × ℝ) | c.1.2 ∈ Ico 0 (2 * Real.pi) ∧
      c.2.2 ∈ Ico 0 (2 * Real.pi) ∧ D c.1.1 c.1.2 = D c.2.1 c.2.2 ∧ D.IsOver c.1.1 c.1.2 ∧
        ¬ D.IsOver c.2.1 c.2.2}.Finite := by
  have hX : {x : Fin n × ℝ | x.2 ∈ Ico 0 (2 * Real.pi) ∧
      ∃ j t, D x.1 x.2 = D j t ∧ ¬ (x.1 = j ∧ ∃ k : ℤ, x.2 - t = k * (2 * Real.pi))}.Finite :=
    Manifold.finite_crossingParams_of_deriv Real.two_pi_pos (by simp) D.toFun D.contDiff
      D.periodic D.deriv_ne_zero fun _ _ _ _ h hne => D.transversal h hne
  refine (hX.prod hX).subset ?_
  rintro ⟨⟨i, s⟩, ⟨j, t⟩⟩ ⟨hs, ht, hst, ho, hu⟩
  exact ⟨⟨hs, j, t, hst, D.not_sameParam_of_over ho hu⟩,
    ⟨ht, i, s, hst.symm, fun h => D.not_sameParam_of_over ho hu (SameParam.symm h)⟩⟩

/-- A plane diagram has a Gauss diagram.  A crossing is a pair of parameter points with the same
image, the first on the overcrossing branch and the second on the undercrossing branch; `pos` is
any rule that says which crossings are positive.  The conclusion gives a Gauss diagram `G` with
lists `ends i` of arrow ends and parameters `θ e` in `[0, 2π)`: `G.circle i` is the cyclic word of
`ends i`, along which the parameters increase strictly; every arrow joins the two points of a
crossing, from the overcrossing to the undercrossing, with sign `1` exactly when the crossing is
positive; and every crossing with parameters in `[0, 2π)` is the crossing of an arrow. -/
theorem exists_gaussDiagram (D : PlaneDiagram n) (pos : Fin n → ℝ → Fin n → ℝ → Prop) :
    ∃ (G : GaussDiagramB n) (ends : Fin n → List (Fin G.arrows × Bool))
      (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
              ¬ D.IsOver j (θ (a, true))) ∧
            (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  refine GaussDiagramB.exists_of_crossings
    (fun i s j t => D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) pos D.finite_overUnderPairs
    ?_ ?_ ?_
  · rintro i s j t j' t' - ht ht' ⟨h1, ho, hu⟩ ⟨h1', -, hu'⟩
    rcases D.no_triple h1.symm h1' with h | h | h
    · exact absurd ((D.over_iff_of_sameParam h).mpr ho) hu
    · exact absurd ((D.over_iff_of_sameParam h).mp ho) hu'
    · exact eq_of_sameParam_of_mem_Ico h ht ht'
  · rintro i s i' s' j t hs hs' - ⟨h1, ho, hu⟩ ⟨h1', ho', -⟩
    rcases D.no_triple h1 h1'.symm with h | h | h
    · exact absurd ((D.over_iff_of_sameParam h).mp ho) hu
    · exact absurd ((D.over_iff_of_sameParam h).mpr ho') hu
    · exact eq_of_sameParam_of_mem_Ico h hs hs'
  · rintro i s j t k u - - - ⟨-, ho, -⟩ ⟨-, -, hu⟩
    exact hu ho

/-- The arrows of a Gauss diagram of a plane diagram are its crossings.  Let the Gauss diagram `G`
record the crossings of the plane diagram `D`, each arrow running from the parameter point of the
overcrossing branch to that of the undercrossing branch, with sign `1` exactly at the crossings of
local writhe `1`.  Then sending an arrow to the point of the plane where its two ends meet is a
bijection from the arrows of `G` onto the crossings of `D`, and the sign of an arrow is the local
writhe of its crossing, as an integer.  In particular no crossing has two arrows. -/
theorem exists_bijOn_crossings_of_gaussDiagram (D : PlaneDiagram n) (G : GaussDiagramB n)
    (hG : ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
              ¬ D.IsOver j (θ (a, true))) ∧
            (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1)) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) :
    ∃ p : Fin G.arrows → EuclideanSpace ℝ (Fin 2),
      BijOn p univ D.crossings ∧ ∀ a, (G.sign a : ℤ) = D.localWrithe (p a) := by
  obtain ⟨ends, θ, hc, hs, hθ, harr, hsurj⟩ := hG
  choose c hcmem hcuniq using G.exists_unique_list_of_circle_eq hc
  have hθI : ∀ e, θ e ∈ Ico 0 (2 * Real.pi) := fun e => hθ e
  -- the crossing of each arrow
  have hcross : ∀ a, D (c (a, false)) (θ (a, false)) = D (c (a, true)) (θ (a, true)) ∧
      D.IsOver (c (a, false)) (θ (a, false)) ∧ ¬ D.IsOver (c (a, true)) (θ (a, true)) := fun a =>
    (harr a _ _ (hcmem (a, false)) (hcmem (a, true))).1
  have hmemc : ∀ a, D (c (a, false)) (θ (a, false)) ∈ D.crossings := fun a =>
    D.mem_crossings (hcross a).1 (D.not_sameParam_of_over (hcross a).2.1 (hcross a).2.2)
  refine ⟨fun a => D (c (a, false)) (θ (a, false)), ⟨fun a _ => hmemc a, ?_, ?_⟩, fun a => ?_⟩
  · -- injectivity
    intro a _ a' _ haa'
    have haa : D (c (a', false)) (θ (a', false)) = D (c (a, false)) (θ (a, false)) := haa'.symm
    obtain ⟨h1, ho, hu⟩ := hcross a
    obtain ⟨-, ho', -⟩ := hcross a'
    have hsp : SameParam (c (a', false)) (c (a, false)) (θ (a', false)) (θ (a, false)) := by
      rcases D.sameParam_or_sameParam h1 haa (D.not_sameParam_of_over ho hu) with h | h
      · exact h
      · exact absurd ((D.over_iff_of_sameParam h).mp ho') hu
    obtain ⟨hcc, hθθ⟩ := eq_of_sameParam_of_mem_Ico hsp (hθI _) (hθI _)
    have hm : (a', false) ∈ ends (c (a, false)) := hcc ▸ hcmem (a', false)
    have := GaussDiagramB.eq_of_pairwise_lt_of_eq (hs (c (a, false))) (hcmem (a, false)) hm hθθ.symm
    exact congrArg Prod.fst this
  · -- surjectivity
    intro q hq
    obtain ⟨i, j, s, t, h1, h2, -, ho, hu⟩ := D.exists_over_of_mem_crossings hq
    obtain ⟨s₀, hs₀, hss'⟩ := exists_sameParam_mem_Ico i s
    obtain ⟨t₀, ht₀, htt'⟩ := exists_sameParam_mem_Ico j t
    have hss : SameParam i i s₀ s := hss'.symm
    have htt : SameParam j j t₀ t := htt'.symm
    have e1 : D i s₀ = D i s := D.apply_eq_of_sameParam hss
    have e2 : D j t₀ = D j t := D.apply_eq_of_sameParam htt
    obtain ⟨a, ha, -, hθa, -⟩ := hsurj i s₀ j t₀ hs₀.1 hs₀.2 ht₀.1 ht₀.2
      ⟨by rw [e1, e2, h1, h2], (D.over_iff_of_sameParam hss).mpr ho,
        fun h => hu ((D.over_iff_of_sameParam htt).mp h)⟩
    refine ⟨a, mem_univ _, ?_⟩
    have hci : c (a, false) = i := (hcuniq (a, false) i ha).symm
    show D (c (a, false)) (θ (a, false)) = q
    rw [hci, hθa, e1, h1]
  · -- signs
    have hiff := (harr a _ _ (hcmem (a, false)) (hcmem (a, true))).2
    show (G.sign a : ℤ) = D.localWrithe (D (c (a, false)) (θ (a, false)))
    rcases D.localWrithe_eq_one_or_neg_one (hmemc a) with h | h
    · rw [h, hiff.mpr h]
      rfl
    · rw [h]
      rcases Int.units_eq_one_or (G.sign a) with h1 | h1
      · rw [hiff.mp h1] at h
        exact absurd h (by decide)
      · rw [h1]
        rfl

/-- A Gauss diagram of a plane diagram has as many arrows as the diagram has crossings, and its
writhe, the sum of the signs of its arrows, is the writhe of the diagram.  The hypothesis says that
`G` records the crossings of `D`, as in
`Diagram.PlaneDiagram.exists_bijOn_crossings_of_gaussDiagram`. -/
theorem arrows_eq_crossingNumber_and_writhe_eq (D : PlaneDiagram n) (G : GaussDiagramB n)
    (hG : ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
              ¬ D.IsOver j (θ (a, true))) ∧
            (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1)) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) :
    G.arrows = D.crossingNumber ∧ G.writhe = D.writhe := by
  obtain ⟨p, hp, hsign⟩ := D.exists_bijOn_crossings_of_gaussDiagram G hG
  have hinj : Injective p := fun a a' h => hp.injOn (mem_univ a) (mem_univ a') h
  have himg : p '' univ = D.crossings := hp.image_eq
  constructor
  · unfold crossingNumber
    rw [← himg, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]
  · have hfin : D.finite_crossings.toFinset = Finset.univ.image p := by
      ext q
      simp only [Finite.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      rw [← himg]
      simp
    rw [D.writhe_eq_sum, hfin, Finset.sum_image fun a _ a' _ h => hinj h]
    unfold GaussDiagramB.writhe
    exact Finset.sum_congr rfl fun a _ => hsign a


/-- The Gauss diagram of the mirror image of a plane diagram is the mirror image of its Gauss
diagram: if `G` records the crossings of `D`, each arrow running from the overcrossing to the
undercrossing with sign `1` exactly at the crossings of local writhe `1`, then `G.mirror`, in
which every arrow is reversed and every sign is changed, records the crossings of `D.mirror` in
the same way. -/
theorem gaussDiagram_mirror (D : PlaneDiagram n) (G : GaussDiagramB n)
    (hG : ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
              ¬ D.IsOver j (θ (a, true))) ∧
            (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1)) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) :
    ∃ (ends : Fin n → List (Fin G.mirror.arrows × Bool)) (θ : Fin G.mirror.arrows × Bool → ℝ),
      (∀ i, G.mirror.circle i = (ends i : Cycle (Fin G.mirror.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          (D.mirror i (θ (a, false)) = D.mirror j (θ (a, true)) ∧
              D.mirror.IsOver i (θ (a, false)) ∧ ¬ D.mirror.IsOver j (θ (a, true))) ∧
            (G.mirror.sign a = 1 ↔ D.mirror.localWrithe (D.mirror i (θ (a, false))) = 1)) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          (D.mirror i s = D.mirror j t ∧ D.mirror.IsOver i s ∧ ¬ D.mirror.IsOver j t) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  refine GaussDiagramB.exists_mirror_of_crossings
    (cross := fun i s j t => D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t)
    (pos := fun i s _ _ => D.localWrithe (D i s) = 1)
    (cross' := fun i s j t => D.mirror i s = D.mirror j t ∧ D.mirror.IsOver i s ∧
      ¬ D.mirror.IsOver j t)
    (pos' := fun i s _ _ => D.mirror.localWrithe (D.mirror i s) = 1) ?_ ?_ G hG
  · intro i s j t
    constructor
    · rintro ⟨h1, hm, hn⟩
      have h1' : D i s = D j t := h1
      have hne : ¬ SameParam i j s t := D.mirror.not_sameParam_of_over hm hn
      exact ⟨h1'.symm, not_not.mp fun h => hm.2 ((D.isOver_xor h1' hne).mpr h), hm.2⟩
    · rintro ⟨h1, ho, hu⟩
      have hne : ¬ SameParam i j s t := fun h => D.not_sameParam_of_over ho hu h.symm
      exact ⟨h1.symm, ⟨⟨j, t, h1.symm, hne⟩, hu⟩, fun h => h.2 ho⟩
  · rintro i s j t ⟨h1, ho, hu⟩
    have hmem : D j t ∈ D.crossings := D.mem_crossings h1 (D.not_sameParam_of_over ho hu)
    show D.mirror.localWrithe (D i s) = 1 ↔ ¬ D.localWrithe (D j t) = 1
    rw [D.localWrithe_mirror, ← h1]
    rcases D.localWrithe_eq_one_or_neg_one hmem with h | h <;> rw [h] <;> decide

/-- The Gauss diagram of the reverse of a plane diagram is the reverse of its Gauss diagram: if
`G` records the crossings of `D`, each arrow running from the overcrossing to the undercrossing
with sign `1` exactly at the crossings of local writhe `1`, then `G.reverse`, in which every
circle is run through in the opposite direction while the arrows and the signs are kept, records
the crossings of `D.reverse` in the same way. -/
theorem gaussDiagram_reverse (D : PlaneDiagram n) (G : GaussDiagramB n)
    (hG : ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
              ¬ D.IsOver j (θ (a, true))) ∧
            (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1)) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) :
    ∃ (ends : Fin n → List (Fin G.reverse.arrows × Bool))
      (θ : Fin G.reverse.arrows × Bool → ℝ),
      (∀ i, G.reverse.circle i = (ends i : Cycle (Fin G.reverse.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          (D.reverse i (θ (a, false)) = D.reverse j (θ (a, true)) ∧
              D.reverse.IsOver i (θ (a, false)) ∧ ¬ D.reverse.IsOver j (θ (a, true))) ∧
            (G.reverse.sign a = 1 ↔ D.reverse.localWrithe (D.reverse i (θ (a, false))) = 1)) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          (D.reverse i s = D.reverse j t ∧ D.reverse.IsOver i s ∧ ¬ D.reverse.IsOver j t) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  refine GaussDiagramB.exists_reverse_of_crossings
    (cross := fun i s j t => D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t)
    (pos := fun i s _ _ => D.localWrithe (D i s) = 1)
    (cross' := fun i s j t => D.reverse i s = D.reverse j t ∧ D.reverse.IsOver i s ∧
      ¬ D.reverse.IsOver j t)
    (pos' := fun i s _ _ => D.reverse.localWrithe (D.reverse i s) = 1) ?_ ?_ ?_ ?_ G hG
  · exact fun i s j t => Iff.rfl
  · intro i s j t _
    show D.reverse.localWrithe (D i (-s)) = 1 ↔ D.localWrithe (D i (-s)) = 1
    rw [D.localWrithe_reverse]
  · intro i s j t
    constructor
    · show (D i (s + 2 * Real.pi) = D j t ∧ D.IsOver i (s + 2 * Real.pi) ∧ ¬ D.IsOver j t) ↔ _
      rw [D.periodic i s, D.isOver_periodic i s]
    · show (D i s = D j (t + 2 * Real.pi) ∧ D.IsOver i s ∧ ¬ D.IsOver j (t + 2 * Real.pi)) ↔ _
      rw [D.periodic j t, D.isOver_periodic j t]
  · intro i s j t
    constructor
    · show D.localWrithe (D i (s + 2 * Real.pi)) = 1 ↔ D.localWrithe (D i s) = 1
      rw [D.periodic i s]
    · exact Iff.rfl

/-- The arrows between two circles of a Gauss diagram of a plane diagram are the crossings of the
two curves: the signs of the arrows from the circle `i` to another circle `j` add up to the sum of
the local writhes of the crossings at which the curve `i` passes over the curve `j`.  The
hypothesis says that `G` records the crossings of `D`, as in
`Diagram.PlaneDiagram.exists_bijOn_crossings_of_gaussDiagram`. -/
theorem sum_sign_eq_finsum_localWrithe_of_gaussDiagram (D : PlaneDiagram n) (G : GaussDiagramB n)
    (hG : ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
              ¬ D.IsOver j (θ (a, true))) ∧
            (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1)) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ a : Fin G.arrows,
        if (a, false) ∈ G.circle i ∧ (a, true) ∈ G.circle j then (G.sign a : ℤ) else 0) =
      ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s}, D.localWrithe p := by
  classical
  obtain ⟨ends, θ, hc, hs, hθ, harr, hsurj⟩ := hG
  have hmem : ∀ k e, e ∈ G.circle k ↔ e ∈ ends k := fun k e => by
    rw [hc k, Cycle.mem_coe_iff]
  have hne : ∀ s t, ¬ SameParam i j s t := fun s t h => hij h.1
  set A : Set (Fin G.arrows) := {a | (a, false) ∈ ends i ∧ (a, true) ∈ ends j} with hA
  have h1 : (∑ a : Fin G.arrows,
      if (a, false) ∈ G.circle i ∧ (a, true) ∈ G.circle j then (G.sign a : ℤ) else 0) =
      ∑ᶠ a ∈ A, (G.sign a : ℤ) := by
    rw [finsum_mem_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hmem, Set.indicator_apply, hA, Set.mem_ofPred_eq]
  rw [h1]
  have hbij1 : BijOn (fun a : Fin G.arrows => (θ (a, false), θ (a, true))) A
      {st : ℝ × ℝ | st.1 ∈ Ico 0 (2 * Real.pi) ∧ st.2 ∈ Ico 0 (2 * Real.pi) ∧
        D i st.1 = D j st.2 ∧ D.IsOver i st.1} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro a ⟨ha, ha'⟩
      obtain ⟨⟨h1, ho, -⟩, -⟩ := harr a i j ha ha'
      exact ⟨hθ _, hθ _, h1, ho⟩
    · rintro a ⟨ha, -⟩ a' ⟨ha', -⟩ h
      have := GaussDiagramB.eq_of_pairwise_lt_of_eq (hs i) ha ha' (congrArg Prod.fst h)
      exact congrArg Prod.fst this
    · rintro ⟨s, t⟩ ⟨hs', ht', hst, ho⟩
      have hu : ¬ D.IsOver j t := (D.isOver_xor hst (hne s t)).1 ho
      obtain ⟨a, ha, ha', e1, e2⟩ := hsurj i s j t hs'.1 hs'.2 ht'.1 ht'.2 ⟨hst, ho, hu⟩
      exact ⟨a, ⟨ha, ha'⟩, by simp [e1, e2]⟩
  have hbij := (D.bijOn_overPairs_of_ne hij).comp hbij1
  refine finsum_mem_eq_of_bijOn _ hbij fun a ha => ?_
  obtain ⟨⟨h1, ho, hu⟩, hiff⟩ := harr a i j ha.1 ha.2
  have hmemc : D i (θ (a, false)) ∈ D.crossings := D.mem_crossings h1 (hne _ _)
  show (G.sign a : ℤ) = D.localWrithe (D i (θ (a, false)))
  rcases D.localWrithe_eq_one_or_neg_one hmemc with h | h
  · rw [h, hiff.mpr h]
    rfl
  · rw [h]
    rcases Int.units_eq_one_or (G.sign a) with h1 | h1
    · rw [hiff.mp h1] at h
      exact absurd h (by decide)
    · rw [h1]
      rfl

/-- **The arrows between two circles balance.**  In a Gauss diagram of a plane diagram, the signs
of the arrows from one circle to another add up to the same number as the signs of the arrows in
the opposite direction: both sums are the linking number of the two components of a link in space
that projects to the diagram.  The hypothesis says that `G` records the crossings of `D`, as in
`Diagram.PlaneDiagram.exists_bijOn_crossings_of_gaussDiagram`. -/
theorem sum_sign_eq_sum_sign_of_gaussDiagram (D : PlaneDiagram n) (G : GaussDiagramB n)
    (hG : ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
              ¬ D.IsOver j (θ (a, true))) ∧
            (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1)) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
          (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ a : Fin G.arrows,
        if (a, false) ∈ G.circle i ∧ (a, true) ∈ G.circle j then (G.sign a : ℤ) else 0) =
      ∑ a : Fin G.arrows,
        if (a, false) ∈ G.circle j ∧ (a, true) ∈ G.circle i then (G.sign a : ℤ) else 0 := by
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  rw [D.sum_sign_eq_finsum_localWrithe_of_gaussDiagram G hG hij,
    D.sum_sign_eq_finsum_localWrithe_of_gaussDiagram G hG hij.symm]
  have hset : {p | ∃ s t, D j s = p ∧ D i t = p ∧ D.IsOver j s} =
      {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver j t} := by
    ext p
    exact ⟨fun ⟨s, t, h1, h2, h3⟩ => ⟨t, s, h2, h1, h3⟩,
      fun ⟨s, t, h1, h2, h3⟩ => ⟨t, s, h2, h1, h3⟩⟩
  rw [hset]
  have h := (hL.linkingIntegral_eq_over hij).symm.trans (hL.linkingIntegral_eq_under hij)
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ hpi h

/-! ### Two overlapping circles -/

section Overlapping

open Real Diagram.PlaneExample

variable {D : PlaneDiagram 2} (hD : ∀ i t, D i t = !₂[(i : ℝ) + cos t, sin t])
include hD

/-- The double points of two overlapping circles, by their parameters in one period: the first
circle passes through the upper common point at `π / 3` and the second at `2π / 3`; the first
circle passes through the lower common point at `5π / 3` and the second at `4π / 3`. -/
theorem eq_iff_of_overlapping {i j : Fin 2} {s t : ℝ} (hs : s ∈ Ico 0 (2 * π))
    (ht : t ∈ Ico 0 (2 * π)) :
    D i s = D j t ∧ ¬ SameParam i j s t ↔
      (i = 0 ∧ s = π / 3 ∧ j = 1 ∧ t = 2 * π / 3) ∨ (i = 1 ∧ s = 2 * π / 3 ∧ j = 0 ∧ t = π / 3) ∨
        (i = 0 ∧ s = 5 * π / 3 ∧ j = 1 ∧ t = 4 * π / 3) ∨
        (i = 1 ∧ s = 4 * π / 3 ∧ j = 0 ∧ t = 5 * π / 3) := by
  have hne01 : ∀ s t : ℝ, ¬ SameParam (0 : Fin 2) 1 s t := fun s t h => absurd h.1 (by decide)
  have hne10 : ∀ s t : ℝ, ¬ SameParam (1 : Fin 2) 0 s t := fun s t h => absurd h.1 (by decide)
  have e1 := zero_apply_pi_div_three hD
  have e2 := zero_apply_five_pi_div_three hD
  have e3 := one_apply_two_pi_div_three hD
  have e4 := one_apply_four_pi_div_three hD
  constructor
  · rintro ⟨h, hne⟩
    have hi : D i s ∈ D.crossings := D.mem_crossings h hne
    have hj : D j t ∈ D.crossings := h ▸ hi
    rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl <;>
      rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
    · rcases (zero_mem_crossings_iff hD hs.1 hs.2).1 hi with rfl | rfl <;>
        rcases (zero_mem_crossings_iff hD ht.1 ht.2).1 hj with rfl | rfl
      · exact absurd (SameParam.refl _ _) hne
      · rw [e1, e2] at h
        exact absurd h upper_ne_lower
      · rw [e1, e2] at h
        exact absurd h.symm upper_ne_lower
      · exact absurd (SameParam.refl _ _) hne
    · rcases (zero_mem_crossings_iff hD hs.1 hs.2).1 hi with rfl | rfl <;>
        rcases (one_mem_crossings_iff hD ht.1 ht.2).1 hj with rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · rw [e1, e4] at h
        exact absurd h upper_ne_lower
      · rw [e2, e3] at h
        exact absurd h.symm upper_ne_lower
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    · rcases (one_mem_crossings_iff hD hs.1 hs.2).1 hi with rfl | rfl <;>
        rcases (zero_mem_crossings_iff hD ht.1 ht.2).1 hj with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      · rw [e3, e2] at h
        exact absurd h upper_ne_lower
      · rw [e4, e1] at h
        exact absurd h.symm upper_ne_lower
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
    · rcases (one_mem_crossings_iff hD hs.1 hs.2).1 hi with rfl | rfl <;>
        rcases (one_mem_crossings_iff hD ht.1 ht.2).1 hj with rfl | rfl
      · exact absurd (SameParam.refl _ _) hne
      · rw [e3, e4] at h
        exact absurd h upper_ne_lower
      · rw [e3, e4] at h
        exact absurd h.symm upper_ne_lower
      · exact absurd (SameParam.refl _ _) hne
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩)
    · exact ⟨e1.trans e3.symm, hne01 _ _⟩
    · exact ⟨e3.trans e1.symm, hne10 _ _⟩
    · exact ⟨e2.trans e4.symm, hne01 _ _⟩
    · exact ⟨e4.trans e2.symm, hne10 _ _⟩

/-- The crossings of a diagram on two overlapping circles, each recorded by the parameters in one
period of its overcrossing and its undercrossing branch: they are among the four passages of
the circles through their two common points, according to the choice of the overcrossings. -/
theorem cross_iff_of_overlapping {i j : Fin 2} {s t : ℝ} (hs : s ∈ Ico 0 (2 * π))
    (ht : t ∈ Ico 0 (2 * π)) :
    D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t ↔
      (i = 0 ∧ s = π / 3 ∧ j = 1 ∧ t = 2 * π / 3 ∧ D.IsOver 0 (π / 3)) ∨
        (i = 1 ∧ s = 2 * π / 3 ∧ j = 0 ∧ t = π / 3 ∧ D.IsOver 1 (2 * π / 3)) ∨
        (i = 0 ∧ s = 5 * π / 3 ∧ j = 1 ∧ t = 4 * π / 3 ∧ D.IsOver 0 (5 * π / 3)) ∨
        (i = 1 ∧ s = 4 * π / 3 ∧ j = 0 ∧ t = 5 * π / 3 ∧ D.IsOver 1 (4 * π / 3)) := by
  constructor
  · rintro ⟨h, ho, hu⟩
    rcases (eq_iff_of_overlapping hD hs ht).1 ⟨h, D.not_sameParam_of_over ho hu⟩ with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, rfl, ho⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, ho⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, ho⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, ho⟩))
  · intro h
    have key : ∀ {i j : Fin 2} {s t : ℝ}, D i s = D j t ∧ ¬ SameParam i j s t → D.IsOver i s →
        D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t := fun h ho =>
      ⟨h.1, ho, (D.isOver_xor h.1 h.2).1 ho⟩
    rcases h with ⟨rfl, rfl, rfl, rfl, ho⟩ | ⟨rfl, rfl, rfl, rfl, ho⟩ | ⟨rfl, rfl, rfl, rfl, ho⟩ |
      ⟨rfl, rfl, rfl, rfl, ho⟩
    · exact key ((eq_iff_of_overlapping hD hs ht).2 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) ho
    · exact key ((eq_iff_of_overlapping hD hs ht).2 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) ho
    · exact key ((eq_iff_of_overlapping hD hs ht).2
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))) ho
    · exact key ((eq_iff_of_overlapping hD hs ht).2
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))) ho

/-- If the first circle passes over the second at the upper crossing, the second circle passes
under there and the crossing is positive. -/
theorem localWrithe_upper_of_zero_over (ho : D.IsOver 0 (π / 3)) :
    ¬ D.IsOver 1 (2 * π / 3) ∧ D.localWrithe !₂[1 / 2, √3 / 2] = 1 := by
  have heq : D 0 (π / 3) = D 1 (2 * π / 3) :=
    (zero_apply_pi_div_three hD).trans (one_apply_two_pi_div_three hD).symm
  have hne : ¬ SameParam (0 : Fin 2) 1 (π / 3) (2 * π / 3) := fun h => absurd h.1 (by decide)
  have hu : ¬ D.IsOver 1 (2 * π / 3) := (D.isOver_xor heq hne).1 ho
  refine ⟨hu, ?_⟩
  rw [← zero_apply_pi_div_three hD]
  refine D.localWrithe_eq_one heq ho hu ?_
  have h23 : 2 * π / 3 = π - π / 3 := by ring
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [deriv_of_overlapping hD, deriv_of_overlapping hD, h23, cos_pi_sub, sin_pi_sub,
    cos_pi_div_three, sin_pi_div_three]
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

end Overlapping

end Diagram.PlaneDiagram
