/-
Gauss diagrams of two plane diagrams that differ inside a disc.
-/
import Canon.Lemmas.GaussDiagram.CyclicOrder
import Canon.Virtual.GaussDiagramOf
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.ProjectionCrossings

/-!
# Gauss diagrams of two plane diagrams that differ inside a disc  It compares the Gauss diagrams of two plane diagrams that agree
outside a disc, as the two diagrams of a Reidemeister move do.

* `GaussDiagramB.exists_arrow_map_of_rel`, `GaussDiagramB.exists_arrow_map_of_transport`: a
  correspondence, or a change, of the parameters that carries crossings to crossings gives a map
  of arrows.
* `GaussDiagramB.next_eq_of_lift`: two arrow ends with no end between their parameters are
  neighbours.
* `Diagram.circleRep`: the parameter in `[0, 2π)` of a point of a circle.
* `Diagram.PlaneDiagram.arrow_eq_of_apply_eq`, `Diagram.PlaneDiagram.exists_arrow_of_cross`: an
  arrow of a Gauss diagram of a plane diagram is determined by its crossing, and every crossing
  has its arrow.
* `Diagram.PlaneDiagram.next_eq_of_forall_notMem_crossings`: two arrow ends with no crossing
  between them are neighbours.
* `Diagram.PlaneDiagram.ChangedInDisc.exists_isSubdiagram`: if the first of two diagrams that
  differ in a disc has no crossing in the disc, then its Gauss diagram is the subdiagram of the
  Gauss diagram of the second on the arrows of the crossings outside the disc.
-/

open Set

namespace GaussDiagramB

variable {n : ℕ}

/-- One half of the comparison of two Gauss diagrams that record crossing data related by a
correspondence `R` of the parameters: if every crossing of the first data has a crossing of the
second data of the same sign whose two parameters correspond to its own, then there is a map of
arrows which carries every arrow end to an end on the same circle with a corresponding parameter,
and which keeps the signs. -/
theorem exists_arrow_map_of_rel {cross pos cross' pos' : Fin n → ℝ → Fin n → ℝ → Prop}
    {G G' : GaussDiagramB n}
    {ends : Fin n → List (Fin G.arrows × Bool)} {θ : Fin G.arrows × Bool → ℝ}
    {ends' : Fin n → List (Fin G'.arrows × Bool)} {θ' : Fin G'.arrows × Bool → ℝ}
    (hc : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool)))
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi)
    (harr : ∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
      cross i (θ (a, false)) j (θ (a, true)) ∧
        (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true))))
    (harr' : ∀ a i j, (a, false) ∈ ends' i → (a, true) ∈ ends' j →
      cross' i (θ' (a, false)) j (θ' (a, true)) ∧
        (G'.sign a = 1 ↔ pos' i (θ' (a, false)) j (θ' (a, true))))
    (hsurj' : ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross' i s j t →
      ∃ a, (a, false) ∈ ends' i ∧ (a, true) ∈ ends' j ∧ θ' (a, false) = s ∧ θ' (a, true) = t)
    (R : Fin n → ℝ → ℝ → Prop)
    (hR : ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
      ∃ s' t', (0 ≤ s' ∧ s' < 2 * Real.pi) ∧ (0 ≤ t' ∧ t' < 2 * Real.pi) ∧ R i s s' ∧
        R j t t' ∧ cross' i s' j t' ∧ (pos i s j t ↔ pos' i s' j t')) :
    ∃ f : Fin G.arrows → Fin G'.arrows,
      (∀ a b i, (a, b) ∈ ends i → (f a, b) ∈ ends' i ∧ R i (θ (a, b)) (θ' (f a, b))) ∧
        ∀ a, G.sign a = G'.sign (f a) := by
  have hmem : ∀ e : Fin G.arrows × Bool, ∃ i, ∀ j, e ∈ ends j ↔ j = i := by
    intro e
    obtain ⟨i, hi⟩ := G.mem_iff e
    refine ⟨i, fun j => ?_⟩
    rw [← hi j, hc j, Cycle.mem_coe_iff]
  choose c hcirc using hmem
  have key : ∀ a : Fin G.arrows, ∃ a' : Fin G'.arrows,
      (a', false) ∈ ends' (c (a, false)) ∧ (a', true) ∈ ends' (c (a, true)) ∧
        R (c (a, false)) (θ (a, false)) (θ' (a', false)) ∧
        R (c (a, true)) (θ (a, true)) (θ' (a', true)) ∧ (G.sign a = 1 ↔ G'.sign a' = 1) := by
    intro a
    have h1 := harr a (c (a, false)) (c (a, true)) ((hcirc _ _).mpr rfl) ((hcirc _ _).mpr rfl)
    obtain ⟨s', t', b1, b2, r1, r2, h2, h3⟩ := hR _ _ _ _ (hθ _).1 (hθ _).2 (hθ _).1 (hθ _).2 h1.1
    obtain ⟨a', m1, m2, e1, e2⟩ := hsurj' _ _ _ _ b1.1 b1.2 b2.1 b2.2 h2
    have h4 := harr' a' (c (a, false)) (c (a, true)) m1 m2
    rw [e1, e2] at h4
    exact ⟨a', m1, m2, by rw [e1]; exact r1, by rw [e2]; exact r2,
      (h1.2.trans h3).trans h4.2.symm⟩
  choose f hf using key
  refine ⟨f, ?_, ?_⟩
  · intro a b i hi
    have hi' : i = c (a, b) := (hcirc _ _).mp hi
    subst hi'
    cases b
    · exact ⟨(hf a).1, (hf a).2.2.1⟩
    · exact ⟨(hf a).2.1, (hf a).2.2.2.1⟩
  · intro a
    have h4 := (hf a).2.2.2.2
    rcases Int.units_eq_one_or (G.sign a) with h5 | h5 <;>
      rcases Int.units_eq_one_or (G'.sign (f a)) with h6 | h6
    · rw [h5, h6]
    · rw [h6] at h4
      exact absurd (h4.mp h5) (by decide)
    · rw [h5] at h4
      exact absurd (h4.mpr h6) (by decide)
    · rw [h5, h6]

/-- The comparison of two Gauss diagrams that record crossing data related by a change `Φ` of
the parameters: if `Φ` carries every crossing of the first data to a crossing of the second data,
of the same sign, then there is a map of arrows which carries every arrow end to an end on the
same circle whose parameter is the image under `Φ`, and which keeps the signs. -/
theorem exists_arrow_map_of_transport {cross pos cross' pos' : Fin n → ℝ → Fin n → ℝ → Prop}
    {G G' : GaussDiagramB n}
    {ends : Fin n → List (Fin G.arrows × Bool)} {θ : Fin G.arrows × Bool → ℝ}
    {ends' : Fin n → List (Fin G'.arrows × Bool)} {θ' : Fin G'.arrows × Bool → ℝ}
    (hc : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool)))
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi)
    (harr : ∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
      cross i (θ (a, false)) j (θ (a, true)) ∧
        (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true))))
    (harr' : ∀ a i j, (a, false) ∈ ends' i → (a, true) ∈ ends' j →
      cross' i (θ' (a, false)) j (θ' (a, true)) ∧
        (G'.sign a = 1 ↔ pos' i (θ' (a, false)) j (θ' (a, true))))
    (hsurj' : ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross' i s j t →
      ∃ a, (a, false) ∈ ends' i ∧ (a, true) ∈ ends' j ∧ θ' (a, false) = s ∧ θ' (a, true) = t)
    (Φ : Fin n → ℝ → ℝ)
    (hΦ : ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
      (0 ≤ Φ i s ∧ Φ i s < 2 * Real.pi) ∧ (0 ≤ Φ j t ∧ Φ j t < 2 * Real.pi) ∧
        cross' i (Φ i s) j (Φ j t) ∧ (pos i s j t ↔ pos' i (Φ i s) j (Φ j t))) :
    ∃ f : Fin G.arrows → Fin G'.arrows,
      (∀ a b i, (a, b) ∈ ends i → (f a, b) ∈ ends' i ∧ θ' (f a, b) = Φ i (θ (a, b))) ∧
        ∀ a, G.sign a = G'.sign (f a) :=
  exists_arrow_map_of_rel hc hθ harr harr' hsurj' (fun i s s' => s' = Φ i s)
    fun i s j t h1 h2 h3 h4 hcr => by
      obtain ⟨b1, b2, h5, h6⟩ := hΦ i s j t h1 h2 h3 h4 hcr
      exact ⟨_, _, b1, b2, rfl, rfl, h5, h6⟩

/-- **Neighbours on a circle of a Gauss diagram.**  Let the arrow ends of the `i`-th circle of `G`
be listed in the order of their parameters `θ` in `[0, 2π)`.  If the ends `x` and `y` have
parameters `u < v`, up to multiples of `2π`, and no end of the circle has a parameter strictly
between `u` and `v`, up to multiples of `2π`, then `y` comes right after `x` on the circle. -/
theorem next_eq_of_lift (G : GaussDiagramB n) {ends : Fin n → List (Fin G.arrows × Bool)}
    {θ : Fin G.arrows × Bool → ℝ}
    (hc : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool)))
    (hsort : ∀ i, (ends i).Pairwise fun e e' => θ e < θ e')
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) {i : Fin n} {x y : Fin G.arrows × Bool}
    (hx : x ∈ ends i) (hy : y ∈ ends i) {u v : ℝ}
    (hu : ∃ k : ℤ, θ x = u + k * (2 * Real.pi)) (hv : ∃ k : ℤ, θ y = v + k * (2 * Real.pi))
    (huv : u < v)
    (hno : ∀ e ∈ ends i, ∀ k : ℤ,
      ¬ (u < θ e + k * (2 * Real.pi) ∧ θ e + k * (2 * Real.pi) < v)) :
    G.next x = y := by
  obtain ⟨ku, hku⟩ := hu
  obtain ⟨kv, hkv⟩ := hv
  rw [next_eq_list_next G hc hx]
  refine next_eq_of_window (hsort i) (fun e _ => hθ e) hx hy (ku - kv) ?_ ?_
  · rw [hku, hkv]
    push_cast
    linarith
  · rintro e he k ⟨h1, h2⟩
    refine hno e he (k - ku) ⟨?_, ?_⟩
    · rw [hku] at h1
      push_cast
      linarith
    · rw [hkv] at h2
      push_cast at h2 ⊢
      linarith

end GaussDiagramB

namespace Diagram

/-- The parameter in `[0, 2π)` of a point of a circle `ℝ / 2πℤ`. -/
noncomputable def circleRep (s : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 s

/-- The parameter of a point of a circle lies in `[0, 2π)`. -/
theorem circleRep_mem (s : ℝ) : 0 ≤ circleRep s ∧ circleRep s < 2 * Real.pi := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0 s
  rw [zero_add] at h
  exact ⟨h.1, h.2⟩

/-- The parameter of a point of a circle in `[0, 2π)` differs from any of its parameters by a
multiple of `2π`. -/
theorem exists_circleRep_eq (s : ℝ) : ∃ k : ℤ, circleRep s = s + k * (2 * Real.pi) := by
  refine ⟨-toIcoDiv Real.two_pi_pos 0 s, ?_⟩
  have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
  rw [zsmul_eq_mul] at h
  unfold circleRep
  push_cast
  linarith

/-- A parameter and its representative in `[0, 2π)` are the same point of the circle. -/
theorem sameParam_circleRep {n : ℕ} (i : Fin n) (s : ℝ) : SameParam i i (circleRep s) s := by
  obtain ⟨k, hk⟩ := exists_circleRep_eq s
  exact ⟨rfl, k, by linarith⟩

namespace PlaneDiagram

open GaussDiagramB

variable {n : ℕ} {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- Two diagrams that differ only inside a disc have the same crossings, with the same
overcrossings, at the parameters that are not mapped into the open disc. -/
theorem ChangedInDisc.cross_iff {C O : Fin n → ℝ → Prop} (h : ChangedInDisc D D' c r C O)
    {i j : Fin n} {s t : ℝ} (hs : ¬ O i s) (ht : ¬ O j t) :
    (D' i s = D' j t ∧ D'.IsOver i s ∧ ¬ D'.IsOver j t) ↔
      (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) := by
  obtain ⟨e1, o1⟩ := h.1 i s hs
  obtain ⟨e2, o2⟩ := h.1 j t ht
  rw [e1, e2, o1, o2]


/-- The parameter of an arrow end of a Gauss diagram of a plane diagram is a parameter of a
crossing of the diagram. -/
theorem apply_mem_crossings_of_mem_ends {G : GaussDiagramB n}
    {ends : Fin n → List (Fin G.arrows × Bool)} {θ : Fin G.arrows × Bool → ℝ}
    (hc : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool)))
    (harr : ∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
      (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
        ¬ D.IsOver j (θ (a, true))) ∧
        (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1))
    {i : Fin n} {e : Fin G.arrows × Bool} (he : e ∈ ends i) : D i (θ e) ∈ D.crossings := by
  obtain ⟨x, β⟩ := e
  obtain ⟨i₁, hi₁, hu₁⟩ := exists_unique_list_of_circle_eq G hc (x, false)
  obtain ⟨j₁, hj₁, hu₂⟩ := exists_unique_list_of_circle_eq G hc (x, true)
  have hcr := (harr x i₁ j₁ hi₁ hj₁).1
  have hp := D.mem_crossings hcr.1 (D.not_sameParam_of_over hcr.2.1 hcr.2.2)
  cases β
  · rw [hu₁ i he]
    exact hp
  · rw [hu₂ i he, ← hcr.1]
    exact hp

/-- An arrow of a Gauss diagram of a plane diagram is determined by its crossing: two arrows whose
tails are mapped to the same point of the plane are equal. -/
theorem arrow_eq_of_apply_eq {G : GaussDiagramB n}
    {ends : Fin n → List (Fin G.arrows × Bool)} {θ : Fin G.arrows × Bool → ℝ}
    (hc : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool)))
    (hsort : ∀ i, (ends i).Pairwise fun e e' => θ e < θ e')
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi)
    (harr : ∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
      (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
        ¬ D.IsOver j (θ (a, true))) ∧
        (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1))
    {x y : Fin G.arrows} {i j : Fin n} (hx : (x, false) ∈ ends i) (hy : (y, false) ∈ ends j)
    (h : D i (θ (x, false)) = D j (θ (y, false))) : x = y := by
  obtain ⟨i₁, hi₁, -⟩ := exists_unique_list_of_circle_eq G hc (x, true)
  obtain ⟨j₁, hj₁, -⟩ := exists_unique_list_of_circle_eq G hc (y, true)
  have hcx := (harr x i i₁ hx hi₁).1
  have hcy := (harr y j j₁ hy hj₁).1
  have hne := D.not_sameParam_of_over hcy.2.1 hcy.2.2
  have hsame : SameParam i j (θ (x, false)) (θ (y, false)) := by
    rcases D.sameParam_or_sameParam hcy.1 h hne with h4 | h4
    · exact h4
    · exact absurd ((D.over_iff_of_sameParam h4).1 hcx.2.1) hcy.2.2
  have hij : i = j := hsame.1
  subst hij
  have h5 : θ (x, false) = θ (y, false) :=
    hsame.eq_of_mem_Ico ⟨(hθ _).1, (hθ _).2⟩ ⟨(hθ _).1, (hθ _).2⟩
  exact congrArg Prod.fst (eq_of_pairwise_lt_of_eq (hsort i) hx hy h5)

/-- The arrow of a crossing: a Gauss diagram of a plane diagram has an arrow from the parameter
of the upper branch to the parameter of the lower branch of every crossing, whichever parameters
of the two points of the circles are given. -/
theorem exists_arrow_of_cross {G : GaussDiagramB n}
    {ends : Fin n → List (Fin G.arrows × Bool)} {θ : Fin G.arrows × Bool → ℝ}
    (hsurj : ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
      (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
      ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t)
    {l m : Fin n} {s t : ℝ} (h : D l s = D m t) (ho : D.IsOver l s) (hu : ¬ D.IsOver m t) :
    ∃ a, (a, false) ∈ ends l ∧ (a, true) ∈ ends m ∧ θ (a, false) = circleRep s ∧
      θ (a, true) = circleRep t := by
  refine hsurj l _ m _ (circleRep_mem s).1 (circleRep_mem s).2 (circleRep_mem t).1
    (circleRep_mem t).2 ?_
  rw [D.apply_eq_of_sameParam (sameParam_circleRep l s),
    D.apply_eq_of_sameParam (sameParam_circleRep m t),
    D.over_iff_of_sameParam (sameParam_circleRep l s),
    D.over_iff_of_sameParam (sameParam_circleRep m t)]
  exact ⟨h, ho, hu⟩

/-- Two arrow ends of a Gauss diagram of a plane diagram are neighbours if the diagram has no
crossing between them: if the ends `e₁` and `e₂` lie at the parameters `u < v` of the `l`-th
circle and no parameter strictly between `u` and `v` is mapped to a crossing, then `e₂` comes
right after `e₁`. -/
theorem next_eq_of_forall_notMem_crossings {G : GaussDiagramB n}
    {ends : Fin n → List (Fin G.arrows × Bool)} {θ : Fin G.arrows × Bool → ℝ}
    (hc : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool)))
    (hsort : ∀ i, (ends i).Pairwise fun e e' => θ e < θ e')
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi)
    (harr : ∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
      (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
        ¬ D.IsOver j (θ (a, true))) ∧
        (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1))
    {l : Fin n} {e₁ e₂ : Fin G.arrows × Bool} (h₁ : e₁ ∈ ends l) (h₂ : e₂ ∈ ends l) {u v : ℝ}
    (hu : θ e₁ = circleRep u) (hv : θ e₂ = circleRep v) (huv : u < v)
    (hno : ∀ w ∈ Ioo u v, D l w ∉ D.crossings) : G.next e₁ = e₂ := by
  refine next_eq_of_lift G hc hsort hθ h₁ h₂ (by rw [hu]; exact exists_circleRep_eq u)
    (by rw [hv]; exact exists_circleRep_eq v) huv ?_
  rintro e he m ⟨hm1, hm2⟩
  refine hno _ ⟨hm1, hm2⟩ ?_
  have hsame : SameParam l l (θ e) (θ e + m * (2 * Real.pi)) := ⟨rfl, -m, by push_cast; ring⟩
  rw [← D.apply_eq_of_sameParam hsame]
  exact apply_mem_crossings_of_mem_ends hc harr he

/-- **Gauss diagrams of two diagrams that differ in a disc.**  Let the plane diagrams `D` and `D'`
differ only inside a disc, and let `D` have no crossing in the closed disc.  Then every Gauss
diagram `G` of `D` is the subdiagram of every Gauss diagram `G'` of `D'` on the arrows of the
crossings of `D'` outside the closed disc.  The Gauss diagram `G'` is given with the lists `ends'`
of its arrow ends and their parameters `θ'`. -/
theorem ChangedInDisc.exists_isSubdiagram {C O : Fin n → ℝ → Prop}
    (h : ChangedInDisc D D' c r C O) (hD : ∀ p ∈ D.crossings, p ∉ Metric.closedBall c r)
    {G G' : GaussDiagramB n} (hG : D.HasGaussDiagram G)
    {ends' : Fin n → List (Fin G'.arrows × Bool)} {θ' : Fin G'.arrows × Bool → ℝ}
    (hc' : ∀ i, G'.circle i = (ends' i : Cycle (Fin G'.arrows × Bool)))
    (hsort' : ∀ i, (ends' i).Pairwise fun e e' => θ' e < θ' e')
    (hθ' : ∀ e, 0 ≤ θ' e ∧ θ' e < 2 * Real.pi)
    (harr' : ∀ a i j, (a, false) ∈ ends' i → (a, true) ∈ ends' j →
      (D' i (θ' (a, false)) = D' j (θ' (a, true)) ∧ D'.IsOver i (θ' (a, false)) ∧
        ¬ D'.IsOver j (θ' (a, true))) ∧
        (G'.sign a = 1 ↔ D'.localWrithe (D' i (θ' (a, false))) = 1))
    (hsurj' : ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
      (D' i s = D' j t ∧ D'.IsOver i s ∧ ¬ D'.IsOver j t) →
      ∃ a, (a, false) ∈ ends' i ∧ (a, true) ∈ ends' j ∧ θ' (a, false) = s ∧ θ' (a, true) = t) :
    ∃ ι : Fin G.arrows → Fin G'.arrows, IsSubdiagram G G' ι ∧
      ∀ x i, (x, false) ∈ ends' i →
        ((∃ y, ι y = x) ↔ D' i (θ' (x, false)) ∉ Metric.closedBall c r) := by
  obtain ⟨ends, θ, hc, hsort, hθ, harr, hsurj⟩ := hG
  -- a crossing of `D` lies outside the disc
  have hout : ∀ {i₁ j₁ : Fin n} {s₁ t₁ : ℝ}, D i₁ s₁ = D j₁ t₁ → D.IsOver i₁ s₁ →
      ¬ D.IsOver j₁ t₁ → D i₁ s₁ ∉ Metric.closedBall c r ∧ ¬ O i₁ s₁ ∧ ¬ O j₁ t₁ := by
    intro i₁ j₁ s₁ t₁ he ho hu
    have hnb : D i₁ s₁ ∉ Metric.closedBall c r :=
      hD _ (D.mem_crossings he (D.not_sameParam_of_over ho hu))
    refine ⟨hnb, fun hO => hnb (Metric.ball_subset_closedBall ((h.2.1.2 i₁ s₁).2 hO)),
      fun hO => hnb ?_⟩
    rw [he]
    exact Metric.ball_subset_closedBall ((h.2.1.2 j₁ t₁).2 hO)
  -- so it is a crossing of `D'`, at the same parameters and with the same sign
  have htr : ∀ (i₁ : Fin n) (s₁ : ℝ) (j₁ : Fin n) (t₁ : ℝ), 0 ≤ s₁ → s₁ < 2 * Real.pi → 0 ≤ t₁ →
      t₁ < 2 * Real.pi → (D i₁ s₁ = D j₁ t₁ ∧ D.IsOver i₁ s₁ ∧ ¬ D.IsOver j₁ t₁) →
      (0 ≤ s₁ ∧ s₁ < 2 * Real.pi) ∧ (0 ≤ t₁ ∧ t₁ < 2 * Real.pi) ∧
        (D' i₁ s₁ = D' j₁ t₁ ∧ D'.IsOver i₁ s₁ ∧ ¬ D'.IsOver j₁ t₁) ∧
        (D.localWrithe (D i₁ s₁) = 1 ↔ D'.localWrithe (D' i₁ s₁) = 1) := by
    intro i₁ s₁ j₁ t₁ h1 h2 h3 h4 hcr
    obtain ⟨hnb, hO1, hO2⟩ := hout hcr.1 hcr.2.1 hcr.2.2
    refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, (h.cross_iff hO1 hO2).2 hcr, ?_⟩
    rw [(h.1 i₁ s₁ hO1).1, h.localWrithe_eq hnb]
  obtain ⟨ι, hι, hsign⟩ := exists_arrow_map_of_transport
    (cross := fun i s j t => D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t)
    (pos := fun i s _ _ => D.localWrithe (D i s) = 1)
    (cross' := fun i s j t => D' i s = D' j t ∧ D'.IsOver i s ∧ ¬ D'.IsOver j t)
    (pos' := fun i s _ _ => D'.localWrithe (D' i s) = 1)
    hc hθ harr harr' hsurj' (fun _ u => u) htr
  simp only [] at harr hsurj
  -- every end lies in exactly one list
  have hmem' : ∀ e : Fin G'.arrows × Bool, ∃ i₁, e ∈ ends' i₁ ∧ ∀ j, e ∈ ends' j → j = i₁ :=
    fun e => exists_unique_list_of_circle_eq G' hc' e
  have hmem : ∀ e : Fin G.arrows × Bool, ∃ i₁, e ∈ ends i₁ ∧ ∀ j, e ∈ ends j → j = i₁ :=
    fun e => exists_unique_list_of_circle_eq G hc e
  refine ⟨ι, ⟨?_, ?_, hsign⟩, ?_⟩
  · -- `ι` is injective
    intro y y' hyy
    obtain ⟨i₁, hi₁, -⟩ := hmem (y, false)
    obtain ⟨i₂, hi₂, -⟩ := hmem (y', false)
    obtain ⟨h1, h2⟩ := hι y false i₁ hi₁
    obtain ⟨h3, h4⟩ := hι y' false i₂ hi₂
    rw [hyy] at h1 h2
    have hi : i₁ = i₂ := by
      obtain ⟨i₃, -, huniq⟩ := hmem' (ι y', false)
      rw [huniq i₁ h1, huniq i₂ h3]
    subst hi
    have h6 := eq_of_pairwise_lt_of_eq (hsort i₁) hi₁ hi₂ (by rw [← h2, ← h4])
    exact congrArg Prod.fst h6
  · -- the circles
    intro i₁
    rw [hc i₁, hc' i₁]
    have e1 : (ends i₁ : Cycle (Fin G.arrows × Bool)).map (Prod.map ι id) =
        (((ends i₁).map (Prod.map ι id) : List (Fin G'.arrows × Bool)) :
          Cycle (Fin G'.arrows × Bool)) := rfl
    have e2 : filterCycle (fun e => decide (∃ b, ι b = e.1))
        (ends' i₁ : Cycle (Fin G'.arrows × Bool)) =
          (((ends' i₁).filter fun e => decide (∃ b, ι b = e.1) : List (Fin G'.arrows × Bool)) :
            Cycle (Fin G'.arrows × Bool)) := rfl
    rw [e1, e2]
    congr 1
    refine map_eq_filter_of_pairwise_lt (hsort i₁) (hsort' i₁) _ _ ?_ ?_ ?_
    · rintro ⟨y, β⟩ hy
      exact ⟨(hι y β i₁ hy).1, by simp⟩
    · rintro ⟨x, β⟩ hx hp
      simp only [decide_eq_true_eq] at hp
      obtain ⟨y, rfl⟩ := hp
      obtain ⟨i₂, hi₂, -⟩ := hmem (y, β)
      have h1 := (hι y β i₂ hi₂).1
      have hi : i₂ = i₁ := by
        obtain ⟨i₃, -, huniq⟩ := hmem' (ι y, β)
        rw [huniq i₂ h1, huniq i₁ hx]
      subst hi
      exact ⟨(y, β), hi₂, rfl⟩
    · rintro ⟨y, β⟩ hy ⟨y', β'⟩ hy' hlt
      show θ' (ι y, β) < θ' (ι y', β')
      rw [(hι y β i₁ hy).2, (hι y' β' i₁ hy').2]
      exact hlt
  · -- the arrows in the range of `ι` are those of the crossings outside the disc
    intro x i₁ hi₁
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i₂, hi₂, -⟩ := hmem (y, false)
      obtain ⟨j₂, hj₂, -⟩ := hmem (y, true)
      have hcr := (harr y i₂ j₂ hi₂ hj₂).1
      obtain ⟨hnb, hO1, -⟩ := hout hcr.1 hcr.2.1 hcr.2.2
      obtain ⟨h1, h2⟩ := hι y false i₂ hi₂
      have hi : i₂ = i₁ := by
        obtain ⟨i₃, -, huniq⟩ := hmem' (ι y, false)
        rw [huniq i₂ h1, huniq i₁ hi₁]
      subst hi
      rw [h2, (h.1 _ _ hO1).1]
      exact hnb
    · intro hnb
      obtain ⟨j₁, hj₁, -⟩ := hmem' (x, true)
      have hcr := (harr' x i₁ j₁ hi₁ hj₁).1
      have hO1 : ¬ O i₁ (θ' (x, false)) := fun hO =>
        hnb (Metric.ball_subset_closedBall ((h.2.2.2 _ _).2 hO))
      have hO2 : ¬ O j₁ (θ' (x, true)) := fun hO =>
        hnb (by rw [hcr.1]; exact Metric.ball_subset_closedBall ((h.2.2.2 _ _).2 hO))
      have hcrD := (h.cross_iff hO1 hO2).1 hcr
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hsurj i₁ _ j₁ _ (hθ' _).1 (hθ' _).2 (hθ' _).1
        (hθ' _).2 hcrD
      refine ⟨y, ?_⟩
      obtain ⟨h1, h2⟩ := hι y false i₁ hy1
      have h6 := eq_of_pairwise_lt_of_eq (hsort' i₁) h1 hi₁ (by rw [h2, hy3])
      exact congrArg Prod.fst h6

end PlaneDiagram

end Diagram
