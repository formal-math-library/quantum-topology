/-
Shaded planar tangles: their colours, their diffeomorphisms and the tangles of the planar operad.
-/
import Canon.Lemmas.Planar.DiscRegions
import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Canon.FurtherNotions.Agreement.ShadedTangle

/-!
# Shaded planar tangles

The distinguished interval of a disc lies next to the shaded regions or next to the unshaded ones,
and diffeomorphisms keep the colours. The tangles of Jones's planar operad are the shaded planar
tangles whose discs with marked points have unshaded regions at their distinguished intervals.

## Main definition

* `FurtherNotions.ShadedTangle.ofPlanarTangle`: a tangle of the planar operad as a shaded planar tangle.

## Main results

* `FurtherNotions.ShadedTangle.interval_subset_or`: the shading at a distinguished interval.
* `FurtherNotions.ShadedTangle.Diffeomorphic.refl`, `FurtherNotions.ShadedTangle.Diffeomorphic.symm`,
  `FurtherNotions.ShadedTangle.Diffeomorphic.trans`: diffeomorphy is an equivalence relation.
* `FurtherNotions.ShadedTangle.Diffeomorphic.colour_eq`: it keeps the colours.
* `FurtherNotions.ShadedTangle.ofPlanarTangle_diffeomorphic_iff`,
  `FurtherNotions.ShadedTangle.exists_ofPlanarTangle_eq_iff`: the tangles of the planar operad.
-/

open Set Metric Filter Topology PlanarAlgebra

namespace FurtherNotions.ShadedTangle

/-! ### The shading at a distinguished interval -/

variable (T : ShadedTangle)

/-- A distinguished interval is a connected part of the boundary circle without marked points. -/
theorem isConnected_interval (i : Fin (T.diagram.n + 1)) : IsConnected (T.interval i) ∧
    T.interval i ⊆ T.diagram.chart i '' sphere 0 1 \ ↑(T.diagram.marks i) := by
  obtain ⟨z, hz, h⟩ := T.interval_spec i
  rw [h]
  exact ⟨isConnected_connectedComponentIn_iff.2 hz, connectedComponentIn_subset _ _⟩

/-- A distinguished interval lies next to the shaded set or next to its complement, and not next to
both. -/
theorem interval_subset_or (i : Fin (T.diagram.n + 1)) :
    (T.interval i ⊆ closure T.shaded ∧
        Disjoint (T.interval i) (closure (T.diagram.complement \ T.shaded))) ∨
      T.interval i ⊆ closure (T.diagram.complement \ T.shaded) ∧
        Disjoint (T.interval i) (closure T.shaded) := by
  obtain ⟨x, hx, hsub, hev⟩ := T.diagram.exists_region (T.isConnected_interval i).2
    (T.isConnected_interval i).1
  by_cases hs : x ∈ T.shaded
  · refine Or.inl ⟨hsub.trans (closure_mono (T.shaded_union x hs)),
      disjoint_left.2 fun p hp hc => ?_⟩
    obtain ⟨w, hw, h⟩ := ((mem_closure_iff_frequently.1 hc).and_eventually (hev p hp)).exists
    exact hw.2 (T.shaded_union x hs (h hw.1))
  · have hns : ∀ w ∈ connectedComponentIn T.diagram.complement x, w ∉ T.shaded := fun w hw hws => by
      refine hs (T.shaded_union w hws ?_)
      rw [← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hx
    refine Or.inr ⟨hsub.trans (closure_mono fun w hw =>
      ⟨connectedComponentIn_subset _ _ hw, hns w hw⟩), disjoint_left.2 fun p hp hc => ?_⟩
    obtain ⟨w, hw, h⟩ := ((mem_closure_iff_frequently.1 hc).and_eventually (hev p hp)).exists
    exact hns w (h (T.shaded_sub hw)) hw

/-- The sign of a disc is `-` when its interval lies next to the shaded set. -/
theorem colour_fst_eq_true_iff (i : Fin (T.diagram.n + 1)) :
    (T.colour i).1 = true ↔ T.interval i ⊆ closure T.shaded := by
  simp [colour]

/-- The sign of a disc is `+` when its interval lies next to the unshaded regions. -/
theorem colour_fst_eq_false_iff (i : Fin (T.diagram.n + 1)) :
    (T.colour i).1 = false ↔ T.interval i ⊆ closure (T.diagram.complement \ T.shaded) := by
  obtain ⟨p, hp⟩ := (T.isConnected_interval i).1.nonempty
  rw [← Bool.not_eq_true, colour_fst_eq_true_iff]
  rcases T.interval_subset_or i with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact iff_of_false (not_not.2 h) fun h1 => disjoint_left.1 h' hp (h1 hp)
  · exact iff_of_true (fun h1 => disjoint_left.1 h' hp (h1 hp)) h

/-! ### Diffeomorphisms -/

variable {T} {S R : ShadedTangle}

/-- Every tangle is diffeomorphic to itself. -/
theorem Diffeomorphic.refl (T : ShadedTangle) : T.Diffeomorphic T := by
  refine ⟨Homeomorph.refl ℂ, ?_, rfl, fun i j hij => ?_, image_id _, image_id _⟩
  · have h := PlaneDiffeo.IsOrientedDiffeo.refl (E := ℂ)
    exact ⟨h.1, h.2, h.3⟩
  · obtain rfl := Fin.ext hij
    exact ⟨image_id _, image_id _, image_id _⟩

/-- Diffeomorphy is symmetric. -/
theorem Diffeomorphic.symm (h : T.Diffeomorphic S) : S.Diffeomorphic T := by
  obtain ⟨φ, hφ, hn, h, hc, hs⟩ := h
  have e : ∀ {A B : Set ℂ}, φ '' A = B → φ.symm '' B = A := fun h =>
    h ▸ φ.toEquiv.symm_image_image _
  have hφ' := PlaneDiffeo.IsOrientedDiffeo.symm ⟨hφ.1, hφ.2.1, hφ.2.2⟩
  refine ⟨φ.symm, ⟨hφ'.1, hφ'.2, hφ'.3⟩, hn.symm, fun i j hij => ?_, e hc, e hs⟩
  obtain ⟨h1, h2, h3⟩ := h j i hij.symm
  exact ⟨e h1, e h2, e h3⟩

/-- Diffeomorphy is transitive. -/
theorem Diffeomorphic.trans (h : T.Diffeomorphic S) (h' : S.Diffeomorphic R) :
    T.Diffeomorphic R := by
  obtain ⟨φ, hφ, hn, h, hc, hs⟩ := h
  obtain ⟨ψ, hψ, hn', h', hc', hs'⟩ := h'
  have e : ∀ {A B C : Set ℂ}, φ '' A = B → ψ '' B = C → φ.trans ψ '' A = C := fun h h' => by
    rw [← h', ← h, ← image_comp]
    rfl
  have hφψ := PlaneDiffeo.IsOrientedDiffeo.trans ⟨hφ.1, hφ.2.1, hφ.2.2⟩ ⟨hψ.1, hψ.2.1, hψ.2.2⟩
  refine ⟨φ.trans ψ, ⟨hφψ.1, hφψ.2, hφψ.3⟩, hn.trans hn', fun i j hij => ?_, e hc hc', e hs hs'⟩
  obtain ⟨h1, h2, h3⟩ := h i (i.cast (congrArg (· + 1) hn)) rfl
  obtain ⟨h1', h2', h3'⟩ := h' (i.cast (congrArg (· + 1) hn)) j hij
  exact ⟨e h1 h1', e h2 h2', e h3 h3'⟩

/-- A diffeomorphism keeps the colours of the discs. -/
theorem Diffeomorphic.colour_eq (h : T.Diffeomorphic S) {i : Fin (T.diagram.n + 1)}
    {j : Fin (S.diagram.n + 1)} (hij : (i : ℕ) = j) : T.colour i = S.colour j := by
  obtain ⟨φ, -, -, h, -, hs⟩ := h
  obtain ⟨-, hm, hI⟩ := h i j hij
  refine Prod.ext (Bool.eq_iff_iff.2 ?_) ?_
  · rw [colour_fst_eq_true_iff, colour_fst_eq_true_iff, ← hI, ← hs, ← φ.image_closure,
      image_subset_image_iff φ.injective]
  · have h1 : (S.diagram.marks j).card = (T.diagram.marks i).card := by
      rw [← Set.ncard_coe_finset, ← hm, ncard_image_of_injective _ φ.injective, ncard_coe_finset]
    rw [T.diagram.card_marks, S.diagram.card_marks] at h1
    exact (Nat.eq_of_mul_eq_mul_left two_pos h1).symm

/-! ### The tangles of the planar operad -/

/-- A tangle of the planar operad is a shaded planar tangle: its stars are the distinguished
intervals, and the discs of colour `0` get their whole boundary circles. -/
noncomputable def ofPlanarTangle (P : PlanarTangle) : ShadedTangle where
  diagram := P.diagram
  shaded := P.black
  shaded_sub := P.black_sub
  shaded_union := P.black_union
  alternate := P.alternate
  interval i := if P.diagram.colour i = 0 then P.diagram.chart i '' sphere 0 1 else P.star i
  interval_spec i := by
    split_ifs with h
    · have hm : P.diagram.marks i = ∅ := by
        rw [← Finset.card_eq_zero, P.diagram.card_marks, h]
      have h2 : P.diagram.chart i 1 ∈ P.diagram.chart i '' sphere 0 1 :=
        mem_image_of_mem _ (by simp)
      refine ⟨P.diagram.chart i 1, ?_⟩
      rw [hm, Finset.coe_empty, sdiff_empty]
      exact ⟨h2, ((P.diagram.isPreconnected_circle i).connectedComponentIn h2).symm⟩
    · exact (P.star_spec i h).1

/-- Tangles of the planar operad are diffeomorphic as shaded planar tangles exactly when they are
equivalent in the planar operad. -/
theorem ofPlanarTangle_diffeomorphic_iff {P Q : PlanarTangle} :
    (ofPlanarTangle P).Diffeomorphic (ofPlanarTangle Q) ↔ P.Equiv Q := by
  constructor
  · intro h
    have hcol := fun {i j} hij => congrArg Prod.snd (h.colour_eq (i := i) (j := j) hij)
    obtain ⟨φ, hφ, hn, h, hc, hs⟩ := h
    refine ⟨φ, hφ, ?_, hn, fun i j hij => ?_, hc, hs⟩
    · have h0 := (h 0 0 rfl).1
      have e : ∀ D : PlanarDiagram, D.disc 0 = closedBall 0 1 := fun D => by
        rw [PlanarDiagram.disc, D.chart_zero]
        exact image_id _
      exact (e P.diagram ▸ e Q.diagram ▸ h0 :)
    · obtain ⟨h1, h2, h3⟩ := h i j hij
      have hk : P.diagram.colour i = Q.diagram.colour j := hcol hij
      refine ⟨h1, hk, h2, ?_⟩
      by_cases h0 : P.diagram.colour i = 0
      · rw [P.star_zero i h0, Q.star_zero j (hk ▸ h0), image_empty]
      · have e1 : (ofPlanarTangle P).interval i = P.star i := if_neg h0
        have e2 : (ofPlanarTangle Q).interval j = Q.star j := if_neg (hk ▸ h0)
        rwa [e1, e2] at h3
  · rintro ⟨φ, hφ, h0, hn, h, hc, hs⟩
    refine ⟨φ, hφ, hn, fun i j hij => ?_, hc, hs⟩
    obtain ⟨h1, h2, h3, h4⟩ := h i j hij
    refine ⟨h1, h3, ?_⟩
    have e : ∀ (D : PlanarDiagram) (k : Fin (D.n + 1)), D.chart k '' sphere 0 1 =
        frontier (D.disc k) := fun D k => by
      rw [PlanarDiagram.disc, ← (D.chart k).image_frontier, frontier_closedBall _ one_ne_zero]
    show φ '' (if P.diagram.colour i = 0 then _ else _) = if Q.diagram.colour j = 0 then _ else _
    rw [← h2]
    split_ifs with hk
    · exact (congrArg (φ '' ·) (e P.diagram i)).trans ((φ.image_frontier _).trans
        ((congrArg frontier h1).trans (e Q.diagram j).symm))
    · exact h4

/-- The stars determine the tangle of the planar operad. -/
theorem ofPlanarTangle_injective : Function.Injective ofPlanarTangle := by
  rintro ⟨D, b, hb1, hb2, hb3, s, hs0, hs⟩ ⟨D', b', hb1', hb2', hb3', s', hs0', hs'⟩ h
  obtain rfl : D = D' := congrArg diagram h
  obtain rfl : b = b' := congrArg shaded h
  have h1 : (fun i => if D.colour i = 0 then D.chart i '' sphere 0 1 else s i) =
      fun i => if D.colour i = 0 then D.chart i '' sphere 0 1 else s' i := by
    injection h
  obtain rfl : s = s' := funext fun i => by
    by_cases hi : D.colour i = 0
    · rw [hs0 i hi, hs0' i hi]
    · simpa [hi] using congrFun h1 i
  rfl

/-- The tangles of the planar operad are the shaded planar tangles in which the discs with marked
points have the sign `+`. -/
theorem exists_ofPlanarTangle_eq_iff : (∃ P, ofPlanarTangle P = T) ↔
    ∀ i, T.diagram.colour i ≠ 0 → (T.colour i).1 = false := by
  constructor
  · rintro ⟨P, rfl⟩ i hi
    rw [colour_fst_eq_false_iff]
    obtain ⟨-, x, hx, h⟩ := P.star_spec i hi
    have e : (ofPlanarTangle P).interval i = P.star i := if_neg hi
    rw [e]
    refine h.trans (closure_mono fun w hw =>
      ⟨connectedComponentIn_subset _ _ hw, fun hb => hx.2 (P.black_union w hb ?_)⟩)
    rw [← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hx.1
  · intro h
    refine ⟨⟨T.diagram, T.shaded, T.shaded_sub, T.shaded_union, T.alternate,
      fun i => if T.diagram.colour i = 0 then ∅ else T.interval i, fun i hi => if_pos hi,
      fun i hi => ?_⟩, ?_⟩
    · rw [if_neg hi]
      refine ⟨T.interval_spec i, ?_⟩
      obtain ⟨x, hx, hsub, hev⟩ := T.diagram.exists_region (T.isConnected_interval i).2
        (T.isConnected_interval i).1
      refine ⟨x, ⟨hx, fun hs => ?_⟩, hsub⟩
      obtain ⟨p, hp⟩ := (T.isConnected_interval i).1.nonempty
      have h1 := (T.colour_fst_eq_false_iff i).1 (h i hi) hp
      obtain ⟨w, hw, h2⟩ := ((mem_closure_iff_frequently.1 h1).and_eventually (hev p hp)).exists
      exact hw.2 (T.shaded_union x hs (h2 hw.1))
    · have h1 : ∀ i, (if T.diagram.colour i = 0 then T.diagram.chart i '' sphere 0 1 else
          if T.diagram.colour i = 0 then ∅ else T.interval i) = T.interval i := fun i => by
        split_ifs with hi
        · obtain ⟨z, hz, hI⟩ := T.interval_spec i
          have hm : T.diagram.marks i = ∅ := by
            rw [← Finset.card_eq_zero, T.diagram.card_marks, hi]
          rw [hI, hm, Finset.coe_empty, sdiff_empty]
          rw [hm, Finset.coe_empty, sdiff_empty] at hz
          exact ((T.diagram.isPreconnected_circle i).connectedComponentIn hz).symm
        · rfl
      obtain ⟨D, b, hb1, hb2, hb3, I, hI⟩ := T
      rw [ofPlanarTangle, ShadedTangle.mk.injEq]
      exact ⟨rfl, rfl, heq_of_eq (funext h1)⟩

end FurtherNotions.ShadedTangle
