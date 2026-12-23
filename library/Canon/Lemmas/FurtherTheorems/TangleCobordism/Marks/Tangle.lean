/-
The code of a tangle placed on curves on which the components of the tangle are run.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.At
import Canon.Lemmas.Tangle.MarkingPoints

/-!
# The code of a tangle on curves

The components of a tangle are parts of curves, which are run with constant speeds in the parameters
of the tangle.  So the code of the tangle is placed on these curves, and marks on the tangle are
marks on the curves.

## Main definitions

* `FurtherTheorems.TangleCobordism.TangleCoordinates`: the components of a tangle as parts of curves.
* `FurtherTheorems.TangleCobordism.TangleCoordinates.placement`: the code of the tangle on the curves.
-/

open KhovanovRozansky TangleB

namespace FurtherTheorems.TangleCobordism

/-- The components of a tangle with `k` arcs and `l` circles as parts of the curves with the points
`Q`: the point of parameter `s` of the component `x` is `pt x s`, and one runs along it with the
speed `rate x`.  Different points of the tangle are different points of the curves. -/
structure TangleCoordinates (k l : ℕ) (Q : Type*) [AddAction ℝ Q] where
  /-- The point of a parameter of a component. -/
  pt : Fin k ⊕ Fin l → ℝ → Q
  /-- The speed in the parameter of a component. -/
  rate : Fin k ⊕ Fin l → ℝ
  rate_pos : ∀ x, 0 < rate x
  vadd_pt : ∀ x s (θ : ℝ), θ +ᵥ pt x s = pt x (s + rate x * θ)
  pt_eq_iff : ∀ {x y s t}, s ∈ familyDomain x → t ∈ familyDomain y →
    (pt x s = pt y t ↔ x = y ∧ SameParam x s t)

namespace TangleCoordinates

variable {a b k l : ℕ} {Q : Type*} [AddAction ℝ Q] (C : TangleCoordinates k l Q) {T : TangleB k l}

/-- Points of the tangle are equal when they are equal on the curves. -/
theorem pt_eq_iff_curve_eq {x y : Fin k ⊕ Fin l} {s t : ℝ} (hs : s ∈ familyDomain x)
    (ht : t ∈ familyDomain y) : C.pt x s = C.pt y t ↔ T.curve x s = T.curve y t := by
  rw [C.pt_eq_iff hs ht]
  refine ⟨?_, T.curve_eq_imp hs ht⟩
  rintro ⟨rfl, h⟩
  exact T.curve_eq_of_sameParam h

variable {D : PD a b} {o : D.Orientation} {comp : D.Dart → Fin k ⊕ Fin l} {par : D.Dart → ℝ}

/-- The parameter of a dart is one of its component. -/
theorem par_mem (hM : D.IsMarking o T comp par) (d : D.Dart) : par d ∈ familyDomain (comp d) :=
  RawPD.IsMarking.par_mem_familyDomain (P := D.toRaw) (o := o.toRaw) hM d

/-- A dart and an end point of the code at the same point of the tangle are the same. -/
theorem eq_inr_of_curve_eq (hM : D.IsMarking o T comp par) {d : D.Dart} {q : Fin a ⊕ Fin b}
    (h : T.curve (comp d) (par d) = T.curve (comp (Sum.inr q)) (par (Sum.inr q))) :
    d = Sum.inr q := by
  have hM' : D.toRaw.IsMarking o.toRaw T comp par := hM
  refine hM'.eq_of_markPoint_eq h ?_
  rcases d with x | q'
  · have h1 : proj (T.curve (comp (Sum.inl x)) (par (Sum.inl x))) ∈ T.crossings :=
      hM'.proj_markPoint_mem_crossings x
    rw [h] at h1
    exact absurd h1 (hM'.proj_markPoint_inr_notMem_crossings q)
  · obtain ⟨e, -, -, h1, h2, -⟩ := hM'.exists_endPoint q'
    obtain ⟨e', -, -, h1', h2', -⟩ := hM'.exists_endPoint q
    obtain rfl : e = e' := T.endPoint_injective (h2.symm.trans (h.trans h2'))
    exact h1.trans h1'.symm

/-- Behind the start of a segment there is no dart as long as one comes neither to a crossing nor to
an end point. -/
theorem pt_ne_dart (hM : D.IsMarking o T comp par) {d : D.Dart} {θ : ℝ} (hθ : 0 < θ)
    (h1 : ∀ i, comp d = Sum.inl i → par d + θ < 1)
    (hcr : proj (T.curve (comp d) (par d + θ)) ∉ T.crossings) (d' : D.Dart) :
    C.pt (comp d) (par d + θ) ≠ C.pt (comp d') (par d') := by
  have hM' : D.toRaw.IsMarking o.toRaw T comp par := hM
  have h0 : ∀ i, comp d = Sum.inl i → par d + θ ∈ Set.Ioo (0 : ℝ) 1 := fun i hi =>
    ⟨by linarith [(hM.2.1 d).1], h1 i hi⟩
  have h1 : par d + θ ∈ familyDomain (comp d) := by
    rcases hd : comp d with i | j
    · exact Set.Ioo_subset_Icc_self (h0 i hd)
    · exact Set.mem_univ _
  intro h
  rcases d' with x | q
  · rw [C.pt_eq_iff_curve_eq (T := T) h1 (par_mem hM _)] at h
    rw [h] at hcr
    exact hcr (hM'.proj_markPoint_mem_crossings x)
  · obtain ⟨e, h2, h3, -⟩ := hM'.exists_endPoint q
    obtain ⟨h4, h5⟩ := (C.pt_eq_iff h1 (par_mem hM _)).1 h
    have h6 := h0 e.1 (h4.trans h2)
    rw [h4.trans h2] at h5
    have h7 : par d + θ = if e.2 = true then 1 else 0 := h5.trans h3
    rw [h7] at h6
    split at h6 <;> simp at h6

/-- From the start of a segment one comes to its end, and to no crossing or end point before. -/
theorem exists_edge (hM : D.IsMarking o T comp par) {d : D.Dart} (hd : o.out d = true) :
    ∃ δ > 0, C.pt (comp d) (par d + δ) = C.pt (comp (D.edge d)) (par (D.edge d)) ∧
      (∀ i, comp d = Sum.inl i → par d + δ ≤ 1) ∧
      ∀ θ ∈ Set.Ioo 0 δ, proj (T.curve (comp d) (par d + θ)) ∉ T.crossings := by
  have hM' : D.toRaw.IsMarking o.toRaw T comp par := hM
  obtain ⟨δ, hδ, h1, h2, h3, h4⟩ := hM'.exists_edge hd
  refine ⟨δ, hδ, (C.pt_eq_iff_curve_eq (T := T) ?_ (par_mem hM _)).2 h2.symm, h3, h4⟩
  rcases hc : comp d with i | j
  · exact ⟨by linarith [(hM.2.1 d).1], h3 i hc⟩
  · exact Set.mem_univ _

/-- The code of a tangle, placed on the curves. -/
noncomputable def placement (hM : D.IsMarking o T comp par)
    (loop : Fin D.loops ≃ {j : Fin l // ∀ s, proj (T.circle j s) ∉ T.crossings}) :
    Placement o Q where
  dart d := C.pt (comp d) (par d)
  dart_inj d d' hd hd' h := by
    have hM' : D.toRaw.IsMarking o.toRaw T comp par := hM
    exact hM'.eq_of_markPoint_eq ((C.pt_eq_iff_curve_eq (par_mem hM d)
      (par_mem hM d')).1 h) (hd.trans hd'.symm)
  dart_boundary q d h := by
    have hM' : D.toRaw.IsMarking o.toRaw T comp par := hM
    exact eq_inr_of_curve_eq hM ((C.pt_eq_iff_curve_eq (par_mem hM d)
      (par_mem hM _)).1 h)
  runs d hd := by
    obtain ⟨δ, hδ, h1, h2, h3⟩ := C.exists_edge hM hd
    have hr := C.rate_pos (comp d)
    refine ⟨δ / C.rate (comp d), div_pos hδ hr, ?_, fun θ hθ => ?_⟩
    · rw [C.vadd_pt, mul_div_cancel₀ _ hr.ne', h1]
    · rintro ⟨d', hd'⟩
      rw [C.vadd_pt] at hd'
      have h5 := (lt_div_iff₀' hr).1 hθ.2
      exact C.pt_ne_dart hM (mul_pos hr hθ.1) (fun i hi => by linarith [h2 i hi])
        (h3 _ ⟨mul_pos hr hθ.1, h5⟩) d' hd'.symm
  loop j := C.pt (Sum.inr (loop j)) 0
  period j := 1 / C.rate (Sum.inr (loop j))
  period_pos j := one_div_pos.2 (C.rate_pos _)
  vadd_loop_iff j j' θ := by
    have hr := (C.rate_pos (Sum.inr (loop j))).ne'
    rw [C.vadd_pt, C.pt_eq_iff (Set.mem_univ _) (Set.mem_univ _), Sum.inr.injEq, ← Subtype.ext_iff,
      loop.injective.eq_iff]
    refine and_congr_right fun _ => exists_congr fun n => ?_
    rw [zero_add, sub_zero, mul_one_div, eq_div_iff hr, mul_comm]
  vadd_loop_ne j θ d h := by
    have hM' : D.toRaw.IsMarking o.toRaw T comp par := hM
    rw [C.vadd_pt] at h
    rcases d with x | q
    · have h1 := (C.pt_eq_iff_curve_eq (T := T) (Set.mem_univ _) (par_mem hM _)).1 h
      refine (loop j).2 (0 + C.rate (Sum.inr (loop j)) * θ) ?_
      show proj (T.curve (Sum.inr (loop j)) _) ∈ _
      rw [h1]
      exact hM'.proj_markPoint_mem_crossings x
    · obtain ⟨e, h2, -⟩ := hM'.exists_endPoint q
      have h3 := ((C.pt_eq_iff (Set.mem_univ _) (par_mem hM _)).1 h).1
      exact absurd (h3.trans h2) (by simp)

/-- The points of the diagram are points of the tangle. -/
theorem exists_pt_of_mem_points (hM : D.IsMarking o T comp par)
    (loop : Fin D.loops ≃ {j : Fin l // ∀ s, proj (T.circle j s) ∉ T.crossings}) {x : Q}
    (hx : x ∈ (C.placement hM loop).points) : ∃ y, ∃ s ∈ familyDomain y, C.pt y s = x := by
  rcases hx with ⟨d, rfl⟩ | ⟨-, ⟨e, θ, hθ, rfl, h⟩ | ⟨j, θ, rfl⟩⟩
  · exact ⟨_, _, par_mem hM d, rfl⟩
  · refine ⟨comp e.1, par e.1 + C.rate (comp e.1) * θ, ?_, (C.vadd_pt _ _ _).symm⟩
    obtain ⟨δ, hδ, h1, h2, -⟩ := C.exists_edge hM e.2
    have hr := C.rate_pos (comp e.1)
    have hle : C.rate (comp e.1) * θ ≤ δ := by
      refine not_lt.1 fun h3 => h (δ / C.rate (comp e.1)) ⟨div_pos hδ hr, ?_⟩ ⟨D.edge e.1, ?_⟩
      · rwa [div_lt_iff₀' hr]
      · refine h1.symm.trans (Eq.symm ((C.vadd_pt _ _ _).trans ?_))
        rw [mul_div_cancel₀ _ hr.ne']
    rcases hc : comp e.1 with i | j
    · rw [hc] at hle hr
      exact ⟨by linarith [(hM.2.1 e.1).1, mul_pos hr hθ], by linarith [h2 i hc]⟩
    · exact Set.mem_univ _
  · exact ⟨_, _, Set.mem_univ _, (C.vadd_pt _ _ _).symm⟩

/-- Every component of the tangle has a point of the diagram. -/
theorem exists_mem_points (hM : D.IsMarking o T comp par) (hT : T.HasGenericProjection)
    (loop : Fin D.loops ≃ {j : Fin l // ∀ s, proj (T.circle j s) ∉ T.crossings})
    (x : Fin k ⊕ Fin l) : ∃ s, C.pt x s ∈ (C.placement hM loop).points := by
  have hM' : D.toRaw.IsMarking o.toRaw T comp par := hM
  have key : ∀ {x s} {d : D.Dart}, s ∈ familyDomain x →
      T.curve (comp d) (par d) = T.curve x s → C.pt x s ∈ (C.placement hM loop).points :=
    fun hs h => Or.inl ⟨_, (C.pt_eq_iff_curve_eq (par_mem hM _) hs).2 h⟩
  rcases x with i | j
  · refine ⟨0, ?_⟩
    have h0 : (0 : ℝ) ∈ familyDomain (Sum.inl i : Fin k ⊕ Fin l) := ⟨le_rfl, zero_le_one⟩
    have h1 : T.endPoint (i, false) = T.arc i 0 := by simp [endPoint]
    rcases (T.arc_zero_mem i).2.2.2 with h | h <;> rw [← h1] at h
    · obtain ⟨q, hq⟩ := hM.2.2.2.2.2.2.2.2.1 (i, false) h
      exact key h0 (hq.trans h1)
    · obtain ⟨q, hq⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.1 (i, false) h
      exact key h0 (hq.trans h1)
  · by_cases h : ∀ s, proj (T.circle j s) ∉ T.crossings
    · have h1 : (C.placement hM loop).loop (loop.symm ⟨j, h⟩) = C.pt (Sum.inr j) 0 := by
        show C.pt (Sum.inr (loop (loop.symm ⟨j, h⟩))) 0 = _
        rw [Equiv.apply_symm_apply]
      refine ⟨0, Or.inr ⟨fun ⟨d, hd⟩ => ?_, Or.inr ⟨loop.symm ⟨j, h⟩, 0, by rw [zero_vadd, h1]⟩⟩⟩
      exact (C.placement hM loop).vadd_loop_ne (loop.symm ⟨j, h⟩) 0 d (by rw [zero_vadd, h1, hd])
    · push Not at h
      obtain ⟨s, hs⟩ := h
      obtain ⟨x, hx, -⟩ := hM'.exists_markPoint_eq hT
        (T.curve_mem_carrier_of_mem_familyDomain (x := Sum.inr j) (t := s) (Set.mem_univ _)) hs true
      exact ⟨s, key (Set.mem_univ _) hx⟩

/-- Marks at points of the tangle are marks at points of the curves. -/
theorem exists_hasMarksAt (hM : D.IsMarking o T comp par)
    (loop : Fin D.loops ≃ {j : Fin l // ∀ s, proj (T.circle j s) ∉ T.crossings}) {m : Marking D}
    {place : m.Mark o → ℝ × ℝ × ℝ}
    (hb : ∀ q, place (m.boundaryMark o q) = T.curve (comp (Sum.inr q)) (par (Sum.inr q)))
    (hs : ∀ e, ∃ θ : Fin (m.marks e.1) → ℝ, StrictMono θ ∧ ∀ r, 0 < θ r ∧
      (∀ i, comp e.1 = Sum.inl i → par e.1 + θ r < 1) ∧
      place (m.arcMark o e r) = T.curve (comp e.1) (par e.1 + θ r) ∧
      ∀ s ∈ Set.Ioc 0 (θ r), proj (T.curve (comp e.1) (par e.1 + s)) ∉ T.crossings)
    (hl : ∀ j, ∃ θ : Fin (m.loopMarks j) → ℝ, StrictMono θ ∧ (∀ r r', θ r < θ r' + 1) ∧
      ∀ r, place (m.loopMark o j r) = T.circle (loop j) (θ r)) :
    ∃ p, (C.placement hM loop).HasMarksAt m p ∧
      ∀ y, ∃ x, ∃ s ∈ familyDomain x, T.curve x s = place y ∧ C.pt x s = p y := by
  choose θ hθ hθ' using hs
  choose φ hφ hφ' hφ'' using hl
  refine ⟨Sum.elim (fun q => C.pt (comp (Sum.inr q)) (par (Sum.inr q)))
    (Sum.elim (fun z => C.pt (comp z.1.1) (par z.1.1 + θ z.1 z.2))
      fun z => C.pt (Sum.inr (loop z.1)) (φ z.1 z.2)), ⟨fun q => rfl, fun e => ?_, fun j => ?_⟩, ?_⟩
  · have hr := C.rate_pos (comp e.1)
    refine ⟨fun r => θ e r / C.rate (comp e.1), fun r r' h => div_lt_div_of_pos_right (hθ e h) hr,
      fun r => ⟨⟨div_pos (hθ' e r).1 hr, ?_, ?_⟩, ?_⟩⟩
    · exact (C.vadd_pt _ _ _).trans (by rw [mul_div_cancel₀ _ hr.ne']; rfl)
    · rintro t ht ⟨d, hd⟩
      have h1 := (lt_div_iff₀' hr).1 ht.2
      exact C.pt_ne_dart hM (mul_pos hr ht.1) (fun i hi => by linarith [(hθ' e r).2.1 i hi])
        ((hθ' e r).2.2.2 _ ⟨mul_pos hr ht.1, h1.le⟩) d ((C.vadd_pt _ _ _).symm.trans hd.symm)
    · rintro ⟨d, hd⟩
      exact C.pt_ne_dart hM (hθ' e r).1 (hθ' e r).2.1 ((hθ' e r).2.2.2 _ ⟨(hθ' e r).1, le_rfl⟩) d
        hd.symm
  · have hr := C.rate_pos (Sum.inr (loop j))
    refine ⟨fun r => φ j r / C.rate (Sum.inr (loop j)),
      fun r r' h => div_lt_div_of_pos_right (hφ j h) hr, fun r r' => ?_, fun r => ?_⟩
    · show φ j r / _ < φ j r' / _ + 1 / _
      rw [← add_div]
      exact div_lt_div_of_pos_right (hφ' j r r') hr
    · exact (C.vadd_pt _ _ _).trans (by rw [mul_div_cancel₀ _ hr.ne', zero_add]; rfl)
  · rintro (q | ⟨e, r⟩ | ⟨j, r⟩)
    · exact ⟨_, _, par_mem hM _, (hb q).symm, rfl⟩
    · refine ⟨comp e.1, par e.1 + θ e r, ?_, (hθ' e r).2.2.1.symm, rfl⟩
      have h1 := (hθ' e r).2.1
      generalize comp e.1 = x at h1
      rcases x with i | j
      · exact ⟨by linarith [(hM.2.1 e.1).1, (hθ' e r).1], (h1 i rfl).le⟩
      · exact Set.mem_univ _
    · exact ⟨Sum.inr (loop j), φ j r, Set.mem_univ _, (hφ'' j r).symm, rfl⟩

end TangleCoordinates

end FurtherTheorems.TangleCobordism
