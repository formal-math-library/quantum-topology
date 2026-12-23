/-
Strands of a single curve of a surface with marked points.
-/
import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Published2.MarkedSurface.Crossingless

/-!
# Strands of a single curve

The multicurve with one member `c` has one strand for every parameter of `c`.  So it is crossingless
and transverse when `c` has no double point, and for an arc whose ends are one marked point when it
has no other double point and leaves the marked point in two directions.
-/

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S} {c : MarkedCurve I S M}

open Classical in
/-- The multicurve with one member `c` has only this member. -/
theorem exists_member (c : MarkedCurve I S M) :
    ∃ x : ({c} : Multiset (MarkedCurve I S M)), x.1 = c ∧ ∀ y, y = x := by
  obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq (Multiset.mem_singleton_self c)
  exact ⟨x, hx, fun y => PlaneMarkedCurve.coe_injective_of_nodup (Multiset.nodup_singleton c)
    ((Multiset.mem_singleton.1 Multiset.coe_mem).trans hx.symm)⟩

/-- Through every point goes at most one strand of a curve without double points. -/
theorem subsingleton_strands (h : InjOn c.toFun (MarkedCurve.params c.loop)) (p : S) :
    (multicurveStrands {c} p).Subsingleton := by
  classical
  obtain ⟨x, hx, hu⟩ := exists_member c
  rintro ⟨y, t⟩ ⟨ht, e⟩ ⟨y', t'⟩ ⟨ht', e'⟩
  obtain rfl := hu y
  obtain rfl := hu y'
  rw [hx] at ht e ht' e'
  exact Prod.ext rfl (h ht ht' (e.trans e'.symm))

/-- A curve without double points is transverse. -/
theorem isTransverseMulticurve_singleton (h : InjOn c.toFun (MarkedCurve.params c.loop)) :
    IsTransverseMulticurve {c} := fun p =>
  have hs := subsingleton_strands h p
  ⟨fun _ h1 _ h2 h3 => absurd (hs h1 h2) h3, fun _ =>
    (encard_le_one_iff_subsingleton.2 hs).trans one_le_two⟩

/-- The marked points on an arc are its ends. -/
theorem mem_marked_iff (hl : c.loop = false) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c.toFun t ∈ M ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h0 | h0 | h0
    exacts [Or.inl h0, Or.inr h0, absurd h (c.2.2.2.2.2.2 t (Or.inr h0))]
  · rintro (rfl | rfl)
    exacts [(c.2.2.2.2.2.1 hl).1, (c.2.2.2.2.2.1 hl).2]

/-- An arc is crossingless when it does not meet itself between its ends. -/
theorem isCrossingless_singleton_iff (hl : c.loop = false) :
    IsCrossingless {c} ↔ InjOn c.toFun (Ioo 0 1) := by
  classical
  obtain ⟨x, hx, hu⟩ := exists_member c
  have hp : MarkedCurve.params c.loop = Icc 0 1 := by rw [hl]; rfl
  refine ⟨fun h t ht u hu e => ?_, fun h p hp' => ?_⟩
  · have key : ∀ v ∈ Ioo (0 : ℝ) 1, c.toFun v = c.toFun t →
        (x, v) ∈ multicurveStrands {c} (c.toFun t) := fun v hv e =>
      ⟨by rw [hx, hp]; exact Ioo_subset_Icc_self hv, by rw [hx]; exact e⟩
    exact congrArg Prod.snd (h _ (c.2.2.2.2.2.2 t (Or.inr ht)) (key t ht rfl) (key u hu e.symm))
  · rintro ⟨y, t⟩ ⟨ht, e⟩ ⟨y', t'⟩ ⟨ht', e'⟩
    obtain rfl := hu y
    obtain rfl := hu y'
    rw [hx] at ht e ht' e'
    rw [hp] at ht ht'
    have key : ∀ v ∈ Icc (0 : ℝ) 1, c.toFun v = p → v ∈ Ioo (0 : ℝ) 1 := fun v hv e => by
      have := (mem_marked_iff hl hv).not.1 (e ▸ hp')
      rw [not_or] at this
      exact ⟨hv.1.lt_of_ne' this.1, hv.2.lt_of_ne this.2⟩
    rw [h (key t ht e) (key t' ht' e') (e.trans e'.symm)]

/-- An arc which does not meet itself between its ends is transverse when it leaves a common marked
point of the two ends along different rays. -/
theorem isTransverseMulticurve_singleton_iff (hl : c.loop = false) (h : InjOn c.toFun (Ioo 0 1)) :
    IsTransverseMulticurve {c} ↔
      (c.toFun 0 = c.toFun 1 → ¬SameRay ℝ (c.outward 0) (c.outward 1)) := by
  classical
  obtain ⟨x, hx, hu⟩ := exists_member c
  have hp : MarkedCurve.params c.loop = Icc 0 1 := by rw [hl]; rfl
  refine ⟨fun ht e => ?_, fun ho p => ?_⟩
  · have key : ∀ v ∈ Icc (0 : ℝ) 1, c.toFun v = c.toFun 0 →
        (x, v) ∈ multicurveStrands {c} (c.toFun 0) := fun v hv e =>
      ⟨by rw [hx, hp]; exact hv, by rw [hx]; exact e⟩
    have := ((ht (c.toFun 0)).1 _ (key 0 (left_mem_Icc.2 zero_le_one) rfl) _
      (key 1 (right_mem_Icc.2 zero_le_one) e.symm) (by simp)).1 (c.2.2.2.2.2.1 hl).1
    simpa only [hx] using this
  · by_cases hm : p ∈ M
    · refine ⟨?_, fun hm' => absurd hm hm'⟩
      rintro ⟨y, t⟩ ⟨ht, e⟩ ⟨y', t'⟩ ⟨ht', e'⟩ hne
      obtain rfl := hu y
      obtain rfl := hu y'
      refine ⟨fun _ => ?_, fun hm' => absurd hm hm'⟩
      rw [hx] at ht e ht' e' ⊢
      rw [hp] at ht ht'
      rcases (mem_marked_iff hl ht).1 (e ▸ hm) with rfl | rfl <;>
        rcases (mem_marked_iff hl ht').1 (e' ▸ hm) with rfl | rfl
      · exact absurd rfl hne
      · exact ho (e.trans e'.symm)
      · exact fun hs => ho (e'.trans e.symm) hs.symm
      · exact absurd rfl hne
    · have hs := (isCrossingless_singleton_iff hl).2 h p hm
      exact ⟨fun _ h1 _ h2 h3 => absurd (hs h1 h2) h3, fun _ =>
        (encard_le_one_iff_subsingleton.2 hs).trans one_le_two⟩

end Published2.MarkedSurface
