/-
Homeomorphisms of the side of a handle extend to the handle.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Extension over a handle of index one below the dimension

The side of the handle `D^k × [-1, 1]` is the product of the sphere and the interval.  For `k ≥ 2`
every homeomorphism of the side that keeps its two ends extends to the handle, first over the discs
at the ends and then over the cone.

## Main results

* `Published2.HandleAttachment.exists_homeomorph_of_isQuotientMap`: homeomorphisms of quotients.
* `Published2.HandleAttachment.exists_homeomorph_extend`: the extension.
-/

open Metric Set Topology

namespace Published2.HandleAttachment

/-- A homeomorphism that respects the fibres of two quotient maps descends to the quotients. -/
theorem exists_homeomorph_of_isQuotientMap {X X' Y Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y'] {q : Y → X} {q' : Y' → X'}
    (hq : IsQuotientMap q) (hq' : IsQuotientMap q') (g : Y ≃ₜ Y')
    (h : ∀ a b, q a = q b ↔ q' (g a) = q' (g b)) : ∃ F : X ≃ₜ X', ∀ a, F (q a) = q' (g a) := by
  let e : Quotient (Setoid.ker (⟨q, hq.continuous⟩ : C(Y, X))) ≃ₜ X :=
    IsQuotientMap.homeomorph (f := ⟨q, hq.continuous⟩) hq
  let e' : Quotient (Setoid.ker (⟨q', hq'.continuous⟩ : C(Y', X'))) ≃ₜ X' :=
    IsQuotientMap.homeomorph (f := ⟨q', hq'.continuous⟩) hq'
  refine ⟨e.symm.trans ((Homeomorph.Quotient.congr g h).trans e'), fun a => ?_⟩
  have h1 : e.symm (q a) = Quotient.mk _ a := e.symm_apply_eq.2 rfl
  rw [Homeomorph.trans_apply, h1]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A point of the side with a radius, which is one off the ends: a place of the boundary. -/
private abbrev Place (V : Type*) [NormedAddCommGroup V] : Type _ :=
  {a : (sphere (0 : V) 1 × closedBall (0 : ℝ) 1) × Icc (0 : ℝ) 1 //
    (a.2 : ℝ) = 1 ∨ ‖(a.1.2 : ℝ)‖ = 1}

private theorem norm_fst (x : sphere (0 : V) 1) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖(r * s) • (x : V)‖ = r * s := by
  rw [norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg (mul_nonneg hr hs)]

/-- The point of the handle at a place of the boundary and at a height of the cone. -/
private def point (a : Place V × Icc (0 : ℝ) 1) : closedBall (0 : V) 1 × closedBall (0 : ℝ) 1 :=
  (⟨((a.2 : ℝ) * (a.1.1.2 : ℝ)) • (a.1.1.1.1 : V), mem_closedBall_zero_iff.2 (by
    rw [norm_fst _ a.2.2.1 a.1.1.2.2.1]
    exact mul_le_one₀ a.2.2.2 a.1.1.2.2.1 a.1.1.2.2.2)⟩,
    ⟨(a.2 : ℝ) * a.1.1.1.2, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Real.norm_of_nonneg a.2.2.1]
      exact mul_le_one₀ a.2.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 a.1.1.1.2.2))⟩)

private theorem max_mul_eq {r s t : ℝ} (hr : 0 ≤ r) (hs : s ≤ 1) (ht : t ≤ 1)
    (h : s = 1 ∨ t = 1) : max (r * s) (r * t) = r := by
  rcases h with rfl | rfl
  · rw [mul_one, max_eq_left (mul_le_of_le_one_right hr ht)]
  · rw [mul_one, max_eq_right (mul_le_of_le_one_right hr hs)]

private theorem point_eq_iff (a b : Place V × Icc (0 : ℝ) 1) : point a = point b ↔
    a.2 = b.2 ∧ ((a.2 : ℝ) = 0 ∨ (a.1.1.2 = b.1.1.2 ∧ a.1.1.1.2 = b.1.1.1.2 ∧
      ((a.1.1.2 : ℝ) = 0 ∨ a.1.1.1.1 = b.1.1.1.1))) := by
  obtain ⟨⟨⟨⟨x, s⟩, u⟩, ha⟩, r⟩ := a
  obtain ⟨⟨⟨⟨y, t⟩, v⟩, hb⟩, r'⟩ := b
  simp only [point, Prod.mk.injEq, Subtype.mk.injEq] at ha hb ⊢
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := congrArg norm h1
    have h4 := congrArg norm h2
    rw [norm_fst _ r.2.1 u.2.1, norm_fst _ r'.2.1 v.2.1] at h3
    rw [norm_mul, norm_mul, Real.norm_of_nonneg r.2.1, Real.norm_of_nonneg r'.2.1] at h4
    obtain rfl : r = r' := Subtype.ext <| by
      rw [← max_mul_eq r.2.1 u.2.2 (mem_closedBall_zero_iff.1 s.2) ha, h3, h4,
        max_mul_eq r'.2.1 v.2.2 (mem_closedBall_zero_iff.1 t.2) hb]
    refine ⟨rfl, or_iff_not_imp_left.2 fun hr => ?_⟩
    obtain rfl : u = v := Subtype.ext (mul_left_cancel₀ hr h3)
    refine ⟨rfl, Subtype.ext (mul_left_cancel₀ hr h2), or_iff_not_imp_left.2 fun hu => ?_⟩
    exact Subtype.ext (smul_right_injective V (mul_ne_zero hr hu) h1)
  · rintro ⟨rfl, hr | ⟨rfl, rfl, hu | rfl⟩⟩
    · simp [hr]
    · simp [hu]
    · exact ⟨rfl, rfl⟩

private theorem isQuotientMap_point [ProperSpace V] [Nontrivial V] :
    IsQuotientMap (point : Place V × Icc (0 : ℝ) 1 → _) := by
  have hc : Continuous (point : Place V × Icc (0 : ℝ) 1 → _) := by
    unfold point
    fun_prop
  have : CompactSpace (Place V) := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <|
    (isClosed_eq (by fun_prop) continuous_const).union (isClosed_eq (by fun_prop) continuous_const)
  refine hc.isClosedMap.isQuotientMap hc fun p => ?_
  obtain ⟨⟨v, hv⟩, ⟨t, ht⟩⟩ := p
  rw [mem_closedBall_zero_iff] at hv ht
  obtain ⟨x, hx⟩ : ∃ x : sphere (0 : V) 1, ‖v‖ • (x : V) = v := by
    by_cases h : v = 0
    · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := V) (x := 0) (r := 1)).2 zero_le_one
      exact ⟨⟨x, hx⟩, by simp [h]⟩
    · exact ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩,
        smul_inv_smul₀ (norm_ne_zero_iff.2 h) v⟩
  rcases (le_max_of_le_left (norm_nonneg v) : 0 ≤ max ‖v‖ ‖t‖).eq_or_lt with h0 | h0
  · obtain ⟨h1, h2⟩ : v = 0 ∧ t = 0 := ⟨norm_le_zero_iff.1 ((le_max_left _ _).trans h0.ge),
      norm_le_zero_iff.1 ((le_max_right _ _).trans h0.ge)⟩
    exact ⟨(⟨((x, ⟨0, by simp⟩), 1), Or.inl rfl⟩, 0), by simp [point, h1, h2]⟩
  · have hs : ‖t / max ‖v‖ ‖t‖‖ = ‖t‖ / max ‖v‖ ‖t‖ := by rw [norm_div, Real.norm_of_nonneg h0.le]
    refine ⟨(⟨((x, ⟨t / max ‖v‖ ‖t‖, mem_closedBall_zero_iff.2 ?_⟩),
      ⟨‖v‖ / max ‖v‖ ‖t‖, div_nonneg (norm_nonneg v) h0.le, ?_⟩), ?_⟩,
      ⟨max ‖v‖ ‖t‖, h0.le, max_le hv ht⟩), ?_⟩
    · exact hs ▸ div_le_one_of_le₀ (le_max_right _ _) h0.le
    · exact div_le_one_of_le₀ (le_max_left _ _) h0.le
    · dsimp only
      rw [hs]
      rcases max_choice ‖v‖ ‖t‖ with h | h
      · exact Or.inl (by rw [h]; exact div_self (h ▸ h0.ne'))
      · exact Or.inr (by rw [h]; exact div_self (h ▸ h0.ne'))
    · simp only [point, mul_div_cancel₀ _ h0.ne', hx]

/-- **Extension over the handle.**  A homeomorphism of the side of the handle that keeps its two
ends extends to the handle. -/
theorem exists_homeomorph_extend [ProperSpace V] (hV : 1 < Module.rank ℝ V)
    (f : sphere (0 : V) 1 × closedBall (0 : ℝ) 1 ≃ₜ sphere (0 : V) 1 × closedBall (0 : ℝ) 1)
    (hf : ∀ p, ‖((f p).2 : ℝ)‖ = 1 ↔ ‖(p.2 : ℝ)‖ = 1) :
    ∃ F : closedBall (0 : V) 1 × closedBall (0 : ℝ) 1 ≃ₜ
        closedBall (0 : V) 1 × closedBall (0 : ℝ) 1,
      (∀ p, F (⟨p.1, sphere_subset_closedBall p.1.2⟩, p.2) =
        (⟨(f p).1, sphere_subset_closedBall (f p).1.2⟩, (f p).2)) ∧
      ∀ p, ‖((F p).2 : ℝ)‖ = 1 ↔ ‖(p.2 : ℝ)‖ = 1 := by
  have : Nontrivial V := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hV)
  have key : ∀ (f : sphere (0 : V) 1 × closedBall (0 : ℝ) 1 ≃ₜ
      sphere (0 : V) 1 × closedBall (0 : ℝ) 1), (∀ p, ‖((f p).2 : ℝ)‖ = 1 ↔ ‖(p.2 : ℝ)‖ = 1) →
      ∀ (p q) (u : ℝ), u = 1 ∨ ‖(p.2 : ℝ)‖ = 1 → p.2 = q.2 ∧ (u = 0 ∨ p.1 = q.1) →
        (f p).2 = (f q).2 ∧ (u = 0 ∨ (f p).1 = (f q).1) := by
    rintro f hf ⟨x, s⟩ ⟨y, t⟩ u hu ⟨rfl : s = t, rfl | rfl : u = 0 ∨ x = y⟩
    · refine ⟨Subtype.ext ?_, Or.inl rfl⟩
      have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hV (0 : V) 1)
      refine isPreconnected_univ.constant_of_mapsTo (S := (univ : Set (sphere (0 : V) 1)))
        (f := fun x => ((f (x, s)).2 : ℝ)) (toFinite {1, -1}).isDiscrete (by fun_prop)
        (fun x _ => ?_) trivial trivial
      exact eq_or_eq_neg_of_abs_eq ((hf _).2 (hu.resolve_left zero_ne_one))
    · exact ⟨rfl, Or.inr rfl⟩
  have hsymm : ∀ p, ‖((f.symm p).2 : ℝ)‖ = 1 ↔ ‖(p.2 : ℝ)‖ = 1 := fun p => by
    rw [← hf, f.apply_symm_apply]
  let g : Place V × Icc (0 : ℝ) 1 ≃ₜ Place V × Icc (0 : ℝ) 1 :=
    (Homeomorph.subtype (f.prodCongr (.refl _)) fun a =>
      or_congr_right (hf a.1).symm).prodCongr (.refl _)
  obtain ⟨F, hF⟩ := exists_homeomorph_of_isQuotientMap isQuotientMap_point isQuotientMap_point g
    fun a b => by
      rw [point_eq_iff, point_eq_iff]
      refine and_congr_right fun _ => or_congr_right (and_congr_right fun _ => ⟨?_, fun h => ?_⟩)
      · exact key f hf a.1.1.1 b.1.1.1 _ a.1.2
      · simpa using key f.symm hsymm (f a.1.1.1) (f b.1.1.1) a.1.1.2
          (a.1.2.imp_right (hf _).2) h
  have hF' : ∀ (p : sphere (0 : V) 1 × closedBall (0 : ℝ) 1), point (⟨(p, 1), Or.inl rfl⟩, 1) =
      (⟨(p.1 : V), sphere_subset_closedBall p.1.2⟩, p.2) := fun p => by simp [point]
  refine ⟨F, fun p => ?_, fun p => ?_⟩
  · rw [← hF', hF, ← hF']
    rfl
  · obtain ⟨a, rfl⟩ := isQuotientMap_point.surjective p
    rw [hF]
    have h1 : ∀ a : Place V × Icc (0 : ℝ) 1, ‖((point a).2 : ℝ)‖ = 1 ↔
        (a.2 : ℝ) = 1 ∧ ‖(a.1.1.1.2 : ℝ)‖ = 1 := fun a => by
      simp only [point, norm_mul, Real.norm_of_nonneg a.2.2.1]
      refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, one_mul]⟩
      have h2 : (a.2 : ℝ) = 1 := a.2.2.2.antisymm <| h.ge.trans <|
        mul_le_of_le_one_right a.2.2.1 (mem_closedBall_zero_iff.1 a.1.1.1.2.2)
      exact ⟨h2, by rwa [h2, one_mul] at h⟩
    rw [h1, h1]
    exact and_congr_right fun _ => hf _

end Published2.HandleAttachment
