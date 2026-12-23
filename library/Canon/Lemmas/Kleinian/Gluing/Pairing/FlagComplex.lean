/-
The triangles on centres and corners form a complex on a bent surface.
-/
import Canon.Lemmas.Hyperbolic.Reflection.PlaneGrowth
import Canon.Lemmas.Kleinian.Gluing.Pairing.Corners
import Canon.Lemmas.Kleinian.Gluing.Pairing.FaceSides

/-!
# The complex of flags

A vector of a face is the sum of a multiple of the centre and of a vector of a side, found where
the ray away from the centre leaves the chamber: there it meets a side, or it is ideal and then a
corner.  The vector of the side is a combination of its two corners.  The multiple is unique as
the centre is positive on the sides, and the combination as corners are determined by their planes.
Near a point only finitely many sides are met: near a timelike one the planes grow while the
heights of a centre are bounded, and near a corner only its own planes vanish in the chamber.

## Main results

* `Kleinian.Gluing.Pairing.IsFrame.isComplex_flagCells`: the triangles form a complex.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

/-- A linear function of the point with given weights. -/
theorem lorentz_point {V : Type*} (pos : V → Fin 4 → ℝ) (x : Fin 4 → ℝ) (c : V →₀ ℝ) :
    lorentz x (point pos c) = ∑ y ∈ c.support, c y * lorentz x (pos y) := by
  simp [point, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]

variable {ι : Type*} {P : RightAngledWalls ι} {A : Set ι} {C : ι → Fin 4 → ℝ}

/-- The weights of a point are carried by one triangle. -/
theorem exists_flag_of_mem_coords {c : (ι ⊕ Finset ι) →₀ ℝ} (hc : c ∈ coords (flagCells P A)) :
    ∃ n s t, IsFlag P A n s t ∧
      ∀ x ∈ c.support, x = Sum.inl n ∨ x = Sum.inr s ∨ x = Sum.inr t := by
  obtain ⟨-, _, ⟨n, s, t, hf, rfl⟩, hsub⟩ := hc
  exact ⟨n, s, t, hf, fun x hx => by simpa using hsub hx⟩

namespace IsFrame

variable (h : IsFrame P A C)
include h

/-- The planes of `A` other than its own are positive at a centre. -/
theorem centre_pos_of_ne {n i : ι} (hn : n ∈ A) (hi : i ∈ A) (hin : i ≠ n) :
    0 < lorentz (P.wall i).normalVector (C n) := by
  refine (h.centre_nonneg n hn i).lt_of_ne' fun h0 => ?_
  rcases eq_or_ne (lorentz (C n) (C n)) 0 with hnull | hnull
  · exact hin (h.centre_only n hn hnull i hi h0)
  · have horth := inner_eq_zero_of_feet ((h.centre_future n hn).2.lt_of_ne hnull)
      (h.centre_future n hn).1 hin.symm (h.centre_eq_zero n hn) h0
    exact (h.centre_pos n hn i horth).ne' h0

/-- The vertices of a triangle are future causal vectors of the chamber on the plane of its
face. -/
theorem flagPos_spec {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t) {x : ι ⊕ Finset ι}
    (hx : x = Sum.inl n ∨ x = Sum.inr s ∨ x = Sum.inr t) :
    0 < flagPos P C x 0 ∧ lorentz (flagPos P C x) (flagPos P C x) ≤ 0 ∧
      (∀ i, 0 ≤ lorentz (P.wall i).normalVector (flagPos P C x)) ∧
      lorentz (P.wall n).normalVector (flagPos P C x) = 0 := by
  obtain ⟨hn, hs, ht, -, hns, hnt, -⟩ := hf
  rcases hx with rfl | rfl | rfl
  · exact ⟨(h.centre_future n hn).1, (h.centre_future n hn).2, h.centre_nonneg n hn,
      h.centre_eq_zero n hn⟩
  · exact ⟨hs.cornerVector_zero_pos, hs.lorentz_cornerVector_self_nonpos,
      hs.cornerVector_nonneg, hs.lorentz_cornerVector_eq_zero_iff.2 hns⟩
  · exact ⟨ht.cornerVector_zero_pos, ht.lorentz_cornerVector_self_nonpos,
      ht.cornerVector_nonneg, ht.lorentz_cornerVector_eq_zero_iff.2 hnt⟩

/-- Every weighted vertex is a future causal vector of the chamber. -/
theorem flagPos_of_mem_support {c : (ι ⊕ Finset ι) →₀ ℝ} (hc : c ∈ coords (flagCells P A))
    {x : ι ⊕ Finset ι} (hx : x ∈ c.support) :
    0 < flagPos P C x 0 ∧ lorentz (flagPos P C x) (flagPos P C x) ≤ 0 ∧
      ∀ i, 0 ≤ lorentz (P.wall i).normalVector (flagPos P C x) := by
  obtain ⟨n, s, t, hf, hsub⟩ := exists_flag_of_mem_coords hc
  obtain ⟨h₁, h₂, h₃, -⟩ := h.flagPos_spec hf (hsub x hx)
  exact ⟨h₁, h₂, h₃⟩

/-- A weighted point is a future causal vector of the chamber. -/
theorem point_causal {c : (ι ⊕ Finset ι) →₀ ℝ} (hc : c ∈ coords (flagCells P A)) :
    0 ≤ point (flagPos P C) c 0 ∧
      lorentz (point (flagPos P C) c) (point (flagPos P C) c) ≤ 0 ∧
      ∀ i, 0 ≤ lorentz (P.wall i).normalVector (point (flagPos P C) c) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [point, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun y hy =>
      mul_nonneg (hc.1 y) (h.flagPos_of_mem_support hc hy).1.le
  · rw [lorentz_point]
    refine Finset.sum_nonpos fun y hy => mul_nonpos_of_nonneg_of_nonpos (hc.1 y) ?_
    rw [lorentz_comm, lorentz_point]
    exact Finset.sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (hc.1 z)
      (lorentz_nonpos_of_future (h.flagPos_of_mem_support hc hy).2.1
        (h.flagPos_of_mem_support hc hy).1.le (h.flagPos_of_mem_support hc hz).2.1
        (h.flagPos_of_mem_support hc hz).1.le)
  · rw [lorentz_point]
    exact Finset.sum_nonneg fun y hy =>
      mul_nonneg (hc.1 y) ((h.flagPos_of_mem_support hc hy).2.2 i)

/-- Where a plane vanishes at a point, it vanishes at its weighted vertices. -/
theorem eq_zero_of_point {c : (ι ⊕ Finset ι) →₀ ℝ} (hc : c ∈ coords (flagCells P A)) {i : ι}
    (hi : lorentz (P.wall i).normalVector (point (flagPos P C) c) = 0) {x : ι ⊕ Finset ι}
    (hx : c x ≠ 0) : lorentz (P.wall i).normalVector (flagPos P C x) = 0 := by
  rw [lorentz_point, Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
    mul_nonneg (hc.1 y) ((h.flagPos_of_mem_support hc hy).2.2 i)] at hi
  exact (mul_eq_zero.1 (hi x (Finsupp.mem_support_iff.2 hx))).resolve_left hx

/-- The plane of the face vanishes at a point of the triangle. -/
theorem lorentz_point_face {c : (ι ⊕ Finset ι) →₀ ℝ} {n : ι} {s t : Finset ι}
    (hf : IsFlag P A n s t)
    (hsub : ∀ x ∈ c.support, x = Sum.inl n ∨ x = Sum.inr s ∨ x = Sum.inr t) :
    lorentz (P.wall n).normalVector (point (flagPos P C) c) = 0 := by
  rw [lorentz_point]
  exact Finset.sum_eq_zero fun y hy => by rw [(h.flagPos_spec hf (hsub y hy)).2.2.2, mul_zero]

omit h in
/-- The value of a plane through both corners at a point comes from the centre alone. -/
theorem lorentz_point_side {c : (ι ⊕ Finset ι) →₀ ℝ} {n m : ι} {s t : Finset ι}
    (hf : IsFlag P A n s t)
    (hsub : ∀ x ∈ c.support, x = Sum.inl n ∨ x = Sum.inr s ∨ x = Sum.inr t)
    (hms : m ∈ s) (hmt : m ∈ t) :
    lorentz (P.wall m).normalVector (point (flagPos P C) c) =
      c (Sum.inl n) * lorentz (P.wall m).normalVector (C n) := by
  rw [lorentz_point, Finset.sum_eq_single (Sum.inl n)]
  · rfl
  · intro x hx hne
    rcases (hsub x hx).resolve_left hne with rfl | rfl
    · show c _ * lorentz _ (cornerVector P s) = 0
      rw [hf.2.1.lorentz_cornerVector_eq_zero_iff.2 hms, mul_zero]
    · show c _ * lorentz _ (cornerVector P t) = 0
      rw [hf.2.2.1.lorentz_cornerVector_eq_zero_iff.2 hmt, mul_zero]
  · intro hn
    rw [Finsupp.notMem_support_iff.1 hn, zero_mul]

/-- The weight of a centre is determined by the point. -/
theorem centre_weight_le {c c' : (ι ⊕ Finset ι) →₀ ℝ} (hc : c ∈ coords (flagCells P A))
    (hc' : c' ∈ coords (flagCells P A))
    (e : point (flagPos P C) c = point (flagPos P C) c') (x : ι) :
    c (Sum.inl x) ≤ c' (Sum.inl x) := by
  rcases eq_or_ne (c (Sum.inl x)) 0 with h0 | h0
  · exact h0.le.trans (hc'.1 _)
  obtain ⟨n, s, t, hf, hsub⟩ := exists_flag_of_mem_coords hc
  obtain ⟨n', s', t', hf', hsub'⟩ := exists_flag_of_mem_coords hc'
  obtain rfl : x = n := by simpa using hsub _ (Finsupp.mem_support_iff.2 h0)
  obtain rfl : n' = x := by
    by_contra hne
    exact (h.centre_pos_of_ne hf.1 hf'.1 hne).ne'
      (h.eq_zero_of_point hc (e ▸ h.lorentz_point_face hf' hsub') h0)
  obtain ⟨-, -, -, -, -, -, m, hms, hmt, hm⟩ := id hf'
  refine le_of_mul_le_mul_right ?_ (h.centre_pos _ hf.1 m hm)
  rw [← lorentz_point_side hf' hsub' hms hmt, ← e, lorentz_point]
  exact Finset.single_le_sum (f := fun y => c y * lorentz (P.wall m).normalVector (flagPos P C y))
    (fun y hy => mul_nonneg (hc.1 y) ((h.flagPos_of_mem_support hc hy).2.2 m))
    (Finsupp.mem_support_iff.2 h0)

omit h in
/-- Weights on two corners vanish when the point does. -/
theorem eq_zero_of_two {u u' : Finset ι} (hu : IsCorner P A u) (hu' : IsCorner P A u')
    {d : (ι ⊕ Finset ι) →₀ ℝ} (hd : ∀ x ∈ d.support, x = Sum.inr u ∨ x = Sum.inr u')
    (e : point (flagPos P C) d = 0) : d = 0 := by
  classical
  rw [point, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset d (s := {Sum.inr u, Sum.inr u'})
      (fun x hx => by simpa using hd x hx) (fun x r => r • flagPos P C x)
      (fun x _ => zero_smul ℝ (flagPos P C x))] at e
  have key : d (Sum.inr u) = 0 ∧ d (Sum.inr u') = 0 := by
    rcases eq_or_ne u u' with rfl | hne
    · simp only [Finset.insert_eq_of_mem, Finset.mem_singleton, Finset.sum_singleton] at e
      have := congrFun e 0
      simp [flagPos, hu.cornerVector_zero_pos.ne'] at this
      exact ⟨this, this⟩
    rw [Finset.sum_pair (by simpa using hne)] at e
    simp only [flagPos, Sum.elim_inr] at e
    have h₁ : d (Sum.inr u) = 0 := by
      by_contra h₀
      set r := -d (Sum.inr u') / d (Sum.inr u)
      have e' : cornerVector P u = r • cornerVector P u' := by
        rw [show r = (d (Sum.inr u))⁻¹ * -d (Sum.inr u') from div_eq_inv_mul _ _, ← smul_smul,
          neg_smul, ← eq_neg_of_add_eq_zero_left e, smul_smul, inv_mul_cancel₀ h₀, one_smul]
      exact hne (hu'.eq_of_smul hu (fun hr => hu.cornerVector_zero_pos.ne'
        (by rw [e', hr, zero_smul]; rfl)) e').symm
    refine ⟨h₁, ?_⟩
    simpa [h₁, hu'.cornerVector_zero_pos.ne'] using congrFun e 0
  ext x
  by_contra hx
  rcases hd x (Finsupp.mem_support_iff.2 hx) with rfl | rfl
  exacts [hx key.1, hx key.2]

/-- Weights of one point with the same centres are equal: the planes of the side pass through every
weighted corner, so it is an end of the side. -/
theorem eq_of_centre_eq {c c' : (ι ⊕ Finset ι) →₀ ℝ} (hc' : c' ∈ coords (flagCells P A))
    (hl : ∀ x, c (Sum.inl x) = c' (Sum.inl x))
    (e : point (flagPos P C) c = point (flagPos P C) c') {n : ι} {s t : Finset ι}
    (hf : IsFlag P A n s t)
    (hsub : ∀ x ∈ c.support, x = Sum.inl n ∨ x = Sum.inr s ∨ x = Sum.inr t) : c = c' := by
  refine sub_eq_zero.1 (eq_zero_of_two (u := s) (u' := t) hf.2.1 hf.2.2.1 (fun x hx => ?_)
    (by rw [map_sub, e, sub_self]))
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hx
  rcases x with x | u
  · exact absurd (sub_eq_zero.2 (hl x)) hx
  by_cases hu : c (Sum.inr u) = 0
  swap
  · simpa using hsub _ (Finsupp.mem_support_iff.2 hu)
  have hu' : c' (Sum.inr u) ≠ 0 := fun h0 => hx (by rw [hu, h0, sub_zero])
  have hucorner : IsCorner P A u := by
    obtain ⟨n', s', t', hf', hsub'⟩ := exists_flag_of_mem_coords hc'
    rcases hsub' _ (Finsupp.mem_support_iff.2 hu') with e | e | e
    · cases e
    · cases e; exact hf'.2.1
    · cases e; exact hf'.2.2.1
  -- the planes of the side pass through `u`
  have hi : ∀ i, i ∈ s → i ∈ t → i ∈ u := by
    intro i his hit
    refine hucorner.lorentz_cornerVector_eq_zero_iff.1 (by_contra fun hne => ?_)
    have e' := congrArg (lorentz (P.wall i).normalVector) e
    rw [lorentz_point_side hf hsub his hit, hl n, lorentz_point] at e'
    have hp : 0 < c' (Sum.inr u) *
        lorentz (P.wall i).normalVector (flagPos P C (Sum.inr u)) :=
      mul_pos ((hc'.1 _).lt_of_ne' hu') ((hucorner.cornerVector_nonneg i).lt_of_ne' hne)
    by_cases h0 : c' (Sum.inl n) = 0
    · rw [h0, zero_mul] at e'
      exact hp.ne' ((Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (hc'.1 y)
        ((h.flagPos_of_mem_support hc' hy).2.2 i)).1 e'.symm _ (Finsupp.mem_support_iff.2 hu'))
    have hadd := Finset.add_le_sum (f := fun y => c' y * lorentz (P.wall i).normalVector
        (flagPos P C y)) (fun y hy => mul_nonneg (hc'.1 y)
          ((h.flagPos_of_mem_support hc' hy).2.2 i))
      (Finsupp.mem_support_iff.2 hu') (Finsupp.mem_support_iff.2 h0) (by simp)
    rw [← e'] at hadd
    simp only [flagPos, Sum.elim_inl, Sum.elim_inr] at hadd hp
    linarith
  obtain ⟨m, hms, hmt, hm⟩ := hf.2.2.2.2.2.2
  obtain ⟨s₀, t₀, -, -, -, huniq, -⟩ := h.exists_two_corners hf.1 hm
  rcases huniq u hucorner (hi n hf.2.2.2.2.1 hf.2.2.2.2.2.1) (hi m hms hmt) with rfl | rfl <;>
    rcases huniq s hf.2.1 hf.2.2.2.2.1 hms with rfl | rfl <;>
    rcases huniq t hf.2.2.1 hf.2.2.2.2.2.1 hmt with rfl | rfl <;>
    first
      | exact absurd rfl hf.2.2.2.1
      | simp

/-- **The weights are unique.** -/
theorem injOn_point : InjOn (point (flagPos P C)) (coords (flagCells P A)) := by
  intro c hc c' hc' e
  obtain ⟨n, s, t, hf, hsub⟩ := exists_flag_of_mem_coords hc
  exact h.eq_of_centre_eq hc' (fun x => (h.centre_weight_le hc hc' e x).antisymm
    (h.centre_weight_le hc' hc e.symm x)) e hf hsub

/-- A face with a timelike vector has a side. -/
theorem exists_isOrth {n : ι} (hn : n ∈ A) {v : Fin 4 → ℝ} (hneg : lorentz v v < 0)
    (hv0 : 0 < v 0) (hvA : ∀ i, 0 ≤ lorentz (P.wall i).normalVector v)
    (hvn : lorentz (P.wall n).normalVector v = 0) : ∃ m, IsOrth P n m := by
  by_contra! hno
  by_cases hprop : ∃ r : ℝ, v = r • C n
  swap
  · obtain ⟨t, -, -, m, hm, -⟩ :=
      h.exists_exit hn ⟨hv0, hneg.le, hvA, hvn⟩ fun r e => hprop ⟨r, e⟩
    exact hno m hm
  have hpos : ∀ i, i ≠ n → 0 < lorentz (P.wall i).normalVector v := fun i hi =>
    (hvA i).lt_of_ne' fun h0 => hno i (inner_eq_zero_of_feet hneg hv0 (Ne.symm hi) hvn h0)
  obtain ⟨x, hx, hxC⟩ : ∃ x ∈ LinearMap.ker (lorentz (P.wall n).normalVector),
      x ∉ Submodule.span ℝ {C n} := by
    by_contra! hle
    have h₁ := Submodule.finrank_mono (show LinearMap.ker (lorentz (P.wall n).normalVector) ≤
      Submodule.span ℝ {C n} from hle)
    have h₂ := finrank_span_le_card (R := ℝ) ({C n} : Set (Fin 4 → ℝ))
    have h₃ := LinearMap.finrank_range_add_finrank_ker (lorentz (P.wall n).normalVector)
    have h₄ := Submodule.finrank_le (LinearMap.range (lorentz (P.wall n).normalVector))
    simp at h₂ h₃ h₄
    omega
  obtain ⟨U, hU, hfin⟩ := RightAngledWalls.exists_finite_nonpos (P := P) h.locallyFinite hneg hv0
  have hc : Continuous fun r : ℝ => v + r • x := by fun_prop
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), v + r • x ∈ U ∧ 0 < (v + r • x) 0 ∧
      lorentz (v + r • x) (v + r • x) < 0 ∧ ∀ i ∈ hfin.toFinset, i ≠ n →
        0 < lorentz (P.wall i).normalVector (v + r • x) := by
    refine Filter.Eventually.and ((hc.continuousAt (x := 0)).preimage_mem_nhds (t := U)
      (by simpa using hU))
      (((continuous_apply 0).comp hc).continuousAt.eventually_const_lt (by simpa using hv0) |>.and
        (((?_ : Continuous fun r : ℝ =>
          lorentz (v + r • x) (v + r • x)).continuousAt.eventually_lt_const
            (by simpa using hneg)).and ((Finset.eventually_all _).2 fun i _ => ?_)))
    · simp only [lorentz_apply]; fun_prop
    · by_cases hin : i = n
      · exact Eventually.of_forall fun r hne => absurd hin hne
      · exact (((LinearMap.continuous_of_finiteDimensional _).comp hc).continuousAt
          |>.eventually_const_lt (by simpa using hpos i hin)).mono fun r hr _ => hr
  obtain ⟨r, ⟨hrU, hr0, hrr, hri⟩, hr⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hrn : lorentz (P.wall n).normalVector (v + r • x) = 0 := by
    rw [map_add, map_smul, hvn, LinearMap.mem_ker.1 hx, smul_zero, add_zero]
  have hrA : ∀ i, 0 ≤ lorentz (P.wall i).normalVector (v + r • x) := fun i => by
    by_cases hin : i = n
    · exact hin ▸ hrn.ge
    · exact not_lt.1 fun hi =>
        (hri i (hfin.mem_toFinset.2 ⟨_, hrU, hi.le⟩) hin).not_ge hi.le
  obtain ⟨t, -, -, m, hm, -⟩ := h.exists_exit hn ⟨hr0, hrr.le, hrA, hrn⟩ (by
    intro s hs
    obtain ⟨s', rfl⟩ := hprop
    refine hxC (Submodule.mem_span_singleton.2 ⟨r⁻¹ * (s - s'), ?_⟩)
    rw [← smul_smul, sub_smul, ← hs, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hr), one_smul])
  exact hno m hm

/-- **The weights cover the bent surface.** -/
theorem feetDomain_subset_image_point :
    feetDomain P A ⊆ point (flagPos P C) '' coords (flagCells P A) := by
  classical
  rintro v ⟨hv0, hvA, hv⟩
  have mem : ∀ {n : ι} {s t : Finset ι}, IsFlag P A n s t → ∀ {α β γ : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
      α • C n + β • cornerVector P s + γ • cornerVector P t ∈
        point (flagPos P C) '' coords (flagCells P A) := by
    intro n s t hf α β γ hα hβ hγ
    refine ⟨Finsupp.single (Sum.inl n) α + Finsupp.single (Sum.inr s) β +
      Finsupp.single (Sum.inr t) γ, ⟨fun x => ?_, _, ⟨n, s, t, hf, rfl⟩, ?_⟩, ?_⟩
    · simp only [Finsupp.add_apply, Finsupp.single_apply]
      positivity
    · intro x hx
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      exact Finsupp.mem_support_iff.1 hx
        (by simp [Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2])
    · simp [point, flagPos]
  have side : ∀ {n m : ι}, n ∈ A → IsOrth P n m → ∀ {α : ℝ}, 0 ≤ α → ∀ w : Fin 4 → ℝ,
      0 < w 0 → lorentz w w ≤ 0 → (∀ i, 0 ≤ lorentz (P.wall i).normalVector w) →
      lorentz (P.wall n).normalVector w = 0 → lorentz (P.wall m).normalVector w = 0 →
      α • C n + w ∈ point (flagPos P C) '' coords (flagCells P A) := by
    intro n m hn hm α hα w h₁ h₂ h₃ h₄ h₅
    obtain ⟨s, t, hf, -, -, -, hcomb⟩ := h.exists_two_corners hn hm
    obtain ⟨β, γ, hβ, hγ, e⟩ := hcomb w h₂ h₁.le h₃ h₄ h₅
    rw [e, ← add_assoc]
    exact mem hf hα hβ hγ
  rcases hv with ⟨hneg, n, hn, hvn⟩ | ⟨hnull, hcor⟩
  · by_cases hprop : ∃ r : ℝ, v = r • C n
    · obtain ⟨r, hr⟩ := hprop
      have hr0 : 0 ≤ r := by
        have := (congrFun hr 0).symm
        simp only [Pi.smul_apply, smul_eq_mul] at this
        nlinarith [(h.centre_future n hn).1]
      obtain ⟨m, hm⟩ := h.exists_isOrth hn hneg hv0 hvA hvn
      obtain ⟨s, t, hf, -⟩ := h.exists_two_corners hn hm
      simpa [← hr] using mem hf hr0 le_rfl (le_refl (0 : ℝ))
    · obtain ⟨t, ht, ⟨h₁, h₂, h₃, h₄⟩, m, hm, h₅⟩ :=
        h.exists_exit hn ⟨hv0, hneg.le, hvA, hvn⟩ fun r e => hprop ⟨r, e⟩
      simpa only [add_sub_cancel] using side hn hm ht (v - t • C n) h₁ h₂ h₃ h₄ h₅
  · obtain ⟨a, ha, b, -, c, -, d, -, ⟨hab, -⟩, h₁, h₂, -⟩ := hcor
    have hz : ∀ i, (P.wall i).idealValue (nullPoint v) = 0 →
        lorentz (P.wall i).normalVector v = 0 := fun i hi => by
      obtain ⟨r, -, e⟩ := exists_smul_nullLift hnull hv0
      rw [Wall.idealValue_eq_lorentz] at hi
      rw [e, map_smul, smul_eq_mul,
        show lorentz (P.wall i).normalVector (nullLift (nullPoint v)) = 0 by linarith, mul_zero]
    simpa using side ha hab (le_refl (0 : ℝ)) v hv0 hnull.le hvA (hz a h₁) (hz b h₂)

/-- Finitely many sides carry finitely many triangles. -/
theorem finite_cells {N : Set (ι × ι)} (hN : N.Finite) :
    {c : Finset (ι ⊕ Finset ι) | ∃ n m s t, (n, m) ∈ N ∧ IsFlag P A n s t ∧ m ∈ s ∧ m ∈ t ∧
      IsOrth P n m ∧ (c : Set (ι ⊕ Finset ι)) = {Sum.inl n, Sum.inr s, Sum.inr t}}.Finite := by
  classical
  have hcorn : ∀ p : ι × ι, {u | p.1 ∈ A ∧ IsOrth P p.1 p.2 ∧ IsCorner P A u ∧
      p.1 ∈ u ∧ p.2 ∈ u}.Finite := by
    intro p
    by_cases hp : p.1 ∈ A ∧ IsOrth P p.1 p.2
    · obtain ⟨s, t, -, -, -, huniq, -⟩ := h.exists_two_corners hp.1 hp.2
      exact ((finite_singleton t).insert s).subset fun u hu =>
        huniq u hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2
    · exact finite_empty.subset fun u hu => absurd ⟨hu.1, hu.2.1⟩ hp
  refine (hN.biUnion fun p _ => ((hcorn p).prod (hcorn p)).image
    fun q => ({Sum.inl p.1, Sum.inr q.1, Sum.inr q.2} : Finset (ι ⊕ Finset ι))).subset ?_
  rintro c ⟨n, m, s, t, hnm, hf, hms, hmt, hm, hc⟩
  exact mem_iUnion₂.2 ⟨(n, m), hnm, (s, t),
    ⟨⟨hf.1, hm, hf.2.1, hf.2.2.2.2.1, hms⟩, ⟨hf.1, hm, hf.2.2.1, hf.2.2.2.2.2.1, hmt⟩⟩,
    Finset.coe_injective (by simp [hc])⟩

/-- The part of a point off the centre. -/
theorem point_sub_centre {c : (ι ⊕ Finset ι) →₀ ℝ} (hc : c ∈ coords (flagCells P A)) (n : ι) :
    let w := point (flagPos P C) c - c (Sum.inl n) • C n
    0 ≤ w 0 ∧ lorentz w w ≤ 0 ∧ ∀ i, 0 ≤ lorentz (P.wall i).normalVector w := by
  intro w
  have e : w = point (flagPos P C) (c.erase (Sum.inl n)) := by
    show point (flagPos P C) c - _ = _
    rw [sub_eq_iff_eq_add', ← show point (flagPos P C)
      (Finsupp.single (Sum.inl n) (c (Sum.inl n))) = c (Sum.inl n) • C n by simp [point, flagPos],
      ← map_add, Finsupp.single_add_erase]
  rw [e]
  obtain ⟨h₁, u, hu, hcu⟩ := hc
  refine h.point_causal ⟨fun x => ?_, u, hu, fun x hx => hcu ?_⟩
  · by_cases hx : x = Sum.inl n
    · simp [hx]
    · simpa [Finsupp.erase_ne hx] using h₁ x
  · classical
    rw [Finsupp.support_erase] at hx
    exact Finset.mem_of_mem_erase hx

/-- **Only finitely many triangles come near a point of the bent surface.** -/
theorem locallyFinite_flagCells : ∀ v ∈ feetDomain P A, ∃ U ∈ 𝓝 v,
    {c ∈ flagCells P A | (U ∩ point (flagPos P C) '' coords {c}).Nonempty}.Finite := by
  classical
  rintro v ⟨hv0, -, hv⟩
  suffices H : ∃ U ∈ 𝓝 v, ∃ N : Set (ι × ι), N.Finite ∧ ∀ {n m : ι} {s t : Finset ι}
      {c : (ι ⊕ Finset ι) →₀ ℝ}, IsFlag P A n s t → c ∈ coords (flagCells P A) →
      (∀ x ∈ c.support, x = Sum.inl n ∨ x = Sum.inr s ∨ x = Sum.inr t) → m ∈ s → m ∈ t →
      IsOrth P n m → point (flagPos P C) c ∈ U → (n, m) ∈ N by
    obtain ⟨U, hU, N, hN, hmem⟩ := H
    refine ⟨U, hU, (h.finite_cells hN).subset ?_⟩
    rintro _ ⟨⟨n, s, t, hf, rfl⟩, _, hwU, c, ⟨hc, _, rfl, hcs⟩, rfl⟩
    obtain ⟨-, -, -, -, -, -, m, hms, hmt, hm⟩ := id hf
    refine ⟨n, m, s, t, hmem hf ⟨hc, _, ⟨n, s, t, hf, rfl⟩, hcs⟩ (fun x hx => ?_) hms hmt hm hwU,
      hf, hms, hmt, hm, by simp⟩
    simpa using hcs hx
  rcases hv with ⟨hneg, -⟩ | ⟨hnull, hcor⟩
  · -- near a timelike point the planes grow
    obtain ⟨U₁, hU₁, hfin₁⟩ := RightAngledWalls.exists_finite_le h.locallyFinite hneg hv0 0
    choose! M hM using h.centre_bdd
    set R := ∑ n ∈ hfin₁.toFinset, |(v 0 + 1) / C n 0 * M n|
    obtain ⟨U₂, hU₂, hfin₂⟩ := RightAngledWalls.exists_finite_le h.locallyFinite hneg hv0 R
    refine ⟨U₁ ∩ U₂ ∩ {w | w 0 < v 0 + 1}, inter_mem (inter_mem hU₁ hU₂)
      ((isOpen_lt (continuous_apply 0) continuous_const).mem_nhds (show v 0 < v 0 + 1 by linarith)),
      _, hfin₁.prod hfin₂, ?_⟩
    intro n m s t c hf hc hsub hms hmt hm hwU
    obtain ⟨⟨hw₁, hw₂⟩, hw0 : point (flagPos P C) c 0 < v 0 + 1⟩ := hwU
    have hn₁ : n ∈ {i | ∃ w ∈ U₁, lorentz (P.wall i).normalVector w ≤ 0} :=
      ⟨_, hw₁, (h.lorentz_point_face hf hsub).le⟩
    refine ⟨hn₁, _, hw₂, ?_⟩
    have hC := (h.centre_future n hf.1).1
    rw [lorentz_point_side hf hsub hms hmt]
    refine le_trans ?_ (Finset.single_le_sum (f := fun n => |(v 0 + 1) / C n 0 * M n|)
      (fun _ _ => abs_nonneg _) (hfin₁.mem_toFinset.2 hn₁))
    refine le_trans (mul_le_mul ?_ (hM n hf.1 m hm) (h.centre_nonneg n hf.1 m) ?_) (le_abs_self _)
    · rw [le_div_iff₀ hC]
      have := (h.point_sub_centre hc n).1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    · exact div_nonneg (by linarith) hC.le
  · -- near a corner only its planes vanish in the chamber
    obtain ⟨S₀, hS₀, hSf, -, hSv, hev⟩ := h.exists_eventually_pos hnull hv0 hcor
    have hzero : ∀ i ∈ S₀, lorentz (P.wall i).normalVector v = 0 := fun i hi => by
      obtain ⟨r, -, e⟩ := exists_smul_nullLift hnull hv0
      obtain ⟨r', hr', e'⟩ := exists_smul_nullLift
        (hS₀.lorentz_cornerVector_self_eq_zero_iff.2 hSf) hS₀.cornerVector_zero_pos
      have h' := hS₀.lorentz_cornerVector_eq_zero_iff.2 hi
      rw [e', hSv, map_smul, smul_eq_mul, mul_eq_zero] at h'
      rw [e, map_smul, h'.resolve_left hr'.ne', smul_zero]
    have hnb : ∀ i ∈ S₀, ∃ j ∈ S₀, IsOrth P i j := by
      obtain ⟨n₀, -, a, b, -, hna, hnb, -, hmem⟩ := id hS₀
      intro i hi
      rcases (hmem i).1 hi with rfl | rfl | rfl | ⟨-, hia, -⟩
      exacts [⟨a, (hmem a).2 (by simp), hna⟩, ⟨n₀, (hmem n₀).2 (by simp), hna.symm⟩,
        ⟨n₀, (hmem n₀).2 (by simp), hnb.symm⟩, ⟨a, (hmem a).2 (by simp), hia⟩]
    set U := {w | lorentz w w ≤ 0 → 0 ≤ w 0 → ∀ i ∉ S₀, 0 < lorentz (P.wall i).normalVector w}
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (show U ∈ 𝓝 v from hev)
    have hU₂ : ∀ᶠ w in 𝓝 v, ∀ n ∈ S₀, n ∈ A →
        ∀ α : ℝ, 0 ≤ α → α * -lorentz (C n) v ≤ -lorentz v w → w - α • C n ∈ U := by
      refine (Finset.eventually_all _).2 fun n hnS => ?_
      by_cases hn : n ∈ A
      swap
      · exact Eventually.of_forall fun w hA => absurd hA hn
      obtain ⟨m, hmS, hm⟩ := hnb n hnS
      have hCv : lorentz (C n) v < 0 := by
        refine (lorentz_nonpos_of_future (h.centre_future n hn).2 (h.centre_future n hn).1.le
          hnull.le hv0.le).lt_of_ne fun he => ?_
        have hp := eq_smul_of_lorentz_eq_zero (h.centre_future n hn).2 (h.centre_future n hn).1
          hnull.le he
        have hmv := hzero m hmS
        rw [hp, map_smul, smul_eq_mul, mul_eq_zero] at hmv
        exact (h.centre_pos n hn m hm).ne'
          (hmv.resolve_left (div_pos hv0 (h.centre_future n hn).1).ne')
      have hpos := neg_pos.2 hCv
      have h1 : Continuous fun w => -lorentz v w / -lorentz (C n) v * ‖C n‖ + ‖w - v‖ :=
        (((LinearMap.continuous_of_finiteDimensional (lorentz v)).neg.div_const _).mul_const
          _).add (by fun_prop)
      filter_upwards [(h1.tendsto v).eventually_lt_const (show
        -lorentz v v / -lorentz (C n) v * ‖C n‖ + ‖v - v‖ < ε by simpa [hnull] using hε)]
        with w hw _ α hα hαle
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖w - α • C n - v‖ = ‖(w - v) - α • C n‖ := by rw [sub_right_comm]
        _ ≤ ‖w - v‖ + ‖α • C n‖ := norm_sub_le _ _
        _ ≤ ‖w - v‖ + -lorentz v w / -lorentz (C n) v * ‖C n‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
          gcongr
          rwa [le_div_iff₀ hpos]
        _ < ε := by linarith
    refine ⟨U ∩ _, inter_mem hev hU₂, _, S₀.finite_toSet.prod S₀.finite_toSet, ?_⟩
    intro n m s t c hf hc hsub hms hmt hm hwU
    obtain ⟨hw₀, hww, hwA⟩ := h.point_causal hc
    obtain ⟨hu₀, huu, huA⟩ := h.point_sub_centre hc n
    have hnS : n ∈ S₀ := by_contra fun hn =>
      (hwU.1 hww hw₀ n hn).ne' (h.lorentz_point_face hf hsub)
    refine ⟨hnS, by_contra fun hmS => ?_⟩
    have hin : point (flagPos P C) c - c (Sum.inl n) • C n ∈ U := by
      refine hwU.2 n hnS hf.1 _ (hc.1 _) ?_
      have hle := lorentz_nonpos_of_future hnull.le hv0.le huu hu₀
      simp only [map_sub, map_smul, smul_eq_mul, lorentz_comm v (C n)] at hle
      linarith
    refine (hin huu hu₀ m hmS).ne' ?_
    rw [map_sub, lorentz_point_side hf hsub hms hmt, map_smul, smul_eq_mul, sub_self]

/-- **The triangles on centres and corners form a complex on the bent surface.** -/
theorem isComplex_flagCells : IsComplex P A (flagCells P A) (flagPos P C) where
  injOn := h.injOn_point
  cover := h.feetDomain_subset_image_point
  locallyFinite := h.locallyFinite_flagCells
  finite_near_corner := h.finite_near_corner

end IsFrame

end Kleinian.Gluing.Pairing
