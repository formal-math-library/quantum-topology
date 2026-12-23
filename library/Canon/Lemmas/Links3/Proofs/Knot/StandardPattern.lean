import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.PlanarPattern
import Canon.Published3.Knot.CompositeSplitting
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.TietzeExtension

/-!
# The disc with holes as a planar pattern

The official disc with holes `Published3.discWithHoles n` is the domain of a pattern in the sense of
`Canon.CompositeExterior.PlanarPattern`: the holes are the discs of radius `1/(4n)` around the
points `i/n`, and their circles have round collars.

The disc has maps to the circle that turn round one of the holes.  On the boundary circles the
direction seen from the centre of the hole is homotopic to the wanted map, as it never is opposite
to it, and the homotopy extends by Tietze's theorem.

## Main results

* `Published3.Links.CompositeExterior.standardPattern`: the pattern.
* `Published3.Links.CompositeExterior.domain_standardPattern`: its domain.
* `Published3.Links.CompositeExterior.exists_turning`: turning round one hole.
-/

open Metric Set Topology

noncomputable section

namespace Published3.Links.CompositeExterior

open Canon.CompositeExterior (PlanarPattern)

/-- An open path connected set of the plane stays path connected when a closed disc is removed that
lies with a neighbourhood in it. -/
theorem isPathConnected_sdiff_closedBall {U : Set ℂ} (hU : IsPathConnected U) {c : ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (h : ball c R ⊆ U) : IsPathConnected (U \ closedBall c r) := by
  have hring : ball c R \ closedBall c r =
      (fun p : ℂ × ℝ => c + (p.2 : ℂ) * p.1) '' (sphere 0 1 ×ˢ Ioo r R) := by
    ext p
    simp only [mem_sdiff, mem_ball_iff_norm, mem_closedBall_iff_norm, not_le, mem_image, mem_prod,
      mem_sphere_zero_iff_norm, mem_Ioo, Prod.exists]
    constructor
    · intro hp
      have h0 : 0 < ‖p - c‖ := hr.trans_lt hp.2
      refine ⟨(p - c) / ‖p - c‖, ‖p - c‖, ⟨by
        rw [norm_div, Complex.norm_real, norm_norm, div_self h0.ne'], hp.2, hp.1⟩, ?_⟩
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne'), add_sub_cancel]
    · rintro ⟨u, s, ⟨hu, hs, hs'⟩, rfl⟩
      rw [add_sub_cancel_left, norm_mul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hr.trans hs.le)]
      exact ⟨hs', hs⟩
  have hring' : IsPathConnected (ball c R \ closedBall c r) := hring ▸
    ((isPathConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 zero_le_one).prod
      ((convex_Ioo r R).isPathConnected (nonempty_Ioo.2 hrR))).image (by fun_prop)
  have := isPathConnected_iff_pathConnectedSpace.1 hU
  have key := isPathConnected_of_isOpen_union_of_inter (X := U)
    (U := Subtype.val ⁻¹' (closedBall c r)ᶜ) (V := Subtype.val ⁻¹' ball c R)
    (isClosed_closedBall.isOpen_compl.preimage continuous_subtype_val)
    (isOpen_ball.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => by
      by_cases hx : (x : ℂ) ∈ closedBall c r
      · exact Or.inr (closedBall_subset_ball hrR hx)
      · exact Or.inl hx)
    (IsInducing.subtypeVal.isPathConnected_iff.2 (by
      rw [← preimage_inter, Subtype.image_preimage_coe, inter_comm _ᶜ, ← Set.sdiff_eq,
        inter_eq_right.2 (sdiff_subset.trans h)]
      exact hring'))
  have h2 := IsInducing.subtypeVal.isPathConnected_iff.1 key
  rwa [Subtype.image_preimage_coe, ← Set.sdiff_eq] at h2

variable {n : ℕ}

/-- The centre of a hole. -/
def centre (i : Fin n) : ℂ := (i : ℕ) / n

/-- The radius of the holes. -/
def radius (n : ℕ) : ℝ := 1 / (4 * n)

theorem cast_pos (i : Fin n) : (0 : ℝ) < n := by exact_mod_cast i.pos

theorem norm_sub_centre (i : Fin n) (p : ℂ) : ‖p - centre i‖ = ‖n * p - (i : ℕ)‖ / n := by
  have hn := cast_pos i
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn.ne', mul_comm]
  conv_lhs => rw [← Complex.norm_natCast n, ← norm_mul, centre, mul_sub, mul_div_cancel₀ _ hn']

theorem mem_closedBall_centre (i : Fin n) (p : ℂ) :
    p ∈ closedBall (centre i) (radius n) ↔ ‖n * p - (i : ℕ)‖ ≤ 1 / 4 := by
  have hn := cast_pos i
  rw [mem_closedBall_iff_norm, norm_sub_centre, radius, div_le_iff₀ hn, one_div_mul_eq_div]
  rw [show (n : ℝ) / (4 * n) = 1 / 4 by field_simp]

theorem one_le_norm_sub {i j : Fin n} (h : i ≠ j) : 1 ≤ ‖((i : ℕ) : ℂ) - (j : ℕ)‖ := by
  rw [show ((i : ℕ) : ℂ) - (j : ℕ) = (((i : ℕ) - (j : ℕ) : ℤ) : ℂ) by push_cast; rfl,
    Complex.norm_intCast]
  have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
    Int.one_le_abs (sub_ne_zero.2 fun e => h (Fin.ext (by exact_mod_cast e)))
  exact_mod_cast this

/-- Points near two centres are far apart. -/
theorem le_norm_sub {i j : Fin n} (h : i ≠ j) (p : ℂ) :
    1 - ‖n * p - (i : ℕ)‖ ≤ ‖n * p - (j : ℕ)‖ := by
  have h1 := one_le_norm_sub h
  have h2 := norm_sub_le_norm_sub_add_norm_sub ((i : ℕ) : ℂ) (n * p) (j : ℕ)
  rw [norm_sub_rev _ (n * p)] at h2
  linarith

/-- A point near a centre lies in the unit disc. -/
theorem norm_lt_one (i : Fin n) {p : ℂ} (h : ‖n * p - (i : ℕ)‖ < 1) : ‖p‖ < 1 := by
  have hn := cast_pos i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have h1 := norm_le_norm_add_norm_sub' (n * p) ((i : ℕ) : ℂ)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h1
  refine lt_of_mul_lt_mul_left ?_ hn.le
  linarith

/-- The open disc without some of the holes is path connected. -/
theorem isPathConnected_sdiff (s : Finset (Fin n)) :
    IsPathConnected (ball (0 : ℂ) 1 \ ⋃ i ∈ s, closedBall (centre i) (radius n)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (convex_ball (0 : ℂ) 1).isPathConnected (nonempty_ball.2 one_pos)
  | insert j s hj ih =>
    have hn := cast_pos j
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    refine isPathConnected_sdiff_closedBall ih (R := 1 / (2 * n)) (by rw [radius]; positivity) ?_ ?_
    · rw [radius]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    · intro p hp
      rw [mem_ball_iff_norm, norm_sub_centre, div_lt_iff₀ hn, one_div_mul_eq_div,
        show (n : ℝ) / (2 * n) = 1 / 2 by field_simp] at hp
      refine ⟨mem_ball_zero_iff.2 (norm_lt_one j (hp.trans one_half_lt_one)), fun h => ?_⟩
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
      have h1 := le_norm_sub (fun e => hj (e ▸ hi) : j ≠ i) p
      have h2 := (mem_closedBall_centre i p).1 h
      linarith

/-- The collar of the circle of a hole. -/
def collar (i : Fin n) : C(Circle × unitInterval, ℂ) where
  toFun p := ((i : ℕ) + (1 / 4 + p.2 / 8 : ℝ) * p.1) / n

theorem collar_apply (i : Fin n) (p : Circle × unitInterval) :
    collar i p = ((i : ℕ) + ((1 / 4 + p.2 / 8 : ℝ) : ℂ) * p.1) / n :=
  rfl

theorem norm_collar_sub (i : Fin n) (p : Circle × unitInterval) :
    ‖n * collar i p - (i : ℕ)‖ = 1 / 4 + p.2 / 8 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (cast_pos i).ne'
  have h : n * collar i p - (i : ℕ) = (1 / 4 + p.2 / 8 : ℝ) * p.1 := by
    rw [collar_apply, mul_div_cancel₀ _ hn, add_sub_cancel_left]
  rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by have := p.2.2.1; positivity)]

/-- The disc with holes is the unit circle, the open disc without the holes and the circles of the
holes. -/
theorem discWithHoles_eq (n : ℕ) : sphere (0 : ℂ) 1 ∪
    ((ball (0 : ℂ) 1 \ ⋃ i, closedBall (centre (n := n) i) (radius n)) ∪
      ⋃ i : Fin n, range fun z : Circle => collar i (z, 0)) = discWithHoles n := by
  ext p
  simp only [mem_union, mem_sphere_zero_iff_norm, mem_sdiff, mem_ball_zero_iff, mem_iUnion,
    mem_closedBall_centre, not_exists, not_le]
  constructor
  · rintro (h | h | ⟨i, z, rfl⟩)
    · refine ⟨h.le, fun i => ?_⟩
      by_contra! hi
      exact (norm_lt_one i (hi.trans (by norm_num))).ne h
    · exact ⟨h.1.le, fun i => (h.2 i).le⟩
    · have h0 := norm_collar_sub i (z, 0)
      norm_num at h0
      refine ⟨(norm_lt_one i (by rw [h0]; norm_num)).le, fun j => ?_⟩
      rcases eq_or_ne i j with rfl | hij
      · simpa using h0.ge
      · have := le_norm_sub hij (collar i (z, 0))
        linarith
  · rintro ⟨h1, h2⟩
    rcases h1.eq_or_lt with h | h
    · exact Or.inl h
    by_cases h3 : ∃ i : Fin n, ‖n * p - (i : ℕ)‖ = 1 / 4
    · obtain ⟨i, hi⟩ := h3
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (cast_pos i).ne'
      obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = 4 * (n * p - (i : ℕ)) :=
        ⟨⟨_, mem_sphere_zero_iff_norm.2 (by rw [norm_mul, hi]; norm_num)⟩, rfl⟩
      refine Or.inr (Or.inr ⟨i, z, (collar_apply i (z, 0)).trans ?_⟩)
      rw [div_eq_iff hn, hz]
      push_cast
      simp
      ring
    · push Not at h3
      exact Or.inr (Or.inl ⟨h, fun i => lt_of_le_of_ne (h2 i) (h3 i).symm⟩)

theorem isClosed_discWithHoles (n : ℕ) : IsClosed (discWithHoles n) := by
  have h : discWithHoles n =
      closedBall 0 1 ∩ ⋂ i : Fin n, {p : ℂ | 1 / 4 ≤ ‖n * p - (i : ℕ)‖} := by
    ext p
    simp [discWithHoles]
  exact h ▸ isClosed_closedBall.inter
    (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))

/-- The holes of the official disc with holes, as a pattern. -/
def standardPattern (n : ℕ) : PlanarPattern (Fin n) where
  hole i := closedBall (centre i) (radius n)
  isCompact_hole _ := isCompact_closedBall _ _
  hole_subset i p hp := mem_ball_zero_iff.2
    (norm_lt_one i (((mem_closedBall_centre i p).1 hp).trans_lt (by norm_num)))
  disjoint_hole i j hij := disjoint_left.2 fun p hi hj => by
    have h1 := le_norm_sub hij p
    have h2 := (mem_closedBall_centre i p).1 hi
    have h3 := (mem_closedBall_centre j p).1 hj
    linarith
  collar := collar
  collar_injective i p q h := by
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (cast_pos i).ne'
    have h1 := norm_collar_sub i p
    rw [h, norm_collar_sub] at h1
    have h2 : (p.2 : ℝ) = q.2 := by linarith
    have h3 : ((i : ℕ) + ((1 / 4 + p.2 / 8 : ℝ) : ℂ) * p.1) / n =
      ((i : ℕ) + ((1 / 4 + q.2 / 8 : ℝ) : ℂ) * q.1) / n := h
    rw [div_left_inj' hn, add_right_inj, h2] at h3
    have h4 : ((1 / 4 + q.2 / 8 : ℝ) : ℂ) ≠ 0 := by
      have := q.2.2.1
      exact Complex.ofReal_ne_zero.2 (by positivity)
    exact Prod.ext (Circle.ext (mul_left_cancel₀ h4 h3)) (Subtype.ext h2)
  collar_zero_mem i z := (mem_closedBall_centre i _).2 (by rw [norm_collar_sub]; norm_num)
  collar_mem i z t ht := by
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
    have h1 := t.2.2
    have h2 := norm_collar_sub i (z, t)
    refine ⟨mem_ball_zero_iff.2 (norm_lt_one i (by rw [h2]; linarith)), fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rw [mem_closedBall_centre] at hj
    rcases eq_or_ne i j with rfl | hij
    · linarith
    · have := le_norm_sub hij (collar i (z, t))
      linarith
  isPathConnected := by simpa using isPathConnected_sdiff (n := n) Finset.univ
  isClosed := discWithHoles_eq n ▸ isClosed_discWithHoles n

theorem domain_standardPattern (n : ℕ) : (standardPattern n).domain = discWithHoles n :=
  discWithHoles_eq n

/-- The circle of a hole. -/
theorem mul_circle (i : Fin n) (z : Circle) :
    n * (standardPattern n).circle i z = (i : ℕ) + z / 4 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (cast_pos i).ne'
  change n * collar i (z, 0) = _
  rw [collar_apply, mul_div_cancel₀ _ hn]
  push_cast
  simp
  ring

/-- The direction of a nonzero number. -/
def direction (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / ‖w‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)])⟩

theorem direction_mul_exp_inv {w t : ℂ} (hw : w ≠ 0) (ht : t ≠ 0) :
    direction w hw * (Circle.exp (Complex.arg (w / t)))⁻¹ = direction t ht := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Circle.ext ?_
  have h := Complex.norm_mul_exp_arg_mul_I (w / t)
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have hn' : (‖t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ht)
  rw [norm_div, Complex.ofReal_div] at h
  rw [Circle.coe_mul, Circle.coe_exp]
  change w / ‖w‖ = t / ‖t‖ * _
  field_simp at h ⊢
  linear_combination -h

/-- The boundary circles of the disc with holes. -/
def boundary (n : ℕ) : C(Circle ⊕ (Fin n × Circle), (standardPattern n).domain) where
  toFun := Sum.elim (fun z => ⟨z, (standardPattern n).coe_mem_domain z⟩)
    fun p => ⟨(standardPattern n).circle p.1 p.2, (standardPattern n).circle_mem_domain p.1 p.2⟩
  continuous_toFun := continuous_sumElim.2 ⟨continuous_subtype_val.subtype_mk _,
    Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i =>
      ((standardPattern n).circle i).continuous) _⟩

theorem boundary_injective (n : ℕ) : Function.Injective (boundary n) := by
  rintro (z | ⟨i, z⟩) (w | ⟨j, w⟩) h
  · have h' : (z : ℂ) = w := congrArg (fun x : (standardPattern n).domain => (x : ℂ)) h
    exact congrArg Sum.inl (Circle.ext h')
  · have h' : (z : ℂ) = (standardPattern n).circle j w := congrArg Subtype.val h
    exact absurd (h' ▸ z.2) ((standardPattern n).circle_notMem_sphere j w)
  · have h' : (standardPattern n).circle i z = w := congrArg Subtype.val h
    exact absurd (h' ▸ w.2) ((standardPattern n).circle_notMem_sphere i z)
  · have h' : (standardPattern n).circle i z = (standardPattern n).circle j w :=
      congrArg Subtype.val h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 ((standardPattern n).disjoint_hole hij)
        ((standardPattern n).circle_mem_hole i z) (h' ▸ (standardPattern n).circle_mem_hole j w)
    exact congrArg _ (Prod.ext rfl (Prod.ext_iff.1 ((standardPattern n).collar_injective i h')).1)

/-- **Turning round one hole.** A map of the disc with holes to the circle that is the identity on
the unit circle and on the circle of the `i`-th hole, and constant on the circles of the others. -/
theorem exists_turning (i : Fin n) : ∃ g : C((standardPattern n).domain, Circle),
    (∀ z : Circle, g ⟨z, (standardPattern n).coe_mem_domain z⟩ = z) ∧
      (∀ z, g ⟨_, (standardPattern n).circle_mem_domain i z⟩ = z) ∧
        ∀ j ≠ i, ∀ z, g ⟨_, (standardPattern n).circle_mem_domain j z⟩ =
          g ⟨_, (standardPattern n).circle_mem_domain j 1⟩ := by
  have hn := cast_pos i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  -- the point seen from the centre of the hole
  let w : C((standardPattern n).domain, ℂ) := ⟨fun p => n * p - (i : ℕ), by fun_prop⟩
  have hw (p) : w p ≠ 0 := fun h => by
    have h1 := (domain_standardPattern n ▸ p.2 : (p : ℂ) ∈ discWithHoles n).2 i
    rw [show n * (p : ℂ) - (i : ℕ) = 0 from h, norm_zero] at h1
    norm_num at h1
  -- the direction that is wanted on the boundary circles
  let t : Circle ⊕ (Fin n × Circle) → ℂ := Sum.elim (fun z => z) fun q =>
    if q.1 = i then q.2 / 4 else (q.1 : ℕ) - (i : ℕ)
  have ht0 (q) : t q ≠ 0 := by
    rcases q with z | ⟨j, z⟩
    · exact Circle.coe_ne_zero z
    · by_cases h : j = i
      · simp [t, h]
      · simpa [t, h, sub_eq_zero] using fun e => h (Fin.ext e)
  have ht (q) : 0 < (w (boundary n q) / t q).re := by
    rcases q with z | ⟨j, z⟩
    · have h1 : w (boundary n (.inl z)) / t (.inl z) = n - (i : ℕ) / z := by
        change (n * (z : ℂ) - (i : ℕ)) / z = _
        rw [sub_div, mul_div_cancel_right₀ _ (Circle.coe_ne_zero z)]
      have h2 := Complex.re_le_norm (((i : ℕ) : ℂ) / z)
      rw [norm_div, Circle.norm_coe, div_one, Complex.norm_natCast] at h2
      rw [h1, Complex.sub_re, Complex.natCast_re]
      linarith
    · have h1 : w (boundary n (.inr (j, z))) = (j : ℕ) + z / 4 - (i : ℕ) :=
        congrArg (· - ((i : ℕ) : ℂ)) (mul_circle j z)
      by_cases h : j = i
      · have h2 : w (boundary n (.inr (j, z))) = t (.inr (j, z)) := by
          rw [h1, h]
          simp [t]
        rw [h2, div_self (ht0 _)]
        exact one_pos
      · have h2 : t (.inr (j, z)) = (j : ℕ) - (i : ℕ) := if_neg h
        have h3 := one_le_norm_sub h
        have h4 : ((j : ℕ) : ℂ) - (i : ℕ) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h3)
        have h5 := Complex.re_le_norm (-(z / 4 / ((j : ℕ) - (i : ℕ)) : ℂ))
        rw [norm_neg, norm_div, norm_div, Circle.norm_coe, Complex.norm_ofNat, Complex.neg_re] at h5
        have h6 : 1 / 4 / ‖((j : ℕ) : ℂ) - (i : ℕ)‖ ≤ 1 / 4 :=
          div_le_self (by norm_num) h3
        rw [h1, h2, add_sub_right_comm, add_div, div_self h4, Complex.add_re, Complex.one_re]
        linarith
  have htc : Continuous t := by
    refine continuous_sumElim.2 ⟨continuous_subtype_val,
      continuous_prod_of_discrete_left.2 fun j => ?_⟩
    by_cases h : j = i
    · simp only [h, if_true]
      fun_prop
    · simp only [h, if_false]
      exact continuous_const
  have hd : Continuous fun q => w (boundary n q) / t q :=
    (w.continuous.comp (boundary n).continuous).div htc ht0
  let f₀ : C(Circle ⊕ (Fin n × Circle), ℝ) := ⟨fun q => Complex.arg (w (boundary n q) / t q),
    continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (f := fun q => w (boundary n q) / t q)
        (Complex.continuousAt_arg (Or.inl (ht q))) hd.continuousAt⟩
  have : CompactSpace (standardPattern n).domain :=
    isCompact_iff_compactSpace.1 (standardPattern n).isCompact_domain
  obtain ⟨f, hf⟩ := f₀.exists_extension'
    ((boundary n).continuous.isClosedEmbedding (boundary_injective n))
  let g : C((standardPattern n).domain, Circle) :=
    ⟨fun p => direction (w p) (hw p) * (Circle.exp (f p))⁻¹,
      (Continuous.subtype_mk (w.continuous.div
        (Complex.continuous_ofReal.comp w.continuous.norm)
        fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw p))) _).mul
          (Circle.exp.continuous.comp f.continuous).inv⟩
  have hg (q) : g (boundary n q) = direction (t q) (ht0 q) := by
    change direction _ _ * (Circle.exp ((f ∘ boundary n) q))⁻¹ = _
    rw [hf]
    exact direction_mul_exp_inv _ _
  refine ⟨g, fun z => (hg (.inl z)).trans (Circle.ext ?_), fun z => (hg (.inr (i, z))).trans
    (Circle.ext ?_), fun j hj z =>
      (hg (.inr (j, z))).trans (Eq.trans (Circle.ext ?_) (hg (.inr (j, 1))).symm)⟩
  · change (z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ) = z
    rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  · change t (.inr (i, z)) / ((‖t (.inr (i, z))‖ : ℝ) : ℂ) = z
    rw [show t (.inr (i, z)) = z / 4 from if_pos rfl, norm_div, Circle.norm_coe]
    simp
  · change t (.inr (j, z)) / ‖t (.inr (j, z))‖ = t (.inr (j, 1)) / ‖t (.inr (j, 1))‖
    simp [t, hj]

end Published3.Links.CompositeExterior
