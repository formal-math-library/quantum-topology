/-
Pushing the points of disjoint horoballs along the geodesics into their centres.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# Pushing points into the cusps

Let `𝒯` be a set of isometries of hyperbolic 3-space such that the horoballs `T ⁻¹' {1 < t}`,
`T ∈ 𝒯`, are pairwise equal or disjoint.  So each `T` is read as coordinates of its horoball, in which
the centre lies at infinity.  A function `φ` of the heights moves the points of all these horoballs:
in each of them a point of height `t` goes to the point of height `φ t` above or below it.

## Main definitions

* `Published2.CuspPush.push 𝒯 φ`: this map of hyperbolic space, the identity outside the horoballs.

## Main results

* `Published2.CuspPush.push_apply`, `push_comp`, `apply_push`, `continuousAt_push`.
-/

open Hyperbolic UpperHalfSpace Set Topology Filter

noncomputable section

namespace Published2.CuspPush

/-- The point of height `φ t` on the vertical line through a point of height `t`, but at least of
height one. -/
def raise (φ : ℝ → ℝ) (p : UpperHalfSpace) : UpperHalfSpace :=
  mk p.z (max 1 (φ p.t)) (lt_max_of_lt_left one_pos)

/-- The distance of two points on a vertical line. -/
private theorem dist_vertical {p q : UpperHalfSpace} (h : p.z = q.z) :
    dist p q = |Real.log p.t - Real.log q.t| := by
  obtain ⟨⟨z, t⟩, ht⟩ := p
  obtain ⟨⟨w, s⟩, hs⟩ := q
  obtain rfl : z = w := h
  exact HalfSpaceAux.rawDist_vertical z ht hs

/-- An isometry that preserves the horoball of the points of height more than one does not raise
these points. -/
private theorem t_le_t {U : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hU : ∀ p, 1 < (U p).t → 1 < p.t)
    {p : UpperHalfSpace} (hp : 1 < p.t) : (U p).t ≤ p.t := by
  let q := mk p.z 1 one_pos
  have h1 : (U q).t ≤ 1 := not_lt.1 fun h => lt_irrefl _ (hU _ h)
  have h2 : dist p q = Real.log p.t := by
    rw [dist_vertical (show p.z = q.z from rfl), mk_t, Real.log_one, sub_zero, abs_of_pos (Real.log_pos hp)]
  have h3 := (le_abs_self _).trans (abs_log_t_sub_log_t_le (U p) (U q))
  rw [U.dist_eq, h2] at h3
  have h4 := Real.log_nonpos (U q).t_pos.le h1
  exact (Real.log_le_log_iff (U p).t_pos p.t_pos).1 (by linarith)

/-- An isometry that preserves the horoball of the points of height more than one preserves the
height of these points. -/
private theorem t_eq_t {U : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hU : ∀ p, 1 < (U p).t ↔ 1 < p.t)
    {p : UpperHalfSpace} (hp : 1 < p.t) : (U p).t = p.t := by
  refine (t_le_t (fun p => (hU p).1) hp).antisymm ?_
  have := t_le_t (U := U.symm) (fun p h => by simpa using (hU _).2 h) ((hU p).2 hp)
  rwa [U.symm_apply_apply] at this

/-- Such an isometry maps vertical lines to vertical lines. -/
private theorem apply_raise {U : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hU : ∀ p, 1 < (U p).t ↔ 1 < p.t)
    {φ : ℝ → ℝ} {p : UpperHalfSpace} (hp : 1 < p.t) (hφ : 1 < φ p.t) :
    U (raise φ p) = raise φ (U p) := by
  have h1 : (raise φ p).t = φ p.t := max_eq_right hφ.le
  have h2 : (U (raise φ p)).t = φ p.t := by rw [t_eq_t hU (by rwa [h1]), h1]
  have h3 := congrArg Real.cosh (U.dist_eq (raise φ p) p)
  rw [cosh_dist, cosh_dist, h1, h2, t_eq_t hU hp] at h3
  have h4 : (raise φ p).z = p.z := rfl
  have h5 := p.t_pos
  rw [h4, sub_self, map_zero, zero_add, add_right_inj,
    div_left_inj' (by positivity), add_eq_right, Complex.normSq_eq_zero, sub_eq_zero] at h3
  refine UpperHalfSpace.ext h3 ?_
  rw [h2]
  exact (by rw [t_eq_t hU hp]; exact (max_eq_right hφ.le).symm : φ p.t = max 1 (φ (U p).t))

variable (𝒯 : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace))

/-- The horoballs `T ⁻¹' {1 < t}`, for `T` in the set `𝒯`, are pairwise equal or disjoint. -/
def IsDisjoint : Prop :=
  ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, ∀ p, 1 < (S p).t → 1 < (T p).t → ∀ q, 1 < (S q).t ↔ 1 < (T q).t

variable {𝒯} in
/-- All coordinates of one horoball give its points the same height. -/
theorem t_eq_of_one_lt (h𝒯 : IsDisjoint 𝒯) {S T : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hS : S ∈ 𝒯)
    (hT : T ∈ 𝒯) {p : UpperHalfSpace} (hp : 1 < (S p).t) (hp' : 1 < (T p).t) : (S p).t = (T p).t := by
  have h := t_eq_t (U := T.symm.trans S) (fun q => by
    have := h𝒯 S hS T hT p hp hp' (T.symm q)
    rwa [T.apply_symm_apply] at this) hp'
  simpa using h

open Classical in
/-- The map that moves the points of the horoballs `T ⁻¹' {1 < t}`, `T ∈ 𝒯`, from the height `t` to the
height `φ t`, and fixes all other points. -/
def push (φ : ℝ → ℝ) (p : UpperHalfSpace) : UpperHalfSpace :=
  if h : ∃ T ∈ 𝒯, 1 < (T p).t then h.choose.symm (raise φ (h.choose p)) else p

variable {𝒯} {φ : ℝ → ℝ}

/-- Outside the horoballs the map is the identity. -/
theorem push_of_forall {p : UpperHalfSpace} (h : ∀ T ∈ 𝒯, (T p).t ≤ 1) : push 𝒯 φ p = p :=
  dif_neg fun ⟨T, hT, h1⟩ => (h T hT).not_gt h1

/-- In the coordinates of a horoball the map moves each point vertically. -/
theorem apply_push (h𝒯 : IsDisjoint 𝒯) (hφ : ∀ t, 1 < t → 1 < φ t)
    {T : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hT : T ∈ 𝒯) {p : UpperHalfSpace} (hp : 1 < (T p).t) :
    T (push 𝒯 φ p) = raise φ (T p) := by
  have h : ∃ T ∈ 𝒯, 1 < (T p).t := ⟨T, hT, hp⟩
  rw [push, dif_pos h]
  obtain ⟨hS, hS'⟩ := h.choose_spec
  generalize h.choose = S at hS hS'
  have h1 := apply_raise (U := S.symm.trans T) (φ := φ) (p := S p) (fun q => by
    have := h𝒯 T hT S hS p hp hS' (S.symm q)
    rwa [S.apply_symm_apply] at this) hS' (hφ _ hS')
  simpa using h1

/-- The map preserves each of the horoballs, and the height of the image in it. -/
theorem t_apply_push (h𝒯 : IsDisjoint 𝒯) (hφ : ∀ t, 1 < t → 1 < φ t)
    {T : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hT : T ∈ 𝒯) {p : UpperHalfSpace} (hp : 1 < (T p).t) :
    (T (push 𝒯 φ p)).t = φ (T p).t := by
  rw [apply_push h𝒯 hφ hT hp]
  exact max_eq_right (hφ _ hp).le

/-- The map preserves each of the horoballs. -/
theorem one_lt_t_push_iff (h𝒯 : IsDisjoint 𝒯) (hφ : ∀ t, 1 < t → 1 < φ t)
    {T : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hT : T ∈ 𝒯) (p : UpperHalfSpace) :
    1 < (T (push 𝒯 φ p)).t ↔ 1 < (T p).t := by
  refine ⟨fun h => ?_, fun h => t_apply_push h𝒯 hφ hT h ▸ hφ _ h⟩
  by_cases h1 : ∃ S ∈ 𝒯, 1 < (S p).t
  · obtain ⟨S, hS, hp⟩ := h1
    exact (h𝒯 S hS T hT _ (t_apply_push h𝒯 hφ hS hp ▸ hφ _ hp) h p).1 hp
  · push Not at h1
    rwa [push_of_forall h1] at h

/-- Composition of two of these maps. -/
theorem push_push (h𝒯 : IsDisjoint 𝒯) (hφ : ∀ t, 1 < t → 1 < φ t) {ψ : ℝ → ℝ}
    (hψ : ∀ t, 1 < t → 1 < ψ t) (p : UpperHalfSpace) :
    push 𝒯 ψ (push 𝒯 φ p) = push 𝒯 (ψ ∘ φ) p := by
  by_cases h : ∃ T ∈ 𝒯, 1 < (T p).t
  · obtain ⟨T, hT, hp⟩ := h
    have h1 := t_apply_push h𝒯 hφ hT hp
    apply T.injective
    rw [apply_push h𝒯 hψ hT (h1 ▸ hφ _ hp),
      apply_push h𝒯 (φ := ψ ∘ φ) (fun t ht => hψ _ (hφ t ht)) hT hp]
    have h2 : (T (push 𝒯 φ p)).z = (T p).z := by rw [apply_push h𝒯 hφ hT hp]; rfl
    exact UpperHalfSpace.ext h2 (congrArg (fun t => max 1 (ψ t)) h1)
  · push Not at h
    rw [push_of_forall h, push_of_forall h, push_of_forall h]

/-- A map that preserves the heights is the identity. -/
theorem push_eq_self (h𝒯 : IsDisjoint 𝒯) (hφ : ∀ t, 1 < t → 1 < φ t) {p : UpperHalfSpace}
    (h : ∀ T ∈ 𝒯, 1 < (T p).t → φ (T p).t = (T p).t) : push 𝒯 φ p = p := by
  by_cases h1 : ∃ T ∈ 𝒯, 1 < (T p).t
  · obtain ⟨T, hT, hp⟩ := h1
    apply T.injective
    rw [apply_push h𝒯 hφ hT hp]
    exact UpperHalfSpace.ext rfl (by rw [raise, mk_t, h T hT hp, max_eq_right hp.le])
  · push Not at h1
    exact push_of_forall h1

/-- An isometry that permutes the horoballs commutes with the map. -/
theorem push_apply (h𝒯 : IsDisjoint 𝒯) (hφ : ∀ t, 1 < t → 1 < φ t)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : ∀ T, T * γ ∈ 𝒯 ↔ T ∈ 𝒯) (p : UpperHalfSpace) :
    push 𝒯 φ (γ p) = γ (push 𝒯 φ p) := by
  by_cases h : ∃ T ∈ 𝒯, 1 < (T (γ p)).t
  · obtain ⟨T, hT, hp⟩ := h
    apply T.injective
    rw [apply_push h𝒯 hφ hT hp]
    exact (apply_push h𝒯 hφ ((hγ T).2 hT) (p := p) hp).symm
  · push Not at h
    rw [push_of_forall h, push_of_forall fun T hT => ?_]
    have := h (T * γ⁻¹) ((hγ _).1 (by rwa [inv_mul_cancel_right]))
    simpa using this

/-- The vertical motion is continuous at each point at whose height the function is. -/
private theorem continuousAt_raise {p : UpperHalfSpace} (hp : ContinuousAt φ p.t) :
    ContinuousAt (raise φ) p := by
  have hc := isOpenEmbedding_coords.continuous.continuousAt (x := p)
  exact isOpenEmbedding_coords.isInducing.continuousAt_iff.2
    (hc.fst.prodMk (continuousAt_const.max (ContinuousAt.comp (g := φ) (f := t) hp hc.snd)))

/-- The map is continuous at each point at whose height the function is. -/
theorem continuousAt_push (h𝒯 : IsDisjoint 𝒯) (hφ : ∀ t, 1 < t → 1 < φ t)
    (h1 : Tendsto φ (𝓝[>] 1) (𝓝 1)) {p : UpperHalfSpace}
    (hp : ∀ T ∈ 𝒯, 1 < (T p).t → ContinuousAt φ (T p).t) : ContinuousAt (push 𝒯 φ) p := by
  by_cases h : ∃ T ∈ 𝒯, 1 < (T p).t
  · obtain ⟨T, hT, h2⟩ := h
    have hopen : IsOpen {q | 1 < (T q).t} :=
      isOpen_lt continuous_const (isOpenEmbedding_coords.continuous.snd.comp T.continuous)
    have h3 : push 𝒯 φ =ᶠ[𝓝 p] fun q => T.symm (raise φ (T q)) := by
      filter_upwards [hopen.mem_nhds h2] with q hq
      exact T.eq_symm_apply.2 (apply_push h𝒯 hφ hT hq)
    refine ContinuousAt.congr ?_ h3.symm
    exact T.symm.continuous.continuousAt.comp
      (ContinuousAt.comp (g := raise φ) (continuousAt_raise (hp T hT h2)) T.continuous.continuousAt)
  · push Not at h
    have h2 : Tendsto (fun t => |Real.log (φ t) - Real.log t|) (𝓝[>] 1) (𝓝 0) := by
      have h3 := (Real.continuousAt_log one_ne_zero).tendsto
      simpa using ((h3.comp h1).sub (h3.mono_left nhdsWithin_le_nhds)).abs
    rw [ContinuousAt, push_of_forall h, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨u, hu, h3⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1
      (h2.eventually_lt_const (half_pos hε)))
    filter_upwards [Metric.ball_mem_nhds p (lt_min (half_pos hε) (Real.log_pos hu))] with q hq
    have hq1 : dist q p < ε / 2 := hq.trans_le (min_le_left _ _)
    have hq2 : dist q p < Real.log u := hq.trans_le (min_le_right _ _)
    refine (dist_triangle _ q _).trans_lt ?_
    suffices dist (push 𝒯 φ q) q < ε / 2 by linarith
    by_cases h4 : ∃ T ∈ 𝒯, 1 < (T q).t
    · obtain ⟨T, hT, h5⟩ := h4
      have h6 : Real.log (T q).t < Real.log u := by
        have h7 := (le_abs_self _).trans (abs_log_t_sub_log_t_le (T q) (T p))
        rw [T.dist_eq] at h7
        linarith [Real.log_nonpos (T p).t_pos.le (h T hT)]
      have h7 : (T q).t < u := (Real.log_lt_log_iff (T q).t_pos (one_pos.trans hu)).1 h6
      rw [← T.dist_eq, dist_vertical (by rw [apply_push h𝒯 hφ hT h5]; rfl), t_apply_push h𝒯 hφ hT h5]
      exact h3 ⟨h5, h7⟩
    · push Not at h4
      rw [push_of_forall h4, dist_self]
      exact half_pos hε

end Published2.CuspPush
