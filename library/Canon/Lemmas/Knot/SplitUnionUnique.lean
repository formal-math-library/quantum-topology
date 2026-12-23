/-
Uniqueness of the split union of two links of Euclidean three-space up to isotopy.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Translate
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# The split union is unique up to isotopy

A split union of two links `L₁` and `L₂` of `ℝ³` is a link isotopic to one in which a copy of
`L₁` and a copy of `L₂` lie in two disjoint balls.  The copies, the balls and their positions are
not prescribed.  This file proves that they do not matter: two links, each made of a copy of `L₁`
in a ball and a copy of `L₂` in a disjoint ball, are isotopic.  The statement is in terms of the
two groups of components and the balls, without the predicate `Knot.Link.IsSplitUnion`, so that
the tests of that predicate can use it.

The proof moves both links to a normal position.  A link made of two groups of components
in disjoint balls is shrunk towards the centres of the balls; then the first centre is moved to
the origin and the second one to the point `(0, 0, 1)`, along segments that avoid the origin.  In
this position the two groups are small, and the isotopies between the copies of `L₁` and between
the copies of `L₂`, scaled down likewise, stay inside two disjoint balls.

## Main results

* `Knot.Link.isotopic_of_groups`: two isotopies that stay in disjoint balls give an isotopy of the
  union.
* `Knot.Link.isotopic_normalPosition`: the normal position of a link made of two groups in
  disjoint balls.
* `Knot.Link.isotopicB_of_groups_in_disjoint_balls`: two links made of copies of the same two
  links in disjoint balls are isotopic.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}

/-- The members of a smooth family of links in a normed space with parameters in `[0, 1]` all lie
in one ball about the origin. -/
theorem exists_norm_lt_of_isSmoothFamily {F : ℝ → Link 𝓘(ℝ, E) E n} (hF : IsSmoothFamily F) :
    ∃ R : ℝ, 0 < R ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, ‖F u i t‖ < R := by
  have hcont : Continuous fun p : ℝ × ℝ => ∑ i, ‖F p.1 i p.2‖ :=
    continuous_finsetSum _ fun i _ => (hF i).continuous.norm
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩)
  refine ⟨C + 1, by linarith, fun u hu i t => ?_⟩
  obtain ⟨t', ht', htt'⟩ := ((F u).periodic i).exists_mem_Ico₀ Real.two_pi_pos t
  have h1 : ‖F u i t'‖ ≤ ∑ j, ‖F u j t'‖ :=
    Finset.single_le_sum (f := fun j => ‖F u j t'‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have h2 := hC (u, t') ⟨hu, ⟨ht'.1, ht'.2.le⟩⟩
  rw [Real.norm_eq_abs] at h2
  have h3 := le_abs_self (∑ j, ‖F u j t'‖)
  rw [htt']
  linarith

/-- The curves of two groups: the curves `γ₁ i` followed by the curves `γ₂ j`. -/
def groupCurve {X : Type*} {m n : ℕ} (γ₁ : Fin m → ℝ → X) (γ₂ : Fin n → ℝ → X) :
    Fin (m + n) → ℝ → X :=
  Fin.addCases γ₁ γ₂

/-- The first `m` curves of `groupCurve γ₁ γ₂` are the curves of `γ₁`. -/
@[simp] theorem groupCurve_castAdd {X : Type*} {m n : ℕ} (γ₁ : Fin m → ℝ → X)
    (γ₂ : Fin n → ℝ → X) (i : Fin m) : groupCurve γ₁ γ₂ (Fin.castAdd n i) = γ₁ i :=
  Fin.addCases_left i

/-- The last `n` curves of `groupCurve γ₁ γ₂` are the curves of `γ₂`. -/
@[simp] theorem groupCurve_natAdd {X : Type*} {m n : ℕ} (γ₁ : Fin m → ℝ → X)
    (γ₂ : Fin n → ℝ → X) (j : Fin n) : groupCurve γ₁ γ₂ (Fin.natAdd m j) = γ₂ j :=
  Fin.addCases_right j

/-- Two points of homothetic images of two balls about the origin are distinct when the centres
of the homotheties are far enough apart. -/
theorem add_smul_ne_add_smul {c₁ c₂ x y : E} {ρ₁ ρ₂ R₁ R₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hx : ‖x‖ < R₁) (hy : ‖y‖ < R₂) (hsep : ρ₁ * R₁ + ρ₂ * R₂ ≤ dist c₁ c₂) :
    c₁ + ρ₁ • x ≠ c₂ + ρ₂ • y := by
  intro h
  have h1 : c₁ - c₂ = ρ₂ • y - ρ₁ • x := by
    rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  have h2 : dist c₁ c₂ ≤ ρ₂ * ‖y‖ + ρ₁ * ‖x‖ := by
    rw [dist_eq_norm, h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ₁, abs_of_pos hρ₂]
  have h3 : ρ₁ * ‖x‖ < ρ₁ * R₁ := mul_lt_mul_of_pos_left hx hρ₁
  have h4 : ρ₂ * ‖y‖ < ρ₂ * R₂ := mul_lt_mul_of_pos_left hy hρ₂
  linarith

/-- The velocity of the homothetic image `t ↦ c + ρ • K i t` of a component of a link. -/
theorem deriv_add_smul (K : Link 𝓘(ℝ, E) E n) (c : E) (ρ : ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun t => c + ρ • K i t) t = ρ • deriv (K i) t := by
  have hK : HasDerivAt (K i) (deriv (K i) t) t :=
    (((K.contDiff i).differentiable (by simp)) t).hasDerivAt
  exact ((hK.const_smul ρ).const_add c).deriv

/-- The homothetic images of two links that lie in balls about the origin, taken together, have
the properties of the curves of a link when the centres of the homotheties are far enough apart:
periodicity, nowhere vanishing velocity and injectivity. -/
theorem groupCurve_add_smul (K₁ : Link 𝓘(ℝ, E) E m) (K₂ : Link 𝓘(ℝ, E) E n) {c₁ c₂ : E}
    {ρ₁ ρ₂ R₁ R₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hR₁ : ∀ i t, ‖K₁ i t‖ < R₁)
    (hR₂ : ∀ j t, ‖K₂ j t‖ < R₂) (hsep : ρ₁ * R₁ + ρ₂ * R₂ ≤ dist c₁ c₂) :
    (∀ k, Function.Periodic
        (groupCurve (fun i t => c₁ + ρ₁ • K₁ i t) (fun j t => c₂ + ρ₂ • K₂ j t) k)
        (2 * Real.pi)) ∧
      (∀ k t, deriv
        (groupCurve (fun i t => c₁ + ρ₁ • K₁ i t) (fun j t => c₂ + ρ₂ • K₂ j t) k) t ≠ 0) ∧
      ∀ k l s t, groupCurve (fun i t => c₁ + ρ₁ • K₁ i t) (fun j t => c₂ + ρ₂ • K₂ j t) k s =
          groupCurve (fun i t => c₁ + ρ₁ • K₁ i t) (fun j t => c₂ + ρ₂ • K₂ j t) l t →
        k = l ∧ ∃ z : ℤ, s - t = z * (2 * Real.pi) := by
  refine ⟨fun k => ?_, fun k t => ?_, fun k l s t => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [groupCurve_castAdd]
      intro t
      show c₁ + ρ₁ • K₁ i (t + 2 * Real.pi) = c₁ + ρ₁ • K₁ i t
      rw [K₁.periodic i t]
    · rw [groupCurve_natAdd]
      intro t
      show c₂ + ρ₂ • K₂ j (t + 2 * Real.pi) = c₂ + ρ₂ • K₂ j t
      rw [K₂.periodic j t]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [groupCurve_castAdd, deriv_add_smul]
      exact smul_ne_zero hρ₁.ne' (K₁.deriv_ne_zero i t)
    · rw [groupCurve_natAdd, deriv_add_smul]
      exact smul_ne_zero hρ₂.ne' (K₂.deriv_ne_zero j t)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l
    · rw [groupCurve_castAdd, groupCurve_castAdd]
      intro h
      have h' : K₁ i s = K₁ i' t := smul_right_injective E hρ₁.ne' (add_left_cancel h)
      obtain ⟨rfl, hz⟩ := K₁.injective h'
      exact ⟨rfl, hz⟩
    · rw [groupCurve_castAdd, groupCurve_natAdd]
      intro h
      exact absurd h (add_smul_ne_add_smul hρ₁ hρ₂ (hR₁ i s) (hR₂ j' t) hsep)
    · rw [groupCurve_natAdd, groupCurve_castAdd]
      intro h
      exact absurd h.symm (add_smul_ne_add_smul hρ₁ hρ₂ (hR₁ i' t) (hR₂ j s) hsep)
    · rw [groupCurve_natAdd, groupCurve_natAdd]
      intro h
      have h' : K₂ j s = K₂ j' t := smul_right_injective E hρ₂.ne' (add_left_cancel h)
      obtain ⟨rfl, hz⟩ := K₂.injective h'
      exact ⟨rfl, hz⟩

/-- Two links that lie in balls about the origin can be placed side by side: when the centres
`c₁` and `c₂` are far enough apart, there is a link whose first components are those of the first
link, scaled by `ρ₁` and moved to `c₁`, and whose remaining components are those of the second
link, scaled by `ρ₂` and moved to `c₂`. -/
theorem exists_link_of_groups (K₁ : Link 𝓘(ℝ, E) E m) (K₂ : Link 𝓘(ℝ, E) E n) {c₁ c₂ : E}
    {ρ₁ ρ₂ R₁ R₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hR₁ : ∀ i t, ‖K₁ i t‖ < R₁)
    (hR₂ : ∀ j t, ‖K₂ j t‖ < R₂) (hsep : ρ₁ * R₁ + ρ₂ * R₂ ≤ dist c₁ c₂) :
    ∃ M : Link 𝓘(ℝ, E) E (m + n), (∀ i t, M (Fin.castAdd n i) t = c₁ + ρ₁ • K₁ i t) ∧
      ∀ j t, M (Fin.natAdd m j) t = c₂ + ρ₂ • K₂ j t := by
  obtain ⟨hper, hderiv, hinj⟩ := groupCurve_add_smul K₁ K₂ hρ₁ hρ₂ hR₁ hR₂ hsep
  refine ⟨ofContDiff (groupCurve (fun i t => c₁ + ρ₁ • K₁ i t) (fun j t => c₂ + ρ₂ • K₂ j t))
    (fun k => ?_) hper hderiv hinj, fun i t => ?_, fun j t => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [groupCurve_castAdd]
      exact contDiff_const.add ((K₁.contDiff i).const_smul ρ₁)
    · rw [groupCurve_natAdd]
      exact contDiff_const.add ((K₂.contDiff j).const_smul ρ₂)
  · rw [ofContDiff_apply, groupCurve_castAdd]
  · rw [ofContDiff_apply, groupCurve_natAdd]

/-- **Isotopy of two groups.**  Let two smooth families of links `F₁ u` and `F₂ u` be given,
the first scaled by `ρ₁ u` and moved to `c₁ u`, the second scaled by `ρ₂ u` and moved to `c₂ u`,
where the scales and the centres depend smoothly on `u`.  Suppose that for the times `u` of
`[0, 1]` the scales are positive, the links `F₁ u` and `F₂ u` lie in the balls of radii `R₁` and
`R₂` about the origin, and the centres are far enough apart for the scaled balls not to meet.
Then a link made of the two groups at the time `0` is isotopic to a link made of the two groups
at the time `1`. -/
theorem isotopic_of_groups (M M' : Link 𝓘(ℝ, E) E (m + n)) {F₁ : ℝ → Link 𝓘(ℝ, E) E m}
    {F₂ : ℝ → Link 𝓘(ℝ, E) E n} (hF₁ : IsSmoothFamily F₁) (hF₂ : IsSmoothFamily F₂)
    {c₁ c₂ : ℝ → E} {ρ₁ ρ₂ : ℝ → ℝ} (hc₁ : ContDiff ℝ ∞ c₁) (hc₂ : ContDiff ℝ ∞ c₂)
    (hρ₁ : ContDiff ℝ ∞ ρ₁) (hρ₂ : ContDiff ℝ ∞ ρ₂) {R₁ R₂ : ℝ}
    (hpos₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < ρ₁ u) (hpos₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < ρ₂ u)
    (hR₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, ‖F₁ u i t‖ < R₁)
    (hR₂ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j t, ‖F₂ u j t‖ < R₂)
    (hsep : ∀ u ∈ Set.Icc (0 : ℝ) 1, ρ₁ u * R₁ + ρ₂ u * R₂ ≤ dist (c₁ u) (c₂ u))
    (h0₁ : ∀ i t, M (Fin.castAdd n i) t = c₁ 0 + ρ₁ 0 • F₁ 0 i t)
    (h0₂ : ∀ j t, M (Fin.natAdd m j) t = c₂ 0 + ρ₂ 0 • F₂ 0 j t)
    (h1₁ : ∀ i t, M' (Fin.castAdd n i) t = c₁ 1 + ρ₁ 1 • F₁ 1 i t)
    (h1₂ : ∀ j t, M' (Fin.natAdd m j) t = c₂ 1 + ρ₂ 1 • F₂ 1 j t) : M.IsotopicB M' := by
  refine isotopic_of_curveFamily M M'
    (fun u => groupCurve (fun i t => c₁ u + ρ₁ u • F₁ u i t) (fun j t => c₂ u + ρ₂ u • F₂ u j t))
    (fun k => ?_) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) (fun k t => ?_)
    (fun k t => ?_)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [groupCurve_castAdd]
      exact (hc₁.comp contDiff_fst).add
        ((hρ₁.comp contDiff_fst).smul (contMDiff_prod_iff_contDiff.1 (hF₁ i)))
    · simp only [groupCurve_natAdd]
      exact (hc₂.comp contDiff_fst).add
        ((hρ₂.comp contDiff_fst).smul (contMDiff_prod_iff_contDiff.1 (hF₂ j)))
  · exact (groupCurve_add_smul (F₁ u) (F₂ u) (hpos₁ u hu) (hpos₂ u hu) (hR₁ u hu) (hR₂ u hu)
      (hsep u hu)).1
  · exact (groupCurve_add_smul (F₁ u) (F₂ u) (hpos₁ u hu) (hpos₂ u hu) (hR₁ u hu) (hR₂ u hu)
      (hsep u hu)).2.1
  · exact (groupCurve_add_smul (F₁ u) (F₂ u) (hpos₁ u hu) (hpos₂ u hu) (hR₁ u hu) (hR₂ u hu)
      (hsep u hu)).2.2
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [groupCurve_castAdd, h0₁]
    · rw [groupCurve_natAdd, h0₂]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [groupCurve_castAdd, h1₁]
    · rw [groupCurve_natAdd, h1₂]

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m n : ℕ}

/-- The points of the segment between two vectors `d` and `w` that make an angle of at most a
right angle stay away from the origin: if both vectors have norm at least `μ`, the points of the
segment have norm at least `μ / 2`. -/
theorem le_norm_segment {d w : E} {μ : ℝ} (hd : μ ≤ ‖d‖) (hw : μ ≤ ‖w‖)
    (hdw : 0 ≤ inner ℝ d w) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    μ / 2 ≤ ‖(1 - u) • d + u • w‖ := by
  rcases lt_or_ge μ 0 with hμ | hμ
  · exact le_trans (by linarith) (norm_nonneg _)
  have h1 : ‖(1 - u) • d + u • w‖ ^ 2 =
      (1 - u) ^ 2 * ‖d‖ ^ 2 + 2 * ((1 - u) * u * inner ℝ d w) + u ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]
    ring
  have h2 : μ ^ 2 ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ hμ hd 2
  have h3 : μ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hμ hw 2
  have h4 : 0 ≤ (1 - u) * u * inner ℝ d w :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hu.1) hdw
  have h5 : (μ / 2) ^ 2 ≤ ‖(1 - u) • d + u • w‖ ^ 2 := by
    rw [h1]
    nlinarith [sq_nonneg (1 - u), sq_nonneg u, sq_nonneg (2 * u - 1), sq_nonneg μ,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 - u)),
      mul_le_mul_of_nonneg_left h3 (sq_nonneg u)]
  exact le_of_sq_le_sq h5 (norm_nonneg _)

/-- **Moving the second group.**  Let two links lie in the balls of radii `R₁` and `R₂` about the
origin, and let both be scaled by `σ`.  If the vectors `d` and `w` make an angle of at most a
right angle and both are at least twice as long as the sum of the scaled radii, then the link
with the first group at the origin and the second at `d` is isotopic to the link with the first
group at the origin and the second at `w`. -/
theorem isotopic_of_groups_move (M M' : Link 𝓘(ℝ, E) E (m + n)) (K₁ : Link 𝓘(ℝ, E) E m)
    (K₂ : Link 𝓘(ℝ, E) E n) {σ R₁ R₂ : ℝ} (hσ : 0 < σ) (hR₁ : ∀ i t, ‖K₁ i t‖ < R₁)
    (hR₂ : ∀ j t, ‖K₂ j t‖ < R₂) {d w : E} (hdw : 0 ≤ inner ℝ d w)
    (hd : 2 * (σ * (R₁ + R₂)) ≤ ‖d‖) (hw : 2 * (σ * (R₁ + R₂)) ≤ ‖w‖)
    (h0₁ : ∀ i t, M (Fin.castAdd n i) t = σ • K₁ i t)
    (h0₂ : ∀ j t, M (Fin.natAdd m j) t = d + σ • K₂ j t)
    (h1₁ : ∀ i t, M' (Fin.castAdd n i) t = σ • K₁ i t)
    (h1₂ : ∀ j t, M' (Fin.natAdd m j) t = w + σ • K₂ j t) : M.IsotopicB M' := by
  refine isotopic_of_groups M M' (F₁ := fun _ => K₁) (F₂ := fun _ => K₂)
    (isSmoothFamily_const K₁) (isSmoothFamily_const K₂) (c₁ := fun _ => 0)
    (c₂ := fun u => (1 - u) • d + u • w) (ρ₁ := fun _ => σ) (ρ₂ := fun _ => σ) contDiff_const
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const))
    contDiff_const contDiff_const (R₁ := R₁) (R₂ := R₂) (fun _ _ => hσ) (fun _ _ => hσ)
    (fun _ _ => hR₁) (fun _ _ => hR₂) (fun u hu => ?_) (fun i t => ?_) (fun j t => ?_)
    (fun i t => ?_) (fun j t => ?_)
  · rw [dist_zero_left]
    have h := le_norm_segment hd hw hdw hu
    linarith
  · rw [h0₁, zero_add]
  · rw [h0₂]
    simp
  · rw [h1₁, zero_add]
  · rw [h1₂]
    simp

end InnerProductSpace

section Euclidean

variable {m n : ℕ}

/-- For every vector `d` of `ℝ³` there is a unit vector `w` that is orthogonal to the third basis
vector and makes an angle of at most a right angle with `d`: one of the two unit vectors of the
first axis. -/
theorem exists_waypoint (d : EuclideanSpace ℝ (Fin 3)) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ 0 ≤ inner ℝ d w ∧
      inner ℝ w (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  rcases le_total 0 (d 0) with h | h
  · refine ⟨EuclideanSpace.single 0 1, by simp, ?_, ?_⟩
    · rw [EuclideanSpace.inner_single_right]
      simpa using h
    · simp [EuclideanSpace.inner_single_right]
  · refine ⟨EuclideanSpace.single 0 (-1), by simp, ?_, ?_⟩
    · rw [EuclideanSpace.inner_single_right]
      simpa using h
    · simp [EuclideanSpace.inner_single_right]

/-- **Normal position.**  Let the first `m` components of a link `P` of `ℝ³` lie in a ball of
radius `r₁` about `p₁` and the remaining `n` components in a ball of radius `r₂` about `p₂`, the
two balls being disjoint; write `A₁` and `A₂` for the two groups, moved to the origin.  Then for
every small enough ratio `σ` the link `P` is isotopic to the link made of `A₁`, scaled by `σ`, at
the origin and of `A₂`, scaled by `σ`, at the point `(0, 0, 1)`. -/
theorem isotopic_normalPosition
    (P N : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n))
    (A₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (A₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 3)} {r₁ r₂ σ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hA₁ : ∀ i t, ‖A₁ i t‖ < r₁) (hA₂ : ∀ j t, ‖A₂ j t‖ < r₂) (hsep : r₁ + r₂ ≤ dist p₁ p₂)
    (hσ : 0 < σ) (hσ' : σ ≤ 1 / 2) (hσr : 2 * (σ * (r₁ + r₂)) ≤ 1)
    (hP₁ : ∀ i t, P (Fin.castAdd n i) t = p₁ + A₁ i t)
    (hP₂ : ∀ j t, P (Fin.natAdd m j) t = p₂ + A₂ j t)
    (hN₁ : ∀ i t, N (Fin.castAdd n i) t = σ • A₁ i t)
    (hN₂ : ∀ j t, N (Fin.natAdd m j) t =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + σ • A₂ j t) : P.IsotopicB N := by
  obtain ⟨w, hw1, hdw, hwe⟩ := exists_waypoint (p₂ - p₁)
  have hd : ‖p₂ - p₁‖ = dist p₁ p₂ := (dist_eq_norm' p₁ p₂).symm
  have hrr : 0 < σ * (r₁ + r₂) := mul_pos hσ (add_pos hr₁ hr₂)
  have hσd : 2 * (σ * (r₁ + r₂)) ≤ ‖p₂ - p₁‖ := by
    rw [hd]
    nlinarith [add_pos hr₁ hr₂]
  have he : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp
  obtain ⟨N₁, hN₁₁, hN₁₂⟩ := exists_link_of_groups A₁ A₂ (c₁ := 0) (c₂ := p₂ - p₁) hσ hσ hA₁ hA₂
    (by rw [dist_zero_left]; linarith)
  obtain ⟨N₂, hN₂₁, hN₂₂⟩ := exists_link_of_groups A₁ A₂ (c₁ := 0) (c₂ := w) hσ hσ hA₁ hA₂
    (by rw [dist_zero_left, hw1]; linarith)
  simp only [zero_add] at hN₁₁ hN₂₁
  have hPN₁ : P.IsotopicB N₁ := by
    refine isotopic_of_groups P N₁ (F₁ := fun _ => A₁) (F₂ := fun _ => A₂)
      (isSmoothFamily_const A₁) (isSmoothFamily_const A₂) (c₁ := fun u => (1 - u) • p₁)
      (c₂ := fun u => p₂ - u • p₁) (ρ₁ := fun u => 1 - u + u * σ) (ρ₂ := fun u => 1 - u + u * σ)
      ((contDiff_const.sub contDiff_id).smul contDiff_const)
      (contDiff_const.sub (contDiff_id.smul contDiff_const))
      ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const))
      ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const))
      (R₁ := r₁) (R₂ := r₂) (fun u hu => ?_) (fun u hu => ?_) (fun _ _ => hA₁) (fun _ _ => hA₂)
      (fun u hu => ?_) (fun i t => ?_) (fun j t => ?_) (fun i t => ?_) (fun j t => ?_)
    · rcases le_or_gt u (1 / 2) with h | h
      · have := mul_nonneg hu.1 hσ.le
        linarith
      · have := mul_pos (lt_trans (by norm_num) h) hσ
        linarith [hu.2]
    · rcases le_or_gt u (1 / 2) with h | h
      · have := mul_nonneg hu.1 hσ.le
        linarith
      · have := mul_pos (lt_trans (by norm_num) h) hσ
        linarith [hu.2]
    · have h1 : (1 - u) • p₁ - (p₂ - u • p₁) = p₁ - p₂ := by
        rw [sub_smul, one_smul]
        abel
      rw [dist_eq_norm, h1, ← dist_eq_norm]
      have h2 : 1 - u + u * σ ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith [add_pos hr₁ hr₂]
    · rw [hP₁]
      simp
    · rw [hP₂]
      simp
    · rw [hN₁₁]
      simp
    · rw [hN₁₂]
      simp
  have hN₁N₂ : N₁.IsotopicB N₂ :=
    isotopic_of_groups_move N₁ N₂ A₁ A₂ hσ hA₁ hA₂ hdw hσd (by rw [hw1]; exact hσr) hN₁₁ hN₁₂
      hN₂₁ hN₂₂
  have hN₂N : N₂.IsotopicB N :=
    isotopic_of_groups_move N₂ N A₁ A₂ hσ hA₁ hA₂ hwe.ge (by rw [hw1]; exact hσr)
      (by rw [he]; exact hσr) hN₂₁ hN₂₂ hN₁ hN₂
  exact hPN₁.trans (hN₁N₂.trans hN₂N)

/-! ### Split unions -/

variable {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- If the first `m` components of a link of `ℝ³` lie in a closed ball and the remaining `n`
components in a second closed ball, disjoint from the first, then the two groups lie in two open
balls of positive radii whose centres are at least the sum of the radii apart.  The balls are
enlarged a little; a ball of negative radius, which contains no component, is replaced by a
distant ball. -/
theorem exists_forall_dist_lt_of_forall_mem_closedBall
    (P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n))
    {p₁ p₂ : EuclideanSpace ℝ (Fin 3)} {r₁ r₂ : ℝ}
    (hdisj : Disjoint (Metric.closedBall p₁ r₁) (Metric.closedBall p₂ r₂))
    (h₁ : ∀ i t, P (Fin.castAdd n i) t ∈ Metric.closedBall p₁ r₁)
    (h₂ : ∀ j t, P (Fin.natAdd m j) t ∈ Metric.closedBall p₂ r₂) :
    ∃ (q₁ q₂ : EuclideanSpace ℝ (Fin 3)) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ ∧ 0 < ρ₂ ∧ ρ₁ + ρ₂ ≤ dist q₁ q₂ ∧
      (∀ i t, dist (P (Fin.castAdd n i) t) q₁ < ρ₁) ∧
      ∀ j t, dist (P (Fin.natAdd m j) t) q₂ < ρ₂ := by
  have he : ∀ (q : EuclideanSpace ℝ (Fin 3)) (a : ℝ), 0 ≤ a →
      dist q (q + a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = a := by
    intro q a ha
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ha]
    simp
  by_cases hr₁ : 0 ≤ r₁
  · by_cases hr₂ : 0 ≤ r₂
    · have hd : r₁ + r₂ < dist p₁ p₂ := (disjoint_closedBall_closedBall_iff hr₁ hr₂).1 hdisj
      refine ⟨p₁, p₂, r₁ + (dist p₁ p₂ - r₁ - r₂) / 2, r₂ + (dist p₁ p₂ - r₁ - r₂) / 2,
        by linarith, by linarith, by linarith, fun i t => ?_, fun j t => ?_⟩
      · have h := Metric.mem_closedBall.1 (h₁ i t)
        linarith
      · have h := Metric.mem_closedBall.1 (h₂ j t)
        linarith
    · have hempty : Metric.closedBall p₂ r₂ = ∅ := Metric.closedBall_eq_empty.2 (not_le.1 hr₂)
      refine ⟨p₁, p₁ + (r₁ + 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), r₁ + 1, 1,
        by linarith, one_pos, ?_, fun i t => ?_, fun j t => ?_⟩
      · rw [he p₁ (r₁ + 2) (by linarith)]
        linarith
      · have h := Metric.mem_closedBall.1 (h₁ i t)
        linarith
      · have h := h₂ j t
        rw [hempty] at h
        exact absurd h (Set.notMem_empty _)
  · have hempty : Metric.closedBall p₁ r₁ = ∅ := Metric.closedBall_eq_empty.2 (not_le.1 hr₁)
    refine ⟨p₂ + (max r₂ 0 + 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), p₂, 1,
      max r₂ 0 + 1, one_pos, by linarith [le_max_right r₂ 0], ?_, fun i t => ?_, fun j t => ?_⟩
    · rw [dist_comm, he p₂ (max r₂ 0 + 2) (by linarith [le_max_right r₂ 0])]
      linarith
    · have h := h₁ i t
      rw [hempty] at h
      exact absurd h (Set.notMem_empty _)
    · have h := Metric.mem_closedBall.1 (h₂ j t)
      linarith [le_max_left r₂ 0]

/-- The two groups of a link whose first `m` components lie in a ball about `p₁` and whose
remaining `n` components lie in a ball about `p₂`, moved to the origin. -/
theorem exists_centred_groups
    (P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n))
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) {r₁ r₂ : ℝ}
    (h₁ : ∀ i t, dist (P (Fin.castAdd n i) t) p₁ < r₁)
    (h₂ : ∀ j t, dist (P (Fin.natAdd m j) t) p₂ < r₂) :
    ∃ (A₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (A₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      A₁.IsotopicB (P.sublink (Fin.castAddEmb n)) ∧ A₂.IsotopicB (P.sublink (Fin.natAddEmb m)) ∧
        (∀ i t, ‖A₁ i t‖ < r₁) ∧ (∀ j t, ‖A₂ j t‖ < r₂) ∧
        (∀ i t, P (Fin.castAdd n i) t = p₁ + A₁ i t) ∧
        ∀ j t, P (Fin.natAdd m j) t = p₂ + A₂ j t := by
  refine ⟨(P.sublink (Fin.castAddEmb n)).translate (-p₁),
    (P.sublink (Fin.natAddEmb m)).translate (-p₂), translate_isotopic _ _, translate_isotopic _ _,
    fun i t => ?_, fun j t => ?_, fun i t => ?_, fun j t => ?_⟩
  · have h := h₁ i t
    rw [dist_eq_norm, sub_eq_add_neg] at h
    exact h
  · have h := h₂ j t
    rw [dist_eq_norm, sub_eq_add_neg] at h
    exact h
  · show P (Fin.castAdd n i) t = p₁ + (P (Fin.castAdd n i) t + -p₁)
    abel
  · show P (Fin.natAdd m j) t = p₂ + (P (Fin.natAdd m j) t + -p₂)
    abel

/-- **Uniqueness of the split union.**  Two links `P` and `Q` of `ℝ³`, each made of a group of
`m` components isotopic to `L₁` in a closed ball and a group of `n` components isotopic to `L₂`
in a second closed ball disjoint from the first, are isotopic: each is brought to a normal
position, in which the two groups are small and sit at the origin and at the point `(0, 0, 1)`,
and there the isotopies between the groups are carried out inside two disjoint balls. -/
theorem isotopicB_of_groups_in_disjoint_balls
    {P Q : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n)}
    {p₁' p₂' q₁' q₂' : EuclideanSpace ℝ (Fin 3)} {r₁' r₂' s₁' s₂' : ℝ}
    (hdisj : Disjoint (Metric.closedBall p₁' r₁') (Metric.closedBall p₂' r₂'))
    (hP₁ : (P.sublink (Fin.castAddEmb n)).IsotopicB L₁)
    (hPb₁' : ∀ i t, P (Fin.castAdd n i) t ∈ Metric.closedBall p₁' r₁')
    (hP₂ : (P.sublink (Fin.natAddEmb m)).IsotopicB L₂)
    (hPb₂' : ∀ j t, P (Fin.natAdd m j) t ∈ Metric.closedBall p₂' r₂')
    (hdisj' : Disjoint (Metric.closedBall q₁' s₁') (Metric.closedBall q₂' s₂'))
    (hQ₁ : (Q.sublink (Fin.castAddEmb n)).IsotopicB L₁)
    (hQb₁' : ∀ i t, Q (Fin.castAdd n i) t ∈ Metric.closedBall q₁' s₁')
    (hQ₂ : (Q.sublink (Fin.natAddEmb m)).IsotopicB L₂)
    (hQb₂' : ∀ j t, Q (Fin.natAdd m j) t ∈ Metric.closedBall q₂' s₂') :
    P.IsotopicB Q := by
  obtain ⟨p₁, p₂, r₁, r₂, hr₁, hr₂, hsepP, hPb₁, hPb₂⟩ :=
    exists_forall_dist_lt_of_forall_mem_closedBall P hdisj hPb₁' hPb₂'
  obtain ⟨q₁, q₂, s₁, s₂, hs₁, hs₂, hsepQ, hQb₁, hQb₂⟩ :=
    exists_forall_dist_lt_of_forall_mem_closedBall Q hdisj' hQb₁' hQb₂'
  obtain ⟨A₁, A₂, hA₁iso, hA₂iso, hA₁, hA₂, hPA₁, hPA₂⟩ := exists_centred_groups P p₁ p₂ hPb₁ hPb₂
  obtain ⟨B₁, B₂, hB₁iso, hB₂iso, hB₁, hB₂, hQB₁, hQB₂⟩ := exists_centred_groups Q q₁ q₂ hQb₁ hQb₂
  obtain ⟨F₁, hF₁, hF₁0, hF₁1⟩ := hA₁iso.trans (hP₁.trans (hQ₁.symm.trans hB₁iso.symm))
  obtain ⟨F₂, hF₂, hF₂0, hF₂1⟩ := hA₂iso.trans (hP₂.trans (hQ₂.symm.trans hB₂iso.symm))
  obtain ⟨R₁, hR₁pos, hR₁⟩ := exists_norm_lt_of_isSmoothFamily hF₁
  obtain ⟨R₂, hR₂pos, hR₂⟩ := exists_norm_lt_of_isSmoothFamily hF₂
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = R₁ + R₂ + r₁ + r₂ + s₁ + s₂ + 1 := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by linarith
  have hσ : 0 < 1 / (2 * T) := by positivity
  have hσ' : 1 / (2 * T) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have key : ∀ x : ℝ, x ≤ T → 2 * (1 / (2 * T) * x) ≤ 1 := by
    intro x hx
    have h1 : 2 * (1 / (2 * T) * x) = x / T := by
      field_simp
    rw [h1]
    exact (div_le_one (by linarith)).2 hx
  have he : dist (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 1 := by
    simp
  have hsep : ∀ x y : ℝ, 0 < x → 0 < y → x + y ≤ T → 1 / (2 * T) * x + 1 / (2 * T) * y ≤
      dist (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    intro x y hx hy hxy
    have h1 := key (x + y) hxy
    have h2 : 0 < 1 / (2 * T) * (x + y) := mul_pos hσ (add_pos hx hy)
    rw [he]
    linarith
  obtain ⟨N₃, hN₃₁, hN₃₂⟩ := exists_link_of_groups A₁ A₂ hσ hσ hA₁ hA₂
    (hsep r₁ r₂ hr₁ hr₂ (by linarith))
  obtain ⟨N₄, hN₄₁, hN₄₂⟩ := exists_link_of_groups B₁ B₂ hσ hσ hB₁ hB₂
    (hsep s₁ s₂ hs₁ hs₂ (by linarith))
  have hPN : P.IsotopicB N₃ :=
    isotopic_normalPosition P N₃ A₁ A₂ hr₁ hr₂ hA₁ hA₂ hsepP hσ hσ' (key _ (by linarith)) hPA₁
      hPA₂ (fun i t => by rw [hN₃₁, zero_add]) hN₃₂
  have hQN : Q.IsotopicB N₄ :=
    isotopic_normalPosition Q N₄ B₁ B₂ hs₁ hs₂ hB₁ hB₂ hsepQ hσ hσ' (key _ (by linarith)) hQB₁
      hQB₂ (fun i t => by rw [hN₄₁, zero_add]) hN₄₂
  have hNN : N₃.IsotopicB N₄ := by
    refine isotopic_of_groups N₃ N₄ hF₁ hF₂ (c₁ := fun _ => 0)
      (c₂ := fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (ρ₁ := fun _ => 1 / (2 * T))
      (ρ₂ := fun _ => 1 / (2 * T)) contDiff_const contDiff_const contDiff_const contDiff_const
      (fun _ _ => hσ) (fun _ _ => hσ) hR₁ hR₂ (fun _ _ => hsep R₁ R₂ hR₁pos hR₂pos (by linarith))
      (fun i t => ?_) (fun j t => ?_) (fun i t => ?_) (fun j t => ?_)
    · rw [hF₁0, hN₃₁]
    · rw [hF₂0, hN₃₂]
    · rw [hF₁1, hN₄₁]
    · rw [hF₂1, hN₄₂]
  exact hPN.trans (hNN.trans hQN.symm)

end Euclidean

end Link

end Knot
