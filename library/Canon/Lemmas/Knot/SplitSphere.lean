/-
Split links: the separating plane may be replaced by a sphere.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Split
import Canon.Lemmas.Topology.PushOut

/-!
# Splitting by planes and by spheres

Let `L` be a link in `ℝ³` and `S` a set of its components, neither empty nor everything.  If a
homeomorphism of `ℝ³` has the components in `S` inside a round sphere and the others outside, then
a homeomorphism has them on the two sides of a plane
(`Knot.Link.exists_homeomorph_inner_lt_of_forall_dist_lt`): the components inside are pushed out
past the others by `PushOut.exists_homeomorph_push_out`.  If a plane separates the link as it
lies, so does a round sphere, a large one in the half-space of the first family, and the link is
a split link (`Knot.Link.isSplitLink_of_forall_inner_lt`).
-/

open scoped Manifold Real
open Set

namespace Knot

namespace Link

variable {n : ℕ}

/-- A finite non-empty family of continuous real functions with a common period attains its
supremum. -/
theorem exists_forall_le_of_finite_periodic {ι : Type*} [Finite ι] [Nonempty ι] {g : ι → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i)) {T : ℝ} (hT : 0 < T) (hper : ∀ i, Function.Periodic (g i) T) :
    ∃ i₀ t₀, ∀ i t, g i t ≤ g i₀ t₀ := by
  have h1 : ∀ i, ∃ t₀, ∀ t, g i t ≤ g i t₀ := by
    intro i
    obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le)
      (hg i).continuousOn
    refine ⟨t₀, fun t => ?_⟩
    obtain ⟨t', ht', htt'⟩ := (hper i).exists_mem_Ico₀ hT t
    rw [htt']
    exact ht₀ (Ico_subset_Icc_self ht')
  choose τ hτ using h1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => g i (τ i)
  exact ⟨i₀, τ i₀, fun i t => (hτ i t).trans (hi₀ i)⟩

/-- If a homeomorphism of `ℝ³` carries a non-empty proper family of the components of a link
inside a round sphere and all the other components outside it, then a homeomorphism carries the
same family and the other components to the two sides of a plane. -/
theorem exists_homeomorph_inner_lt_of_forall_dist_lt
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3))
    (r : ℝ) (S : Set (Fin n)) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (h1 : ∀ i ∈ S, ∀ t, dist (h (L i t)) p < r) (h2 : ∀ i ∉ S, ∀ t, r < dist (h (L i t)) p) :
    ∃ (g : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3))
      (c : ℝ), v ≠ 0 ∧ (∀ i ∈ S, ∀ t, inner ℝ v (g (L i t)) < c) ∧
        ∀ i ∉ S, ∀ t, c < inner ℝ v (g (L i t)) := by
  have hc : ∀ i, Continuous fun t => dist (h (L i t)) p := fun i =>
    (h.continuous.comp (L.contDiff i).continuous).dist continuous_const
  have hp : ∀ i, Function.Periodic (fun t => dist (h (L i t)) p) (2 * π) := fun i t => by
    simp only [L.periodic i t]
  have : Nonempty S := hS.to_subtype
  have : Nonempty ↥Sᶜ := hS'.to_subtype
  obtain ⟨i₁, t₁, hmax⟩ := exists_forall_le_of_finite_periodic
    (g := fun (i : S) t => dist (h (L i t)) p) (fun i => hc i) Real.two_pi_pos fun i => hp i
  obtain ⟨i₂, t₂, hmin⟩ := exists_forall_le_of_finite_periodic
    (g := fun (i : ↥Sᶜ) t => -dist (h (L i t)) p) (fun i => (hc i).neg) Real.two_pi_pos
    fun i t => by simp only [L.periodic (i : Fin n) t]
  have h12 : dist (h (L i₁ t₁)) p < dist (h (L i₂ t₂)) p :=
    (h1 i₁ i₁.2 t₁).trans (h2 i₂ i₂.2 t₂)
  have hK : IsCompact (⋃ i : ↥Sᶜ, range (L (i : Fin n))) := by
    refine isCompact_iUnion fun i => ?_
    rw [← (L.periodic (i : Fin n)).image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image (L.contDiff i).continuous
  obtain ⟨G, u, c, hu, hG1, hG2⟩ := PushOut.exists_homeomorph_push_out
    (E := EuclideanSpace ℝ (Fin 3)) (by simp) h p dist_nonneg h12
    (fun (i : ↥Sᶜ) => L (i : Fin n)) (fun i => (L.contDiff i).of_le (mod_cast le_top)) hK
    (fun i t => by
      have := hmin i t
      rw [← dist_eq_norm]
      linarith)
  have hu0 : -u ≠ 0 := by
    rw [neg_ne_zero]
    rintro rfl
    simp at hu
  refine ⟨G, -u, -c, hu0, fun i hi t => ?_, fun i hi t => ?_⟩
  · rw [inner_neg_left]
    have h3 : ‖h (L i t) - p‖ ≤ dist (h (L i₁ t₁)) p := by
      rw [← dist_eq_norm]
      exact hmax ⟨i, hi⟩ t
    exact neg_lt_neg (hG2 _ h3)
  · rw [inner_neg_left]
    obtain ⟨h3, h4⟩ := hG1 ⟨i, hi⟩ t
    rw [h3]
    exact neg_lt_neg h4

/-- A link whose components, as they lie in `ℝ³`, fall strictly on the two sides of a plane, with
at least one component on each side, is a split link: a large ball in one half-space contains the
components on that side and misses the others. -/
theorem isSplitLink_of_forall_inner_lt
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (S : Set (Fin n)) (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) (h1 : ∀ i ∈ S, ∀ t, inner ℝ v (L i t) < c)
    (h2 : ∀ i ∉ S, ∀ t, c < inner ℝ v (L i t)) : L.IsSplitLink := by
  have hv : ‖v‖ ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hS
    obtain ⟨j, hj⟩ := hS'
    have h3 := h1 i hi 0
    have h4 := h2 j hj 0
    rw [norm_eq_zero.mp h, inner_zero_left] at h3 h4
    exact lt_asymm h3 h4
  set u : EuclideanSpace ℝ (Fin 3) := (‖v‖⁻¹ : ℝ) • v with hu
  set d : ℝ := c / ‖v‖ with hd
  have hun : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]
  have hs : ∀ x, inner ℝ u (x - d • u) = (inner ℝ v x - c) / ‖v‖ := by
    intro x
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hun, hu,
      real_inner_smul_left, hd]
    field_simp
  have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hc : ∀ i, Continuous fun t => L i t - d • u := fun i =>
    (L.contDiff i).continuous.sub continuous_const
  have : Nonempty S := hS.to_subtype
  -- the components in `S` stay away from the plane and are bounded
  obtain ⟨i₁, t₁, hmax⟩ := exists_forall_le_of_finite_periodic
    (g := fun (i : S) t => inner ℝ u (L i t - d • u))
    (fun i => continuous_const.inner (hc i)) Real.two_pi_pos
    fun i t => by simp only [L.periodic (i : Fin n) t]
  obtain ⟨i₂, t₂, hbd⟩ := exists_forall_le_of_finite_periodic
    (g := fun (i : S) t => ‖L i t - d • u‖) (fun i => (hc i).norm) Real.two_pi_pos
    fun i t => by simp only [L.periodic (i : Fin n) t]
  set ε : ℝ := -inner ℝ u (L i₁ t₁ - d • u) with hε
  have hε0 : 0 < ε := by
    rw [hε, hs, neg_pos]
    exact div_neg_of_neg_of_pos (sub_neg.2 (h1 i₁ i₁.2 t₁)) hpos
  set R : ℝ := ‖L i₂ t₂ - d • u‖ with hR
  set ρ : ℝ := R ^ 2 / (2 * ε) + 1 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρR : R ^ 2 < 2 * ρ * ε := by
    rw [hρ]
    field_simp
    linarith
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 3), dist x (d • u - ρ • u) ^ 2 =
      ‖x - d • u‖ ^ 2 + 2 * ρ * inner ℝ u (x - d • u) + ρ ^ 2 := by
    intro x
    rw [dist_eq_norm, show x - (d • u - ρ • u) = (x - d • u) + ρ • u by abel, norm_add_sq_real,
      norm_smul, hun, inner_smul_right, real_inner_comm u, Real.norm_eq_abs, abs_of_pos hρ0]
    ring
  refine ⟨L, d • u - ρ • u, ρ, S, Link.IsotopicB.refl _, hS, hS', fun i hi t => ?_,
    fun i hi t => ?_⟩
  · refine (pow_lt_pow_iff_left₀ dist_nonneg hρ0.le two_ne_zero).1 ?_
    rw [hsq]
    have h3 : inner ℝ u (L i t - d • u) ≤ -ε := by
      rw [hε, neg_neg]
      exact hmax ⟨i, hi⟩ t
    have h5 : ‖L i t - d • u‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbd ⟨i, hi⟩ t) 2
    nlinarith
  · refine (pow_lt_pow_iff_left₀ hρ0.le dist_nonneg two_ne_zero).1 ?_
    rw [hsq]
    have h3 : 0 < inner ℝ u (L i t - d • u) := by
      rw [hs]
      exact div_pos (sub_pos.2 (h2 i hi t)) hpos
    nlinarith [sq_nonneg ‖L i t - d • u‖]

end Link

end Knot
