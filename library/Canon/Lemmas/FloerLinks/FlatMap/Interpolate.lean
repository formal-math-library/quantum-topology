/-
Interpolation on the triangles of an embedded polyhedron.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Interpolation on embedded triangles

A function on the vertices of triangles that meet in common faces extends to their union, affine on
each of them.  An injective map that is affine on each triangle keeps all this.

* `FloerLinks.exists_interpolation`: the extension.
* `FloerLinks.sum_weight_max_zero`: the positive part of an affine function of constant sign.
* `FloerLinks.convexHull_range_image`: images of the triangles.
* `FloerLinks.affineIndependent_image`, `FloerLinks.inter_image`: they stay embedded.
-/

namespace FloerLinks

open Set

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  {ι : Type*} [Fintype ι]

theorem mem_convexHull_range_iff {v : ι → E} {x : E} :
    x ∈ convexHull ℝ (range v) ↔
      ∃ w : ι → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∑ k, w k • v k = x := by
  classical
  refine ⟨fun hx => ?_, fun ⟨w, h₀, h₁, hx⟩ => hx ▸ (convex_convexHull ℝ _).sum_mem
    (fun k _ => h₀ k) h₁ fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩⟩
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, h₀, h₁, rfl⟩ := hx
  refine ⟨fun k => if k ∈ s then w k else 0, fun k => ?_, by simpa using h₁, ?_⟩
  · by_cases hk : k ∈ s <;> simp [hk, h₀]
  · rw [s.affineCombination_eq_linear_combination v w h₁]
    simp [ite_smul, Finset.sum_ite_mem]

open Classical in
omit [AddCommGroup E] [Module ℝ E] in
/-- A sum over some of the vertices as a sum over all of them. -/
theorem sum_common {M : Type*} [AddCommGroup M] [Module ℝ M] (v : ι → E)
    (hinj : Function.Injective v) {S : Finset E} (hS : (S : Set E) ⊆ range v) (ω : E → ℝ)
    (g : E → M) :
    ∑ k, (if v k ∈ S then ω (v k) else 0) • g (v k) = ∑ p ∈ S, ω p • g p := by
  have hS' : S = (Finset.univ.filter fun k => v k ∈ S).image v := Finset.ext fun p => by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hp => ?_, fun ⟨k, hk, e⟩ => e ▸ hk⟩
    obtain ⟨k, rfl⟩ := hS hp
    exact ⟨k, hp, rfl⟩
  conv_rhs => rw [hS', Finset.sum_image fun i _ j _ h => hinj h]
  simp [Finset.sum_filter, ite_smul]

/-- A point of the hull of some of the vertices of a simplex has there the weights it has in the
simplex. -/
theorem exists_weight_common {v : ι → E} (hv : AffineIndependent ℝ v) {S : Finset E}
    (hS : (S : Set E) ⊆ range v) {ω : E → ℝ} (hω : ∑ p ∈ S, ω p = 1) {w : ι → ℝ}
    (hw : ∑ k, w k = 1) (hx : ∑ k, w k • v k = ∑ p ∈ S, ω p • p) (f : E → ℝ) :
    ∑ k, w k * f (v k) = ∑ p ∈ S, ω p * f p := by
  classical
  let μ : ι → ℝ := fun k => if v k ∈ S then ω (v k) else 0
  have hμ₁ : ∑ k, μ k = 1 := by
    simpa [μ] using (sum_common (fun k => v k) hv.injective hS ω fun _ => (1 : ℝ)).trans
      (by simpa using hω)
  have hwμ : ∀ k ∈ Finset.univ, w k = μ k := hv.eq_of_sum_eq_sum (hw.trans hμ₁.symm)
    (hx.trans (sum_common v hv.injective hS ω id).symm)
  calc ∑ k, w k * f (v k) = ∑ k, μ k • f (v k) :=
        Finset.sum_congr rfl fun k hk => by rw [hwμ k hk, smul_eq_mul]
    _ = _ := sum_common v hv.injective hS ω f

/-- Two combinations at one point of triangles that meet in common faces give equal values. -/
theorem sum_mul_eq_of_inter {v v' : ι → E} (hv : AffineIndependent ℝ v)
    (hv' : AffineIndependent ℝ v')
    (hinter : convexHull ℝ (range v) ∩ convexHull ℝ (range v') ⊆
      convexHull ℝ (range v ∩ range v'))
    {w w' : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hw₁ : ∑ k, w k = 1) (hw' : ∀ k, 0 ≤ w' k)
    (hw'₁ : ∑ k, w' k = 1) (hx : ∑ k, w k • v k = ∑ k, w' k • v' k) (f : E → ℝ) :
    ∑ k, w k * f (v k) = ∑ k, w' k * f (v' k) := by
  classical
  have hmem := hinter ⟨mem_convexHull_range_iff.2 ⟨w, hw, hw₁, rfl⟩,
    mem_convexHull_range_iff.2 ⟨w', hw', hw'₁, hx.symm⟩⟩
  let S : Finset E := Finset.univ.image v ∩ Finset.univ.image v'
  rw [show range v ∩ range v' = (S : Set E) by simp [S], Finset.mem_convexHull'] at hmem
  obtain ⟨ω, -, hω, hωx⟩ := hmem
  rw [exists_weight_common hv (by simp [S]) hω hw₁ hωx.symm,
    exists_weight_common hv' (by simp [S]) hω hw'₁ (hx.symm.trans hωx.symm)]

/-- **Interpolation.** -/
theorem exists_interpolation {τ : Type*} {v : τ → ι → E} (hv : ∀ t, AffineIndependent ℝ (v t))
    (hinter : ∀ t t', convexHull ℝ (range (v t)) ∩ convexHull ℝ (range (v t')) ⊆
      convexHull ℝ (range (v t) ∩ range (v t'))) (f : E → ℝ) :
    ∃ Φ : E → ℝ, (∀ (t : τ) (w : ι → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
        Φ (∑ k, w k • v t k) = ∑ k, w k * f (v t k)) ∧
      ∀ lo hi : ℝ, lo ≤ 0 → 0 ≤ hi → (∀ x, f x ∈ Icc lo hi) → ∀ x, Φ x ∈ Icc lo hi := by
  classical
  let P : E → Prop := fun x =>
    ∃ (t : τ) (w : ι → ℝ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ ∑ k, w k • v t k = x
  refine ⟨fun x => if h : P x then ∑ k, h.choose_spec.choose k * f (v h.choose k) else 0,
    fun t w h₀ h₁ => ?_, fun lo hi hlo hhi hf x => ?_⟩
  · have h : P (∑ k, w k • v t k) := ⟨t, w, h₀, h₁, rfl⟩
    simp only [dif_pos h]
    obtain ⟨g₀, g₁, gx⟩ := h.choose_spec.choose_spec
    exact sum_mul_eq_of_inter (hv _) (hv t) (hinter _ t) g₀ g₁ h₀ h₁ gx f
  · by_cases h : P x
    · obtain ⟨g₀, g₁, -⟩ := h.choose_spec.choose_spec
      simp only [dif_pos h]
      exact (convex_Icc lo hi).sum_mem (fun k _ => g₀ k) g₁ fun k _ => hf _
    · simp only [dif_neg h]
      exact ⟨hlo, hhi⟩

/-- The positive part of an affine function of constant sign on a simplex is affine. -/
theorem sum_weight_max_zero {w ℓ : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hℓ : (∀ k, 0 ≤ ℓ k) ∨ ∀ k, ℓ k ≤ 0) :
    max 0 (∑ k, w k * ℓ k) = ∑ k, w k * max 0 (ℓ k) := by
  rcases hℓ with h | h
  · rw [max_eq_right (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (h k))]
    exact Finset.sum_congr rfl fun k _ => by rw [max_eq_right (h k)]
  · rw [max_eq_left (Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hw k) (h k))]
    simp [fun k => max_eq_left (h k)]

variable {g : E → E'} {v : ι → E}

/-- A map that is affine on a simplex carries it to the hull of the images of its corners. -/
theorem convexHull_range_image (hg : ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      g (∑ k, w k • v k) = ∑ k, w k • g (v k)) :
    convexHull ℝ (range (g ∘ v)) = g '' convexHull ℝ (range v) := by
  ext y
  rw [mem_convexHull_range_iff]
  constructor
  · rintro ⟨w, h₀, h₁, rfl⟩
    exact ⟨_, mem_convexHull_range_iff.2 ⟨w, h₀, h₁, rfl⟩, hg w h₀ h₁⟩
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨w, h₀, h₁, rfl⟩ := mem_convexHull_range_iff.1 hx
    exact ⟨w, h₀, h₁, (hg w h₀ h₁).symm⟩

/-- An injective map that is affine on a simplex keeps it non-degenerate. -/
theorem affineIndependent_image [Nonempty ι] (hv : AffineIndependent ℝ v)
    (hinj : Function.Injective g) (hg : ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      g (∑ k, w k • v k) = ∑ k, w k • g (v k)) :
    AffineIndependent ℝ (g ∘ v) := by
  classical
  refine affineIndependent_iff.2 fun s w hw hx => ?_
  let w' : ι → ℝ := fun k => if k ∈ s then w k else 0
  have hw' : ∑ k, w' k = 0 := by simpa [w'] using hw
  have hx' : ∑ k, w' k • g (v k) = 0 := by simpa [w', ite_smul] using hx
  set c : ℝ := (Fintype.card ι : ℝ)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (by exact_mod_cast Fintype.card_pos)
  set ε : ℝ := c / (1 + ∑ k, |w' k|) with hε
  have hpos : 0 < 1 + ∑ k, |w' k| := by
    linarith [Finset.sum_nonneg fun k (_ : k ∈ (Finset.univ : Finset ι)) => abs_nonneg (w' k)]
  have hε0 : 0 < ε := div_pos hc0 hpos
  have hc1 : ∑ _k : ι, c = 1 := by
    simp [hc]
  have h1 : ∀ k, 0 ≤ c + ε * w' k := fun k => by
    have h2 : |w' k| ≤ 1 + ∑ i, |w' i| := by
      linarith [Finset.single_le_sum (fun i _ => abs_nonneg (w' i)) (Finset.mem_univ k)]
    have h3 : ε * |w' k| ≤ c := by
      rw [hε, div_mul_eq_mul_div, div_le_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left h2 hc0.le
    nlinarith [neg_abs_le (w' k)]
  have key : ∑ k, (c + ε * w' k) • v k = ∑ k, c • v k := hinj <| by
    rw [hg _ h1 (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw', hc1]; ring),
      hg _ (fun _ => hc0.le) hc1]
    simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hx']
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum] at key
  have h0 := (smul_eq_zero.1 (left_eq_add.1 key.symm)).resolve_left hε0.ne'
  intro k hk
  simpa [w', hk] using hv.eq_zero_of_sum_eq_zero hw' h0 k (Finset.mem_univ k)

/-- An injective map that is affine on two simplices keeps them meeting in common faces. -/
theorem inter_image {v' : ι → E} (hinj : Function.Injective g)
    (hg : ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      g (∑ k, w k • v k) = ∑ k, w k • g (v k))
    (hg' : ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      g (∑ k, w k • v' k) = ∑ k, w k • g (v' k))
    (h : convexHull ℝ (range v) ∩ convexHull ℝ (range v') ⊆ convexHull ℝ (range v ∩ range v')) :
    convexHull ℝ (range (g ∘ v)) ∩ convexHull ℝ (range (g ∘ v')) ⊆
      convexHull ℝ (range (g ∘ v) ∩ range (g ∘ v')) := by
  classical
  rw [convexHull_range_image hg, convexHull_range_image hg', ← image_inter hinj]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := h hx
  let κ := {k // v k ∈ range v'}
  have hrange : range v ∩ range v' = range fun k : κ => v k := by
    ext p
    exact ⟨fun ⟨⟨k, hk⟩, hp⟩ => ⟨⟨k, hk ▸ hp⟩, hk⟩, fun ⟨k, hk⟩ => hk ▸ ⟨⟨_, rfl⟩, k.2⟩⟩
  rw [hrange, mem_convexHull_range_iff] at hx'
  obtain ⟨w, h₀, h₁, rfl⟩ := hx'
  let w' : ι → ℝ := fun k => if hk : v k ∈ range v' then w ⟨k, hk⟩ else 0
  have hw' : ∀ k : κ, w' k = w k := fun k => dif_pos k.2
  have hS : ∀ k ∈ Finset.univ, k ∉ Finset.univ.filter (fun k => v k ∈ range v') → w' k = 0 :=
    fun k _ hk => dif_neg (by simpa using hk)
  have e₁ : ∑ k, w' k = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ _) hS, Finset.sum_subtype (p := fun k => v k ∈ range v')
      _ (fun k => by simp), ← h₁]
    exact Finset.sum_congr rfl fun k _ => hw' k
  have e₂ : ∑ k, w' k • v k = ∑ k : κ, w k • v k := by
    rw [← Finset.sum_subset (Finset.subset_univ _) fun k a b => by rw [hS k a b, zero_smul],
      Finset.sum_subtype (p := fun k => v k ∈ range v') _ (fun k => by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [hw' k]
  have e₃ : ∑ k, w' k • g (v k) = ∑ k : κ, w k • g (v k) := by
    rw [← Finset.sum_subset (Finset.subset_univ _) fun k a b => by rw [hS k a b, zero_smul],
      Finset.sum_subtype (p := fun k => v k ∈ range v') _ (fun k => by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [hw' k]
  have e₀ : ∀ k, 0 ≤ w' k := fun k => by
    simp only [w']
    split_ifs
    exacts [h₀ _, le_rfl]
  rw [← e₂, hg w' e₀ e₁, e₃]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => h₀ k) h₁ fun k _ => subset_convexHull ℝ _ ?_
  obtain ⟨k', hk'⟩ := k.2
  exact ⟨⟨k, rfl⟩, ⟨k', congrArg g hk'⟩⟩

end FloerLinks
