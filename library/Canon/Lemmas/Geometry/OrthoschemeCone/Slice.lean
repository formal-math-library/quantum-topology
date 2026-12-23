/-
The slice of coordinate sum zero in an orthoscheme cone.
-/
import Canon.Lemmas.Geometry.CATZero.Radial
import Canon.Lemmas.Geometry.OrthoschemeCone.Concave

/-!
# The slice of an orthoscheme cone

The points whose coordinates add up to `0` form a slice across the line of the weights at the top
of the interval. The scalings of the weights make it a space with a radial structure, flat near
each point as nearby points share a chamber with it.

## Main definitions

* `Geometry.OrthoschemeCone.Slice N r a b`: the points with coordinate sum zero.
* `Geometry.OrthoschemeCone.sliceRadial`: its radial structure.
-/

open Set Function

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b : P}

variable (N r a b) in
/-- The points whose coordinates add up to zero. -/
abbrev Slice : Type _ := {p : OrthoschemeCone N r a b // ∑ i, vec p i = 0}

/-- The point whose weights are those of `p` times the non-negative part of `c`. -/
noncomputable def scaleWeight (c : ℝ) (p : OrthoschemeCone N r a b) :
    OrthoschemeCone N r a b where
  weight := max c 0 • p.weight
  mem z hz := p.mem z fun h => hz (by simp [h])
  chain := p.chain.mono fun z hz => fun h => hz (by simp [h])
  nonneg z hz := mul_nonneg (le_max_right _ _) (p.nonneg z hz)

/-- The coordinates scale with the weights. -/
theorem vec_scaleWeight (c : ℝ) (p : OrthoschemeCone N r a b) :
    vec (scaleWeight c p) = max c 0 • vec p := by
  ext i
  simp only [vec, tail, scaleWeight, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_ite,
    mul_zero, Finset.mul_sum]

omit [Fintype P] in
/-- Scalings keep points in one chamber. -/
theorem Joined.scaleWeight {p q : OrthoschemeCone N r a b} (h : Joined p q) (c c' : ℝ) :
    Joined (scaleWeight c p) (OrthoschemeCone.scaleWeight c' q) :=
  h.mono (union_subset_union (fun z hz => fun hp => hz (by simp [OrthoschemeCone.scaleWeight, hp]))
    (fun z hz => fun hq => hz (by simp [OrthoschemeCone.scaleWeight, hq])))

/-- A scaling multiplies distances. -/
theorem dist_scaleWeight_le (c : ℝ) (p q : OrthoschemeCone N r a b) :
    dist (scaleWeight c p) (scaleWeight c q) ≤ max c 0 * dist p q := by
  have key : ∀ L, Broken p q L →
      Broken (scaleWeight c p) (scaleWeight c q) (max c 0 * L) := fun L h => by
    induction h with
    | refl => simpa using Broken.refl
    | @step x y L _ hj ih =>
      have := ih.step (hj.scaleWeight c c)
      rwa [vec_scaleWeight, vec_scaleWeight, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (le_max_right _ _), ← mul_add] at this
  rcases (le_max_right c 0).eq_or_lt with h0 | h0
  · obtain ⟨L, hL⟩ := exists_broken p q
    have := dist_le_of_broken (key L hL)
    rw [← h0, zero_mul] at this ⊢
    exact this
  · rw [mul_comm, ← div_le_iff₀ h0]
    exact le_dist_of_forall_broken fun L hL =>
      (div_le_iff₀ h0).2 ((dist_le_of_broken (key L hL)).trans_eq (mul_comm _ _))

/-- The radial structure of the slice by the scalings of the weights. -/
noncomputable def sliceRadial (hr : StrictMono r) (hN : ∀ z, r z ≤ N) :
    Metric.RadialStructure (Slice N r a b) where
  origin := ⟨⟨0, fun z hz => absurd rfl hz, by simp [IsChain], fun _ _ => le_rfl⟩, by
    simp [vec, tail]⟩
  scale c p := ⟨scaleWeight c p.1, by
    simp only [vec_scaleWeight, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, p.2, mul_zero]⟩
  scale_one p := Subtype.ext (OrthoschemeCone.ext (by simp [scaleWeight]))
  scale_zero p := Subtype.ext (OrthoschemeCone.ext (by simp [scaleWeight]))
  scale_mul hc hc' p := Subtype.ext (OrthoschemeCone.ext (by
    simp [scaleWeight, max_eq_left hc, max_eq_left hc', max_eq_left (mul_nonneg hc hc'),
      smul_smul]))
  dist_scale {c} hc p q := by
    refine le_antisymm ((dist_scaleWeight_le c p.1 q.1).trans_eq (by rw [max_eq_left hc]; rfl)) ?_
    rcases hc.eq_or_lt with rfl | hc'
    · rw [zero_mul]
      exact dist_nonneg
    · have e : ∀ o : Slice N r a b, scaleWeight c⁻¹ (scaleWeight c o.1) = o.1 := fun o =>
        OrthoschemeCone.ext (by
          simp [scaleWeight, max_eq_left hc, max_eq_left (inv_nonneg.2 hc), smul_smul,
            inv_mul_cancel₀ hc'.ne'])
      have := dist_scaleWeight_le c⁻¹ (scaleWeight c p.1) (scaleWeight c q.1)
      rw [e, e, max_eq_left (inv_nonneg.2 hc), le_inv_mul_iff₀ hc'] at this
      exact this
  flat y := by
    obtain ⟨δ, hδ, hjoin⟩ := exists_forall_joined hr hN y.1
    refine ⟨δ, hδ, fun p hp {α β} hα hβ => ?_⟩
    have hj : Joined p.1 y.1 := (hjoin p.1 (by rwa [dist_comm])).symm
    have ho : ∀ o : Slice N r a b,
        dist (⟨0, fun z hz => absurd rfl hz, by simp [IsChain], fun _ _ => le_rfl⟩ :
          OrthoschemeCone N r a b) o.1 = ‖vec o.1‖ := fun o => by
      rw [dist_eq_of_joined (by simpa [Joined] using o.1.chain), ← norm_neg (vec o.1)]
      congr 1
      ext i
      simp [vec, tail]
    simp only [Subtype.dist_eq, dist_eq_of_joined (hj.scaleWeight α β), dist_eq_of_joined hj,
      vec_scaleWeight, max_eq_left hα, max_eq_left hβ, ho]
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hα,
      Real.norm_of_nonneg hβ, real_inner_smul_left, real_inner_smul_right]
    ring

end Geometry.OrthoschemeCone
