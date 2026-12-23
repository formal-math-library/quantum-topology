/-
The complement of a split link is reducible; hyperbolic links are non-split.
-/
import Canon.Lemmas.Hyperbolic.IrreducibleQuotient
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.Knot.BorromeanVolume
import Canon.Knot.Complement
import Canon.Knot.JSJDecomposition
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Split links have reducible complements

A link of the 3-sphere is split when a 2-sphere, the image of a round sphere `⟪v, y⟫ = c` under a
homeomorphism of the 3-sphere, separates some of its components from the others.  That sphere is
bicollared in the complement of the link and bounds no ball there, because each of its two sides
in the 3-sphere contains a component of the link.  So the complement of a split link is not
irreducible.

A space with a complete hyperbolic structure is irreducible.  Hence a link whose complement
carries a complete hyperbolic structure is non-split; the Borromean rings are such a link.

## Main results

* `Knot.isPreconnected_setOf_inner_lt`: an open cap of the unit sphere is connected.
* `Knot.exists_collar_setOf_inner_eq`: a round 2-sphere `⟪e, y⟫ = a` of the 3-sphere has a collar
  on which `⟪e, y⟫` stays as close to `a` as we please.
* `Knot.not_isIrreducible_compl_of_inner_lt_of_lt_inner`: the complement of a closed subset of
  the 3-sphere with points on both sides of a sphere that it misses is not irreducible.
* `Knot.Link.not_isIrreducible_complement_of_isSplitOn`: the complement of a split link is not
  irreducible.
* `Knot.Link.not_isSplitOn_univ_of_completeStructure`: a link whose complement has a complete
  hyperbolic structure is non-split.
* `Knot.not_isSplitOn_univ_borromeanRings`: the Borromean rings are non-split.
-/

open Topology Metric Set

open scoped Manifold

namespace Knot

section Cap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An open cap of the unit sphere of a real inner product space is connected: the points `z`
with `⟪e, z⟫ < a`, for a unit vector `e` and `-1 < a ≤ 1`.  Each point of the cap is joined to
the pole `-e` by an arc of a great circle inside the cap. -/
theorem isPreconnected_setOf_inner_lt {e : F} (he : ‖e‖ = 1) {a : ℝ} (ha : -1 < a)
    (ha1 : a ≤ 1) : IsPreconnected {z : sphere (0 : F) 1 | inner ℝ e (z : F) < a} := by
  rw [← IsEmbedding.subtypeVal.isPreconnected_image]
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  -- the arcs of great circles from the pole `-e`
  let arc : F → Set F := fun w =>
    (fun t : ℝ => (-t) • e + Real.sqrt (1 - t ^ 2) • w) '' Ioc (-a) 1
  have hsub : Subtype.val '' {z : sphere (0 : F) 1 | inner ℝ e (z : F) < a} =
      ⋃₀ (insert {-e} (arc '' {w : F | ‖w‖ = 1 ∧ inner ℝ e w = 0})) := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖(z : F)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
      set α := inner ℝ e (z : F) with hα
      have hαa : α < a := hz
      have hα1 : |α| ≤ 1 := by
        have := abs_real_inner_le_norm e (z : F)
        rwa [he, hz1, one_mul] at this
      set w₀ : F := (z : F) - α • e with hw₀
      have hw₀e : inner ℝ e w₀ = 0 := by
        rw [hw₀, inner_sub_right, inner_smul_right, hee, mul_one, ← hα, sub_self]
      have hw₀n : ‖w₀‖ ^ 2 = 1 - α ^ 2 := by
        have h1 : (z : F) = α • e + w₀ := by rw [hw₀]; abel
        have h2 : ‖(z : F)‖ ^ 2 = ‖α • e‖ ^ 2 + 2 * inner ℝ (α • e) w₀ + ‖w₀‖ ^ 2 := by
          conv_lhs => rw [h1]
          exact norm_add_sq_real _ _
        rw [hz1, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_left, hw₀e] at h2
        simp only [conj_trivial, mul_zero, add_zero, one_pow] at h2
        linarith
      by_cases h0 : w₀ = 0
      · refine ⟨{-e}, mem_insert _ _, ?_⟩
        rw [h0, norm_zero] at hw₀n
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hw₀n
        have hα2 : α = -1 := by
          have h3 : (α - 1) * (α + 1) = 0 := by linear_combination hw₀n
          rcases mul_eq_zero.1 h3 with h4 | h4
          · exact absurd (sub_eq_zero.1 h4) (by linarith)
          · linarith
        have h5 : (z : F) = α • e := by
          have := sub_eq_zero.1 (hw₀.symm.trans h0)
          exact this
        rw [mem_singleton_iff, h5, hα2, neg_one_smul]
      · have hn : 0 < ‖w₀‖ := norm_pos_iff.2 h0
        refine ⟨arc (‖w₀‖⁻¹ • w₀), mem_insert_of_mem _ ⟨_, ⟨?_, ?_⟩, rfl⟩, -α, ⟨?_, ?_⟩, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        · rw [inner_smul_right, hw₀e, mul_zero]
        · linarith
        · linarith [(abs_le.1 hα1).1]
        · have h6 : Real.sqrt (1 - (-α) ^ 2) = ‖w₀‖ := by
            rw [neg_sq, ← hw₀n, Real.sqrt_sq hn.le]
          change (- -α) • e + Real.sqrt (1 - (-α) ^ 2) • ‖w₀‖⁻¹ • w₀ = (z : F)
          rw [h6, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, neg_neg, hw₀]
          abel
    · rintro ⟨s, hs, hzs⟩
      rcases hs with rfl | ⟨w, ⟨hw1, hw0⟩, rfl⟩
      · rw [mem_singleton_iff] at hzs
        refine ⟨⟨-e, by simp [he]⟩, ?_, hzs.symm⟩
        change inner ℝ e (-e) < a
        rw [inner_neg_right, hee]
        exact ha
      · obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hzs
        have ht : 0 ≤ 1 - t ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 ht2) (by linarith : (0 : ℝ) ≤ 1 + t)]
        have hnorm : ‖(-t) • e + Real.sqrt (1 - t ^ 2) • w‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, he, hw1, inner_smul_left, inner_smul_right,
            hw0, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
            Real.sq_sqrt ht]
          simp only [conj_trivial, mul_zero, add_zero, neg_sq]
          ring
        refine ⟨⟨_, mem_sphere_zero_iff_norm.2
          ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hnorm)⟩, ?_, rfl⟩
        change inner ℝ e ((-t) • e + Real.sqrt (1 - t ^ 2) • w) < a
        rw [inner_add_right, inner_smul_right, inner_smul_right, hee, hw0]
        linarith
  rw [hsub]
  refine isPreconnected_sUnion (-e) _ ?_ ?_
  · rintro s (rfl | ⟨w, -, rfl⟩)
    · rfl
    · exact ⟨1, ⟨by linarith, le_rfl⟩, by simp⟩
  · rintro s (rfl | ⟨w, -, rfl⟩)
    · exact isPreconnected_singleton
    · refine isPreconnected_Ioc.image _ (Continuous.continuousOn ?_)
      fun_prop

end Cap

section Collar

/-- **A collar of a round 2-sphere of the 3-sphere.**  Let `e` be a unit vector of `ℝ⁴`, let
`|a| < 1` and `δ > 0`.  The round sphere `⟪e, y⟫ = a` of the unit 3-sphere is the middle level of
an injective continuous map `b` of `S² × ℝ` into the 3-sphere, along which `⟪e, y⟫` stays within
`δ` of `a`. -/
theorem exists_collar_setOf_inner_eq {e : EuclideanSpace ℝ (Fin 4)} (he : ‖e‖ = 1) {a : ℝ}
    (ha : |a| < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous b ∧ Function.Injective b ∧
        (∀ p, |inner ℝ e (b p : EuclideanSpace ℝ (Fin 4)) - a| < δ) ∧
        (∀ u, inner ℝ e (b (u, 0) : EuclideanSpace ℝ (Fin 4)) = a) ∧
        ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          inner ℝ e (y : EuclideanSpace ℝ (Fin 4)) = a → ∃ u, b (u, 0) = y := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  -- an isometry of `ℝ³` onto the orthogonal complement of `e`
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3 he0
  let ι : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun u => (B.repr.symm u : _)
  have hιc : Continuous ι := continuous_subtype_val.comp B.repr.symm.continuous
  have hιn : ∀ u, ‖ι u‖ = ‖u‖ := fun u => by
    change ‖B.repr.symm u‖ = ‖u‖
    exact B.repr.symm.norm_map u
  have hιe : ∀ u, inner ℝ e (ι u) = 0 := fun u =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (B.repr.symm u).2
  have hιinj : Function.Injective ι :=
    Subtype.val_injective.comp B.repr.symm.injective
  have hιsmul : ∀ (r : ℝ) u, ι (r • u) = r • ι u := fun r u => by
    change ((B.repr.symm (r • u) : (ℝ ∙ e)ᗮ) : EuclideanSpace ℝ (Fin 4)) = _
    rw [map_smul]
    rfl
  -- the line, squeezed into an interval around `a`
  let σ : ℝ → ℝ := fun s => ((Homeomorph.unitBall s : ball (0 : ℝ) 1) : ℝ)
  have hσc : Continuous σ :=
    continuous_subtype_val.comp (Homeomorph.unitBall (E := ℝ)).continuous
  have hσinj : Function.Injective σ := fun s t h =>
    (Homeomorph.unitBall (E := ℝ)).injective (Subtype.ext h)
  have hσ0 : σ 0 = 0 := Homeomorph.coe_unitBall_apply_zero
  have hσ1 : ∀ s, |σ s| < 1 := fun s => by
    have h := (Homeomorph.unitBall s : ball (0 : ℝ) 1).2
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at h
  set δ' : ℝ := min δ (1 - |a|) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by linarith)
  let ℓ : ℝ → ℝ := fun s => a + δ' * σ s
  have hℓc : Continuous ℓ := continuous_const.add (continuous_const.mul hσc)
  have hℓa : ∀ s, |ℓ s - a| < δ' := fun s => by
    change |a + δ' * σ s - a| < δ'
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ'pos]
    have := hσ1 s
    nlinarith
  have hℓ1 : ∀ s, 0 < 1 - ℓ s ^ 2 := fun s => by
    have h1 := abs_lt.1 (hℓa s)
    have h2 : δ' ≤ 1 - |a| := min_le_right _ _
    have h3 := abs_lt.1 ha
    have h5 : -1 < ℓ s ∧ ℓ s < 1 := by
      constructor <;> linarith [neg_abs_le a, le_abs_self a]
    nlinarith [mul_pos (sub_pos.2 h5.2) (by linarith [h5.1] : (0 : ℝ) < 1 + ℓ s)]
  have hℓ0 : ℓ 0 = a := by
    change a + δ' * σ 0 = a
    rw [hσ0, mul_zero, add_zero]
  -- the collar
  let x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 4) := fun p =>
    ℓ p.2 • e + Real.sqrt (1 - ℓ p.2 ^ 2) • ι (p.1 : EuclideanSpace ℝ (Fin 3))
  have hxe : ∀ p, inner ℝ e (x p) = ℓ p.2 := fun p => by
    change inner ℝ e (ℓ p.2 • e + Real.sqrt (1 - ℓ p.2 ^ 2) • ι (p.1 : EuclideanSpace ℝ (Fin 3)))
      = ℓ p.2
    rw [inner_add_right, inner_smul_right, inner_smul_right, hee, hιe, mul_one, mul_zero,
      add_zero]
  have hxn : ∀ p, ‖x p‖ = 1 := fun p => by
    have hu : ‖ι (p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [hιn, mem_sphere_zero_iff_norm.1 p.1.2]
    have h2 : ‖x p‖ ^ 2 = 1 := by
      change ‖ℓ p.2 • e + Real.sqrt (1 - ℓ p.2 ^ 2) • ι (p.1 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1
      rw [norm_add_sq_real, norm_smul, norm_smul, he, hu, inner_smul_left, inner_smul_right,
        hιe, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
        Real.sq_sqrt (hℓ1 p.2).le]
      simp only [conj_trivial, mul_zero, add_zero]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have hxc : Continuous x := by
    have h1 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => ℓ p.2 :=
      hℓc.comp continuous_snd
    have h2 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
        ι (p.1 : EuclideanSpace ℝ (Fin 3)) :=
      hιc.comp (continuous_subtype_val.comp continuous_fst)
    exact (h1.smul continuous_const).add
      ((Real.continuous_sqrt.comp (continuous_const.sub (h1.pow 2))).smul h2)
  refine ⟨fun p => ⟨x p, mem_sphere_zero_iff_norm.2 (hxn p)⟩, hxc.subtype_mk _, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    have hpq' : x p = x q := congrArg Subtype.val hpq
    have h1 : ℓ p.2 = ℓ q.2 := by rw [← hxe p, ← hxe q, hpq']
    have h2 : p.2 = q.2 := by
      have h3 : δ' * σ p.2 = δ' * σ q.2 := add_left_cancel h1
      exact hσinj (mul_left_cancel₀ hδ'pos.ne' h3)
    have h4 : Real.sqrt (1 - ℓ p.2 ^ 2) • ι (p.1 : EuclideanSpace ℝ (Fin 3)) =
        Real.sqrt (1 - ℓ p.2 ^ 2) • ι (q.1 : EuclideanSpace ℝ (Fin 3)) := by
      have h5 : ℓ p.2 • e + Real.sqrt (1 - ℓ p.2 ^ 2) • ι (p.1 : EuclideanSpace ℝ (Fin 3)) =
          ℓ q.2 • e + Real.sqrt (1 - ℓ q.2 ^ 2) • ι (q.1 : EuclideanSpace ℝ (Fin 3)) := hpq'
      rw [← h1] at h5
      exact add_left_cancel h5
    have h6 : Real.sqrt (1 - ℓ p.2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hℓ1 p.2)).ne'
    exact Prod.ext (Subtype.ext (hιinj (smul_right_injective _ h6 h4))) h2
  · intro p
    change |inner ℝ e (x p) - a| < δ
    rw [hxe]
    exact (hℓa p.2).trans_le (min_le_left _ _)
  · intro u
    change inner ℝ e (x (u, 0)) = a
    rw [hxe]
    exact hℓ0
  · intro y hy
    have hy1 : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    set w₀ : EuclideanSpace ℝ (Fin 4) := (y : EuclideanSpace ℝ (Fin 4)) - a • e with hw₀
    have hw₀e : inner ℝ e w₀ = 0 := by
      rw [hw₀, inner_sub_right, inner_smul_right, hee, mul_one, hy, sub_self]
    have hw₀n : ‖w₀‖ ^ 2 = 1 - a ^ 2 := by
      have h1 : (y : EuclideanSpace ℝ (Fin 4)) = a • e + w₀ := by rw [hw₀]; abel
      have h2 : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
          ‖a • e‖ ^ 2 + 2 * inner ℝ (a • e) w₀ + ‖w₀‖ ^ 2 := by
        conv_lhs => rw [h1]
        exact norm_add_sq_real _ _
      rw [hy1, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_left, hw₀e] at h2
      simp only [conj_trivial, mul_zero, add_zero, one_pow] at h2
      linarith
    have ha2 : 0 < 1 - a ^ 2 := by
      have := abs_lt.1 ha
      nlinarith
    have hn : 0 < ‖w₀‖ := by
      by_contra h
      have h0 : ‖w₀‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
      rw [h0] at hw₀n
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hw₀n
      linarith
    have hsq : Real.sqrt (1 - a ^ 2) = ‖w₀‖ := by rw [← hw₀n, Real.sqrt_sq hn.le]
    -- the point of `ℝ³` over `w₀`
    let u₀ : EuclideanSpace ℝ (Fin 3) :=
      B.repr ⟨w₀, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw₀e⟩
    have hιu₀ : ι u₀ = w₀ := by
      change ((B.repr.symm (B.repr ⟨w₀, _⟩) : (ℝ ∙ e)ᗮ) : EuclideanSpace ℝ (Fin 4)) = w₀
      rw [LinearIsometryEquiv.symm_apply_apply]
    have hu₀n : ‖u₀‖ = ‖w₀‖ := by rw [← hιn, hιu₀]
    refine ⟨⟨‖w₀‖⁻¹ • u₀, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, hu₀n, inv_mul_cancel₀ hn.ne']
    · change ℓ 0 • e + Real.sqrt (1 - ℓ 0 ^ 2) • ι (‖w₀‖⁻¹ • u₀) = (y : EuclideanSpace ℝ (Fin 4))
      rw [hℓ0, hsq, hιsmul, hιu₀, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, hw₀]
      abel

end Collar

section Reducible

/-- **A separated closed set has a reducible complement.**  Let `K` be a closed subset of the
3-sphere, `h` a homeomorphism of the 3-sphere, `v` a vector and `c` a number such that `h K`
misses the round sphere `⟪v, y⟫ = c` and has points on both sides of it.  Then the complement of
`K` is not irreducible: the inverse image of the round sphere is a bicollared 2-sphere in the
complement of `K`, and a ball bounded by it would contain one of its two sides, and with it a
point of `K`. -/
theorem not_isIrreducible_compl_of_inner_lt_of_lt_inner
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsClosed K)
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : EuclideanSpace ℝ (Fin 4)) (c : ℝ)
    (hlo : ∃ x ∈ K, inner ℝ v (h x : EuclideanSpace ℝ (Fin 4)) < c)
    (hhi : ∃ x ∈ K, c < inner ℝ v (h x : EuclideanSpace ℝ (Fin 4)))
    (hne : ∀ x ∈ K, inner ℝ v (h x : EuclideanSpace ℝ (Fin 4)) ≠ c) :
    ¬ Manifold3.IsIrreducible ↥Kᶜ := by
  intro hirr
  obtain ⟨x₁, hx₁K, hx₁⟩ := hlo
  obtain ⟨x₂, hx₂K, hx₂⟩ := hhi
  -- normalise the vector
  have hvn : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      |inner ℝ v (y : EuclideanSpace ℝ (Fin 4))| ≤ ‖v‖ := fun y => by
    have := abs_real_inner_le_norm v (y : EuclideanSpace ℝ (Fin 4))
    rwa [mem_sphere_zero_iff_norm.1 y.2, mul_one] at this
  have hc1 : -‖v‖ < c := lt_of_le_of_lt (abs_le.1 (hvn (h x₁))).1 hx₁
  have hc2 : c < ‖v‖ := lt_of_lt_of_le hx₂ (abs_le.1 (hvn (h x₂))).2
  have hv : 0 < ‖v‖ := by linarith
  set e : EuclideanSpace ℝ (Fin 4) := ‖v‖⁻¹ • v with he
  set a : ℝ := c / ‖v‖ with ha
  have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne']
  have hin : ∀ y : EuclideanSpace ℝ (Fin 4), inner ℝ e y = inner ℝ v y / ‖v‖ := fun y => by
    rw [he, inner_smul_left, conj_trivial, inv_mul_eq_div]
  have haa : |a| < 1 := by
    rw [ha, abs_div, abs_of_pos hv, div_lt_one hv, abs_lt]
    exact ⟨hc1, hc2⟩
  let g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun y =>
    inner ℝ e (h y : EuclideanSpace ℝ (Fin 4))
  have hgc : Continuous g :=
    (continuous_const.inner continuous_subtype_val).comp h.continuous
  have hg : ∀ y, g y = inner ℝ v (h y : EuclideanSpace ℝ (Fin 4)) / ‖v‖ := fun y => hin _
  have hg1 : g x₁ < a := by rw [hg, ha]; exact div_lt_div_of_pos_right hx₁ hv
  have hg2 : a < g x₂ := by rw [hg, ha]; exact div_lt_div_of_pos_right hx₂ hv
  have hgK : ∀ x ∈ K, g x ≠ a := fun x hx hgx => by
    rw [hg, ha, div_left_inj' hv.ne'] at hgx
    exact hne x hx hgx
  -- the distance of the levels of `K` from the level `a`
  have hKc : IsCompact K := hK.isCompact
  obtain ⟨x₀, hx₀K, hx₀⟩ := hKc.exists_isMinOn ⟨x₁, hx₁K⟩
    (continuous_abs.comp (hgc.sub continuous_const)).continuousOn
  have hδ : 0 < |g x₀ - a| := abs_pos.2 (sub_ne_zero.2 (hgK x₀ hx₀K))
  have hδK : ∀ x ∈ K, |g x₀ - a| ≤ |g x - a| := fun x hx => isMinOn_iff.1 hx₀ x hx
  -- the bicollared sphere
  obtain ⟨b, hbc, hbinj, hbδ, hb0, hbsurj⟩ := exists_collar_setOf_inner_eq hen haa hδ
  have hbK : ∀ p, h.symm (b p) ∈ Kᶜ := fun p hp => by
    have h1 := hδK _ hp
    have h2 : g (h.symm (b p)) = inner ℝ e (b p : EuclideanSpace ℝ (Fin 4)) := by
      change inner ℝ e (h (h.symm (b p)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [h.apply_symm_apply]
    rw [h2] at h1
    exact absurd (hbδ p) (not_lt.2 h1)
  let c₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ↥Kᶜ := fun p => ⟨h.symm (b p), hbK p⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hemb : IsOpenEmbedding fun p => (c₀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold3.isOpenEmbedding_of_continuous_of_injective (F := EuclideanSpace ℝ (Fin 3)) rfl
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (h.symm.continuous.comp hbc) (h.symm.injective.comp hbinj)
  have hc₀ : IsOpenEmbedding c₀ :=
    IsOpenEmbedding.of_comp _ hK.isOpen_compl.isOpenEmbedding_subtypeVal hemb
  obtain ⟨f, hf, hfo, hfS⟩ := hirr c₀ hc₀
  have hfc : Continuous f := hf.continuous
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  -- the open ball, the sphere and the closed ball, in the 3-sphere
  set U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.val '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) with hU
  set T : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.val '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}) with hT
  have hUo : IsOpen U := hK.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ hfo
  have hUK : ∀ y ∈ U, y ∉ K := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hR : IsClosed (U ∪ T) := by
    rw [hU, hT, ← image_union, ← Manifold3.range_eq_image_union_image, ← range_comp]
    exact (isCompact_range (continuous_subtype_val.comp hfc)).isClosed
  have hUT : Disjoint U T := by
    rw [hU, hT, Set.disjoint_image_iff Subtype.val_injective,
      Set.disjoint_image_iff hf.injective, Set.disjoint_left]
    intro x hx hx'
    exact (ne_of_lt hx) hx'
  have hTg : T = {y | g y = a} := by
    rw [hT, hfS]
    ext y
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      change inner ℝ e (h (h.symm (b (u, 0))) : EuclideanSpace ℝ (Fin 4)) = a
      rw [h.apply_symm_apply]
      exact hb0 u
    · intro hy
      obtain ⟨u, hu⟩ := hbsurj (h y) hy
      refine ⟨c₀ (u, 0), ⟨u, rfl⟩, ?_⟩
      change h.symm (b (u, 0)) = y
      rw [hu, h.symm_apply_apply]
  have hUne : U.Nonempty := ⟨_, ⟨f ⟨0, by simp⟩, ⟨⟨0, by simp⟩, by simp, rfl⟩, rfl⟩⟩
  -- each side of the sphere is connected and contains a point of `K`, so it misses the ball
  have side : ∀ V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsPreconnected V →
      (∀ y ∈ V, g y ≠ a) → (∃ x ∈ K, x ∈ V) → Disjoint V U := by
    intro V hV hVa ⟨x, hxK, hxV⟩
    have hsub : V ⊆ U ∪ (U ∪ T)ᶜ := by
      intro y hy
      by_cases hyU : y ∈ U
      · exact Or.inl hyU
      · refine Or.inr fun hyR => ?_
        rcases hyR with hyU' | hyT
        · exact hyU hyU'
        · rw [hTg] at hyT
          exact hVa y hy hyT
    rcases hV.subset_or_subset hUo hR.isOpen_compl
      (Set.disjoint_left.2 fun y hy hy' => hy' (Or.inl hy)) hsub with h1 | h1
    · exact absurd hxK (hUK x (h1 hxV))
    · exact Set.disjoint_left.2 fun y hy hyU => h1 hy (Or.inl hyU)
  have hlow : IsPreconnected {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | g y < a} := by
    have h1 := isPreconnected_setOf_inner_lt hen (abs_lt.1 haa).1 (abs_lt.1 haa).2.le
    have h2 : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | g y < a} =
        h.symm '' {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inner ℝ e (z : EuclideanSpace ℝ (Fin 4)) < a} := by
      ext y
      constructor
      · intro hy
        exact ⟨h y, hy, h.symm_apply_apply y⟩
      · rintro ⟨z, hz, rfl⟩
        change inner ℝ e (h (h.symm z) : EuclideanSpace ℝ (Fin 4)) < a
        rw [h.apply_symm_apply]
        exact hz
    rw [h2]
    exact h1.image _ h.symm.continuous.continuousOn
  have hupp : IsPreconnected {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | a < g y} := by
    have hen' : ‖-e‖ = 1 := by rw [norm_neg, hen]
    have h1 := isPreconnected_setOf_inner_lt hen' (a := -a) (by linarith [(abs_lt.1 haa).2])
      (by linarith [(abs_lt.1 haa).1])
    have h2 : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | a < g y} =
        h.symm '' {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inner ℝ (-e) (z : EuclideanSpace ℝ (Fin 4)) < -a} := by
      ext y
      constructor
      · intro hy
        refine ⟨h y, ?_, h.symm_apply_apply y⟩
        change inner ℝ (-e) (h y : EuclideanSpace ℝ (Fin 4)) < -a
        rw [inner_neg_left]
        exact neg_lt_neg hy
      · rintro ⟨z, hz, rfl⟩
        change a < inner ℝ e (h (h.symm z) : EuclideanSpace ℝ (Fin 4))
        rw [h.apply_symm_apply]
        have hz' : inner ℝ (-e) (z : EuclideanSpace ℝ (Fin 4)) < -a := hz
        rw [inner_neg_left] at hz'
        exact neg_lt_neg_iff.1 hz'
    rw [h2]
    exact h1.image _ h.symm.continuous.continuousOn
  have hd1 := side _ hlow (fun y hy => ne_of_lt hy) ⟨x₁, hx₁K, hg1⟩
  have hd2 := side _ hupp (fun y hy => ne_of_gt hy) ⟨x₂, hx₂K, hg2⟩
  obtain ⟨y, hyU⟩ := hUne
  rcases lt_trichotomy (g y) a with hy | hy | hy
  · exact Set.disjoint_left.1 hd1 hy hyU
  · exact Set.disjoint_left.1 hUT hyU (by rw [hTg]; exact hy)
  · exact Set.disjoint_left.1 hd2 hy hyU

end Reducible

namespace Link

variable {n : ℕ}

/-- **The complement of a split link is reducible.**  If a sphere separates some components of a
link of the 3-sphere from the others, then the complement of the link is not irreducible. -/
theorem not_isIrreducible_complement_of_isSplitOn
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (hL : L.IsSplitOn univ) :
    ¬ Manifold3.IsIrreducible ↥L.complement := by
  obtain ⟨h, v, c, a, ⟨i, -, hia⟩, ⟨j, -, hja⟩, h1, h2⟩ := hL
  refine not_isIrreducible_compl_of_inner_lt_of_lt_inner L.isClosed_carrier h v c
    ⟨L i 0, mem_iUnion.2 ⟨i, mem_range_self 0⟩, h1 i ⟨mem_univ _, hia⟩ 0⟩
    ⟨L j 0, mem_iUnion.2 ⟨j, mem_range_self 0⟩, h2 j ⟨mem_univ _, hja⟩ 0⟩ ?_
  rintro x hx
  obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
  by_cases hk : k ∈ a
  · exact ne_of_lt (h1 k ⟨mem_univ _, hk⟩ t)
  · exact ne_of_gt (h2 k ⟨mem_univ _, hk⟩ t)

/-- **Hyperbolic links are non-split.**  A link of the 3-sphere whose complement carries a
complete hyperbolic structure is non-split: its complement is irreducible. -/
theorem not_isSplitOn_univ_of_completeStructure
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (S : Hyperbolic.CompleteStructure ↥L.complement) : ¬ L.IsSplitOn univ :=
  fun hL => L.not_isIrreducible_complement_of_isSplitOn hL S.isIrreducible

end Link

/-- **The Borromean rings are non-split**: their complement is a complete hyperbolic
3-manifold, so it is irreducible, while the complement of a split link is not. -/
theorem not_isSplitOn_univ_borromeanRings : ¬ borromeanRings.IsSplitOn univ := by
  obtain ⟨S, -⟩ := exists_completeStructure_complement_borromeanRings_volume_eq
  exact borromeanRings.not_isSplitOn_univ_of_completeStructure S

end Knot
