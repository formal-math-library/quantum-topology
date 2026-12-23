/-
The normal push of a compact surface with edge is injective for small parameters.
-/
import Canon.Lemmas.Knot.SeifertCollar
import Mathlib.Topology.Separation.Hausdorff

/-!
# The normal push of a compact surface with edge

Let `F` be a compact surface of `ℝ³` with boundary curve `C` and `ν` a smooth field that is a unit
normal along `F`.  The map `(p, a) ↦ p + a ν(p)` is one-to-one on `F × [-η, η]` for some `η > 0`,
boundary points included.

## Main results

* `Knot.exists_chart_flat_orthogonal`: a chart at a point of the surface that flattens it, with
  the field orthogonal to the plane;
* `Knot.exists_pos_injOn_normalPush`: the injectivity.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- At every point of a surface with edge there is a chart that carries the surface into the plane
`y₀ = 0` and in which the field is orthogonal to this plane at the point. -/
theorem exists_chart_flat_orthogonal (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hperp : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) ∧ p ∈ φ.source ∧
      (∀ q ∈ φ.source, q ∈ F → φ q 0 = 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
        inner ℝ (ν p) (fderiv ℝ φ.symm (φ p) v) = 0 := by
  by_cases hpC : p ∈ C
  · obtain ⟨φ, hφ, hpφ, hF, hC⟩ := hedge p hpC
    have f1 : ∀ q ∈ φ.source, q ∈ F → φ q 0 = 0 := fun q hq hqF => by
      have h : φ q ∈ φ '' (φ.source ∩ F) := mem_image_of_mem _ ⟨hq, hqF⟩
      rw [hF] at h
      exact h.2.1
    refine ⟨φ, hφ, hpφ, f1, fun v hv => ?_⟩
    have hp1 : φ p 1 = 0 := by
      have h : φ p ∈ φ '' (φ.source ∩ C) := mem_image_of_mem _ ⟨hpφ, hpC⟩
      rw [hC] at h
      exact h.2.2
    have key : ∀ u : EuclideanSpace ℝ (Fin 3), u 0 = 0 → 0 ≤ u 1 →
        inner ℝ (ν p) (fderiv ℝ φ.symm (φ p) u) = 0 := by
      intro u hu hu1
      obtain ⟨γ, δ, hδ, hγF, hγ0, hγd⟩ := exists_curve_of_chart hφ hF hpφ (v := u) fun s hs => by
        refine ⟨?_, ?_⟩
        · simp [f1 p hpφ hp, hu]
        · simpa [hp1] using mul_nonneg hs hu1
      have h := hperp γ _ hγF hγd
      rw [hγ0, inner_smul_right] at h
      exact (mul_eq_zero.1 h).resolve_left hδ.ne'
    rcases le_total 0 (v 1) with h | h
    · exact key v hv h
    · have := key (-v) (by simp [hv]) (by simpa using h)
      simpa using this
  · obtain ⟨φ, hφ, hpφ, hF⟩ := hint p ⟨hp, hpC⟩
    have f1 : ∀ q ∈ φ.source, q ∈ F → φ q 0 = 0 := fun q hq hqF => chart_mem_of_mem hF hq hqF
    refine ⟨φ, hφ, hpφ, f1, fun v hv => ?_⟩
    obtain ⟨γ, δ, hδ, hγF, hγ0, hγd⟩ := exists_curve_of_chart hφ hF hpφ (v := v) fun s _ => by
      show (φ p + s • v) 0 = 0
      simp [f1 p hpφ hp, hv]
    have h := hperp γ _ hγF hγd
    rw [hγ0, inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left hδ.ne'

/-- **The normal push is one-to-one for small parameters**, boundary points included. -/
theorem exists_pos_injOn_normalPush (hF : IsCompact F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (hperp : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0) :
    ∃ η > 0, InjOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.1 + q.2 • ν q.1)
      (F ×ˢ Icc (-η) η) := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  set f : F × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => (q.1 : EuclideanSpace ℝ (Fin 3)) + q.2 • ν q.1
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_snd.smul (hν.continuous.comp (continuous_subtype_val.comp continuous_fst)))
  have hloc : ∀ x ∈ (univ : Set F) ×ˢ ({0} : Set ℝ), ∃ u ∈ 𝓝 x, InjOn f u := by
    rintro ⟨p, a⟩ ⟨-, ha⟩
    obtain rfl : a = 0 := ha
    obtain ⟨φ, hφ, hpφ, f1, hperp'⟩ := exists_chart_flat_orthogonal hint hedge hperp p.2
    obtain ⟨e, hes, he⟩ := exists_openPartialHomeomorph_normalChart hφ hν hpφ (f1 p hpφ p.2)
      (fun h0 => by simpa [h0] using hunit p p.2) hperp'
    set κ : F × ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun q => φ q.1 + q.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    set u : Set (F × ℝ) := {q | (q.1 : EuclideanSpace ℝ (Fin 3)) ∈ φ.source}
    have hu : IsOpen u := φ.open_source.preimage (continuous_subtype_val.comp continuous_fst)
    have hκc : ContinuousAt κ (p, 0) :=
      ((φ.continuousAt hpφ).comp (f := fun q : F × ℝ => (q.1 : EuclideanSpace ℝ (Fin 3)))
        (continuous_subtype_val.comp continuous_fst).continuousAt).add
        (continuous_snd.smul continuous_const).continuousAt
    have hκp : κ (p, 0) ∈ e.source := by simpa [κ] using hes
    refine ⟨u ∩ κ ⁻¹' e.source,
      Filter.inter_mem (hu.mem_nhds hpφ) (hκc (e.open_source.mem_nhds hκp)), ?_⟩
    rintro q ⟨hq, hqe⟩ q' ⟨hq', hqe'⟩ h
    have hval : ∀ z : F × ℝ, (z.1 : EuclideanSpace ℝ (Fin 3)) ∈ φ.source → e (κ z) = f z := by
      intro z hz
      have hz0 := f1 _ hz z.1.2
      have h1 : flatProj (κ z) = φ z.1 := flatProj_add_smul hz0 z.2
      have h2 : κ z 0 = z.2 := by simp [κ, hz0]
      rw [he, normalChart, h1, h2, φ.left_inv hz]
    rw [← hval q hq, ← hval q' hq'] at h
    have h1 : κ q = κ q' := e.injOn hqe hqe' h
    have h2 : q.2 = q'.2 := by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h1
      simpa [κ, f1 _ hq q.1.2, f1 _ hq' q'.1.2] using this
    have h3 : φ q.1 = φ q'.1 := by
      have h4 : φ q.1 + q.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
          φ q'.1 + q'.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := h1
      rw [h2] at h4
      exact add_right_cancel h4
    exact Prod.ext (Subtype.ext (φ.injOn hq hq' h3)) h2
  have hinj : InjOn f ((univ : Set F) ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨p, a⟩ ⟨-, ha⟩ ⟨q, b⟩ ⟨-, hb⟩ h
    obtain rfl : a = 0 := ha
    obtain rfl : b = 0 := hb
    simp only [f, zero_smul, add_zero] at h
    rw [Subtype.ext h]
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet (isCompact_univ.prod isCompact_singleton)
    (fun x _ => hf.continuousAt) hloc
  obtain ⟨U, hU, hsU, hUt⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨A, B, hA, hB, hsA, h0B, hABU⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hsU
  obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB 0 (h0B rfl)
  refine ⟨η / 2, half_pos hη, ?_⟩
  rintro ⟨p, a⟩ ⟨hp, ha⟩ ⟨q, b⟩ ⟨hq, hb⟩ h
  have hmem : ∀ (z : F) (c : ℝ), c ∈ Icc (-(η / 2)) (η / 2) → ((z, c) : F × ℝ) ∈ t := fun z c hc =>
    hUt (hABU ⟨hsA (mem_univ z), hηB (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hc.1, hc.2])⟩)
  have := htinj (hmem ⟨p, hp⟩ a ha) (hmem ⟨q, hq⟩ b hb) h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
  exact Prod.ext this.1 this.2

end Knot
