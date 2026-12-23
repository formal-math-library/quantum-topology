/-
Outward vector fields are deformed to fields that run straight out of the ends.
-/
import Canon.Lemmas.Links3.Manifold3.AngularEnd
import Canon.Lemmas.Links3.Manifold3.EndHeights
import Canon.Lemmas.Links3.Manifold3.EndLine
import Canon.Lemmas.Links3.Manifold3.PushedField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Straightening of outward vector fields

On a 3-manifold with torus ends every outward vector field is deformed, through outward vector
fields, to one that is the coordinate direction of the ends near infinity.

## Main result

* `Published3.TorusEndedManifold.exists_straight`: the deformation.
-/

open Set Filter Topology Manifold
open scoped ContDiff

namespace Published3.TorusEndedManifold

universe u v

variable {ι : Type v} {M : TorusEndedManifold.{u} ι} {v : ∀ x : M.carrier, TangentSpace (𝓡 3) x}

/-- **Every outward field is straightened** by a deformation through outward fields. -/
theorem exists_straight (h : M.IsOutwardField v) : ∃ v' : ∀ x : M.carrier, TangentSpace (𝓡 3) x,
    (∃ c : ℝ, ∀ i p, c ≤ p.2 → v' (M.torusEnd i p) = M.endDirection i p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, M.IsOutwardField fun x => (1 - s) • v x + s • v' x := by
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.1 h.eventually_torusEnd
  set c := max c₀ 0 with hc
  let ρ : ℝ → ℝ := fun t => Real.smoothTransition (t - c)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hρ0 {t : ℝ} (ht : t ≤ c) : ρ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hρ1 {t : ℝ} (ht : c + 1 ≤ t) : ρ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hval (y : M.carrier) : ∃ V : EuclideanSpace ℝ (Fin 3),
      (∀ i p, M.torusEnd i p = y →
        V = (1 - ρ p.2) • v (M.torusEnd i p) + ρ p.2 • M.endDirection i p) ∧
      ((∀ i p, M.torusEnd i p ≠ y) → V = v y) := by
    by_cases hy : ∃ i p, M.torusEnd i p = y
    · obtain ⟨i, p, rfl⟩ := hy
      refine ⟨(1 - ρ p.2) • v (M.torusEnd i p) + ρ p.2 • M.endDirection i p, fun j q hq => ?_,
        fun h => absurd rfl (h i p)⟩
      obtain ⟨rfl, rfl⟩ := M.injective_torusEnd j i q p hq
      rfl
    · push Not at hy
      exact ⟨v y, fun i p hp => absurd hp (hy i p), fun _ => rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : ∀ x : M.carrier, TangentSpace (𝓡 3) x, ∀ y,
      (∀ i p, M.torusEnd i p = y →
        v' y = (1 - ρ p.2) • v (M.torusEnd i p) + ρ p.2 • M.endDirection i p) ∧
      ((∀ i p, M.torusEnd i p ≠ y) → v' y = v y) := ⟨_, fun y => (hval y).choose_spec⟩
  have h1' (i : ι) (p : (Circle × Circle) × ℝ) : v' (M.torusEnd i p) =
      (1 - ρ p.2) • v (M.torusEnd i p) + ρ p.2 • M.endDirection i p := (hv' _).1 i p rfl
  have hsmooth : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v' x⟩ : TangentBundle (𝓡 3) M.carrier) := by
    intro y
    by_cases hy : ∃ i p, M.torusEnd i p = y
    · obtain ⟨i, p, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := exists_angular p
      have he := M.isLocalDiffeomorph_angular i
      have hi : ∀ᶠ q in 𝓝 z, (he z).localInverse (M.angular i q) = q :=
        (he z).localInverse_eventuallyEq_left
      obtain ⟨E, hE, hE'⟩ : ∃ E : ∀ w : M.carrier, TangentSpace (𝓡 3) w,
          ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun w => (⟨w, E w⟩ : TangentBundle (𝓡 3) M.carrier))
            (M.angular i z) ∧ ∀ᶠ q in 𝓝 z, E (M.angular i q) =
              mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (M.angular i) q (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by
        have h3 := hi.mono fun q hq => congrArg (fun x => (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3)
          (M.angular i) x (((0, 0), 1) : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3))) hq
        exact ⟨fun w => mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) (M.angular i) ((he z).localInverse w)
          (((0, 0), 1) : (ℝ × ℝ) × ℝ), contMDiffAt_of_push he (V := fun _ =>
            (((0, 0), 1) : (ℝ × ℝ) × ℝ)) (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) h3,
          h3⟩
      have hr : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun w => ρ ((he z).localInverse w).2)
          (M.angular i z) :=
        (hρ.comp contDiff_snd).contMDiff.contMDiffAt.comp _ (he z).localInverse_contMDiffAt
      refine (((contMDiffAt_const (c := (1 : ℝ))).sub hr).smul_section (h.contMDiff _)).add_section
        (hr.smul_section hE) |>.congr_of_eventuallyEq ?_
      rw [EventuallyEq, ← he.isLocalHomeomorph.map_nhds_eq z, eventually_map]
      filter_upwards [hi, hE'] with q hq hq'
      congr 1
      change v' (M.angular i q) = (1 - ρ ((he z).localInverse (M.angular i q)).2) •
        v (M.angular i q) + ρ ((he z).localInverse (M.angular i q)).2 • E (M.angular i q)
      rw [hq, hq', ← endDirection_angular]
      exact h1' i _
    · have := M.finite_ends
      have hC : IsClosed (⋃ i, M.torusEnd i '' {p | c ≤ p.2}) :=
        isClosed_iUnion_of_finite fun i => M.isClosed_image_height i (le_max_right _ _)
      refine (h.contMDiff y).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds fun h => by
        obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
        exact hy ⟨i, p, hp⟩] with x hx
      congr 1
      by_cases hx' : ∃ i p, M.torusEnd i p = x
      · obtain ⟨i, p, rfl⟩ := hx'
        have hp : p.2 ≤ c := (not_le.1 fun hp => hx (mem_iUnion.2 ⟨i, p, hp, rfl⟩)).le
        rw [h1', hρ0 hp, sub_zero, one_smul, zero_smul, add_zero]
      · push Not at hx'
        exact (hv' x).2 hx'
  have hpos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : ι) (p : (Circle × Circle) × ℝ) (hp : c ≤ p.2) :
      ∃ w : TangentSpace (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) p, 0 < w.2 ∧
        mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (M.torusEnd i) p w =
          (1 - s) • v (M.torusEnd i p) + s • v' (M.torusEnd i p) := by
    obtain ⟨w, hw, hw'⟩ := hc₀ p.2 ((le_max_left _ _).trans hp) i p.1
    have h3 : 0 ≤ s * ρ p.2 := mul_nonneg hs.1 (Real.smoothTransition.nonneg _)
    have h4 : s * ρ p.2 ≤ 1 := mul_le_one₀ hs.2 (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
    refine ⟨(1 - s * ρ p.2) • w + (s * ρ p.2) • up p, ?_, ?_⟩
    · change 0 < (1 - s * ρ p.2) * w.2 + s * ρ p.2 * 1
      rcases h4.eq_or_lt with h5 | h5
      · rw [h5]
        norm_num
      · have := mul_pos (sub_pos.2 h5) hw
        linarith
    · rw [h1', endDirection, mfderiv_line, map_add, map_smul, map_smul, hw']
      module
  refine ⟨v', ⟨c + 1, fun i p hp => ?_⟩, fun s hs => ⟨?_, fun x => ?_,
    (eventually_ge_atTop c).mono fun t ht i q => hpos hs i (q, t) ht⟩⟩
  · rw [h1', hρ1 hp, sub_self, zero_smul, one_smul, zero_add]
  · exact (h.contMDiff.const_smul_section (a := 1 - s)).add_section
      (hsmooth.const_smul_section (a := s))
  · by_cases hx : ∃ i p, M.torusEnd i p = x ∧ c ≤ p.2
    · obtain ⟨i, p, rfl, hp⟩ := hx
      obtain ⟨w, hw, hw'⟩ := hpos hs i p hp
      rw [← hw']
      intro h0
      have h3 := ((M.isLocalDiffeomorph_torusEnd i p).mfderivToContinuousLinearEquiv
        (by simp)).injective (h0.trans (map_zero _).symm)
      rw [h3] at hw
      exact lt_irrefl _ hw
    · push Not at hx
      have h3 : v' x = v x := by
        by_cases hx' : ∃ i p, M.torusEnd i p = x
        · obtain ⟨i, p, rfl⟩ := hx'
          rw [h1', hρ0 (hx i p rfl).le, sub_zero, one_smul, zero_smul, add_zero]
        · push Not at hx'
          exact (hv' x).2 hx'
      rw [h3, ← add_smul, sub_add_cancel, one_smul]
      exact h.ne_zero x

end Published3.TorusEndedManifold
