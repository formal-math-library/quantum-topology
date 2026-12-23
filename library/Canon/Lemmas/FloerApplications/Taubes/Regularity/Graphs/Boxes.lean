/-
Small coordinates for a punctured holomorphic curve, with uniform bounds.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.EndBoxes
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Small coordinates with uniform bounds

A punctured holomorphic curve is not compact, and it has critical points.  Still each of its regular
points lies in a coordinate of the surface in which all bounds are the same.

## Main definitions

* `FarFloer.Taubes.HasBox ι v j Z B K δ z`: the point `z` has such a coordinate.

## Main results

* `FarFloer.Taubes.exists_hasBox`: uniform bounds exist.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {N n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}
  {j : v.Domain → EuclideanSpace ℝ (Fin n)} {Z : Finset v.Domain} {B : Set v.Domain}

variable (ι v j Z B) in
/-- The curve has a small coordinate near `z`, with all bounds `K`.  Either its derivative is not
small and the translates of the curve are nearly the curve, or `z` is near a critical point and not
in `B`. -/
def HasBox (K δ : ℝ) (z : v.Domain) : Prop :=
  ∃ (κ : ℂ → v.Domain) (l : ℝ), IsSurfaceBox j Z K z κ ∧ IsCurveBox ι v K l κ ∧
    (1 ≤ K * l ∧ HasShift ι v K (heightWeight v δ z) κ ∨
      z ∉ B ∧ ∃ x ∈ v.interior \ immersedPart v, 1 ≤ K * heightWeight v δ z ∧
        ∀ η D, 0 ≤ η → IsRelativelySmall ι v η D → ‖D z - D x‖ ≤ K * η * l)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem heightWeight_anti {δ δ' : ℝ} (h : δ ≤ δ') (z : v.Domain) :
    heightWeight v δ' z ≤ heightWeight v δ z :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg h) (abs_nonneg (v.map z).1))

omit [IsManifold (𝓡 3) ∞ M] in
theorem HasBox.mono {K K' δ δ' : ℝ} {z : v.Domain} (h : HasBox ι v j Z B K δ z) (hK : K ≤ K')
    (hK0 : 0 ≤ K) (hδ : δ' ≤ δ) : HasBox ι v j Z B K' δ' z := by
  obtain ⟨κ, l, h1, h2, h3⟩ := h
  have hW := heightWeight_anti hδ z
  have hW0 : 0 ≤ heightWeight v δ z := (Real.exp_pos _).le
  have hl := h2.pos
  refine ⟨κ, l, h1.mono hK, h2.mono hK, h3.imp (fun h => ⟨h.1.trans (by gcongr),
    h.2.mono hK hK0 hW hW0⟩) fun ⟨hB, x, hx, h4, h5⟩ => ⟨hB, x, hx, h4.trans (by
      gcongr; exact hK0.trans hK), fun η D hη hD => (h5 η D hη hD).trans (by gcongr)⟩⟩

variable [CompactSpace M] [T2Space M]
  (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
  (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hα : IsContactForm o α)
  (hn : IsNondegenerateReeb α) (hv : v.IsCurve α J.1) (hj : IsClosedEmbedding j)
  (hj' : ∀ p : v.Domain,
    (fun q : ℂ × ℂ => j ((chartAt ℂ p).symm q.1) - j ((chartAt ℂ p).symm q.2)) =Θ[
      𝓝 (chartAt ℂ p p, chartAt ℂ p p)] fun q => q.1 - q.2)
  (hZ : (Z : Set v.Domain) = (immersedPart v)ᶜ) (hB : IsClosed B) (hB' : B ⊆ immersedPart v)
include hι hι1 hι2 hα hn hv hj hj' hZ hB hB'

/-- Small coordinates near a point. -/
theorem exists_eventually_hasBox (p : v.Domain) : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
    ∀ᶠ z in 𝓝 p, z ∈ immersedPart v → HasBox ι v j Z B K δ z := by
  have hT2 : T2Space v.Domain := hv.2.1
  have hman : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have hZ' (z : v.Domain) : z ∈ Z ↔ z ∉ immersedPart v := by
    rw [← mem_compl_iff, ← hZ, SetLike.mem_coe]
  obtain ⟨R₁, hR₁, h1⟩ := exists_isSurfaceBox (Z := Z) hj (hj' p)
  by_cases hp : p ∈ v.interior
  · obtain ⟨R₂, hR₂, h2⟩ := exists_isCurveBox hι hι2 hα hv hp
    set E := Real.exp (|(v.map p).1| + 1)
    have hW : ∀ᶠ z in 𝓝 p, 1 ≤ E * heightWeight v 1 z := by
      have h3 := (hv.2.2.2.2.1.contMDiffAt (isOpen_punctured.mem_nhds hp)).continuousAt.fst.abs
      filter_upwards [h3.eventually_lt_const (lt_add_one _)] with z hz
      rw [heightWeight, ← Real.exp_add, Real.one_le_exp_iff]
      linarith
    by_cases hpi : p ∈ immersedPart v
    · set r := min R₁ R₂ / 2
      have hr : 0 < r := by positivity
      set y := chartAt ℂ p p - r
      have hy : ‖chartAt ℂ p p - y‖ = r := by simp [y, abs_of_pos hr]
      have hy0 : chartAt ℂ p p ≠ y := fun h => by simp [h] at hy; exact hr.not_ge hy.ge
      obtain ⟨K₁, h1⟩ := h1 y (hy.trans_lt ((half_lt_self (lt_min hR₁ hR₂)).trans_le
        (min_le_left _ _))) (iff_of_false (by simp [hZ', hpi]) hy0)
      obtain ⟨K₂, m, h2⟩ := h2 y (hy.trans_lt ((half_lt_self (lt_min hR₁ hR₂)).trans_le
        (min_le_right _ _))) (.inl hpi)
      have h3 : ∀ᶠ z in 𝓝 p, r / 2 < ‖chartAt ℂ p z - y‖ :=
        (((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).sub_const y).norm.eventually_const_lt
          (by rw [hy]; exact half_lt_self hr)
      have hE : 0 < E := Real.exp_pos _
      refine ⟨max (max K₁ K₂) (max ((2 / r) ^ (m + 1)) E), 1, hE.le.trans ((le_max_right _ _).trans
        (le_max_right _ _)), one_pos, ?_⟩
      filter_upwards [h1, h2, h3, hW] with z h1 h2 h3 hW hz
      obtain ⟨h4, h5⟩ := h1 (by simp [hZ', hz])
      refine ⟨_, _, h5.mono ((le_max_left _ _).trans (le_max_left _ _)),
        (h2 h4).1.mono ((le_max_right _ _).trans (le_max_left _ _)), .inl ⟨?_, fun c _ => ?_⟩⟩
      · calc (1 : ℝ) = (2 / r) ^ (m + 1) * (r / 2) ^ (m + 1) := by
              rw [← mul_pow, div_mul_div_cancel₀ hr.ne', div_self two_ne_zero, one_pow]
          _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
      · have hW0 : 0 < heightWeight v 1 z := Real.exp_pos _
        have h6 : |c| ≤ max (max K₁ K₂) (max ((2 / r) ^ (m + 1)) E) * heightWeight v 1 z * |c| := by
          refine le_mul_of_one_le_left (abs_nonneg c) (hW.trans ?_)
          gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)
        refine ⟨0, ?_, ?_, ?_⟩
        · rw [norm_zero]
          positivity
        · rw [add_sub_cancel_left]
          simpa [Prod.norm_def] using h6
        · rw [sub_self, norm_zero]
          exact (abs_nonneg c).trans h6
    · obtain ⟨K₁, h1⟩ := h1 (chartAt ℂ p p) (by simpa using hR₁)
        (iff_of_true (by simp [hZ', hpi]) rfl)
      obtain ⟨K₂, m, h2⟩ := h2 (chartAt ℂ p p) (by simpa using hR₂) (.inr rfl)
      have h3 : ∀ᶠ z in 𝓝 p, z ∉ B := hB.isOpen_compl.eventually_mem fun h => hpi (hB' h)
      have hE : 0 < E := Real.exp_pos _
      refine ⟨max (max K₁ K₂) E, 1, hE.le.trans (le_max_right _ _), one_pos, ?_⟩
      filter_upwards [h1, h2, h3, hW] with z h1 h2 h3 hW hz
      obtain ⟨h4, h5⟩ := h1 (by simp [hZ', hz])
      have hW0 : 0 < heightWeight v 1 z := Real.exp_pos _
      refine ⟨_, _, h5.mono ((le_max_left _ _).trans (le_max_left _ _)),
        (h2 h4).1.mono ((le_max_right _ _).trans (le_max_left _ _)), .inr ⟨h3, p, ⟨hp, hpi⟩,
          hW.trans (by gcongr; exact le_max_right _ _), fun η D hη hD =>
            ((h2 h4).2 rfl η D hη hD).trans ?_⟩⟩
      gcongr
      exact (le_max_right _ _).trans (le_max_left _ _)
  · obtain ⟨K₁, h1⟩ := h1 (chartAt ℂ p p) (by simpa using hR₁)
      (iff_of_true (by simp [hZ', immersedPart, hp]) rfl)
    obtain ⟨K₂, δ, hδ, h2⟩ := exists_isCurveBox_end hι hι1 hι2 hα hn hv (not_not.1 hp)
    rw [eventually_nhdsWithin_iff] at h2
    refine ⟨max (max K₁ K₂) 1, δ, zero_le_one.trans (le_max_right _ _), hδ, ?_⟩
    filter_upwards [h1, h2] with z h1 h2 hz
    obtain ⟨h4, h5⟩ := h1 (by simp [hZ', hz])
    obtain ⟨h6, h7⟩ := h2 (fun h => hp (h ▸ hz.1)) _ rfl
    have hK₂ : 0 ≤ K₂ := by simpa using (norm_nonneg _).trans h6.norm_fderiv_le
    exact ⟨_, _, h5.mono ((le_max_left _ _).trans (le_max_left _ _)),
      h6.mono ((le_max_right _ _).trans (le_max_left _ _)), .inl ⟨by simp,
        h7.mono ((le_max_right _ _).trans (le_max_left _ _)) hK₂ le_rfl (Real.exp_pos _).le⟩⟩

/-- **Small coordinates exist with uniform bounds.** -/
theorem exists_hasBox : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
    ∀ z ∈ immersedPart v, HasBox ι v j Z B K δ z := by
  have hcpt : CompactSpace v.Domain := hv.1
  have h : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ z ∈ (univ : Set v.Domain), z ∈ immersedPart v →
      HasBox ι v j Z B K δ z := by
    refine isCompact_univ.induction_on (p := fun s => ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ z ∈ s,
      z ∈ immersedPart v → HasBox ι v j Z B K δ z) ⟨0, 1, le_rfl, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨K, δ, hK, hδ, h⟩
      exact ⟨K, δ, hK, hδ, fun z hz => h z (hst hz)⟩
    · rintro s t ⟨K, δ, hK, hδ, h⟩ ⟨K', δ', hK', hδ', h'⟩
      refine ⟨max K K', min δ δ', hK.trans (le_max_left _ _), lt_min hδ hδ', ?_⟩
      rintro z (hz | hz) hzi
      · exact (h z hz hzi).mono (le_max_left _ _) hK (min_le_left _ _)
      · exact (h' z hz hzi).mono (le_max_right _ _) hK' (min_le_right _ _)
    · intro p _
      obtain ⟨K, δ, hK, hδ, h⟩ :=
        exists_eventually_hasBox hι hι1 hι2 hα hn hv hj hj' hZ hB hB' p
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, K, δ, hK, hδ, fun z hz => hz⟩
  obtain ⟨K, δ, hK, hδ, h⟩ := h
  exact ⟨K, δ, hK, hδ, fun z => h z (mem_univ z)⟩

end FarFloer.Taubes
