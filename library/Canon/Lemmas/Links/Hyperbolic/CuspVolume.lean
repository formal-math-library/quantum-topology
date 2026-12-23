/-
The volume of the cusps of a discrete group of hyperbolic isometries.
-/
import Canon.Lemmas.Links.Hyperbolic.Busemann
import Canon.Lemmas.Links.Hyperbolic.CuspHoroball
import Canon.Lemmas.Links.Hyperbolic.Volume
import Canon.Published.Hyperbolic.CuspSystem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The volume of cusps

Above a bounded part of the bounding plane, the points of the upper half-space that lie above a
given height have finite hyperbolic volume if the dimension of the space is at least two. Hence the
orbit space of a group with a cusp system has finite volume.

## Main results

* `Published.Hyperbolic.hyperbolicVolume_setOf_height_lt_top`: the volume of a cusp.
* `Published.Hyperbolic.IsCuspSystem.exists_hyperbolicVolume_lt_top`: the orbit space.
-/

noncomputable section

open Hyperbolic MeasureTheory Metric Set
open scoped ENNReal

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The points above a given height over a bounded part of the bounding plane have finite hyperbolic
volume. -/
theorem hyperbolicVolume_setOf_height_lt_top (hn : n ≠ 0) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    hyperbolicVolume {x : HalfSpaceModel n | ‖base x‖ ≤ R ∧ h < x.height} < ∞ := by
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
  have hψ : MeasurePreserving ψ volume volume :=
    (PiLp.volume_preserving_ofLp (Fin (n + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
  set F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (n + 1))⁻¹ with hF
  have hFm : Measurable F := by fun_prop
  set B : Set (Fin n → ℝ) := closedBall 0 |R| with hB
  have hint : ∫⁻ t in Ioi h, F t < ∞ := by
    have h1 := integrableOn_Ioi_rpow_of_lt (a := -((n + 1 : ℕ) : ℝ)) (c := h) (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      push_cast
      linarith) hh
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
      h1.lintegral_lt_top
    rw [hF, Real.rpow_neg (hh.trans ht).le, Real.rpow_natCast]
  have hsub : inclusion '' {x : HalfSpaceModel n | ‖base x‖ ≤ R ∧ h < x.height} ⊆
      ψ ⁻¹' (Ioi h ×ˢ B) := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨hx2, mem_closedBall_zero_iff.2 ?_⟩
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun i => ?_
    have h1 := (PiLp.norm_apply_le (base x) i).trans (hx1.trans (le_abs_self R))
    change ‖x.1 ((Fin.last n).succAbove i)‖ ≤ |R|
    rwa [Fin.succAbove_last]
  have hm : MeasurableSet (Ioi h ×ˢ B) := measurableSet_Ioi.prod measurableSet_closedBall
  rw [hyperbolicVolume_eq]
  refine (measure_mono hsub).trans_lt ?_
  rw [densityMeasure, withDensity_apply _ (ψ.measurable hm)]
  calc ∫⁻ z in ψ ⁻¹' (Ioi h ×ˢ B), F (ψ z).1
      = ∫⁻ p in Ioi h ×ˢ B, F p.1 * 1 := by
        simp_rw [mul_one]
        exact hψ.setLIntegral_comp_preimage hm (hFm.comp measurable_fst)
    _ = (∫⁻ t in Ioi h, F t) * ∫⁻ _ in B, 1 := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod_mul hFm.aemeasurable aemeasurable_const
    _ < ∞ := by
        rw [setLIntegral_one]
        exact ENNReal.mul_lt_top hint measure_closedBall_lt_top

/-- An isometry that fixes `∞` and preserves a horoball there preserves all heights. -/
theorem exists_eq_similarity_one {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} {o : HalfSpaceModel n}
    (hg : boundaryMap g OnePoint.infty = OnePoint.infty)
    (ho : g '' horoball OnePoint.infty o = horoball OnePoint.infty o) :
    ∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
      g = similarity 1 one_pos L b := by
  have h1 := tendsto_boundaryMap g OnePoint.infty
  rw [hg] at h1
  obtain ⟨s, hs, L, b, rfl⟩ := exists_eq_similarity g h1
  have ho0 : 0 < o.height := o.2
  rw [image_horoball, hg] at ho
  have h2 : ∀ {r : ℝ} (_ : 0 < r), s * o.height < r ↔ o.height < r := fun {r} hr => by
    have h3 := Set.ext_iff.1 ho (point 0 r hr)
    rwa [mem_horoball_infty, mem_horoball_infty, height_point, height_similarity] at h3
  have h3 : s * o.height = o.height := le_antisymm
    (not_lt.1 fun h => lt_irrefl _ ((h2 (mul_pos hs ho0)).2 h))
    (not_lt.1 fun h => lt_irrefl _ ((h2 ho0).1 h))
  obtain rfl : s = 1 := mul_right_cancel₀ ho0.ne' (h3.trans (one_mul _).symm)
  exact ⟨L, b, rfl⟩

/-- If a group of isometries of hyperbolic space of dimension at least two has a cusp system, then a
set of finite volume meets each of its orbits. -/
theorem IsCuspSystem.exists_hyperbolicVolume_lt_top (hn : n ≠ 0)
    {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {k : ℕ}
    {p : Fin k → OnePoint (EuclideanSpace ℝ (Fin n))} {o : Fin k → HalfSpaceModel n}
    (h : IsCuspSystem Γ p o) : ∃ D, hyperbolicVolume D < ∞ ∧ ∀ x, ∃ γ ∈ Γ, γ x ∈ D := by
  obtain ⟨K, hK, hcov⟩ := h.exists_isCompact_cover
  have hcusp : ∀ i, ∃ D, hyperbolicVolume D < ∞ ∧
      ∀ x ∈ horoball (p i) (o i), ∃ γ ∈ Γ, γ x ∈ D := fun i => by
    obtain ⟨L, hL, hLcov⟩ := h.exists_isCompact_horosphere i
    obtain ⟨g, hg⟩ := exists_boundaryMap_eq_infty (p i)
    obtain ⟨R, hR⟩ := (hL.image (continuous_base.comp g.continuous)).isBounded.exists_norm_le
    have hh : 0 < (g (o i)).height := (g (o i)).2
    refine ⟨g ⁻¹' {x | ‖base x‖ ≤ R ∧ (g (o i)).height < x.height}, ?_, fun x hx => ?_⟩
    · rw [← hyperbolicVolume_image g, image_preimage_eq _ g.surjective]
      exact hyperbolicVolume_setOf_height_lt_top hn R hh
    · have hgx : (g (o i)).height < (g x).height := by
        rw [← mem_horoball_infty, ← hg, ← image_horoball]
        exact mem_image_of_mem g hx
      set y := point (base (g x)) _ hh with hy
      have hx' : g.symm y ∈ horosphere (p i) (o i) := by
        have h1 : y ∈ horosphere OnePoint.infty (g (o i)) :=
          mem_horosphere_infty.2 (height_point _ _)
        rw [← hg, ← image_horosphere] at h1
        obtain ⟨z, hz, hzy⟩ := h1
        rwa [← hzy, g.symm_apply_apply]
      obtain ⟨γ, hγ, hγL⟩ := hLcov _ hx'
      have hγp : boundaryMap γ (p i) = p i := hγ.2
      have hγB : γ '' horoball (p i) (o i) = horoball (p i) (o i) := by
        refine (h.eq_of_nonempty_inter i i γ hγ.1 ?_).2
        rw [image_horoball, hγp]
        exact nonempty_horoball_inter _ _ _
      have hB : g '' horoball (p i) (o i) = horoball OnePoint.infty (g (o i)) := by
        rw [image_horoball, hg]
      have hconj : ∀ z, (g * γ * g⁻¹) (g z) = g (γ z) := fun z =>
        congrArg (fun z => g (γ z)) (g.symm_apply_apply z)
      obtain ⟨M, b, hM⟩ := exists_eq_similarity_one (g := g * γ * g⁻¹) (o := g (o i))
        (by rw [boundaryMap_mul, boundaryMap_mul, (boundaryMap_inv_eq_iff g _ _).2 hg, hγp, hg])
        (by rw [← hB, image_image, image_congr fun z _ => hconj z, ← image_image g γ, hγB])
      have hMx : g (γ x) = similarity 1 one_pos M b (g x) := by rw [← hM, hconj]
      have hMy : g (γ (g.symm y)) = similarity 1 one_pos M b y := by
        rw [← hM, ← hconj, g.apply_symm_apply]
      refine ⟨γ, hγ.1, ?_, ?_⟩
      · have h1 := hR _ (mem_image_of_mem _ hγL)
        rwa [Function.comp_apply, hMy, base_similarity, hy, base_point, ← base_similarity one_pos,
          ← hMx] at h1
      · rwa [hMx, height_similarity, one_mul]
  choose D hD hDcov using hcusp
  refine ⟨K ∪ ⋃ i, D i, ?_, fun x => ?_⟩
  · rw [hyperbolicVolume_eq, image_union, image_iUnion]
    refine measure_union_lt_top ?_ ?_
    · rw [← hyperbolicVolume_eq]
      exact hyperbolicVolume_lt_top hK
    · have h1 := measure_biUnion_lt_top (μ := densityMeasure n) (f := fun i => inclusion '' D i)
        (finite_univ (α := Fin k)) fun i _ => (hyperbolicVolume_eq (D i)).symm.trans_lt (hD i)
      rwa [biUnion_univ] at h1
  · obtain ⟨γ, hγ, hx | hx⟩ := hcov x
    · exact ⟨γ, hγ, Or.inl hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨δ, hδ, hx'⟩ := hDcov i _ hi
      exact ⟨δ * γ, Γ.mul_mem hδ hγ, Or.inr (mem_iUnion.2 ⟨i, hx'⟩)⟩

end Published.Hyperbolic

end
