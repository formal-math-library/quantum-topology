/-
The energy of a sphere of the positive class.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.GenericPaths.SphereCount
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.EN.Conformal
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The energy bound for spheres

A sphere of the positive class for a field that is the complex structure near the diagonal and
tames the product form with a constant meets the divisor of almost every point with signed count
one, so its energy is at most that constant times a constant of the surface.

## Main results

* `FloerTheory.GenericPaths.energy_ne_top_of_glue`: the two charts give finite energy.
* `FloerTheory.GenericPaths.exists_energy_le_of_sphere`: the bound.
-/

open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerTheory.GenericPaths

open FloerAnalysis HeegaardFloer
open SymmetricProductSpace (points mk_surjective mem_points_mk nodup_points_mk)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- A smooth map has finite energy on a compact set. -/
theorem energy_ne_top_of_isCompact {u : ℂ → SymmetricProductSpace S d}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u) {A : Set ℂ} (hA : IsCompact A) :
    energy G A u ≠ ⊤ := by
  have hcont : ∀ c : ℂ, Continuous fun z => G.inner (u z) (planeDeriv u z c) (planeDeriv u z c) :=
    fun c => continuous_iff_continuousAt.2 fun z => continuousAt_inner_symmetricProduct G
      (((hu.continuous_tangentMap (by simp)).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
          (continuous_id.prodMk continuous_const))).continuousAt (x := z))
  refine ENNReal.mul_ne_top (by simp) ?_
  exact (((hcont 1).add
    (hcont Complex.I)).continuousOn.integrableOn_compact hA).setLIntegral_lt_top.ne

/-- Two maps of the plane glued by `ζ ↦ 1/ζ` have finite energy. -/
theorem energy_ne_top_of_glue {u v : ℂ → SymmetricProductSpace S d}
    (hglue : ∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹) (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ v) : energy G univ v ≠ ⊤ := by
  set A : Set ℂ := (closedBall 0 1)ᶜ
  have hA0 : ∀ z ∈ A, z ≠ 0 := fun z hz h => hz (by simp [h])
  have hAm : MeasurableSet A := measurableSet_closedBall.compl
  have hloc : ∀ z ∈ A, planeDeriv v z = planeDeriv (u ∘ Inv.inv) z ∧ v z = (u ∘ Inv.inv) z := by
    intro z hz
    have hev : v =ᶠ[𝓝 z] u ∘ Inv.inv := by
      filter_upwards [isOpen_ne.mem_nhds (hA0 z hz)] with y hy
      rw [comp_apply, hglue _ (inv_ne_zero hy), inv_inv]
    exact ⟨hev.mfderiv_eq, hev.eq_of_nhds⟩
  have hout : energy G A v ≠ ⊤ := by
    have h1 : energy G A v = energy G A (u ∘ Inv.inv) := by
      rw [energy, energy]
      congr 1
      refine setLIntegral_congr_fun hAm fun z hz => ?_
      obtain ⟨h, h'⟩ := hloc z hz
      simp only [planeDeriv] at h
      rw [h, h']
    rw [h1, EN.energy_comp_of_hasDerivAt hAm
      (fun z hz => hasDerivAt_inv (hA0 z hz)) inv_injective.injOn
      fun z _ => (hu _).mdifferentiableAt (by simp)]
    refine ne_top_of_le_ne_top (energy_ne_top_of_isCompact G hu (isCompact_closedBall 0 1))
      (mul_le_mul' le_rfl (lintegral_mono_set ?_))
    rintro _ ⟨z, hz, rfl⟩
    simp only [A, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    rw [mem_closedBall_zero_iff, norm_inv]
    exact (inv_lt_one_of_one_lt₀ hz).le
  have hin := energy_ne_top_of_isCompact G hv (isCompact_closedBall (0 : ℂ) 1)
  have h2 : energy G univ v = energy G (closedBall 0 1) v + energy G A v := by
    simp only [energy, ← mul_add]
    rw [lintegral_add_compl _ measurableSet_closedBall, setLIntegral_univ]
  exact h2 ▸ ENNReal.add_ne_top.2 ⟨hin, hout⟩

variable [CompactSpace S] [ConnectedSpace S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

omit [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] [Nonempty S] in
/-- A finite set of the surface is null. -/
theorem isChartNull_of_finite {N : Set S} (hN : N.Finite) : IsChartNull N := fun _ =>
  ((hN.inter_of_left _).image _).measure_zero volume

/-- **The energy of a sphere.**  With `K` a constant of the surface, a sphere of the positive
class through a tuple of distinct points, for a field that is the complex structure on an open
set about the diagonal and tamed with constant `C`, has energy at most `C K`. -/
theorem exists_energy_le_of_sphere (hg : IsInvariantI g) :
    ∃ K : ℝ≥0, ∀ (V : Set (SymmetricProductSpace S d)) (C : ℝ≥0)
      (F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (z : S), IsOpen V →
      SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V →
      IsTamedField g G V C F → (∀ x ∈ V, ∀ v : Fin d → ℂ, F x v = Complex.I • v) →
      ∀ u v : C(ℂ, SymmetricProductSpace S d),
        FloerAnalysis.GenericPaths.IsUnitSphere SymmetricProductSpace.mk z F u v →
        (points (u 0)).Nodup → energy G univ v ≤ C * K := by
  obtain ⟨K, hK⟩ := exists_energy_le_of_counts G hg
  refine ⟨K, fun V C F z hV hdiag hF hFV u v huv hu0 => ?_⟩
  obtain ⟨hglue, hhol, hpos⟩ := huv
  obtain ⟨hvs, hveq⟩ := hhol v (by simp)
  have hnodup : ∃ ζ ∈ (univ : Set ℂ), (points (v ζ)).Nodup := by
    have ho : ∀ᶠ ζ in 𝓝 (0 : ℂ), (points (u ζ)).Nodup :=
      u.continuous.continuousAt.eventually
        (SymmetricProductSpace.isOpen_setOf_nodup.mem_nhds hu0)
    obtain ⟨ζ, hζ, hζ0⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds ho).and (eventually_mem_nhdsWithin
        (s := {(0 : ℂ)}ᶜ))).exists
    exact ⟨ζ⁻¹, mem_univ _, by rwa [← hglue ζ hζ0]⟩
  have hcount := countable_diagonalPreimage hV hdiag (u := v) isOpen_univ isPreconnected_univ
    hvs.contMDiffOn (fun ζ _ hζ => (hveq ζ).trans (hFV _ hζ _)) hnodup
  have hNfin : {w : S | w ∈ points (u 0)}.Finite := by
    obtain ⟨p, hp⟩ := mk_surjective (u 0)
    exact (finite_range p).subset fun w hw => mem_points_mk.1 (hp.symm ▸ hw)
  have hcompact : ∀ w ∉ {w : S | w ∈ points (u 0)},
      IsCompact {ζ ∈ (univ : Set ℂ) | w ∈ points (v ζ)} := by
    intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      (u.continuous.continuousAt.eventually
        ((isClosed_setOf_mem_points w).isOpen_compl.mem_nhds hw))
    refine (isCompact_closedBall (0 : ℂ) r⁻¹).of_isClosed_subset ?_ fun ζ hζ => ?_
    · simpa using (isClosed_setOf_mem_points w).preimage v.continuous
    · rw [mem_closedBall_zero_iff]
      by_contra hlt
      have hpos : 0 < ‖ζ‖ := (inv_pos.2 hr).trans (not_le.1 hlt)
      have hne : ζ ≠ 0 := norm_pos_iff.1 hpos
      refine hball (show dist ζ⁻¹ 0 < r from ?_) ?_
      · rw [dist_zero_right, norm_inv]
        exact inv_lt_of_inv_lt₀ hr (not_le.1 hlt)
      · show w ∈ points (u ζ⁻¹)
        rw [hglue _ (inv_ne_zero hne), inv_inv]
        exact hζ.2
  have hu_smooth := (hhol u (by simp)).1
  have h := hK V C (fun _ => F) univ v isOpen_univ hvs.contMDiffOn (fun ζ _ => ⟨hF, hFV⟩)
    (fun ζ _ => hveq ζ) hcount (energy_ne_top_of_glue G hglue hu_smooth hvs) _
    (isChartNull_of_finite hNfin) hcompact 1 fun w hw T ε hT hε => ?_
  · simpa using h
  · exact (sum_sign_eq_one_of_sphere hglue hpos hw (fun η => by simpa using hT η) hε).le

end FloerTheory.GenericPaths
