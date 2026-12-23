/-
Families of operators on a punctured surface whose potentials have limits at the punctures.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Scale
import Canon.Lemmas.FloerApplications.Taubes.Surface.BanachIndex

/-!
# Families of operators on a punctured surface

If the potentials depend continuously on a parameter, in the supremum norm, and their limits are
nondegenerate after all small shifts, then the operators on exponentially decaying functions are
realised by continuous families of Fredholm operators between Banach spaces.  So they have framings,
which frame near operators, too.

## Main definition

* `FarFloer.Taubes.weightedPotential hX hH T`: the potential `T` after the product with the
  exponential of a height.

## Main results

* `FarFloer.Taubes.realisesFamily_surfaceOperator`: the family on functions that decay at one rate.
* `FarFloer.Taubes.exists_realisesScale_surfaceOperator`: the family on all decaying functions.
-/

universe u

open Complex EmbeddedContact Filter Set Topology
open FurtherProofs.InstantonKnot (WeakSpaces)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {H : v.Domain → ℝ} {r δ : ℝ} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

open Classical in
/-- The potential `T` after the product with the exponential of the height `H`. -/
def weightedPotential (hH : IsHeight v σ (fun _ => -r) H) (T : v.Domain → ℂ →L[ℝ] ℂ) :
    (testSpace hX).potentials :=
  if h : ∃ A, IsSurfacePotential v σ l T A then
    (h.choose_spec.add_height hX hH).toPotential hX else 0

theorem weightedPotential_eq (hH : IsHeight v σ (fun _ => -r) H) {T : v.Domain → ℂ →L[ℝ] ℂ}
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hT : IsSurfacePotential v σ l T A) :
    weightedPotential hX hH T = (hT.add_height hX hH).toPotential hX := dif_pos ⟨A, hT⟩

section Family

variable {Λ : Type*} [TopologicalSpace Λ] {I : Set Λ} {T : Λ → v.Domain → ℂ →L[ℝ] ℂ}
  {A : Λ → v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hT : ∀ t ∈ I, IsSurfacePotential v σ l (T t) (A t))
  (hc : ∀ t₀ ∈ I, ∀ ε > 0, ∀ᶠ t in 𝓝[I] t₀, ∀ z, ‖T t z - T t₀ z‖ ≤ ε)
  (hA : ∀ t ∈ I, ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ,
    IsNondegeneratePotential fun y => A t p y - c • .id ℝ ℂ)
include hT hc

theorem continuousOn_weightedPotential (hH : IsHeight v σ (fun _ => -r) H) :
    ContinuousOn (fun t => weightedPotential hX hH (T t)) I := fun t₀ ht₀ => by
  refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
  filter_upwards [hc t₀ ht₀ (ε / 2) (half_pos hε), self_mem_nhdsWithin] with t ht htI
  rw [weightedPotential_eq hX hH (hT t htI), weightedPotential_eq hX hH (hT t₀ ht₀), dist_eq_norm]
  refine ((BoundedMap.norm_le (half_pos hε).le).2 fun z => ?_).trans_lt (half_lt_self hε)
  refine (congrArg norm ?_).trans_le (ht z)
  exact add_sub_add_right_eq_sub _ _ _

include hA

/-- The family on functions that decay at one rate. -/
theorem realisesFamily_surfaceOperator (hH : IsHeight v σ (fun _ => -r) H) (hr : 0 < r)
    (hrδ : r < δ) : (weightedSpaces hX hH hr hrδ).RealisesFamily (surfaceForms v) I
      (fun t => surfaceOperator v X (T t))
      fun t => (testSpace hX).operator (weightedPotential hX hH (T t)) where
  realises t ht := by
    rw [weightedPotential_eq hX hH (hT t ht)]
    exact realises_surfaceOperator hX (hT t ht) (hA t ht) hH hr hrδ
  isFredholm t ht := by
    rw [weightedPotential_eq hX hH (hT t ht)]
    exact (hT t ht).isFredholm_add_height hX hH fun p hp => hA t ht p hp r ⟨hr, hrδ.le⟩
  continuousOn := TestSpace.continuous_operator.comp_continuousOn
    (continuousOn_weightedPotential hX hT hc hH)
  isLinearMap_form := by
    rintro _ ⟨z, -, w, rfl⟩
    exact ⟨fun f g => map_add w _ _, fun c f => map_smul w _ _⟩
  continuousOn_form := by
    rintro _ ⟨z, -, w, rfl⟩ J - n f c u x - hx hu -
    have h1 : ContinuousOn (fun t => (x t).1.1 z) J := ((BoundedMap.continuous_apply z).comp
      (continuous_fst.comp continuous_subtype_val)).comp_continuousOn hx
    refine (w.continuous.comp_continuousOn (h1.const_smul (Real.exp (H z)))).congr
      fun t ht => congrArg w ?_
    have h2 : (x t).1.1 z = Real.exp (-H z) • (u t).1 z :=
      congrArg (fun g : (testSpace hX).values => g.1 z) (hu t ht)
    change (u t).1 z = Real.exp (H z) • (x t).1.1 z
    rw [h2, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- **Continuous families** of operators between Banach spaces, on functions that decay at the rate
`δ` or a smaller one. -/
theorem exists_realisesScale_surfaceOperator (hδ : 0 < δ) :
    ∃ (V : ℕ → Submodule ℝ (v.Domain → ℂ))
      (W : ∀ n, WeakSpaces (V n) (testSpace hX).fields (testSpace hX).values)
      (L : ℕ → Λ → (testSpace hX).fields →L[ℝ] (testSpace hX).values),
      V 0 = decayingSpace v σ δ ∧ RealisesScale (surfaceSpace v σ) W (surfaceForms v) I
        (fun t => surfaceOperator v X (T t)) L := by
  have hρ (n : ℕ) : 0 < δ / (n + 1) := by positivity
  have hρδ (n : ℕ) : δ / (n + 1) ≤ δ := div_le_self hδ.le (by simp)
  have hm {m n : ℕ} (h : m ≤ n) : δ / (n + 1) ≤ δ / (m + 1) := by gcongr
  choose H hH using fun n : ℕ => exists_isHeight v σ fun _ => -(δ / (n + 1) / 2)
  refine ⟨fun n => decayingSpace v σ (δ / (n + 1)), fun n =>
    weightedSpaces hX (hH n) (half_pos (hρ n)) (half_lt_self (hρ n)), fun n t =>
      (testSpace hX).operator (weightedPotential hX (hH n) (T t)), by simp,
    ⟨⟨fun m n h => monotone_decayingSpace (hm h), fun n f hf => hf.1, fun {f} hf => ?_, fun n =>
      denseRange_expWeight hX (hH n) (half_pos (hρ n)) (half_lt_self (hρ n)) (hm n.zero_le)⟩,
      fun n t ht f hf hg => mem_decayingSpace hX (hT t ht) (fun p hp c h =>
        hA t ht p hp c ⟨h.1, h.2.trans (hρδ n)⟩) (hρ n) hf hg, fun n =>
          realisesFamily_surfaceOperator hX hT hc (fun t ht p hp c h =>
            hA t ht p hp c ⟨h.1, h.2.trans (hρδ n)⟩) (hH n) _ _⟩⟩
  obtain ⟨r, hr, h⟩ := exists_mem_decayingSpace hf hδ
  obtain ⟨n, hn⟩ := exists_nat_ge (δ / r)
  refine ⟨n, monotone_decayingSpace ?_ h⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hr.1] at hn
  nlinarith [hr.1]

end Family

end FarFloer.Taubes
