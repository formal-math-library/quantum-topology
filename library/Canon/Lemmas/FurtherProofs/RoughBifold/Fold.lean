/-
Space is folded along a line.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The fold along a line

The map `(s, z) ↦ (s, z ^ 2)` folds space along the line `z = 0`.

## Main definition

* `FurtherProofs.RoughBifold.fold`

## Main result

* `FurtherProofs.RoughBifold.eventually_odd`: diffeomorphisms of the folded space are odd before
  the fold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace FurtherProofs.RoughBifold

/-- Space is folded along a line. -/
def fold (p : ℝ × ℂ) : ℝ × ℂ := (p.1, p.2 ^ 2)

theorem continuous_fold : Continuous fold :=
  continuous_fst.prodMk (continuous_snd.pow 2)

theorem surjective_fold : Surjective fold := fun q =>
  let ⟨z, hz⟩ := (Complex.isOpenQuotientMap_pow 2).surjective q.2
  ⟨(q.1, z), Prod.ext rfl hz⟩

theorem fold_eq_iff {p q : ℝ × ℂ} : fold p = fold q ↔ q = p ∨ q = (p.1, -p.2) := by
  simp only [fold, Prod.ext_iff, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact .inl ⟨h1.symm, h2.symm⟩
    · exact .inr ⟨h1.symm, by rw [h2, neg_neg]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1.symm, .inl h2.symm⟩
    · exact ⟨h1.symm, .inr (by rw [h2, neg_neg])⟩

theorem map_fold_nhds (p : ℝ × ℂ) : map fold (𝓝 p) = 𝓝 (fold p) :=
  (IsOpenMap.id.prodMap (Complex.isOpenQuotientMap_pow 2).isOpenMap).map_nhds_eq (by fun_prop)

theorem fold_zero : fold 0 = 0 :=
  Prod.ext rfl (zero_pow two_ne_zero)

/-- The fold is proper at the origin. -/
theorem comap_fold_le : comap fold (𝓝 (fold 0)) ≤ 𝓝 0 := by
  have h1 : Tendsto fold (comap fold (𝓝 (fold 0))) (𝓝 0) := by
    rw [fold_zero]
    exact tendsto_comap
  have h2 := h1.snd_nhds.norm.sqrt
  simp only [fold, Prod.snd_zero, norm_pow, norm_zero, Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _)] at h2
  exact tendsto_id'.1 (h1.fst_nhds.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 h2))

theorem tendsto_fold (s : ℝ) : Tendsto fold (𝓝 (s, 0)) (𝓝 (s, 0)) :=
  continuous_fold.tendsto' _ _ (by simp [fold])

/-- Off the line the fold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_fold {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ fold p := by
  have h1 : HasFDerivAt (fun z : ℂ => z ^ 2) (.mul ℝ ℂ (2 * p.2)) p.2 := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) p.2).pow 2).congr_fderiv ?_
    ext
    simp
  exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun q => (contDiff_fst.prodMk (contDiff_snd.pow 2)).contDiffAt)
    ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMap _ h1)
    (bijective_id.prodMap (mulLeft_bijective₀ _ (mul_ne_zero two_ne_zero hp)))

theorem tendsto_neg (s : ℝ) :
    Tendsto (fun p : ℝ × ℂ => (p.1, -p.2)) (𝓝 (s, 0)) (𝓝 (s, 0)) :=
  (by fun_prop : Continuous fun p : ℝ × ℂ => (p.1, -p.2)).tendsto' _ _ (by simp)

/-- Local diffeomorphisms which keep the pairs of points that are folded are odd about the line. -/
theorem eventually_odd {Φ : ℝ × ℂ → ℝ × ℂ} {a : ℝ}
    (hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ Φ (a, 0))
    (h : ∀ᶠ p : ℝ × ℂ in 𝓝 (a, 0), fold (Φ (p.1, -p.2)) = fold (Φ p)) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (a, 0), Φ (p.1, -p.2) = ((Φ p).1, -(Φ p).2) := by
  have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (a, 0), p.2 ≠ 0 → Φ (p.1, -p.2) = ((Φ p).1, -(Φ p).2) := by
    obtain ⟨U, hU, hinj⟩ := hΦ.exists_injOn
    filter_upwards [hU, (tendsto_neg a).eventually hU, h] with p h1 h2 h3 hp
    refine (fold_eq_iff.1 h3.symm).resolve_left fun h4 => hp ?_
    exact self_eq_neg.1 (congrArg Prod.snd (hinj h2 h1 h4)).symm
  have h2 : ∀ᶠ p in 𝓝 (a, 0), ContinuousAt Φ p := by
    obtain ⟨Ψ, hΨ, h⟩ := hΦ
    filter_upwards [Ψ.open_source.mem_nhds hΨ] with p hp
    exact IsLocalDiffeomorphAt.contMDiffAt ⟨Ψ, hp, h⟩ |>.continuousAt
  filter_upwards [h1.eventually_nhds, h2, (tendsto_neg a).eventually h2] with p h3 h4 h5
  have h6 := mem_closure_iff_nhdsWithin_neBot.1
    ((dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_snd (X := ℝ)) p)
  have h7 : ContinuousAt (fun q : ℝ × ℂ => Φ (q.1, -q.2)) p :=
    ContinuousAt.comp (f := fun q : ℝ × ℂ => (q.1, -q.2)) h5 (by fun_prop)
  exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[Prod.snd ⁻¹' {0}ᶜ] p)
    (h7.tendsto.mono_left nhdsWithin_le_nhds)
    ((h4.fst.prodMk h4.snd.neg).tendsto.mono_left nhdsWithin_le_nhds)
    ((h3.filter_mono nhdsWithin_le_nhds).mp (eventually_mem_nhdsWithin.mono fun q hq h => h hq))

end FurtherProofs.RoughBifold
