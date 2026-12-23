/-
Making curves that cross a level vertical near it, at given places.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Complex.Basic

/-!
# Straightening curves near a level

Finitely many curves `z ↦ (ν k z, z)` cross the level `c` of a product `D × (-B, B)`.  If their
points at the level can be moved in `D` along paths `γ k` that do not meet, then an isotopy with
compact support, which keeps the level, makes the curves vertical near the level, over the ends of
the paths.

## Main results

* `FurtherNotions.FlatCrossing.exists_straightening`
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.FlatCrossing

/-- The shear of the product of the plane and the line by a differentiable curve has a bijective
differential. -/
theorem bijective_fderiv_shear {a : ℝ → ℂ} {q : ℂ × ℝ} (ha : DifferentiableAt ℝ a q.2) :
    Bijective (fderiv ℝ (fun p : ℂ × ℝ => (p.1 + a p.2, p.2)) q) := by
  have h : HasFDerivAt (fun p : ℂ × ℝ => (p.1 + a p.2, p.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℝ +
        (fderiv ℝ a q.2).comp (ContinuousLinearMap.snd ℝ ℂ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
    (hasFDerivAt_fst.add (ha.hasFDerivAt.comp q hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  rw [h.fderiv]
  refine bijective_iff_has_inverse.2 ⟨fun p => (p.1 - fderiv ℝ a q.2 p.2, p.2), fun p => ?_,
    fun p => ?_⟩ <;> simp

/-- **Straightening curves near a level.**  Curves over a level that cross it at different points
become vertical near it, over the ends of given paths that do not meet. -/
theorem exists_straightening {D : Set ℂ} (hD : IsOpen D) {B c : ℝ} (hc : c ∈ Ioo (-B) B) {N : ℕ}
    {ν : Fin N → ℝ → ℂ} (hν : ∀ k, ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ (ν k) z) {γ : Fin N → ℝ → ℂ}
    (hγ : ∀ k, ContDiff ℝ ∞ (γ k)) (hγ0 : ∀ k, γ k 0 = ν k c)
    (hγD : ∀ r ∈ Icc (0 : ℝ) 1, (∀ k, γ k r ∈ D) ∧ Injective fun k => γ k r) :
    ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, Manifold.IsSupportedFamily (D ×ˢ Ioo (-B) B) Θ ∧
      (∀ t q, (Θ t q).2 = c ↔ q.2 = c) ∧ ∀ k, ∀ᶠ z in 𝓝 c, Θ 1 (ν k z, z) = (γ k 1, z) := by
  have hinj : Injective fun k => ν k c := by
    simpa only [hγ0] using (hγD 0 ⟨le_rfl, zero_le_one⟩).2
  -- disjoint neighbourhoods of the points at the level, and heights where all curves are smooth
  obtain ⟨U, hU, hUd⟩ := (finite_range fun k => ν k c).t2_separation
  obtain ⟨Z, hZν, hZ, hcZ⟩ := eventually_nhds_iff.1 (eventually_all.2 hν)
  have huniq : ∀ k l, ∀ v ∈ U (ν k c), v ∈ U (ν l c) → k = l := fun k l v hk hl =>
    hinj (hUd.elim_set (mem_range_self k) (mem_range_self l) v hk hl)
  -- the shears near the points
  let a : Fin N → ℝ → ℝ → ℂ := fun k s z => γ k s - ν k c - (s : ℂ) * (ν k z - ν k c)
  let f : ℝ → ℂ × ℝ → ℂ × ℝ := fun s p =>
    (p.1 + ∑ k, (U (ν k c)).indicator (fun _ => a k s p.2) p.1, p.2)
  have hf : ∀ k s, ∀ p : ℂ × ℝ, p.1 ∈ U (ν k c) → f s p = (p.1 + a k s p.2, p.2) := by
    intro k s p hp
    simp only [f]
    rw [Finset.sum_eq_single k (fun l _ hl => indicator_of_notMem (fun h => hl
      (huniq l k p.1 h hp)) _) (fun h => absurd (Finset.mem_univ k) h), indicator_of_mem hp]
  have hat : ∀ k (s : ℝ), ∀ p : ℂ × ℝ, p.1 ∈ U (ν k c) →
      uncurry f =ᶠ[𝓝 (s, p)] fun q => (q.2.1 + a k q.1 q.2.2, q.2.2) := fun k s p hp => by
    have h : ∀ᶠ q : ℝ × ℂ × ℝ in 𝓝 (s, p), q.2.1 ∈ U (ν k c) :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually ((hU _).2.mem_nhds hp)
    filter_upwards [h] with q hq using hf k q.1 q.2 hq
  let K : Set (ℂ × ℝ) := range fun k => (ν k c, c)
  let W : Set (ℂ × ℝ) := (⋃ k, U (ν k c)) ×ˢ Z
  have hfK : ∀ s k, f s (ν k c, c) = (γ k s, c) := fun s k => by
    rw [hf k s _ (hU _).1]
    simp [a]
  have hW : IsOpen W := (isOpen_iUnion fun k => (hU _).2).prod hZ
  have hKW : K ⊆ W := range_subset_iff.2 fun k => ⟨mem_iUnion.2 ⟨k, (hU _).1⟩, hcZ⟩
  obtain ⟨Θ, τ, hΘ, hside, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending (K := K) (W := W) (O := D ×ˢ Ioo (-B) B) (V := ∅)
      (f := f) (finite_range _).isCompact hW hKW
      (fun q hq => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hq.2.1
        refine (ContDiffAt.congr_of_eventuallyEq ?_ (hat k q.1 q.2 hk)).contDiffWithinAt
        have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ × ℝ => ν k q.2.2) q :=
          (hZν _ hq.2.2 k).comp q (contDiff_snd.comp contDiff_snd).contDiffAt
        have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ × ℝ => γ k q.1) q :=
          ((hγ k).comp contDiff_fst).contDiffAt
        have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ × ℝ => (q.1 : ℂ)) q :=
          (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
        exact ((contDiff_fst.comp contDiff_snd).contDiffAt.add
          ((h2.sub contDiffAt_const).sub (h3.mul (h1.sub contDiffAt_const)))).prodMk
            (contDiff_snd.comp contDiff_snd).contDiffAt)
      (fun p hp => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hp.1
        rw [hf k 0 p hk]
        simp [a, hγ0])
      (hD.prod isOpen_Ioo) isOpen_empty (fun _ _ h => h.1.elim)
      (fun s hs => by
        rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h
        simp only [hfK, Prod.mk.injEq, and_true] at h
        rw [(hγD s hs).2 h])
      (fun s _ => by
        rintro _ ⟨k, rfl⟩
        have h : f s =ᶠ[𝓝 (ν k c, c)] fun p => (p.1 + a k s p.2, p.2) := by
          filter_upwards [continuous_fst.continuousAt.eventually ((hU _).2.mem_nhds (hU _).1)]
            with p hp using hf k s p hp
        rw [h.fderiv_eq]
        exact bijective_fderiv_shear ((differentiableAt_const _).sub
          ((differentiableAt_const _).mul (((hZν c hcZ k).differentiableAt (by simp)).sub
            (differentiableAt_const _)))))
      (fun s hs => by
        rintro _ ⟨k, rfl⟩
        rw [hfK]
        exact .inl ⟨(hγD s hs).1 k, hc⟩)
  refine ⟨Θ, hΘ, fun t q => ?_, fun k => ?_⟩
  · have h := hside (ContinuousLinearMap.snd ℝ ℂ ℝ) c (0, 1) rfl
      (by simp) (fun _ _ _ _ => Iff.rfl) t q
    rw [← sub_eq_zero (a := (Θ t q).2), ← sub_eq_zero (a := q.2), ← _root_.sign_eq_zero_iff,
      ← _root_.sign_eq_zero_iff (a := q.2 - c)]
    exact Eq.congr_left h
  · have h1 : ContinuousAt (fun z => (ν k z, z)) c :=
      (hZν c hcZ k).continuousAt.prodMk continuousAt_id
    have h2 := h1.eventually (eventually_nhdsSet_iff_forall.1 hag _ (mem_range_self k))
    have h3 := (hZν c hcZ k).continuousAt.eventually ((hU _).2.mem_nhds (hU _).1)
    filter_upwards [h2, h3] with z hz hzU
    rw [hz, hτ1, hf k 1 (ν k z, z) hzU]
    simp [a]

end FurtherNotions.FlatCrossing
