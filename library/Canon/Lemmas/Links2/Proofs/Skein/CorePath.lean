import Canon.Knot.KnotIsotopy
import Canon.Lemmas.Skein.SameBands.CorePath

/-!
# Moving embedded closed curves and knot isotopies

The proofs move one embedded closed curve inside a set `V` by a smooth family
`Skein.IsCorePath`, with times from `0` to `1`. In a Hausdorff manifold this is an official isotopy
of knots (`Knot.IsKnotIsotopy`), with the times shifted by one, that runs inside `V` and the
interior of the manifold and is the restriction of a smooth function of all real times.

## Main results

* `Published2.Links.Skein.isCoreLoop_iff`
* `Published2.Links.Skein.isCorePath_iff`
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {V : Set M}

/-- A smooth curve is an embedded closed curve inside `V` in the sense of the proofs exactly when
it is an official parametrized knot that runs inside `V` and the interior of the manifold. -/
theorem isCoreLoop_iff {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) :
    _root_.Skein.IsCoreLoop I V c ↔
      (∃ L : Knot.Link I M 1, L 0 = c) ∧ ∀ s, I.IsInteriorPoint (c s) ∧ c s ∈ V := by
  have hinj : ∀ f : ℝ →L[ℝ] E, Injective f ↔ f ≠ 0 := fun f => by
    refine ⟨fun h h0 => one_ne_zero (α := ℝ) (h (by simp [h0])), fun h => ?_⟩
    refine (injective_iff_map_eq_zero f).2 fun t ht => by_contra fun h0 => h ?_
    refine ContinuousLinearMap.ext_ring ?_
    have h1 := ht
    rw [← mul_one t, ← smul_eq_mul, map_smul] at h1
    simpa [h0] using h1
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨fun _ => c, fun _ => hc, fun _ => h1, fun _ t => (hinj _).1 (h2 t),
      fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩⟩, rfl⟩, h4⟩
    obtain ⟨k, hk⟩ := h3 s t h
    exact ⟨-k, by rw [hk]; push_cast; ring⟩
  · rintro ⟨⟨L, rfl⟩, h4⟩
    refine ⟨L.periodic' 0, fun t => (hinj _).2 (L.mfderiv_ne_zero' 0 t), fun s t h => ?_, h4⟩
    obtain ⟨k, hk⟩ := (L.injective' 0 0 s t h).2
    exact ⟨-k, by push_cast; linear_combination -hk⟩

/-- The curves `c u`, `0 ≤ u ≤ 1`, are a family of embedded closed curves inside `V` in the sense
of the proofs exactly when `c` is smooth and, with times shifted by one, an official isotopy from
the knot `c 0` to the knot `c 1` inside `V` and the interior of the manifold. -/
theorem isCorePath_iff {c : ℝ → ℝ → M} :
    _root_.Skein.IsCorePath I V c ↔
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => c q.1 q.2) ∧
        Knot.IsKnotIsotopy I (range (c 0)) (range (c 1)) (fun x t => c (t - 1) x) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, I.IsInteriorPoint (c u s) ∧ c u s ∈ V := by
  refine and_congr_right fun hc => ?_
  have hcu : ∀ u, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c u) := fun u =>
    hc.comp (contDiff_const.prodMk contDiff_id).contMDiff
  constructor
  · intro h
    refine ⟨⟨?_, fun t ht => ?_, by simp, by norm_num⟩,
      fun u hu => ((isCoreLoop_iff (hcu u)).1 (h u hu)).2⟩
    · have h1 : ContDiff ℝ ∞ fun t : ℝ => t - 1 := by fun_prop
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (p.2 - 1, p.1) :=
        (h1.contMDiff.comp contMDiff_snd).prodMk_space contMDiff_fst
      exact (hc.comp h2).contMDiffOn
    · exact ((isCoreLoop_iff (hcu _)).1 (h (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
  · rintro ⟨⟨-, h, -, -⟩, hV⟩ u hu
    refine (isCoreLoop_iff (hcu u)).2 ⟨?_, hV u hu⟩
    simpa using h (u + 1) ⟨by linarith [hu.1], by linarith [hu.2]⟩

end Published2.Links.Skein
