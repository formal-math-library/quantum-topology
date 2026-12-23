/-
The writhe of framed closed curves in three-space.
-/
import Canon.Lemmas.Homfly.Writhe.Band
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Analysis.GaussLinking.Integrality
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Knot.GaussLinking
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The writhe of framed closed curves in three-space

For finitely many disjoint embedded closed curves `c i` of period `1` with nowhere tangent
fields `v i`, the sum over all ordered pairs `(i, j)` of the Gauss linking numbers of
`c i - ε v i` and `c j + ε v j` is one integer for all small `ε > 0`, the writhe. It does not
change under deformations and changes sign under a reflection.

## Main definitions

* `Homfly.Writhe.IsFramed c v`: the curves and fields are as above.
* `Homfly.Writhe.bandLinking c v ε`: the sum of the Gauss linking integrals.
* `Homfly.Writhe.writhe c v`: the writhe.

## Main results

* `Homfly.Writhe.IsFramed.eventually_bandLinking`: the sum is `4π` times the writhe.
* `Homfly.Writhe.writhe_eq_of_family`: invariance under deformations.
* `Homfly.Writhe.writhe_reflect`, `Homfly.Writhe.writhe_comp`.
-/

noncomputable section

namespace Homfly.Writhe

open Set Function Filter GaussLinking Knot
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The curves `c i` are disjoint smoothly embedded closed curves of period `1` and the fields
`v i` along them are smooth, of period `1` and nowhere tangent. -/
structure IsFramed (c v : Fin n → ℝ → R3) : Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  /-- The fields are smooth. -/
  contDiff_field : ∀ i, ContDiff ℝ ∞ (v i)
  /-- The curves have period `1`. -/
  periodic : ∀ i, Periodic (c i) 1
  /-- The fields have period `1`. -/
  periodic_field : ∀ i, Periodic (v i) 1
  /-- The curves are simple and disjoint. -/
  inj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k
  /-- The fields are nowhere tangent and the curves immersed. -/
  indep : ∀ i t, LinearIndependent ℝ ![deriv (c i) t, v i t]

/-- The curve `c i` pushed by `a` times its field, in coordinates. -/
def sideCurve (c v : Fin n → ℝ → R3) (a : ℝ) (i : Fin n) (t : ℝ) : ℝ × ℝ × ℝ :=
  coords3 (c i t + a • v i t)

/-- The sum over all pairs of the Gauss linking integrals of the curves pushed by `-ε` and by
`ε` times their fields. -/
def bandLinking (c v : Fin n → ℝ → R3) (ε : ℝ) : ℝ :=
  ∑ i, ∑ j, gaussLinking 1 (sideCurve c v (-ε) i) (sideCurve c v ε j)

open scoped Classical in
/-- The writhe: the integer `w` with `bandLinking c v ε = 4π w` for all small `ε > 0`, and `0` if
there is none. -/
def writhe (c v : Fin n → ℝ → R3) : ℤ :=
  if h : ∃ w : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), bandLinking c v ε = 4 * Real.pi * w then h.choose else 0

/-- The writhe is the value of any such integer. -/
theorem writhe_eq {c v : Fin n → ℝ → R3} {w : ℤ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), bandLinking c v ε = 4 * Real.pi * w) : writhe c v = w := by
  have hex : ∃ w : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), bandLinking c v ε = 4 * Real.pi * w := ⟨w, h⟩
  obtain ⟨ε, h1, h2⟩ := (hex.choose_spec.and h).exists
  rw [writhe, dif_pos hex]
  have : (4 * Real.pi) * ((hex.choose : ℤ) : ℝ) = 4 * Real.pi * (w : ℝ) := h1.symm.trans h2
  exact_mod_cast mul_left_cancel₀ (by positivity) this

namespace IsFramed

variable {c v : Fin n → ℝ → R3}

/-- The pushed curves are smooth. -/
theorem contDiff_sideCurve (h : IsFramed c v) (a : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ (sideCurve c v a i) :=
  coords3.contDiff.comp ((h.contDiff i).add ((h.contDiff_field i).const_smul a))

/-- The pushed curves have period `1`. -/
theorem periodic_sideCurve (h : IsFramed c v) (a : ℝ) (i : Fin n) :
    Periodic (sideCurve c v a i) 1 := fun t => by
  simp [sideCurve, h.periodic i t, h.periodic_field i t]

/-- For small amounts a pushed point lies on one curve, at one amount. -/
theorem exists_pos_sideCurve_eq (h : IsFramed c v) :
    ∃ ε₀ > 0, ∀ a b, |a| ≤ ε₀ → |b| ≤ ε₀ → ∀ i j s t,
      sideCurve c v a i s = sideCurve c v b j t → i = j ∧ a = b := by
  obtain ⟨ε₀, hε₀, hne⟩ := exists_pos_forall_band_eq
    (fun i p => c i p.2.1 + p.2.2 • v i p.2.1)
    (fun i => ((h.contDiff i).of_le (by norm_cast)).comp (by fun_prop) |>.add
      ((contDiff_snd.comp contDiff_snd).smul
        (((h.contDiff_field i).of_le (by norm_cast)).comp (by fun_prop))))
    (fun i u t a => by simp [h.periodic i t, h.periodic_field i t])
    (fun u _ i j s t e => h.inj i j s t (by simpa using e))
    (fun u _ i t => by
      have e : deriv (fun a : ℝ => c i t + a • v i t) 0 = v i t :=
        (((hasDerivAt_id' (0 : ℝ)).smul_const (v i t)).const_add (c i t)).deriv.trans
          (one_smul ℝ _)
      simpa [e] using h.indep i t)
  exact ⟨ε₀, hε₀, fun a b ha hb i j s t e =>
    ⟨(hne 0 ⟨le_rfl, zero_le_one⟩ i j s t a b ha hb (coords3_injective e)).1,
      (hne 0 ⟨le_rfl, zero_le_one⟩ i j s t a b ha hb (coords3_injective e)).2.1⟩⟩

/-- For small amounts, pushes by different amounts are disjoint. -/
theorem exists_pos_sideCurve_ne (h : IsFramed c v) :
    ∃ ε₀ > 0, ∀ a b, |a| ≤ ε₀ → |b| ≤ ε₀ → a ≠ b → ∀ i j s t,
      sideCurve c v a i s ≠ sideCurve c v b j t := by
  obtain ⟨ε₀, hε₀, he⟩ := h.exists_pos_sideCurve_eq
  exact ⟨ε₀, hε₀, fun a b ha hb hab i j s t e => hab (he a b ha hb i j s t e).2⟩

/-- The sum does not depend on the small positive amount, and it is a multiple of `4π`. -/
theorem exists_pos_bandLinking (h : IsFramed c v) :
    ∃ ε₀ > 0, ∃ w : ℤ, ∀ ε ∈ Ioc 0 ε₀, bandLinking c v ε = 4 * Real.pi * w := by
  obtain ⟨ε₀, hε₀, hne⟩ := h.exists_pos_sideCurve_ne
  have hne' : ∀ ε ∈ Ioc 0 ε₀, ∀ i j s t, sideCurve c v (-ε) i s ≠ sideCurve c v ε j t :=
    fun ε hε => hne _ _ (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2)
      (by rw [abs_of_pos hε.1]; exact hε.2) (by linarith [hε.1])
  have hC1 : ∀ a i, ContDiff ℝ 1 (sideCurve c v a i) := fun a i =>
    (h.contDiff_sideCurve a i).of_le (by norm_cast)
  choose z hz using fun i j => GaussLinking.exists_int_gaussLinking (hC1 (-ε₀) i) (hC1 ε₀ j)
    (h.periodic_sideCurve _ i) (h.periodic_sideCurve _ j) (hne' ε₀ ⟨hε₀, le_rfl⟩ i j)
  refine ⟨ε₀, hε₀, ∑ i, ∑ j, z i j, fun ε hε => ?_⟩
  have hjoint : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => sideCurve c v p.1 i p.2 := fun i =>
    coords3.contDiff.comp ((((h.contDiff i).of_le (by norm_cast)).comp contDiff_snd).add
      (contDiff_fst.smul (((h.contDiff_field i).of_le (by norm_cast)).comp contDiff_snd)))
  have key : ∀ i j, gaussLinking 1 (sideCurve c v (-ε) i) (sideCurve c v ε j) =
      4 * Real.pi * z i j := fun i j => by
    rw [← hz i j]
    exact gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun u => sideCurve c v (-u) i)
      (c₂ := fun u => sideCurve c v u j)
      ((hjoint i).comp (contDiff_fst.neg.prodMk contDiff_snd)) (hjoint j)
      (fun u => h.periodic_sideCurve _ i) (fun u => h.periodic_sideCurve _ j)
      fun u hu => by
        rw [uIcc_of_le hε.2] at hu
        exact hne' u ⟨hε.1.trans_le hu.1, hu.2⟩ i j
  simp only [bandLinking, key, ← Finset.mul_sum]
  push_cast
  rfl

/-- For all small positive amounts the sum is `4π` times the writhe. -/
theorem eventually_bandLinking (h : IsFramed c v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), bandLinking c v ε = 4 * Real.pi * writhe c v := by
  obtain ⟨ε₀, hε₀, w, hw⟩ := h.exists_pos_bandLinking
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), bandLinking c v ε = 4 * Real.pi * w :=
    mem_of_superset (Ioc_mem_nhdsGT hε₀) hw
  rwa [writhe_eq hev]

end IsFramed

/-- A deformation through framed closed curves keeps the writhe. -/
theorem writhe_eq_of_family {C V : ℝ → Fin n → ℝ → R3}
    (hC : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 i p.2)
    (hV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 i p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsFramed (C u) (V u)) : writhe (C 0) (V 0) = writhe (C 1) (V 1) := by
  set σ := Real.smoothTransition with hσ
  have hσm : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hC' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => C (σ p.1) i p.2 := fun i =>
    (hC i).comp ((hσc.comp contDiff_fst).prodMk contDiff_snd)
  have hV' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => V (σ p.1) i p.2 := fun i =>
    (hV i).comp ((hσc.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨ε₀, hε₀, hne⟩ := exists_pos_forall_band_eq
    (fun i p => C (σ p.1) i p.2.1 + p.2.2 • V (σ p.1) i p.2.1)
    (fun i => (((hC' i).of_le (by norm_cast)).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
      ((contDiff_snd.comp contDiff_snd).smul (((hV' i).of_le (by norm_cast)).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))))
    (fun i u t a => by
      simp [(h _ (hσm u)).periodic i t, (h _ (hσm u)).periodic_field i t])
    (fun u _ i j s t e => (h _ (hσm u)).inj i j s t (by simpa using e))
    (fun u _ i t => by
      have e : deriv (fun a : ℝ => C (σ u) i t + a • V (σ u) i t) 0 = V (σ u) i t :=
        (((hasDerivAt_id' (0 : ℝ)).smul_const (V (σ u) i t)).const_add
          (C (σ u) i t)).deriv.trans (one_smul ℝ _)
      simpa [e] using (h _ (hσm u)).indep i t)
  have key : ∀ ε ∈ Ioc 0 ε₀, bandLinking (C 0) (V 0) ε = bandLinking (C 1) (V 1) ε := by
    intro ε hε
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hjoint : ∀ a k, ContDiff ℝ 2 fun p : ℝ × ℝ =>
        sideCurve (C (σ p.1)) (V (σ p.1)) a k p.2 := fun a k =>
      coords3.contDiff.comp (((hC' k).of_le (by norm_cast)).add
        (((hV' k).of_le (by norm_cast)).const_smul a))
    have := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
      (c₁ := fun u => sideCurve (C (σ u)) (V (σ u)) (-ε) i)
      (c₂ := fun u => sideCurve (C (σ u)) (V (σ u)) ε j) (hjoint _ i) (hjoint _ j)
      (fun u => (h _ (hσm u)).periodic_sideCurve _ i)
      (fun u => (h _ (hσm u)).periodic_sideCurve _ j) (u := 0) (u' := 1)
      (fun u hu s t e => by
        rw [uIcc_of_le zero_le_one] at hu
        have := (hne u hu i j s t (-ε) ε (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2)
          (by rw [abs_of_pos hε.1]; exact hε.2) (coords3_injective e)).2.1
        linarith [hε.1])
    simpa [hσ, Real.smoothTransition.zero, Real.smoothTransition.one] using this
  have h1 := (h 1 ⟨zero_le_one, le_rfl⟩).eventually_bandLinking
  refine writhe_eq ?_
  filter_upwards [h1, Ioc_mem_nhdsGT hε₀] with ε hε hmem
  rw [key ε hmem, hε]

/-- Fields joined by segments of nowhere tangent fields give one writhe. -/
theorem writhe_eq_of_segment {c v w : Fin n → ℝ → R3} (h : IsFramed c v) (h' : IsFramed c w)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t,
      LinearIndependent ℝ ![deriv (c i) t, (1 - s) • v i t + s • w i t]) :
    writhe c v = writhe c w := by
  have key := writhe_eq_of_family (C := fun _ => c)
    (V := fun u i t => (1 - u) • v i t + u • w i t)
    (fun i => (h.contDiff i).comp contDiff_snd)
    (fun i => ((contDiff_const.sub contDiff_fst).smul ((h.contDiff_field i).comp contDiff_snd)).add
      (contDiff_fst.smul ((h'.contDiff_field i).comp contDiff_snd)))
    (fun u hu => ⟨h.contDiff,
      fun i => ((h.contDiff_field i).const_smul _).add ((h'.contDiff_field i).const_smul _),
      h.periodic, fun i t => by simp [h.periodic_field i t, h'.periodic_field i t], h.inj,
      hs u hu⟩)
  simpa using key

/-- A framed family stays framed when the fields are reversed. -/
theorem IsFramed.neg {c v : Fin n → ℝ → R3} (h : IsFramed c v) :
    IsFramed c fun i t => -v i t :=
  ⟨h.contDiff, fun i => (h.contDiff_field i).neg, h.periodic,
    fun i t => by simp [h.periodic_field i t], h.inj, fun i t => by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have := LinearIndependent.pair_iff.1 (h.indep i t) a (-b) (by simpa using hab)
      exact ⟨this.1, neg_eq_zero.1 this.2⟩⟩

/-- The reflection in the plane of the first two coordinates changes the sign of the writhe. -/
theorem writhe_reflect {c v : Fin n → ℝ → R3} (h : IsFramed c v) (M : R3 →L[ℝ] R3)
    (hM : ∀ p, coords3 (M p) = reflection (coords3 p)) :
    writhe (fun i t => M (c i t)) (fun i t => M (v i t)) = -writhe c v := by
  refine writhe_eq ?_
  filter_upwards [h.eventually_bandLinking] with ε hε
  have e : ∀ a k, sideCurve (fun i t => M (c i t)) (fun i t => M (v i t)) a k =
      fun t => reflection (sideCurve c v a k t) := fun a k => by
    funext t
    simp only [sideCurve, ← hM, map_add, map_smul]
  simp only [bandLinking, e, gaussLinking_reflection, Finset.sum_neg_distrib] at hε ⊢
  rw [hε]
  push_cast
  ring

/-- Renumbering and reparametrising by maps of degree one keeps the writhe. -/
theorem writhe_comp {m : ℕ} {c v : Fin n → ℝ → R3} (h : IsFramed c v) (σ : Fin m ≃ Fin n)
    {θ : Fin m → ℝ → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hθ1 : ∀ i t, θ i (t + 1) = θ i t + 1) :
    writhe (fun i t => c (σ i) (θ i t)) (fun i t => v (σ i) (θ i t)) = writhe c v := by
  obtain ⟨ε₀, hε₀, hne⟩ := h.exists_pos_sideCurve_ne
  refine writhe_eq ?_
  filter_upwards [h.eventually_bandLinking, Ioc_mem_nhdsGT hε₀] with ε hε hmem
  rw [← hε, bandLinking, bandLinking, ← σ.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  show gaussLinking 1 (fun t => sideCurve c v (-ε) (σ i) (θ i t))
    (fun t => sideCurve c v ε (σ j) (θ j t)) = _
  exact gaussLinking_comp_reparam ((h.contDiff_sideCurve _ _).of_le (by norm_cast))
    ((h.contDiff_sideCurve _ _).of_le (by norm_cast)) (h.periodic_sideCurve _ _)
    (h.periodic_sideCurve _ _)
    (hne _ _ (by rw [abs_neg, abs_of_pos hmem.1]; exact hmem.2)
      (by rw [abs_of_pos hmem.1]; exact hmem.2) (by linarith [hmem.1]) _ _)
    ((hθ i).of_le (by norm_cast)) ((hθ j).of_le (by norm_cast)) (hθ1 i) (hθ1 j)

end Homfly.Writhe
