/-
Bands with another centre line.
-/
import Canon.Lemmas.Skein.Relative.IsoJunctionCollared

/-!
# Bands with another centre line

The closed bands and rectangles of a relative framed link can be parametrised again, with the same
sets, so that their centre lines run along the graphs of given small functions.

## Main results

* `FurtherTheorems.GraphLikeBasis.isRelLinkParam_recore`.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.KRel

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The band `|t| ≤ 1` mapped to itself so that its centre line goes to the graph of `g`. -/
def recore (g : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.2 + g q.1 * (1 - q.2 ^ 2))

@[simp] theorem recore_zero_right (g : ℝ → ℝ) (s : ℝ) : recore g (s, 0) = (s, g s) := by
  simp [recore]

variable {g : ℝ → ℝ}

/-- The change of the band is smooth. -/
theorem contDiff_recore (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (recore g) :=
  contDiff_fst.prodMk (contDiff_snd.add ((hg.comp contDiff_fst).mul
    (contDiff_const.sub (contDiff_snd.pow 2))))

/-- The change of the band keeps its width. -/
theorem abs_recore_le {s t : ℝ} (hg : |g s| ≤ 1 / 4) (ht : |t| ≤ 1) :
    |t + g s * (1 - t ^ 2)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hg
  obtain ⟨h3, h4⟩ := abs_le.1 ht
  have h5 : 0 ≤ 1 - t ^ 2 := by nlinarith
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The change of the band is injective. -/
theorem eq_of_recore {s t t' : ℝ} (hg : |g s| ≤ 1 / 4) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : t + g s * (1 - t ^ 2) = t' + g s * (1 - t' ^ 2)) : t = t' := by
  obtain ⟨h1, h2⟩ := abs_le.1 hg
  obtain ⟨h3, h4⟩ := abs_le.1 ht
  obtain ⟨h5, h6⟩ := abs_le.1 ht'
  have h7 : (t - t') * (1 - g s * (t + t')) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h7 with h8 | h8
  · exact sub_eq_zero.1 h8
  · nlinarith

/-- The change of the band is onto. -/
theorem exists_recore_eq (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ r, |r| ≤ 1 ∧ r + g s * (1 - r ^ 2) = t := by
  have hc : Continuous fun r : ℝ => r + g s * (1 - r ^ 2) := by fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show t ∈ Icc _ _ by simpa using abs_le.1 ht)
  exact ⟨r, abs_le.2 hr, he⟩

/-- The change of the band is an immersion. -/
theorem injective_fderiv_recore (hg : ContDiff ℝ ∞ g) {q : ℝ × ℝ} (hgq : |g q.1| ≤ 1 / 4)
    (hq : |q.2| ≤ 1) : Injective (fderiv ℝ (recore g) q) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => g q.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv g q.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      q := ((hg.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt).comp q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => 1 - q.2 ^ 2)
      (-((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    have h3 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2).const_sub 1
    simpa using h3
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).add (h1.mul h2))
  have h' : HasFDerivAt (recore g) _ q := h
  rw [h'.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e1 : v.1 = 0 := congrArg Prod.fst hv
  have e2 := congrArg Prod.snd hv
  simp [e1] at e2
  refine Prod.ext e1 ?_
  obtain ⟨k1, k2⟩ := abs_le.1 hgq
  obtain ⟨k3, k4⟩ := abs_le.1 hq
  have e3 : v.2 * (1 - 2 * (g q.1 * q.2)) = 0 := by linear_combination e2
  rcases mul_eq_zero.1 e3 with h0 | h0
  · exact h0
  · nlinarith

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [T2Space W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- **A relative framed link with other centre lines.** -/
theorem isRelLinkParam_recore (h : IsRelLinkParam I N ξ b a) {gb : Fin n → ℝ → ℝ}
    {ga : Fin m → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (gb i)) (hbp : ∀ i s, gb i (s + 1) = gb i s)
    (hb4 : ∀ i s, |gb i s| ≤ 1 / 4) (ha : ∀ j, ContDiff ℝ ∞ (ga j))
    (ha4 : ∀ j s, |ga j s| ≤ 1 / 4) (ha0 : ∀ j, ga j 0 = 0 ∧ ga j 1 = 0) :
    IsRelLinkParam I N ξ (fun i q => b i (recore (gb i) q)) (fun j q => a j (recore (ga j) q)) ∧
      bandSet (fun i q => b i (recore (gb i) q)) ∪ arcSet (fun j q => a j (recore (ga j) q)) =
        bandSet b ∪ arcSet a := by
  refine ⟨h.of_rectMaps (Equiv.refl (Fin m)) (σ := id) injective_id
    (fun i => (h.1.1 i).comp (contDiff_recore (hb i)).contMDiff)
    (fun i => ⟨fun s t => ?_, fun s t ht => ?_, fun s t s' t' ht ht' he => ?_, fun s t ht =>
        ⟨recore (gb i) (s, t), ⟨mem_univ _, abs_le.1 (abs_recore_le (hb4 i s) ht)⟩, rfl⟩⟩)
    (ρ := fun j => recore (ga j)) (fun j => contDiff_recore (ha j))
    (fun j p hp => ⟨hp.1, abs_le.1 (abs_recore_le (ha4 j p.1) (abs_le.2 hp.2))⟩)
    (fun j p hp p' hp' he => ?_)
    (fun j p hp => injective_fderiv_recore (ha j) (ha4 j p.1) (abs_le.2 hp.2))
    (fun j p _ he => ?_) fun _ _ _ => rfl, ?_⟩
  · show b i (s + 1, t + gb i (s + 1) * (1 - t ^ 2)) = b i (s, t + gb i s * (1 - t ^ 2))
    rw [hbp]
    exact h.1.2.1 i s _
  · have hc := mfderiv_comp ((s, t) : ℝ × ℝ)
      ((h.1.1 i).mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (recore (gb i) (s, t)))
      ((contDiff_recore (hb i)).differentiable (by simp) (s, t)).mdifferentiableAt
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i ∘ recore (gb i)) (s, t))
    rw [hc, mfderiv_eq_fderiv]
    exact (h.1.2.2.1 i s _ (abs_recore_le (hb4 i s) ht)).comp
      (injective_fderiv_recore (hb i) (hb4 i s) ht)
  · obtain ⟨-, h2, z, rfl⟩ := h.1.2.2.2.1 i i s _ s' _ (abs_recore_le (hb4 i s) ht)
      (abs_recore_le (hb4 i s') ht') he
    have hz : gb i (s + z) = gb i s := by
      simpa using (show Function.Periodic (gb i) 1 from hbp i).int_mul z s
    rw [hz] at h2
    exact ⟨eq_of_recore (hb4 i s) ht ht' h2, z, rfl⟩
  · have h1 : p.1 = p'.1 := (Prod.mk.inj he).1
    have h2 : p.2 + ga j p.1 * (1 - p.2 ^ 2) = p'.2 + ga j p'.1 * (1 - p'.2 ^ 2) :=
      (Prod.mk.inj he).2
    rw [← h1] at h2
    exact Prod.ext h1 (eq_of_recore (ha4 j p.1) (abs_le.2 hp.2) (abs_le.2 hp'.2) h2)
  · rcases he with he | he <;> simp [recore, he, ha0 j, Prod.ext_iff]
  · refine congr_arg₂ (· ∪ ·) ?_ ?_ <;> ext x
    · refine exists_congr fun i => exists_congr fun s => ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, abs_recore_le (hb4 i s) ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨r, hr, he⟩ := exists_recore_eq (g := gb i) s ht
        exact ⟨r, hr, congrArg (fun t => b i (s, t)) he⟩
    · refine exists_congr fun j => exists_congr fun s => ⟨?_, ?_⟩
      · rintro ⟨t, h0, h1, ht, rfl⟩
        exact ⟨_, h0, h1, abs_recore_le (ha4 j s) ht, rfl⟩
      · rintro ⟨t, h0, h1, ht, rfl⟩
        obtain ⟨r, hr, he⟩ := exists_recore_eq (g := ga j) s ht
        exact ⟨r, h0, h1, hr, congrArg (fun t => a j (s, t)) he⟩

end FurtherTheorems.GraphLikeBasis
