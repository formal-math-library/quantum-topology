/-
From visible fibres of the double to the manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.FieldChange
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.TopSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Complexity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SeamConnected

/-!
# The double step

In the double of the complement of a fibre let `G` be a crossing map times a large odd power of the
angle next to both seams.  If the fibre of `G` is visible in the double, the old fibre is visible in
the cut manifold: two sheets at one seam and one at the other are made into holes, and the cut
manifold lies between them.

## Main results

* `FurtherProofs.PropertyP.exists_isCutVisible_of_double`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {E : N → ℂ} {r : ℝ}

/-- **From the double to the manifold.** -/
theorem exists_isCutVisible_of_double {n : Counting} {α : ℝ} {σ : ℤ → Finset ℂ}
    (hn : IsInvariant n) (hα : 0 < α) (hσ : IsSpectrum n α σ) (hs : SplitsHoles n) [T2Space N]
    [CompactSpace N] [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N) {a b : N → ℂ}
    (hE : IsOddFibre a b E) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ} (hJ : IsCollar E J ρ) {g g' : S → ℂ}
    (hg : IsCrossing g fun s => b (J (s, 0))) (hg' : IsCrossing g' fun s => b (J (s, 0)))
    (H : IsFold 3 E r) (hr : Real.pi - ρ < r) :
    ∃ K, ∀ k ≥ K, ∀ G : H.Double → ℂ, IsCircleMap G →
      (∀ y, G y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G y ≠ 0) → IsConnected {y | G y = 1} →
      (∀ y s, ∀ t ∈ Ioo 0 ρ, H.proj y = J (s, t) → G y = g s * H.angle y ^ (2 * k + 1)) →
      (∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) → G y = g' s * H.angle y ^ (2 * k + 1)) →
      ∀ {a' : N → ℂ}, IsCircleMap a' → IsVisible n α H.Double (a' ∘ H.proj) (b ∘ H.proj) G →
        IsCutVisible n α N a' b E := by
  have hπ := Real.pi_pos
  have hrπ := H.mem_Ioo
  -- a smaller collar
  obtain ⟨ρ', hρ', hρρ, hρπ, hr'⟩ : ∃ ρ' > 0, ρ' ≤ ρ ∧ ρ' < Real.pi ∧ Real.pi - ρ' < r :=
    ⟨min ρ (Real.pi - r / 2), lt_min hJ.pos (by linarith [hrπ.2]), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith [hrπ.1]),
      sub_lt_comm.1 (lt_min (by linarith) (by linarith [hrπ.1]))⟩
  have hJ' := hJ.mono hρ' hρρ
  obtain ⟨K, hK⟩ := H.exists_sheets hJ' hρπ hr' hE.contMDiff_right.continuous hE.norm_right hg hg'
  obtain ⟨K', hK'⟩ := hJ'.exists_hasDualCurves H hr' hg 3
  refine ⟨max K K', fun k hk G hG0 hGr hGc hG1 hG2 a' ha' hV => ?_⟩
  obtain ⟨hk, hk'⟩ := max_le_iff.1 hk
  replace hG1 : ∀ y s, ∀ t ∈ Ioo 0 ρ', H.proj y = J (s, t) → G y = g s * H.angle y ^ (2 * k + 1) :=
    fun y s t ht => hG1 y s t ⟨ht.1, ht.2.trans_le hρρ⟩
  replace hG2 : ∀ y s, ∀ t ∈ Ioo (-ρ') 0, H.proj y = J (s, t) →
      G y = g' s * H.angle y ^ (2 * k + 1) :=
    fun y s t ht => hG2 y s t ⟨(neg_le_neg hρρ).trans_lt ht.1, ht.2⟩
  obtain ⟨τ₀, τ₁, τ₂, G₁, G₂, G₃, J₁, J₂, J₃, ρ₁, ρ₂, ρ₃, μ₁, μ₂, μ₃, ν₁, ν₂, ν₃, O, h₁, h₂, h₃,
    ⟨hτ₀, hτ₁, hτ₁0, hτ₂0, hτ₂⟩, hr₁, hr₂, hO, hne, hOG, hOh⟩ :=
    hK (2 * k + 1) (by omega) G hG1 hG2
  have : ConnectedSpace H.Double :=
    hJ'.connectedSpace_of_fibre hρπ H hr' hg hg' hGc hG1 hG2
  obtain ⟨o', -⟩ := H.regularZero.exists_orientation o
  have hD : ContMDiff (𝓡 3) (𝓡 3) ∞ H.proj := H.regularZero.contMDiff_proj
  have hb : IsCircleMap b := ⟨hE.contMDiff_right, hE.norm_right⟩
  have hE1 : IsCircleMap E := ⟨hE.contMDiff, hE.norm_eq_one⟩
  have hτ := H.isCircleMap_seam
  have hG₁ := h₁.isCircleMap (hτ _) hG0
  have hG₂ := h₂.isCircleMap (hτ _) hG₁
  have hG₃ := h₃.isCircleMap (hτ _) hG₂
  have H₀ : IsStack a' b [(0, E)] := ⟨ha', hb, by simpa using hE1⟩
  have H' : IsStack (a' ∘ H.proj) (b ∘ H.proj) [(1 / 5, H.seam τ₀), (2 / 5, H.seam τ₁),
      (3 / 5, H.seam τ₂), (4 / 5, G₃)] := by
    refine ⟨⟨ha'.contMDiff.comp hD, fun y => ha'.norm_eq_one _⟩,
      ⟨hb.contMDiff.comp hD, fun y => hb.norm_eq_one _⟩, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨by norm_num, hτ _⟩, ⟨by norm_num, hτ _⟩, ⟨by norm_num, hτ _⟩, by norm_num, hG₃⟩
  refine ⟨‹_›, ‹_›, ‹_›, H₀, fun f hf v hv => ⟨ρ' / 3, by positivity, fun δ hδ hδρ => ?_⟩⟩
  obtain ⟨F, hF, hcut⟩ := H₀.exists_cutMap hJ' hρπ H hf
  obtain ⟨w, hw, hw1, hw0, hwG⟩ := hG0.exists_isNormalField o' hF hGr
    hGc.isPreconnected hO hne hOG (v := v ∘ H.proj) (hv.contMDiff.comp hD)
    fun y => hv.mul_self _
  obtain ⟨m, ε, η, hε, hεt, hη, hηρ, hm, hmv, hm0, hmb⟩ := hcut hw hw1 hv.contMDiff hv.mul_self
    (fun y hy => hw0 y fun h => (hOh y h).not_gt hy) H' (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hτ₀ hτ₁ hτ₁0 hτ₂0 hτ₂ hr₁ hr₂ hδ.1 (by linarith)
  have hpos : 0 < complexity (H.seam τ₀) := by
    rw [h₁.isCollar.complexity_eq, ← hJ'.complexity_eq]
    exact hE.complexity_pos o
  have hpos' := hG0.complexity_pos o' hGr hGc
    (hK' (2 * k + 1) (by omega) 1 norm_one G (by simpa using hG1))
  obtain ⟨X, j, hj, l, i, hX, hl, hlj, hgr⟩ := exists_hasGrowth_of_hasMoreSheet o' hn hα hσ hs
    hGr hGc (hτ τ₀) (hτ τ₁) h₁ h₂ h₃ ⟨fun _ => τ₀ - τ₁, contMDiff_const,
      fun y => by
        rw [IsFold.seam, IsFold.seam, mul_right_comm, ← Complex.exp_add]
        push_cast
        ring_nf⟩ hpos hpos' hV (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hG₂ H' hF hwG
  refine ⟨X, j ∘ m, ⟨hj.isPart.comp hm, hj.carriesField.comp hmv hj.isPart hm⟩,
    ((H'.slab hF).map hj.isPart).places 0 ((List.replicate i ⟨G₂, hG₂⟩).map (H'.angle hF hj)) ++ l,
    hX, Slab.isSeparated_places hl fun p hp x hx hxS =>
      (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim,
    H'.disjoint_zeros hF hj hlj fun x => (hm0 x).le, ?_⟩
  have hc : complexity E = complexity (H.seam τ₀) :=
    hJ'.complexity_eq.trans h₁.isCollar.complexity_eq.symm
  rw [hc]
  convert hgr using 2 with i
  refine congrArg _ (H.number_cutPlace hn H₀ hf H' hF hδ hm hε hεt hη hmb ?_ hX hj hl hlj _ _
    _).symm
  -- no hole lies in the way
  have harg : ∀ {τ : ℝ} {y}, H.seam τ y = 1 → Complex.arg (-E (H.proj y)) = r * Real.sin τ :=
    fun {τ y} hy => by
      have h1 : H.angle y = Complex.exp (τ * Complex.I) := by
        rw [← mul_one (Complex.exp (τ * Complex.I)), ← hy, IsFold.seam, ← mul_assoc,
          ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
      have h2 := congrArg Complex.im h1
      rw [Complex.exp_ofReal_mul_I_im] at h2
      rw [← h2]
      exact (mul_div_cancel₀ _ hrπ.1.ne').symm
  have hr₀ : r * Real.sin τ₀ < -(Real.pi - ρ') := hr₁.trans' (mul_lt_mul_of_pos_left
    (Real.sin_lt_sin_of_lt_of_le_pi_div_two hτ₀.le (by linarith) hτ₁) hrπ.1)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨fun y _ hy h => ?_, fun y _ hy h => ?_, fun y _ hy h => ?_, fun y _ _ _ => by norm_num⟩
  · rw [harg h] at hy
    linarith [(abs_lt.1 hy).1]
  · rw [harg h] at hy
    linarith [(abs_lt.1 hy).1]
  · norm_num

end FurtherProofs.PropertyP
