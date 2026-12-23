/-
A family of bands of a surface through a gate.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Piece
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Side

/-!
# Families of bands through a gate

Two bands pass a point at the same time from one open set to another, which are the two half
planes of coordinates `E` at the point, with their cross fields on the same side.  Squeezed thin
enough they are joined near this time by a family of immersed bands passing in the same way.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_gateFamily`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {c δ : ℝ} {β : ℝ → ℝ × ℝ → F} {U₀ U₁ : Set F} {p : F}
  {E : OpenPartialHomeomorph F ℂ}

/-- Near a time at which two bands are at a point of a chart their thin parts are in the chart. -/
theorem exists_thin_in_chart (hδ : 0 < δ)
    (hβ : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (β j)
      (Icc (c - δ) (c + δ) ×ˢ Icc (-1) 1))
    (hp : ∀ j ∈ ({0, 1} : Set ℝ), β j (c, 0) ∈ E.source) :
    ∃ δ₁ K : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ 0 < K ∧ ∀ j ∈ ({0, 1} : Set ℝ),
      ∀ s ∈ Icc (c - δ₁) (c + δ₁), ∀ k ≥ K, ∀ t : ℝ, t ∈ Icc (-1 : ℝ) 1 →
        β j (s, squeeze k t) ∈ E.source := by
  have hev : ∀ j ∈ ({0, 1} : Set ℝ),
      ∀ᶠ q in 𝓝[Icc (c - δ) (c + δ) ×ˢ Icc (-1) 1] ((c, 0) : ℝ × ℝ), β j q ∈ E.source :=
    fun j hj => ((hβ j hj).continuousOn (c, 0)
      ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩).tendsto.eventually
      (E.open_source.mem_nhds (hp j hj))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hev 0 (by simp)).and (hev 1 (by simp)))
  refine ⟨min δ (r / 2), 2 / r, lt_min hδ (half_pos hr), min_le_left _ _, by positivity,
    fun j hj s hs k hk t ht => ?_⟩
  have hk0 : 0 < k := (by positivity : (0 : ℝ) < 2 / r).trans_le hk
  have hmem := @hball (s, squeeze k t) ⟨?_, ⟨show c - δ ≤ s by
      linarith [hs.1, min_le_left δ (r / 2)], show s ≤ c + δ by
      linarith [hs.2, min_le_left δ (r / 2)]⟩, squeeze_mem_Icc k ht⟩
  · rcases hj with rfl | rfl
    exacts [hmem.1, hmem.2]
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    refine ⟨?_, lt_of_le_of_lt (abs_squeeze_le_inv hk0 t) ?_⟩
    · exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hs.1, min_le_right δ (r / 2)],
        by linarith [hs.2, min_le_right δ (r / 2)]⟩) (half_lt_self hr)
    · exact lt_of_le_of_lt (inv_anti₀ (by positivity) hk) (by rw [inv_div]; exact half_lt_self hr)

/-- **A family of bands through a gate.** -/
theorem exists_gateFamily (hE : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source)
    (hE' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm univ) (hEt : E.target = univ)
    (hpE : p ∈ E.source) (hp0 : E p = 0)
    (hside : ∀ x ∈ E.source, (x ∈ U₀ ↔ (E x).re < 0) ∧ (x ∈ U₁ ↔ 0 < (E x).re))
    (hδ : 0 < δ)
    (hβ : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (β j)
      (Icc (c - δ) (c + δ) ×ˢ Icc (-1) 1))
    (hβp : ∀ j ∈ ({0, 1} : Set ℝ), β j (c, 0) = p)
    (hβ₀ : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ico (c - δ) c, β j (s, 0) ∈ U₀)
    (hβ₁ : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioc c (c + δ), β j (s, 0) ∈ U₁)
    (hsame : 0 < coreDet (β 0) (Icc (c - δ) (c + δ)) c * coreDet (β 1) (Icc (c - δ) (c + δ)) c) :
    ∃ δ₁ K : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ 0 < K ∧ ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ →
      (∀ s ∈ Icc (c - δ₁) (c + δ₁), K ≤ κ s) → ∃ (δ' : ℝ) (G : ℝ × ℝ × ℝ → F), 0 < δ' ∧
        δ' ≤ δ₁ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ G
          (Icc 0 1 ×ˢ (Icc (c - δ') (c + δ') ×ˢ Icc (-1) 1)) ∧
        (∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ Icc (c - δ') (c + δ') ×ˢ Icc (-1 : ℝ) 1,
          G (j, q) = β j (q.1, squeeze (κ q.1) q.2)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, G (u, c, 0) = p) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (c - δ') c, G (u, s, 0) ∈ U₀) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc c (c + δ'), G (u, s, 0) ∈ U₁) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => G (u, s, 0)) (Icc (c - δ') (c + δ'))) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (c - δ') (c + δ'),
          Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => G (u, q))
            (Icc (c - δ') (c + δ') ×ˢ Icc (-1) 1) (s, 0)) := by
  obtain ⟨δ₁, K, hδ₁, hδ₁δ, hK, hthin⟩ :=
    exists_thin_in_chart hδ hβ (fun j hj => (hβp j hj).symm ▸ hpE)
  refine ⟨δ₁, K, hδ₁, hδ₁δ, hK, fun κ hκ hκK => ?_⟩
  let T : Set ℝ := Icc (-1) 1
  let J : Set ℝ := Icc (c - δ) (c + δ)
  let J₁ : Set ℝ := Icc (c - δ₁) (c + δ₁)
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hJJ : J₁ ⊆ J := Icc_subset_Icc (by linarith) (by linarith)
  have hcJ₁ : c ∈ J₁ := ⟨by linarith, by linarith⟩
  have hu₁ : UniqueDiffWithinAt ℝ J₁ c := uniqueDiffOn_Icc (by linarith) c hcJ₁
  let sq : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, squeeze (κ q.1) q.2)
  have hsq : ContDiff ℝ ∞ sq :=
    contDiff_fst.prodMk (contDiff_squeeze.comp ((hκ.comp contDiff_fst).prodMk contDiff_snd))
  let e : ℝ → ℝ × ℝ → ℂ := fun j q => E (β j (sq q))
  have hmem : ∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ J₁ ×ˢ T, β j (sq q) ∈ E.source := fun j hj q hq =>
    hthin j hj q.1 hq.1 _ (hκK q.1 hq.1) q.2 hq.2
  have hcore : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s, s ∈ J₁ →
      e j (s, 0) = E (β j (s, 0)) ∧ β j (s, 0) ∈ E.source := fun j hj s hs => by
    have h : sq (s, 0) = (s, 0) := by simp [sq]
    have := hmem j hj (s, 0) ⟨hs, h0T⟩
    rw [h] at this
    exact ⟨by simp only [e, h], this⟩
  have he : ∀ j ∈ ({0, 1} : Set ℝ), ContDiffOn ℝ ∞ (e j) (J₁ ×ˢ T) := fun j hj =>
    contMDiffOn_iff_contDiffOn.1 (hE.comp ((hβ j hj).comp hsq.contMDiff.contMDiffOn
      fun q hq => ⟨hJJ hq.1, squeeze_mem_Icc _ hq.2⟩) fun q hq => hmem j hj q hq)
  -- the ratios of the two bands at the time of the gate
  have hfd : ∀ j ∈ ({0, 1} : Set ℝ), MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (β j)
      (J ×ˢ T) (c, 0) := fun j hj =>
    (hβ j hj (c, 0) ⟨hJJ hcJ₁, h0T⟩).mdifferentiableWithinAt (by simp)
  have hd : ∀ j ∈ ({0, 1} : Set ℝ),
      derivWithin (fun t => e j (c, t)) T 0 = derivWithin (fun t => E (β j (c, t))) T 0 ∧
      derivWithin (fun r => e j (r, 0)) J₁ c = derivWithin (fun r => E (β j (r, 0))) J c := by
    intro j hj
    have hEd := (hE.contMDiffAt (E.open_source.mem_nhds ((hβp j hj).symm ▸ hpE))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine ⟨derivWithin_comp_squeeze (g := fun t => E (β j (c, t))) (κ c)
      (mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hEd.comp_mdifferentiableWithinAt
        (0 : ℝ) ((hfd j hj).comp (0 : ℝ) (f := fun r : ℝ => (c, r))
          ((contDiff_prodMk_right c).contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
            0).mdifferentiableWithinAt fun r hr => ⟨hJJ hcJ₁, hr⟩))), ?_⟩
    rw [derivWithin_congr (fun r hr => (hcore j hj r hr).1) (hcore j hj c hcJ₁).1]
    exact derivWithin_eq_of_subset hJJ
      (mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hEd.comp_mdifferentiableWithinAt
        c ((hfd j hj).comp c (f := fun r : ℝ => (r, (0 : ℝ)))
          ((contDiff_prodMk_left (0 : ℝ)).contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
            c).mdifferentiableWithinAt fun r hr => ⟨hr, h0T⟩))) hu₁
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have m1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have hp := im_div_mul_pos hE (hfd 0 m0) (hfd 1 m1) (hJJ hcJ₁)
    (uniqueDiffOn_Icc (by linarith) c (hJJ hcJ₁)) (hEt ▸ hE') ((hβp 0 m0).symm ▸ hpE)
    ((hβp 0 m0).trans (hβp 1 m1).symm) hsame
  rw [← (hd 0 m0).1, ← (hd 0 m0).2, ← (hd 1 m1).1, ← (hd 1 m1).2] at hp
  obtain ⟨δ', G, hδ', hδ'δ, hG, hGe, hG0, hGs, hGinj, hGimm⟩ :=
    exists_gateZone (e := e) hδ₁ he
      (fun j hj => by rw [(hcore j hj c hcJ₁).1, hβp j hj, hp0])
      (fun j hj s hs hsc => by
        obtain ⟨h1, h2⟩ := hcore j hj s hs
        rw [h1]
        rcases lt_or_gt_of_ne hsc with h | h
        · exact mul_pos_of_neg_of_neg (sub_neg.2 h)
            ((hside _ h2).1.1 (hβ₀ j hj s ⟨(hJJ hs).1, h⟩))
        · exact mul_pos (sub_pos.2 h) ((hside _ h2).2.1 (hβ₁ j hj s ⟨h, (hJJ hs).2⟩)))
      hp
  have hJ' : Icc (c - δ') (c + δ') ⊆ J₁ := Icc_subset_Icc (by linarith) (by linarith)
  have hsrc : ∀ z, E.symm z ∈ E.source := fun z => E.map_target (hEt ▸ mem_univ z)
  have hEs : ∀ z, E (E.symm z) = z := fun z => E.right_inv (hEt ▸ mem_univ z)
  refine ⟨δ', fun x => E.symm (G x), hδ', hδ'δ, ?_, fun j hj q hq => ?_, fun u hu => ?_,
    fun u hu s hs => ?_, fun u hu s hs => ?_, fun u hu x hx y hy hxy => ?_, fun u hu s hs => ?_⟩
  · exact hE'.comp hG.contMDiffOn fun x _ => mem_univ _
  · show E.symm (G (j, q)) = _
    rw [hGe j hj q hq]
    exact E.left_inv (hmem j hj q ⟨hJ' hq.1, hq.2⟩)
  · show E.symm (G (u, c, 0)) = p
    rw [hG0 u hu, ← hp0, E.left_inv hpE]
  · refine (hside _ (hsrc _)).1.2 ?_
    rw [hEs]
    exact neg_of_mul_pos_right (hGs u hu s ⟨hs.1, by linarith [hs.2]⟩ hs.2.ne)
      (sub_nonpos.2 hs.2.le)
  · refine (hside _ (hsrc _)).2.2 ?_
    rw [hEs]
    exact pos_of_mul_pos_right (hGs u hu s ⟨by linarith [hs.1], hs.2⟩ hs.1.ne')
      (sub_nonneg.2 hs.1.le)
  · refine hGinj u hu hx hy (E.symm.injOn ?_ ?_ hxy) <;> rw [E.symm_source, hEt] <;> trivial
  · have hfd' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => E.symm (G (u, q)))
        (Icc (c - δ') (c + δ') ×ˢ T) (s, 0) :=
      ((hE'.comp hG.contMDiffOn fun x _ => mem_univ _).comp
        (contDiff_prodMk_right u).contMDiff.contMDiffOn fun q hq => ⟨hu, hq⟩).mdifferentiableOn
          (by simp) _ ⟨hs, h0T⟩
    refine (injective_reading_iff hE (hEt ▸ hE') hfd' hs h0T
      (uniqueDiffOn_Icc (by linarith) s hs) (hT 0 h0T) (hsrc _)).2 ?_
    simp only [hEs]
    exact hGimm u hu s hs

end FurtherTheory.ColouredRelUnique
