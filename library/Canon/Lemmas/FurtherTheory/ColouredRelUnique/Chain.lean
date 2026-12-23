/-
A family of bands along a whole band which runs through several cells.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Piece
import Canon.Lemmas.Skein.Relative.GermTube

/-!
# A chain of pieces

Two bands pass the same points at the same times and run between consecutive ones in the same
cells, and near each of these times they are joined by a family of bands.  Then the zones and the
pieces between them glue to one family of bands, squeezed towards the cores away from the two ends.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_chain`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {N : ℕ} {t : Fin (N + 1) → ℝ}

/-- A point between the first and the last time lies between two consecutive ones. -/
theorem exists_between (hN : 0 < N) {s : ℝ} (hs : s ∈ Icc (t 0) (t (Fin.last N))) :
    ∃ k : Fin N, s ∈ Icc (t k.castSucc) (t k.succ) := by
  classical
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun k : Fin N => t k.castSucc ≤ s) (fun k => (k : ℕ))
    ⟨⟨0, hN⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.1⟩⟩
  refine ⟨k, (Finset.mem_filter.1 hk).2, le_of_not_gt fun h => ?_⟩
  rcases Nat.lt_or_ge ((k : ℕ) + 1) N with hk' | hk'
  · have he : (⟨k + 1, hk'⟩ : Fin N).castSucc = k.succ := Fin.ext rfl
    have := hmax ⟨k + 1, hk'⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [he]; exact h.le⟩)
    simp at this
  · rw [show k.succ = Fin.last N from Fin.ext (by simp; omega)] at h
    exact h.not_ge hs.2

/-- Two different times are at least a gap apart. -/
theorem lt_abs_sub (hm : StrictMono t) {d : ℝ} (hd : ∀ k : Fin N, d < t k.succ - t k.castSucc)
    {k k' : Fin (N + 1)} (h : k ≠ k') : d < |t k - t k'| := by
  wlog hlt : k < k' generalizing k k'
  · rw [abs_sub_comm]
    exact this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)
  have hk : (k : ℕ) < N := by omega
  have h1 : t (⟨k, hk⟩ : Fin N).succ ≤ t k' := hm.monotone (Fin.le_iff_val_le_val.2
    (by simp; omega))
  have h2 := hd ⟨k, hk⟩
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hm hlt))]
  rw [show (⟨k, hk⟩ : Fin N).castSucc = k from Fin.ext rfl] at h2
  linarith

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- **The family of bands along a chain of pieces.** -/
theorem exists_chain (hN : 0 < N) (hm : StrictMono t) (ht0 : t 0 = 0) (ht1 : t (Fin.last N) = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδt : ∀ k : Fin N, 2 * δ < t k.succ - t k.castSucc)
    {ψ : Fin N → OpenPartialHomeomorph F ℂ} (hψt : ∀ k, (ψ k).target = univ)
    (hψ : ∀ k, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (ψ k) (ψ k).source)
    (hψ' : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (ψ k).symm univ)
    {β : ℝ → ℝ × ℝ → F} (hβ : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (β j) bandRect)
    (hβi : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (β j) bandRect (s, 0)))
    (hβc : ∀ j ∈ ({0, 1} : Set ℝ), ∀ k : Fin N,
      InjOn (fun s => β j (s, 0)) (Icc (t k.castSucc) (t k.succ)))
    (hβm : ∀ j ∈ ({0, 1} : Set ℝ), ∀ k : Fin N, ∀ s ∈ Ioo (t k.castSucc) (t k.succ),
      β j (s, 0) ∈ (ψ k).source)
    {p : Fin (N + 1) → F}
    (hp : ∀ k : Fin N, p k.castSucc ∉ (ψ k).source ∧ p k.succ ∉ (ψ k).source ∧
      p k.castSucc ≠ p k.succ)
    {G : Fin (N + 1) → ℝ × ℝ × ℝ → F}
    (hG : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (G k)
      (Icc 0 1 ×ˢ ((Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1) 1)))
    (hGβ : ∀ k, ∀ j ∈ ({0, 1} : Set ℝ),
      ∀ q ∈ (Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1 : ℝ) 1, G k (j, q) = β j q)
    (hG0 : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, G k (u, t k, 0) = p k)
    (hGl : ∀ (k : Fin N), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (t k.castSucc) (t k.castSucc + δ),
      G k.castSucc (u, s, 0) ∈ (ψ k).source)
    (hGr : ∀ (k : Fin N), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (t k.succ - δ) (t k.succ),
      G k.succ (u, s, 0) ∈ (ψ k).source)
    (hGc : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
      InjOn (fun s => G k (u, s, 0)) (Icc (t k - δ) (t k + δ) ∩ Icc 0 1))
    (hGi : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (t k - δ) (t k + δ) ∩ Icc (0 : ℝ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => G k (u, q))
        ((Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1) 1) (s, 0))) :
    ∃ (η : ℝ) (κ : ℝ → ℝ) (H : ℝ × ℝ × ℝ → F), 0 < η ∧ η < δ ∧ ContDiff ℝ ∞ κ ∧
      (∀ s, s ≤ η ∨ 1 - η ≤ s → κ s = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ H (Icc 0 1 ×ˢ bandRect) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ bandRect, q.1 ≤ η → H (u, q) = G 0 (u, q)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ bandRect, 1 - η ≤ q.1 → H (u, q) = G (Fin.last N) (u, q)) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ bandRect, H (j, q) = β j (q.1, squeeze (κ q.1) q.2)) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, H (u, t k, 0) = p k) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ k : Fin N, ∀ s ∈ Ioo (t k.castSucc) (t k.succ),
        H (u, s, 0) ∈ (ψ k).source) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => H (u, q)) bandRect (s, 0) ((0, 1) : ℝ × ℝ) ≠ 0 := by
  classical
  let I : Set ℝ := Icc 0 1
  let T : Set ℝ := Icc (-1) 1
  let Z : Fin (N + 1) → Set ℝ := fun k => Icc (t k - δ) (t k + δ) ∩ Icc 0 1
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have htI : ∀ k, t k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨ht0 ▸ hm.monotone (Fin.zero_le k), ht1 ▸ hm.monotone (Fin.le_last k)⟩
  have hgap : ∀ k : Fin N, t k.castSucc < t k.succ := fun k => by linarith [hδt k]
  have hzl : ∀ k : Fin N, Icc (t k.castSucc) (t k.castSucc + δ) ⊆ Z k.castSucc := fun k s hs =>
    ⟨⟨by linarith [hs.1], hs.2⟩, (htI _).1.trans hs.1,
      by linarith [hs.2, hδt k, (htI k.succ).2]⟩
  have hzr : ∀ k : Fin N, Icc (t k.succ - δ) (t k.succ) ⊆ Z k.succ := fun k s hs =>
    ⟨⟨hs.1, by linarith [hs.2]⟩, by linarith [hs.1, hδt k, (htI k.castSucc).1],
      hs.2.trans (htI _).2⟩
  have hpiece : ∀ k : Fin N, Icc (t k.castSucc) (t k.succ) ⊆ Icc 0 1 := fun k =>
    Icc_subset_Icc (htI _).1 (htI _).2
  have hcoreI : ∀ (j : ℝ) (q : Set ℝ), MapsTo (fun s : ℝ => (j, s, (0 : ℝ))) q ({j} ×ˢ (q ×ˢ T)) :=
    fun j q s hs => ⟨rfl, hs, h0T⟩
  -- the cores of the pieces
  have hcore : ∀ k : Fin N, ∃ (c : ℝ × ℝ → ℂ) (η₀ : ℝ), 0 < η₀ ∧ η₀ ≤ δ / 4 ∧
      ContDiffOn ℝ ∞ c (I ×ˢ Ioo (t k.castSucc) (t k.succ)) ∧
      (∀ u ∈ I, ∀ s ∈ Ioc (t k.castSucc) (t k.castSucc + δ / 2),
        c (u, s) = ψ k (G k.castSucc (u, s, 0))) ∧
      (∀ u ∈ I, ∀ s ∈ Ico (t k.succ - δ / 2) (t k.succ), c (u, s) = ψ k (G k.succ (u, s, 0))) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioo (t k.castSucc) (t k.succ), c (j, s) = ψ k (β j (s, 0))) ∧
      ∀ η ∈ Ioc 0 η₀, ∀ u ∈ I,
        (∀ s ∈ Ioc (t k.castSucc + η) (t k.succ - η), c (u, s) ≠ c (u, t k.castSucc + η)) ∧
          ∀ s ∈ Ico (t k.castSucc + η) (t k.succ - η), c (u, s) ≠ c (u, t k.succ - η) := by
    intro k
    let mid : ℝ := (t k.castSucc + t k.succ) / 2
    let g : ℝ × ℝ → F := fun x =>
      if x.2 ≤ mid then G k.castSucc (x.1, x.2, 0) else G k.succ (x.1, x.2, 0)
    have hgl : ∀ (u : ℝ), ∀ s ∈ Icc (t k.castSucc) (t k.castSucc + δ),
        g (u, s) = G k.castSucc (u, s, 0) := fun u s hs =>
      if_pos (by simp only [mid]; linarith [hs.2, hδt k] : s ≤ mid)
    have hgr : ∀ (u : ℝ), ∀ s ∈ Icc (t k.succ - δ) (t k.succ),
        g (u, s) = G k.succ (u, s, 0) := fun u s hs =>
      if_neg (by simp only [mid, not_le]; linarith [hs.1, hδt k] : ¬ s ≤ mid)
    have hincl : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.1, x.2, (0 : ℝ)) := by fun_prop
    obtain ⟨c, η₀, h1, h2, h3, h4, h5, h6⟩ := exists_core (ψ := ψ k) (hψt k) (hψ k) hδ
      (hδt k) (g := g) (b := fun j s => β j (s, 0)) (p₀ := p k.castSucc) (p₁ := p k.succ)
      (((hG k.castSucc).comp hincl.contMDiff.contMDiffOn fun x hx =>
        ⟨hx.1, hzl k hx.2, h0T⟩).congr fun x hx => hgl x.1 x.2 hx.2)
      (((hG k.succ).comp hincl.contMDiff.contMDiffOn fun x hx =>
        ⟨hx.1, hzr k hx.2, h0T⟩).congr fun x hx => hgr x.1 x.2 hx.2)
      (fun j hj => (hβ j hj).comp
        ((by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (s, (0 : ℝ))).contMDiff.contMDiffOn)
        fun s hs => ⟨hpiece k hs, h0T⟩)
      (fun j hj s hs => hs.elim
        (fun h => (hgl j s h).trans (hGβ _ j hj (s, 0) ⟨hzl k h, h0T⟩))
        fun h => (hgr j s h).trans (hGβ _ j hj (s, 0) ⟨hzr k h, h0T⟩))
      (fun u hu => (hgl u _ (left_mem_Icc.2 (by linarith))).trans (hG0 _ u hu))
      (fun u hu => (hgr u _ (right_mem_Icc.2 (by linarith))).trans (hG0 _ u hu))
      (hp k).1 (hp k).2.1 (hp k).2.2
      (fun u hu s hs => by rw [hgl u s (Ioc_subset_Icc_self hs)]; exact hGl k u hu s hs)
      (fun u hu s hs => by rw [hgr u s (Ico_subset_Icc_self hs)]; exact hGr k u hu s hs)
      (fun j hj s hs => hβm j hj k s hs)
      (fun u hu x hx y hy hxy => hGc _ u hu (hzl k hx) (hzl k hy)
        (by simpa [hgl u x hx, hgl u y hy] using hxy))
      (fun u hu x hx y hy hxy => hGc _ u hu (hzr k hx) (hzr k hy)
        (by simpa [hgr u x hx, hgr u y hy] using hxy))
    refine ⟨c, η₀, h1, h2, h3, fun u hu s hs => ?_, fun u hu s hs => ?_, h5, h6⟩
    · rw [h4 u hu s (.inl hs), hgl u s ⟨hs.1.le, by linarith [hs.2]⟩]
    · rw [h4 u hu s (.inr hs), hgr u s ⟨by linarith [hs.1], hs.2.le⟩]
  choose c η₀ hη₀ hη₀δ hc hcl hcr hcβ hcne using hcore
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set η := Finset.univ.inf' Finset.univ_nonempty η₀
  have hη : 0 < η := (Finset.lt_inf'_iff _).2 fun k _ => hη₀ k
  have hηle : ∀ k, η ≤ η₀ k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hηδ : η ≤ δ / 4 := (hηle ⟨0, hN⟩).trans (hη₀δ _)
  let A : Fin N → ℝ := fun k => t k.castSucc + η
  let B : Fin N → ℝ := fun k => t k.succ - η
  have hAB : ∀ k, t k.castSucc < A k ∧ A k < t k.castSucc + δ / 2 ∧
      t k.succ - δ / 2 < B k ∧ B k < t k.succ ∧ t k.castSucc + δ / 2 < t k.succ - δ / 2 :=
    fun k => ⟨by simp only [A]; linarith, by simp only [A]; linarith,
      by simp only [B]; linarith, by simp only [B]; linarith, by linarith [hδt k]⟩
  have hzA : ∀ k : Fin N, Icc (A k) (t k.castSucc + δ / 2) ⊆ Z k.castSucc := fun k s hs =>
    hzl k ⟨(hAB k).1.le.trans hs.1, by linarith [hs.2]⟩
  have hzB : ∀ k : Fin N, Icc (t k.succ - δ / 2) (B k) ⊆ Z k.succ := fun k s hs =>
    hzr k ⟨by linarith [hs.1], hs.2.trans (hAB k).2.2.2.1.le⟩
  have hR : UniqueDiffOn ℝ bandRect := (uniqueDiffOn_Icc zero_lt_one).prod hT
  -- the pieces
  have hpieces : ∀ k : Fin N, ∃ (K a₁ b₁ : ℝ), 0 < K ∧ A k < a₁ ∧
      a₁ < t k.castSucc + δ / 2 ∧ t k.succ - δ / 2 < b₁ ∧ b₁ < B k ∧
      ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ → (∀ s ∈ Icc (A k) (B k), K ≤ κ s) → ∃ H : ℝ × ℝ × ℝ → F,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ H (I ×ˢ (Icc (A k) (B k) ×ˢ T)) ∧
        (∀ u ∈ I, ∀ s ∈ Icc (A k) a₁, ∀ r ∈ T,
          H (u, s, r) = G k.castSucc (u, s, squeeze (κ s) r)) ∧
        (∀ u ∈ I, ∀ s ∈ Icc b₁ (B k), ∀ r ∈ T,
          H (u, s, r) = G k.succ (u, s, squeeze (κ s) r)) ∧
        (∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (A k) (B k), ∀ r ∈ T,
          H (j, s, r) = β j (s, squeeze (κ s) r)) ∧
        ∀ u ∈ I, ∀ s ∈ Icc (A k) (B k), H (u, s, 0) ∈ (ψ k).source ∧
          derivWithin (fun r => ψ k (H (u, s, r))) T 0 ≠ 0 := by
    intro k
    obtain ⟨hA1, hA2, hB1, hB2, hmid⟩ := hAB k
    have hsub : Icc (A k) (B k) ⊆ Ioo (t k.castSucc) (t k.succ) := fun s hs =>
      ⟨hA1.trans_le hs.1, hs.2.trans_lt hB2⟩
    have hsubI : Icc (A k) (B k) ⊆ Icc 0 1 := fun s hs =>
      hpiece k (Ioo_subset_Icc_self (hsub hs))
    have hrest : ∀ (i : Fin (N + 1)) (lo hi : ℝ), lo < hi → Icc lo hi ⊆ Z i → ∀ u ∈ I,
        ∀ s ∈ Icc lo hi, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
          (fun q => G i (u, q)) (Icc lo hi ×ˢ T) (s, 0)) := fun i lo hi hlh hsub u hu s hs => by
      have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => G i (u, q)) (Z i ×ˢ T)
          (s, 0) := ((hG i).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn
        fun q hq => ⟨hu, hq⟩).mdifferentiableOn (by simp) _ ⟨hsub hs, h0T⟩
      rw [mfderivWithin_subset (prod_mono_left hsub)
        (((uniqueDiffOn_Icc hlh).prod hT) (s, 0) ⟨hs, h0T⟩).uniqueMDiffWithinAt hd]
      exact hGi i u hu s (hsub hs)
    exact exists_piece (hψt k) (hψ k) (hψ' k) (a := A k) (a₃ := t k.castSucc + δ / 2)
      (b₃ := t k.succ - δ / 2) (b' := B k) hA2 hmid hB1 (Gl := G k.castSucc) (Gr := G k.succ)
      (β := β) (c := c k)
      ((hG _).mono (prod_mono_right (prod_mono_left (hzA k))))
      ((hG _).mono (prod_mono_right (prod_mono_left (hzB k))))
      (fun j hj => (hβ j hj).mono (prod_mono_left hsubI))
      (fun j hj q hq => hGβ _ j hj q ⟨hzA k hq.1, hq.2⟩)
      (fun j hj q hq => hGβ _ j hj q ⟨hzB k hq.1, hq.2⟩)
      (fun u hu s hs => hGl k u hu s ⟨hA1.trans_le hs.1, by linarith [hs.2]⟩)
      (fun u hu s hs => hGr k u hu s ⟨by linarith [hs.1], hs.2.trans_lt hB2⟩)
      (fun j hj s hs => hβm j hj k s (hsub hs))
      ((hc k).mono (prod_mono_right hsub))
      (fun u hu s hs => hcl k u hu s ⟨hA1.trans_le hs.1, hs.2⟩)
      (fun u hu s hs => hcr k u hu s ⟨hs.1, hs.2.trans_lt hB2⟩)
      (fun j hj s hs => hcβ k j hj s (hsub hs))
      (fun j hj => (hβc j hj k).mono fun s hs => Ioo_subset_Icc_self (hsub hs))
      (fun u hu => (hcne k η ⟨hη, hηle k⟩ u hu).1)
      (fun u hu => (hcne k η ⟨hη, hηle k⟩ u hu).2)
      (hrest _ _ _ hA2 (hzA k)) (hrest _ _ _ hB1 (hzB k))
      (fun j hj s hs => by
        rw [mfderivWithin_subset (prod_mono_left hsubI)
          (((uniqueDiffOn_Icc (hA2.trans (hmid.trans hB1))).prod hT) (s, 0)
            ⟨hs, h0T⟩).uniqueMDiffWithinAt
          ((hβ j hj).mdifferentiableOn (by simp) _ ⟨hsubI hs, h0T⟩)]
        exact hβi j hj s (hsubI hs))
  choose K a₁ b₁ hK ha1 ha3 hb3 hb1 hH using hpieces
  let κ : ℝ → ℝ := fun s => (∑ k, K k) * (Real.smoothTransition ((s - η / 2) / (η / 2)) *
    Real.smoothTransition ((1 - η / 2 - s) / (η / 2)))
  have hη2 : 0 < η / 2 := half_pos hη
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))
  have hκ0 : ∀ s, s ≤ η / 2 ∨ 1 - η / 2 ≤ s → κ s = 0 := by
    rintro s (h | h)
    · simp [κ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hη2.le)]
    · simp [κ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hη2.le)]
  have hκK : ∀ k, ∀ s ∈ Icc (A k) (B k), K k ≤ κ s := fun k s hs => by
    have h1 : η ≤ s := le_trans (by simp only [A]; linarith [(htI k.castSucc).1]) hs.1
    have h2 : s ≤ 1 - η := hs.2.trans (by simp only [B]; linarith [(htI k.succ).2])
    simp only [κ, Real.smoothTransition.one_of_one_le
      ((one_le_div hη2).2 (by linarith : η / 2 ≤ s - η / 2)),
      Real.smoothTransition.one_of_one_le ((one_le_div hη2).2 (by linarith : η / 2 ≤ 1 - η / 2 - s)),
      mul_one]
    exact Finset.single_le_sum (fun i _ => (hK i).le) (Finset.mem_univ k)
  choose H hHs hHl hHr hHe hHψ using fun k => hH k κ hκ (hκK k)
  -- glue
  let sq : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, x.2.1, squeeze (κ x.2.1) x.2.2)
  let Htot : ℝ × ℝ × ℝ → F := fun x =>
    if h : ∃ k, |x.2.1 - t k| ≤ η then G h.choose (sq x)
    else if h' : ∃ k : Fin N, x.2.1 ∈ Icc (A k) (B k) then H h'.choose x else p 0
  have hsep : ∀ {k k' : Fin (N + 1)} {s : ℝ}, |s - t k| ≤ η → |s - t k'| ≤ η → k = k' := by
    intro k k' s h h'
    by_contra hne
    have h1 := lt_abs_sub hm (d := 2 * δ) hδt hne
    have h2 := abs_sub_le (t k) s (t k')
    rw [abs_sub_comm (t k) s] at h2
    linarith
  have hzone : ∀ k : Fin (N + 1), ∀ x : ℝ × ℝ × ℝ, |x.2.1 - t k| ≤ η → Htot x = G k (sq x) := by
    intro k x h
    have he : ∃ k, |x.2.1 - t k| ≤ η := ⟨k, h⟩
    simp only [Htot, dif_pos he]
    rw [hsep he.choose_spec h]
  have hinner : ∀ (k : Fin N) (i : Fin (N + 1)) (s : ℝ), s ∈ Ioo (A k) (B k) → η < |s - t i| := by
    intro k i s hs
    rcases le_or_gt (i : ℕ) k with h | h
    · have h1 : t i ≤ t k.castSucc := hm.monotone (Fin.le_iff_val_le_val.2 (by simpa using h))
      rw [abs_of_pos (by linarith [(hAB k).1, hs.1] : 0 < s - t i)]
      have := hs.1
      simp only [A] at this
      linarith
    · have h1 : t k.succ ≤ t i := hm.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))
      rw [abs_of_neg (by linarith [(hAB k).2.2.2.1, hs.2] : s - t i < 0)]
      have := hs.2
      simp only [B] at this
      linarith
  have hHtot : ∀ k : Fin N, ∀ x ∈ I ×ˢ (Icc (A k) (B k) ×ˢ T), Htot x = H k x := by
    intro k x hx
    obtain ⟨u, s, r⟩ := x
    obtain ⟨hu, (hs : s ∈ Icc (A k) (B k)), hr⟩ := hx
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [hzone k.castSucc _ (by
        show |s - t k.castSucc| ≤ η
        rw [← h, add_sub_cancel_left, abs_of_pos hη])]
      exact (hHl k u hu s ⟨hs.1, h.symm.le.trans (ha1 k).le⟩ r hr).symm
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · rw [hzone k.succ _ (by
        show |s - t k.succ| ≤ η
        rw [h', sub_sub_cancel_left, abs_neg, abs_of_pos hη])]
      exact (hHr k u hu s ⟨(hb1 k).le.trans h'.symm.le, hs.2⟩ r hr).symm
    have hn : ¬∃ i, |s - t i| ≤ η := fun ⟨i, hi⟩ => (hinner k i s ⟨h, h'⟩).not_ge hi
    have hex : ∃ i : Fin N, s ∈ Icc (A i) (B i) := ⟨k, hs⟩
    simp only [Htot, dif_neg hn, dif_pos hex]
    have hsp : s ∈ Icc (A hex.choose) (B hex.choose) := hex.choose_spec
    generalize hex.choose = i at hsp ⊢
    rcases lt_trichotomy i k with hlt | he | hlt
    · have h1 : t i.succ ≤ t k.castSucc :=
        hm.monotone (Fin.le_iff_val_le_val.2 (by have := Fin.lt_def.1 hlt; simp; omega))
      have := hsp.2
      simp only [B] at this
      simp only [A] at h
      linarith
    · rw [he]
    · have h1 : t k.succ ≤ t i.castSucc :=
        hm.monotone (Fin.le_iff_val_le_val.2 (by have := Fin.lt_def.1 hlt; simp; omega))
      have := hsp.1
      simp only [A] at this
      simp only [B] at h'
      linarith
  have hcase : ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ i, |s - t i| ≤ η) ∨ ∃ k : Fin N, s ∈ Ioo (A k) (B k) := by
    intro s hs
    obtain ⟨k, hk⟩ := exists_between (t := t) hN (show s ∈ Icc (t 0) (t (Fin.last N)) by
      rw [ht0, ht1]; exact hs)
    rcases le_or_gt s (A k) with h | h
    · exact .inl ⟨k.castSucc, abs_le.2 ⟨by linarith [hk.1], by simp only [A] at h; linarith⟩⟩
    rcases le_or_gt (B k) s with h' | h'
    · exact .inl ⟨k.succ, abs_le.2 ⟨by simp only [B] at h'; linarith, by linarith [hk.2]⟩⟩
    · exact .inr ⟨k, h, h'⟩
  have hnear : ∀ i s, |s - t i| ≤ η → ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] s,
      y ∈ Z i ∧ ∀ u ∈ I, ∀ r ∈ T, Htot (u, y, r) = G i (sq (u, y, r)) := by
    intro i s hsi
    obtain ⟨hs1, hs2⟩ := abs_le.1 hsi
    have hup : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] s, y ≤ t i + δ ∧
        (t i + η < y → ∀ u ∈ I, ∀ r ∈ T, Htot (u, y, r) = G i (sq (u, y, r))) := by
      rcases Nat.lt_or_ge (i : ℕ) N with h | h
      · let k : Fin N := ⟨i, h⟩
        have hki : k.castSucc = i := Fin.ext rfl
        have ha := ha1 k
        have hb := ha3 k
        simp only [A, hki] at ha hb
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s < a₁ k by linarith))]
          with y hy
        simp only [mem_Iio] at hy
        refine ⟨by linarith, fun hyl u hu r hr => ?_⟩
        have hyk : y ∈ Icc (A k) (B k) := ⟨by simp only [A, hki]; linarith, by
          have := (hAB k).2.2.1
          have := (hAB k).2.2.2.2
          simp only [hki] at this
          linarith⟩
        rw [hHtot k (u, y, r) ⟨hu, hyk, hr⟩, hHl k u hu y ⟨hyk.1, hy.le⟩ r hr, hki]
      · have hlast : i = Fin.last N := Fin.ext (by simp; omega)
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hlast, ht1]
        exact ⟨by linarith [hy.2], fun hyl => absurd hy.2 (by linarith)⟩
    have hdown : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] s, t i - δ ≤ y ∧
        (y < t i - η → ∀ u ∈ I, ∀ r ∈ T, Htot (u, y, r) = G i (sq (u, y, r))) := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · have hzero : i = 0 := Fin.ext h
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hzero, ht0]
        exact ⟨by linarith [hy.1], fun hyl => absurd hy.1 (by linarith)⟩
      · let k : Fin N := ⟨i - 1, by omega⟩
        have hki : k.succ = i := Fin.ext (by simp [k]; omega)
        have hb := hb1 k
        have ha := hb3 k
        simp only [B, hki] at hb ha
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show b₁ k < s by linarith))]
          with y hy
        simp only [mem_Ioi] at hy
        refine ⟨by linarith, fun hyl u hu r hr => ?_⟩
        have hyk : y ∈ Icc (A k) (B k) := ⟨by
          have := (hAB k).2.1
          have := (hAB k).2.2.2.2
          simp only [hki] at this
          linarith, by simp only [B, hki]; linarith⟩
        rw [hHtot k (u, y, r) ⟨hu, hyk, hr⟩, hHr k u hu y ⟨hy.le, hyk.2⟩ r hr, hki]
    filter_upwards [hup, hdown, self_mem_nhdsWithin] with y h1 h2 hy
    refine ⟨⟨⟨h2.1, h1.1⟩, hy⟩, fun u hu r hr => ?_⟩
    rcases le_or_gt y (t i + η) with h | h
    · rcases le_or_gt (t i - η) y with h' | h'
      · exact hzone i _ (abs_le.2 ⟨by show -η ≤ y - t i; linarith,
          by show y - t i ≤ η; linarith⟩)
      · exact h2.2 h' u hu r hr
    · exact h1.2 h u hu r hr
  have hsq : ContDiff ℝ ∞ sq := contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_squeeze.comp ((hκ.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))))
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ Htot (I ×ˢ bandRect) := by
    rintro ⟨u, s, r⟩ ⟨hu, hs, hr⟩
    have hpr : Tendsto (fun y : ℝ × ℝ × ℝ => y.2.1) (𝓝[I ×ˢ bandRect] (u, s, r))
        (𝓝[Icc (0 : ℝ) 1] s) :=
      ((continuous_fst.comp continuous_snd).continuousWithinAt).tendsto_nhdsWithin
        fun y hy => hy.2.1
    rcases hcase s hs with ⟨i, hi⟩ | ⟨k, hk⟩
    · have hsi : s ∈ Z i :=
        ⟨⟨by linarith [(abs_le.1 hi).1], by linarith [(abs_le.1 hi).2]⟩, hs⟩
      have hev := hpr.eventually (hnear i s hi)
      have hnhd : I ×ˢ (Z i ×ˢ T) ∈ 𝓝[I ×ˢ bandRect] ((u, s, r) : ℝ × ℝ × ℝ) := by
        filter_upwards [hev, self_mem_nhdsWithin] with y hy hy'
        exact ⟨hy'.1, hy.1, hy'.2.2⟩
      have hcomp : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun y => G i (sq y))
          (I ×ˢ (Z i ×ˢ T)) :=
        (hG i).comp hsq.contMDiff.contMDiffOn fun y hy => ⟨hy.1, hy.2.1, squeeze_mem_Icc _ hy.2.2⟩
      refine ((hcomp (u, s, r) ⟨hu, hsi, hr⟩).mono_of_mem_nhdsWithin hnhd).congr_of_eventuallyEq
        ?_ ?_
      · filter_upwards [hev, self_mem_nhdsWithin] with y hy hy'
        exact hy.2 y.1 hy'.1 y.2.2 hy'.2.2
      · exact hzone i _ hi
    · refine ((hHs k) (u, s, r) ⟨hu, Ioo_subset_Icc_self hk, hr⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem self_mem_nhdsWithin
            (hpr (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hk.1 hk.2))))
            fun y hy => ⟨hy.1.1, Ioo_subset_Icc_self hy.2, hy.1.2.2⟩) |>.congr_of_eventuallyEq
        ?_ (hHtot k _ ⟨hu, Ioo_subset_Icc_self hk, hr⟩)
      filter_upwards [self_mem_nhdsWithin,
        hpr (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hk.1 hk.2))] with y hy hy'
      exact hHtot k _ ⟨hy.1, Ioo_subset_Icc_self hy', hy.2.2⟩
  refine ⟨η / 2, κ, Htot, hη2, by linarith, hκ, hκ0, hsmooth, fun u hu q hq hqη => ?_,
    fun u hu q hq hqη => ?_, fun j hj q hq => ?_, fun k u hu => ?_, fun u hu k s hs => ?_,
    fun u hu s hs => ?_⟩
  · rw [hzone 0 (u, q) (by
      show |q.1 - t 0| ≤ η
      rw [ht0, sub_zero, abs_of_nonneg hq.1.1]; linarith)]
    show G 0 (u, q.1, squeeze (κ q.1) q.2) = _
    rw [hκ0 q.1 (.inl hqη), squeeze_zero_left]
  · rw [hzone (Fin.last N) (u, q) (by
      show |q.1 - t (Fin.last N)| ≤ η
      rw [ht1, abs_le]; constructor <;> linarith [hq.1.2])]
    show G (Fin.last N) (u, q.1, squeeze (κ q.1) q.2) = _
    rw [hκ0 q.1 (.inr hqη), squeeze_zero_left]
  · rcases hcase q.1 hq.1 with ⟨i, hi⟩ | ⟨k, hk⟩
    · rw [hzone i (j, q) hi]
      exact hGβ i j hj _ ⟨⟨⟨by linarith [(abs_le.1 hi).1], by linarith [(abs_le.1 hi).2]⟩, hq.1⟩,
        squeeze_mem_Icc _ hq.2⟩
    · rw [hHtot k (j, q) ⟨by rcases hj with rfl | rfl <;> simp [I], Ioo_subset_Icc_self hk, hq.2⟩]
      exact hHe k j hj q.1 (Ioo_subset_Icc_self hk) q.2 hq.2
  · rw [hzone k (u, t k, 0) (by show |t k - t k| ≤ η; simp [hη.le])]
    show G k (u, t k, squeeze (κ (t k)) 0) = _
    rw [squeeze_zero_right, hG0 k u hu]
  · rcases le_or_gt s (A k) with h | h
    · rw [hzone k.castSucc (u, s, 0) (abs_le.2 ⟨by show -η ≤ s - _; linarith [hs.1],
        by show s - _ ≤ η; simp only [A] at h; linarith⟩)]
      show G k.castSucc (u, s, squeeze (κ s) 0) ∈ _
      rw [squeeze_zero_right]
      exact hGl k u hu s ⟨hs.1, by simp only [A] at h; linarith⟩
    rcases le_or_gt (B k) s with h' | h'
    · rw [hzone k.succ (u, s, 0) (abs_le.2 ⟨by show -η ≤ s - _; simp only [B] at h'; linarith,
        by show s - _ ≤ η; linarith [hs.2]⟩)]
      show G k.succ (u, s, squeeze (κ s) 0) ∈ _
      rw [squeeze_zero_right]
      exact hGr k u hu s ⟨by simp only [B] at h'; linarith, hs.2⟩
    rw [hHtot k (u, s, 0) ⟨hu, ⟨h.le, h'.le⟩, h0T⟩]
    exact (hHψ k u hu s ⟨h.le, h'.le⟩).1
  · have hJ : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
    have hHd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => Htot (u, q)) bandRect (s, 0) :=
      (hsmooth.comp (contDiff_prodMk_right u).contMDiff.contMDiffOn fun q hq => ⟨hu, hq⟩
        ).mdifferentiableOn (by simp) _ ⟨hs, h0T⟩
    rcases hcase s hs with ⟨i, hi⟩ | ⟨k, hk⟩
    · have hsi : s ∈ Z i :=
        ⟨⟨by linarith [(abs_le.1 hi).1], by linarith [(abs_le.1 hi).2]⟩, hs⟩
      -- read in a chart at the point
      let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
        Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
      let φ : OpenPartialHomeomorph F ℂ :=
        (chartAt (EuclideanSpace ℝ (Fin 2)) (Htot (u, s, 0))).transHomeomorph e.toHomeomorph
      have hφ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ φ φ.source :=
        e.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := Htot (u, s, 0)))
      have hφ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ.symm φ.target :=
        (contMDiffOn_chart_symm (x := Htot (u, s, 0))).comp e.symm.contDiff.contMDiff.contMDiffOn
          fun z hz => hz
      have hmem : Htot (u, s, 0) ∈ φ.source := mem_chart_source _ _
      refine (crossField_reading_iff (J := Icc (0 : ℝ) 1) (T := T) hφ hφ' hHd hs h0T hJ
        (hT 0 h0T) hmem).2 ?_
      have hGd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => G i (u, q)) (Z i ×ˢ T) (s, 0) :=
        ((hG i).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn
          fun q hq => ⟨hu, hq⟩).mdifferentiableOn (by simp) _ ⟨hsi, h0T⟩
      have hGs : G i (u, s, 0) = Htot (u, s, 0) := by
        rw [hzone i (u, s, 0) hi]
        show _ = G i (u, s, squeeze (κ s) 0)
        rw [squeeze_zero_right]
      have hZu : UniqueDiffWithinAt ℝ (Z i) s := by
        have hlh : max (t i - δ) 0 < min (t i + δ) 1 := max_lt
          (lt_min (by linarith) (by linarith [(htI i).2]))
          (lt_min (by linarith [(htI i).1]) one_pos)
        have hZi : Z i = Icc (max (t i - δ) 0) (min (t i + δ) 1) := Icc_inter_Icc
        rw [hZi] at hsi ⊢
        exact uniqueDiffOn_Icc hlh s hsi
      have hinj := (injective_reading_iff hφ hφ' hGd hsi h0T hZu (hT 0 h0T)
        (hGs.symm ▸ hmem : G i (u, s, 0) ∈ φ.source)).1 (hGi i u hu s hsi)
      have hne : derivWithin (fun r => φ (G i (u, s, r))) T 0 ≠ 0 := fun h => hinj (by simp [T] at h; simp [h, T])
      have hgd : DifferentiableWithinAt ℝ (fun r => φ (G i (u, s, r))) T 0 :=
        mdifferentiableWithinAt_iff_differentiableWithinAt.1
          (((hφ.contMDiffAt (φ.open_source.mem_nhds (hGs.symm ▸ hmem))).mdifferentiableAt (by simp)
            ).comp_mdifferentiableWithinAt (0 : ℝ) (hGd.comp (0 : ℝ) (f := fun r : ℝ => (s, r))
              ((contDiff_prodMk_right s).contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
                0).mdifferentiableWithinAt fun r hr => ⟨hsi, hr⟩))
      rw [derivWithin_congr (fun r hr => congrArg φ (hzone i (u, s, r) hi))
        (congrArg φ (hzone i (u, s, 0) hi))]
      show derivWithin (fun r => φ (G i (u, s, squeeze (κ s) r))) T 0 ≠ 0
      rwa [derivWithin_comp_squeeze (g := fun r => φ (G i (u, s, r))) (κ s) hgd]
    · have hk' := Ioo_subset_Icc_self hk
      have hmem : Htot (u, s, 0) ∈ (ψ k).source := by
        rw [hHtot k (u, s, 0) ⟨hu, hk', h0T⟩]
        exact (hHψ k u hu s hk').1
      refine (crossField_reading_iff (J := Icc (0 : ℝ) 1) (T := T) (hψ k)
        (by rw [hψt k]; exact hψ' k) hHd hs h0T hJ (hT 0 h0T) hmem).2 ?_
      rw [derivWithin_congr (fun r hr => congrArg (ψ k) (hHtot k (u, s, r) ⟨hu, hk', hr⟩))
        (congrArg (ψ k) (hHtot k (u, s, 0) ⟨hu, hk', h0T⟩))]
      exact (hHψ k u hu s hk').2

end FurtherTheory.ColouredRelUnique
