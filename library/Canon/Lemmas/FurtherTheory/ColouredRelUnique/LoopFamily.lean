/-
A family of shadows between two closed bands with one walk.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Chain
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.LoopZones
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.OpenCells
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.PeriodicExtend
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Stages

/-!
# Families of shadows between two closed bands

Two closed bands with the same walk are squeezed, joined piece by piece, and released again.

## Main results

* `FurtherTheory.ColouredRelUnique.IsLoopPair.exists_family`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ} {N : ℕ}
  {t : Fin (N + 1) → ℝ} {cell : Fin N → Fin nV ⊕ Fin nE} {b : ℝ → ℝ × ℝ → F}

/-- A member of the family of shadows: a closed band of period one whose core lies in the
interior and passes the base point once, immersed there, with a cross field. -/
structure IsLoopMember (P : Set F) (f : ℝ × ℝ → F) : Prop where
  /-- The period one. -/
  periodic : ∀ s r, f (s + 1, r) = f (s, r)
  /-- The core lies in the interior. -/
  mem : ∀ s, f (s, 0) ∈ interior P
  /-- The core passes the base point once. -/
  base : ∀ s, f (s, 0) = f (0, 0) → ∃ z : ℤ, s = z
  /-- The band is immersed at the base point. -/
  immersed : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f ((0, 0) : ℝ × ℝ))
  /-- The cross field has no zero on the core. -/
  field : ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f ((s, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) ≠ 0

/-- A closed band squeezed at periodic rates is a member. -/
theorem IsLoopPair.isLoopMember_squeeze (hb : IsLoopPair G colour t cell b) {j : ℝ}
    (hj : j ∈ ({0, 1} : Set ℝ)) {κ₁ κ₂ κ₃ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ κ₁)
    (h₂ : ContDiff ℝ ∞ κ₂) (h₃ : ContDiff ℝ ∞ κ₃) (p₁ : Function.Periodic κ₁ 1)
    (p₂ : Function.Periodic κ₂ 1) (p₃ : Function.Periodic κ₃ 1) :
    IsLoopMember G.pointSurface
      fun q => b j (squeezeMap κ₁ (squeezeMap κ₂ (squeezeMap κ₃ q))) := by
  have hd : ∀ s : ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => b j (squeezeMap κ₁ (squeezeMap κ₂ (squeezeMap κ₃ q))))
        ((s, 0) : ℝ × ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b j) ((s, 0) : ℝ × ℝ) := by
    intro s
    have h3 := hasFDerivAt_squeezeMap h₃ s
    have h2 : HasFDerivAt (squeezeMap κ₂) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (squeezeMap κ₃ (s, 0)) := by
      rw [squeezeMap_zero_right]; exact hasFDerivAt_squeezeMap h₂ s
    have h1 : HasFDerivAt (squeezeMap κ₁) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (squeezeMap κ₂ (squeezeMap κ₃ (s, 0))) := by
      rw [squeezeMap_zero_right, squeezeMap_zero_right]; exact hasFDerivAt_squeezeMap h₁ s
    have hsq : HasFDerivAt (fun q => squeezeMap κ₁ (squeezeMap κ₂ (squeezeMap κ₃ q)))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ((s, 0) : ℝ × ℝ) := by
      have h := (h1.comp _ h2).comp ((s, 0) : ℝ × ℝ) h3
      simpa [Function.comp_def] using h
    have hbd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b j)
        (squeezeMap κ₁ (squeezeMap κ₂ (squeezeMap κ₃ (s, 0))))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b j) ((s, 0) : ℝ × ℝ)) := by
      rw [squeezeMap_zero_right, squeezeMap_zero_right, squeezeMap_zero_right]
      exact ((hb.smooth j hj).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (hbd.comp ((s, 0) : ℝ × ℝ) hsq.hasMFDerivAt).mfderiv.trans
      (ContinuousLinearMap.comp_id _)
  refine ⟨fun s r => ?_, fun s => ?_, fun s h => ?_, ?_, fun s h => ?_⟩
  · simp only [squeezeMap]
    rw [p₁ s, p₂ s, p₃ s]
    exact hb.periodic j hj _ _
  · simpa only [squeezeMap_zero_right] using hb.mem j hj s
  · simp only [squeezeMap_zero_right] at h
    obtain ⟨z, hz⟩ := hb.simple j hj s 0 h
    exact ⟨-z, by push_cast; linarith⟩
  · rw [hd]; exact hb.immersed j hj 0
  · rw [hd] at h
    exact absurd (congrArg Prod.snd (hb.immersed j hj s (h.trans (map_zero _).symm) :))
      one_ne_zero

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- The squeezed middle stage of the family. -/
theorem IsLoopPair.exists_squeezed (o : Manifold.Orientation (𝓡 2) F)
    (hb : IsLoopPair G colour t cell b)
    (hsign : 0 < coreDet (b 0) (Icc 0 1) 0 * coreDet (b 1) (Icc 0 1) 0) :
    ∃ (K : ℝ) (κ : ℝ → ℝ) (H : ℝ × ℝ × ℝ → F), ContDiff ℝ ∞ κ ∧ Function.Periodic κ 1 ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ H (Icc 0 1 ×ˢ univ) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ q,
        H (j, q) = b j (squeezeMap (fun _ => K) (squeezeMap κ (squeezeMap (fun _ => 1) q)))) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, IsLoopMember G.pointSurface fun q => H (r, q) := by
  let T : Set ℝ := Icc (-1) 1
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  obtain ⟨hm, hz, hl, hgate, -, -⟩ := hb.walk 0 m0
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h
    exact zero_ne_one (hz.symm.trans hl)
  have htI : ∀ k, t k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨hz ▸ hm.monotone (Fin.zero_le k), hl ▸ hm.monotone (Fin.le_last k)⟩
  have hN2 : 1 < N := by
    by_contra h
    obtain ⟨e, c, i, -, -, hc⟩ := hb.turn ⟨0, hN⟩ ⟨0, hN⟩ (by show 0 + 1 = N; omega) rfl
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by simp)
  have hlen : ∀ k : Fin N, t k.succ - t k.castSucc < 1 := fun k => by
    rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
    · have := hm (show k.succ < Fin.last N from Fin.lt_def.2 (by simp [h]; omega))
      linarith [(htI k.castSucc).1]
    · have := hm (show (0 : Fin (N + 1)) < k.castSucc from Fin.lt_def.2 (by simpa using h))
      linarith [(htI k.succ).2]
  have hone : ∀ {s s' : ℝ} {j : ℝ}, j ∈ ({0, 1} : Set ℝ) → |s' - s| < 1 →
      b j (s, 0) = b j (s', 0) → s = s' := fun {s s' j} hj hd he => by
    obtain ⟨z, rfl⟩ := hb.simple j hj s s' he
    rw [add_sub_cancel_left] at hd
    have : |z| < 1 := by exact_mod_cast hd
    obtain rfl : z = 0 := by rw [abs_lt] at this; omega
    simp
  obtain ⟨δ, K, Z, hδ, hgap, hZs, hZN, hZ, hZβ, hZ0, hZl, hZr, hZc, hZi⟩ := hb.exists_zones o hsign
  choose ψ hψs hψt hψ hψ' using fun k => exists_openCellChart (G := G) (cell k)
  let β : ℝ → ℝ × ℝ → F := fun j q => b j (squeezeMap (fun _ => K) q)
  have hcore : ∀ j s, β j (s, 0) = b j (s, 0) := fun j s => by
    simp only [β, squeezeMap_zero_right]
  obtain ⟨η, κ, H, hη, hηδ, hκ, hκ0, hH, hHl, hHr, hHβ, hHp, hHm, hHf⟩ :=
    exists_chain (β := β) (p := fun k => b 0 (t k, 0)) (G := Z) hN hm hz hl hδ hgap
      (ψ := ψ) hψt hψ hψ'
      (fun j hj => ((hb.smooth j hj).comp (contDiff_squeezeMap contDiff_const).contMDiff).contMDiffOn)
      (fun j hj s hs => by
        show Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
          (fun q => b j (squeezeMap (fun _ => K) q)) bandRect (s, 0))
        unfold bandRect
        rw [mfderivWithin_comp_squeezeMap contDiff_const (hI s hs)
          ((hb.smooth j hj).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
          mfderivWithin_eq_mfderiv ((hI.prod hT) (s, 0) ⟨hs, h0T⟩).uniqueMDiffWithinAt
            ((hb.smooth j hj).mdifferentiableAt (by simp))]
        exact hb.immersed j hj s)
      (fun j hj k x hx y hy h => hone hj
        (abs_lt.2 ⟨by linarith [hx.2, hy.1, hlen k], by linarith [hx.1, hy.2, hlen k]⟩)
        (by simpa only [hcore] using h))
      (fun j hj k s hs => by rw [hcore, hψs]; exact (hb.walk j hj).mem k s hs)
      (fun k => by
        rw [hψs]
        refine ⟨?_, ?_, fun h => (hm (Fin.castSucc_lt_succ (i := k))).ne
          (hone m0 (abs_lt.2 ⟨by linarith [hm (Fin.castSucc_lt_succ (i := k))], hlen k⟩) h)⟩
        · obtain ⟨e, c, i, h⟩ := hgate k.castSucc
          exact h.symm ▸ endPoint_notMem_openCell colour e c i _
        · obtain ⟨e, c, i, h⟩ := hgate k.succ
          exact h.symm ▸ endPoint_notMem_openCell colour e c i _)
      hZ hZβ hZ0 (fun k u hu s hs => hψs k ▸ hZl k u hu s hs)
      (fun k u hu s hs => hψs k ▸ hZr k u hu s hs) hZc hZi
  have hη2 : η ≤ 1 / 2 := by
    have := hgap ⟨0, hN⟩
    linarith [(htI (⟨0, hN⟩ : Fin N).succ).2, (htI (⟨0, hN⟩ : Fin N).castSucc).1]
  obtain ⟨g, hg, hgp, hge⟩ := exists_periodicExtension hη hη2 hηδ.le hH hZs hHl
    (fun u hu q hq h => (hHr u hu q hq h).trans (hZN _))
  refine ⟨K, fun s => κ (Int.fract s), g, contDiff_fract_comp hκ hη hη2 hκ0,
    fun s => by simp, hg, fun j hj q => ?_, fun r hr => ?_⟩
  · have hjI : j ∈ Icc (0 : ℝ) 1 := by rcases hj with rfl | rfl <;> simp
    have hp : ∀ (s r : ℝ), b j (Int.fract s, r) = b j (s, r) := fun s r => by
      have h : Function.Periodic (fun s => b j (s, r)) 1 := fun s => hb.periodic j hj s r
      have := h.sub_int_mul_eq (x := s) ⌊s⌋
      rwa [mul_one] at this
    have hsq : squeeze 1 q.2 ∈ T := abs_le.1 (by simpa using abs_squeeze_le_inv one_pos q.2)
    rw [show q = (q.1, q.2) from rfl, (hge j hjI q.1 q.2).1,
      hHβ j hj (Int.fract q.1, squeeze 1 q.2) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hsq⟩]
    exact hp _ _
  have hfc : ∀ s, g (r, s, 0) = H (r, Int.fract s, 0) := fun s => by
    rw [(hge r hr s 0).1, squeeze_zero_right]
  have hbase : g (r, 0, 0) = b 0 (0, 0) := by
    rw [hfc, Int.fract_zero, show (0 : ℝ) = t 0 from hz.symm]
    simpa [hz] using hHp 0 r hr
  have hpos : ∀ s, (∃ k, Int.fract s = t k ∧ g (r, s, 0) = b 0 (t k, 0)) ∨
      ∃ k, g (r, s, 0) ∈ openCell G (cell k) := fun s => by
    obtain ⟨k, hk⟩ := exists_between hN (t := t) (show Int.fract s ∈ Icc (t 0) (t (Fin.last N)) by
      rw [hz, hl]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    rw [hfc]
    rcases hk.1.eq_or_lt with h | h
    · exact .inl ⟨_, h.symm, by rw [← h]; exact hHp _ r hr⟩
    rcases hk.2.eq_or_lt with h' | h'
    · exact .inl ⟨_, h', by rw [h']; exact hHp _ r hr⟩
    · exact .inr ⟨k, hψs k ▸ hHm r hr k _ ⟨h, h'⟩⟩
  have hgat : ∀ q : ℝ × ℝ, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => g (r, q)) q := fun q =>
    ((hg.comp (contDiff_prodMk_right r).contMDiff.contMDiffOn fun q hq =>
      ⟨hr, hq⟩ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => g (r, q)) univ).contMDiffAt
      univ_mem).mdifferentiableAt (by simp)
  have hper : ∀ s : ℝ, ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => g (r, q)) (s, 0) v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => g (r, q)) (Int.fract s, 0) v := fun s v => by
    have htr : HasFDerivAt (fun q : ℝ × ℝ => ((q.1 - (⌊s⌋ : ℝ), q.2) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
      (hasFDerivAt_fst.sub_const _).prodMk hasFDerivAt_snd
    have heq : (fun q => g (r, q)) =
        (fun q => g (r, q)) ∘ fun q : ℝ × ℝ => ((q.1 - (⌊s⌋ : ℝ), q.2) : ℝ × ℝ) := by
      funext q
      have h : Function.Periodic (fun s => g (r, s, q.2)) 1 := fun s => hgp r s q.2
      have := h.sub_int_mul_eq (x := q.1) ⌊s⌋
      rw [mul_one] at this
      exact this.symm
    have h := ((hgat _).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ) htr.hasMFDerivAt).mfderiv
    rw [← heq] at h
    exact DFunLike.congr_fun h v
  have hin : ∀ s ∈ Icc (0 : ℝ) 1,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => g (r, q)) ((s, 0) : ℝ × ℝ) =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => H (r, q)) bandRect (s, 0) := fun s hs => by
    unfold bandRect
    rw [← mfderivWithin_eq_mfderiv ((hI.prod hT) (s, 0) ⟨hs, h0T⟩).uniqueMDiffWithinAt (hgat _),
      mfderivWithin_congr (fun q hq => ((hge r hr q.1 q.2).2 hq.1 :
        g (r, q) = H (r, squeezeMap (fun _ => 1) q))) ((hge r hr s 0).2 hs)]
    exact mfderivWithin_comp_squeezeMap (f := fun q => H (r, q)) contDiff_const (hI s hs)
      ((hH.comp (contDiff_prodMk_right r).contMDiff.contMDiffOn
        fun q hq => ⟨hr, hq⟩).mdifferentiableOn (by simp) _ ⟨hs, h0T⟩)
  refine ⟨fun s t => hgp r s t, fun s => ?_, fun s h => ?_, ?_, fun s => ?_⟩
  · rcases hpos s with ⟨k, -, h⟩ | ⟨k, h⟩
    · rw [h]; exact hb.mem 0 m0 _
    · exact openCell_subset_interior (hb.cell_disc k) h
  · simp only [hbase] at h
    rcases hpos s with ⟨k, hk, h'⟩ | ⟨k, h'⟩
    · have := hone m0 (by
        rw [zero_sub, abs_neg, abs_of_nonneg (htI k).1, ← hk]
        exact Int.fract_lt_one s) (h'.symm.trans h)
      obtain ⟨z, hz'⟩ := Int.fract_eq_zero_iff.1 (hk.trans this)
      exact ⟨z, hz'.symm⟩
    · obtain ⟨e, c, i, hi⟩ := hgate 0
      rw [h, show b 0 (0, 0) = G.endPoint colour e c i by simpa [hz] using hi] at h'
      exact absurd h' (endPoint_notMem_openCell colour e c i _)
  · rw [hin 0 ⟨le_rfl, zero_le_one⟩]
    let J : Set ℝ := Icc 0 η
    have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hη
    have hJW : J ⊆ Icc (t 0 - δ) (t 0 + δ) ∩ Icc 0 1 := fun s hs => by
      rw [hz]; exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hs.1, by linarith [hs.2]⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ J ×ˢ T := ⟨⟨le_rfl, hη.le⟩, h0T⟩
    rw [mfderivWithin_eq_of_eqOn (S := J ×ˢ T) (A := bandRect)
      (B := (Icc (t 0 - δ) (t 0 + δ) ∩ Icc 0 1) ×ˢ T) (g := fun q => Z 0 (r, q))
      (prod_mono_left (Icc_subset_Icc_right (by linarith))) (prod_mono_left hJW) h00
      ((hJ.prod hT) _ h00)
      (fun q hq => hHl r hr q ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩ hq.1.2)
      ((hH.comp (contDiff_prodMk_right r).contMDiff.contMDiffOn
        fun q hq => ⟨hr, hq⟩).mdifferentiableOn (by simp) _ ⟨⟨le_rfl, zero_le_one⟩, h0T⟩)
      (((hZ 0).comp (contDiff_prodMk_right r).contMDiff.contMDiffOn
        fun q hq => ⟨hr, hq⟩).mdifferentiableOn (by simp) _ ⟨hJW h00.1, h0T⟩)]
    exact hZi 0 r hr 0 (hJW h00.1)
  · rw [hper, hin _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
    exact hHf r hr _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- **A family of shadows between two closed bands with one walk.** -/
theorem IsLoopPair.exists_family (o : Manifold.Orientation (𝓡 2) F)
    (hb : IsLoopPair G colour t cell b)
    (hsign : 0 < coreDet (b 0) (Icc 0 1) 0 * coreDet (b 1) (Icc 0 1) 0) :
    ∃ β : ℝ → ℝ × ℝ → F,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x : ℝ × ℝ × ℝ => β x.1 x.2) ∧
      β 0 = b 0 ∧ β 1 = b 1 ∧ ∀ u, IsLoopMember G.pointSurface (β u) := by
  obtain ⟨K, κ, H, hκ, hκp, hH, hHβ, hHm⟩ := hb.exists_squeezed o hsign
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  let sq : ℝ × ℝ × ℝ → ℝ × ℝ := fun x =>
    (x.2.1, squeeze (x.1 * K) (squeeze (x.1 * κ x.2.1) (squeeze x.1 x.2.2)))
  have hsq : ContDiff ℝ ∞ sq := contDiff_snd.fst.prodMk (contDiff_squeeze.comp
    ((contDiff_fst.mul contDiff_const).prodMk (contDiff_squeeze.comp
      ((contDiff_fst.mul (hκ.comp contDiff_snd.fst)).prodMk
        (contDiff_squeeze.comp (contDiff_fst.prodMk contDiff_snd.snd))))))
  have hrel : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((1 - x.1, x.2) : ℝ × ℝ × ℝ) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x => b 0 (sq x)) (Icc 0 1 ×ˢ univ) :=
    ((hb.smooth 0 m0).comp hsq.contMDiff).contMDiffOn
  have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x => b 1 (sq (1 - x.1, x.2)))
      (Icc 0 1 ×ˢ univ) :=
    ((hb.smooth 1 (by simp)).comp (hsq.comp hrel).contMDiff).contMDiffOn
  obtain ⟨β, hβ, hβ0, hβ1, hβu⟩ := exists_concat hf hH hh
    (fun q _ => by rw [hHβ 0 m0 q]; simp [sq, squeezeMap])
    (fun q _ => by rw [hHβ 1 (by simp) q]; simp [sq, squeezeMap])
  refine ⟨β, contMDiffOn_univ.1 (by simpa only [univ_prod_univ] using hβ),
    by rw [hβ0]; funext q; simp [sq], by rw [hβ1]; funext q; simp [sq], fun u => ?_⟩
  obtain ⟨r, hr, h | h | h⟩ := hβu u <;> rw [h]
  · exact hb.isLoopMember_squeeze m0 (κ₁ := fun _ => r * K) (κ₂ := fun s => r * κ s)
      (κ₃ := fun _ => r) contDiff_const (contDiff_const.mul hκ) contDiff_const
      (fun _ => rfl) (fun s => congrArg (r * ·) (hκp s)) fun _ => rfl
  · exact hHm r hr
  · exact hb.isLoopMember_squeeze (by simp) (κ₁ := fun _ => (1 - r) * K)
      (κ₂ := fun s => (1 - r) * κ s) (κ₃ := fun _ => 1 - r) contDiff_const
      (contDiff_const.mul hκ) contDiff_const (fun _ => rfl)
      (fun s => congrArg ((1 - r) * ·) (hκp s)) fun _ => rfl

end FurtherTheory.ColouredRelUnique
