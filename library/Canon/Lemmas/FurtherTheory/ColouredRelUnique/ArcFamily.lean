/-
A family of shadows between two rectangles with one walk.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.ArcZones
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Chain
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Stages

/-!
# Families of shadows between two rectangles

Two rectangles with the same walk are squeezed away from their ends, joined piece by piece, and
released again.

## Main results

* `FurtherTheory.ColouredRelUnique.IsArcPair.exists_family`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ} {N : ℕ}
  {t : Fin (N + 1) → ℝ} {cell : Fin N → Fin nV ⊕ Fin nE} {a : ℝ → ℝ × ℝ → F}

/-- A member of the family of shadows: it stands still at the ends and is immersed there, runs
into the interior near them, keeps the core there and has a cross field. -/
structure IsShadowMember (P : Set F) (η : ℝ) (a₀ f : ℝ × ℝ → F) : Prop where
  /-- The inner points of the core lie in the interior. -/
  mem : ∀ s ∈ Ioo (0 : ℝ) 1, f (s, 0) ∈ interior P
  /-- Near the ends the band runs into the interior. -/
  near : ∀ p ∈ bandRect, (0 < p.1 ∧ p.1 < η) ∨ (1 - η < p.1 ∧ p.1 < 1) → f p ∈ interior P
  /-- The ends stand still. -/
  still : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → f p = a₀ p
  /-- The band is immersed at the ends. -/
  immersed : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f bandRect p)
  /-- The cross field has no zero on the core. -/
  field : ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f bandRect ((s, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) ≠ 0

/-- A rectangle squeezed away from its ends is a member. -/
theorem IsArcPair.isShadowMember_squeeze (ha : IsArcPair G colour t cell a) {j : ℝ}
    (hj : j ∈ ({0, 1} : Set ℝ)) {κ₁ κ₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ κ₁) (h₂ : ContDiff ℝ ∞ κ₂)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hz₁ : ∀ s, s ≤ η ∨ 1 - η ≤ s → κ₁ s = 0)
    (hz₂ : ∀ s, s ≤ η ∨ 1 - η ≤ s → κ₂ s = 0) :
    IsShadowMember G.pointSurface η (a 0) fun q => a j (squeezeMap κ₁ (squeezeMap κ₂ q)) := by
  have h0T : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have heq : ∀ q : ℝ × ℝ, q.1 ≤ η ∨ 1 - η ≤ q.1 →
      squeezeMap κ₁ (squeezeMap κ₂ q) = q := fun q hq => by
    rw [squeezeMap_of_eq_zero (hz₂ _ hq), squeezeMap_of_eq_zero (hz₁ _ hq)]
  refine ⟨fun s hs => ?_, fun p hp hn => ?_, fun p hp he => ?_, fun p hp he => ?_, fun s hs => ?_⟩
  · simp only [squeezeMap_zero_right]
    exact ha.mem j hj s hs 0 h0T
  · exact ha.mem j hj p.1 (by rcases hn with h | h <;> constructor <;> linarith [hp.1.1, hp.1.2])
      _ (squeezeMap_mem κ₁ (squeezeMap_mem κ₂ hp)).2
  · show a j (squeezeMap κ₁ (squeezeMap κ₂ p)) = _
    rw [heq p (by rcases he with h | h
                  · exact .inl (h ▸ hη.le)
                  · exact .inr (by rw [h]; linarith))]
    have hi : p.1 ∈ ({0, 1} : Set ℝ) := by rcases he with h | h <;> simp [h]
    obtain ⟨e, b, y, -, -, hy⟩ := ha.ends p.1 hi
    exact (hy j hj p.2 hp.2).trans (hy 0 (by simp) p.2 hp.2).symm
  · rw [Filter.EventuallyEq.mfderivWithin_eq (f₁ := fun q => a j (squeezeMap κ₁ (squeezeMap κ₂ q)))
      (f := a j) (eventually_nhdsWithin_of_eventually_nhds ?_) (by
        rw [heq p (by rcases he with h | h
                      · exact .inl (h ▸ hη.le)
                      · exact .inr (by rw [h]; linarith))])]
    · exact ha.immersed j hj p hp
    · have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ≤ η ∨ 1 - η ≤ q.1 := by
        rcases he with h | h
        · filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
            (show p.1 < η by rw [h]; exact hη)] with q hq using .inl (le_of_lt hq)
        · filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
            (show 1 - η < p.1 by rw [h]; linarith)] with q hq using .inr (le_of_lt hq)
      filter_upwards [this] with q hq using congrArg (a j) (heq q hq)
  · have hm : ((s, 0) : ℝ × ℝ) ∈ bandRect := ⟨hs, h0T⟩
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => a j (squeezeMap κ₁ q)) bandRect :=
      (ha.smooth j hj).comp (contDiff_squeezeMap h₁).contMDiff.contMDiffOn
        fun q hq => squeezeMap_mem κ₁ hq
    intro hf
    have e1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => a j (squeezeMap κ₁ (squeezeMap κ₂ q)))
        bandRect (s, 0) = mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (a j) bandRect (s, 0) :=
      (mfderivWithin_comp_squeezeMap (f := fun q => a j (squeezeMap κ₁ q)) h₂ (hI s hs)
        (hsm.mdifferentiableOn (by simp) _ hm)).trans
        (mfderivWithin_comp_squeezeMap h₁ (hI s hs)
          ((ha.smooth j hj).mdifferentiableOn (by simp) _ hm))
    rw [e1] at hf
    exact absurd (congrArg Prod.snd (ha.immersed j hj _ hm (hf.trans (map_zero _).symm) :))
      one_ne_zero

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- The squeezed middle stage of the family. -/
theorem IsArcPair.exists_squeezed (o : Manifold.Orientation (𝓡 2) F)
    (ha : IsArcPair G colour t cell a) :
    ∃ (η : ℝ) (κ₀ κ : ℝ → ℝ) (H : ℝ × ℝ × ℝ → F), 0 < η ∧ η ≤ 1 / 2 ∧
      ContDiff ℝ ∞ κ₀ ∧ ContDiff ℝ ∞ κ ∧ (∀ s, s ≤ η ∨ 1 - η ≤ s → κ₀ s = 0) ∧
      (∀ s, s ≤ η ∨ 1 - η ≤ s → κ s = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ H (Icc 0 1 ×ˢ bandRect) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ bandRect,
        H (j, q) = a j (squeezeMap κ₀ (squeezeMap κ q))) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, IsShadowMember G.pointSurface η (a 0) fun q => H (r, q) := by
  let T : Set ℝ := Icc (-1) 1
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  obtain ⟨hm, hz, hl, hgate, -, -⟩ := ha.walk 0 m0
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h
    exact zero_ne_one (hz.symm.trans hl)
  have htI : ∀ k, t k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨hz ▸ hm.monotone (Fin.zero_le k), hl ▸ hm.monotone (Fin.le_last k)⟩
  obtain ⟨δ, κ₀, Z, hδ, hgap, hκ₀, hκ₀0, hZ, hZβ, hZ0, hZl, hZr, hZc, hZi, hZe⟩ :=
    ha.exists_zones o
  choose ψ hψs hψt hψ hψ' using fun k => exists_openCellChart (G := G) (cell k)
  let β : ℝ → ℝ × ℝ → F := fun j q => a j (squeezeMap κ₀ q)
  have hβ : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (β j) bandRect := fun j hj =>
    (ha.smooth j hj).comp (contDiff_squeezeMap hκ₀).contMDiff.contMDiffOn
      fun q hq => squeezeMap_mem κ₀ hq
  have hcore : ∀ j s, β j (s, 0) = a j (s, 0) := fun j s => by
    simp only [β, squeezeMap_zero_right]
  obtain ⟨η₀, κ, H, hη₀, hη₀δ, hκ, hκ0, hH, hHl, hHr, hHβ, hHp, hHm, hHf⟩ :=
    exists_chain (β := β) (p := fun k => a 0 (t k, 0)) (G := Z) hN hm hz hl hδ hgap
      (ψ := ψ) hψt hψ hψ' hβ
      (fun j hj s hs => by
        show Function.Injective
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => a j (squeezeMap κ₀ q)) bandRect (s, 0))
        unfold bandRect
        rw [mfderivWithin_comp_squeezeMap hκ₀ (hI s hs)
          ((ha.smooth j hj).mdifferentiableOn (by simp) _ ⟨hs, h0T⟩)]
        exact ha.immersed j hj _ ⟨hs, h0T⟩)
      (fun j hj k => by
        simp only [hcore]
        exact (ha.injOn j hj).mono (Icc_subset_Icc (htI _).1 (htI _).2))
      (fun j hj k s hs => by rw [hcore, hψs]; exact (ha.walk j hj).mem k s hs)
      (fun k => by
        rw [hψs]
        refine ⟨?_, ?_, fun h => (hm (Fin.castSucc_lt_succ (i := k))).ne
          (ha.injOn 0 m0 (htI _) (htI _) h)⟩
        · obtain ⟨e, b, i, h⟩ := hgate k.castSucc
          exact h.symm ▸ endPoint_notMem_openCell colour e b i _
        · obtain ⟨e, b, i, h⟩ := hgate k.succ
          exact h.symm ▸ endPoint_notMem_openCell colour e b i _)
      hZ hZβ hZ0 (fun k u hu s hs => hψs k ▸ hZl k u hu s hs)
      (fun k u hu s hs => hψs k ▸ hZr k u hu s hs) hZc hZi
  let η : ℝ := η₀
  have hη : 0 < η := hη₀
  have hκ₀η : ∀ s, s ≤ η ∨ 1 - η ≤ s → κ₀ s = 0 := fun s hs => hκ₀0 s
    (hs.imp (fun h => h.trans hη₀δ.le) fun h => le_trans (by linarith) h)
  have hη1 : 2 * η < 1 := by
    have := hgap ⟨0, hN⟩
    linarith [(htI (⟨0, hN⟩ : Fin N).succ).2, (htI (⟨0, hN⟩ : Fin N).castSucc).1]
  refine ⟨η, κ₀, κ, H, hη, by linarith, hκ₀, hκ, hκ₀η, hκ0, hH, hHβ, fun r hr => ?_⟩
  have hwin : ∀ {k : Fin (N + 1)} {s : ℝ}, |s - t k| ≤ η → s ∈ Icc (0 : ℝ) 1 →
      s ∈ Icc (t k - δ) (t k + δ) ∩ Icc 0 1 := fun h hs =>
    ⟨⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩, hs⟩
  have hend : ∀ k, k = 0 ∨ k = Fin.last N → ∀ q ∈ bandRect, |q.1 - t k| ≤ η →
      H (r, q) = Z k (r, q) := by
    rintro k (rfl | rfl) q hq hd
    · exact hHl r hr q hq (by rw [hz] at hd; linarith [(abs_le.1 hd).2])
    · exact hHr r hr q hq (by rw [hl] at hd; linarith [(abs_le.1 hd).1])
  have hpick : ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 → ∃ k, (k = 0 ∨ k = Fin.last N) ∧ t k = p.1 := by
    rintro p (h | h)
    exacts [⟨0, .inl rfl, hz.trans h.symm⟩, ⟨_, .inr rfl, hl.trans h.symm⟩]
  refine ⟨fun s hs => ?_, fun p hp hn => ?_, fun p hp he => ?_, fun p hp he => ?_,
    fun s hs => hHf r hr s hs⟩
  · obtain ⟨k, hk⟩ := exists_between hN (t := t)
      (show s ∈ Icc (t 0) (t (Fin.last N)) by rw [hz, hl]; exact Ioo_subset_Icc_self hs)
    have hat : ∀ i, t i = s → H (r, s, 0) ∈ interior G.pointSurface := fun i hi => by
      rw [← hi, hHp i r hr]
      exact ha.mem 0 m0 _ (hi ▸ hs) 0 h0T
    rcases hk.1.eq_or_lt with h | h
    · exact hat _ h
    rcases hk.2.eq_or_lt with h' | h'
    · exact hat _ h'.symm
    exact openCell_subset_interior (ha.cell_disc k) (hψs k ▸ hHm r hr k s ⟨h, h'⟩)
  · rcases hn with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hd : |p.1 - t 0| ≤ η := by rw [hz, sub_zero, abs_of_pos h]; exact h'.le
      rw [hend 0 (.inl rfl) p hp hd]
      exact (hZe 0 (.inl rfl) r hr p.2 hp.2).2.2 p.1 (hwin hd hp.1) (by rw [hz]; exact h.ne')
    · have hd : |p.1 - t (Fin.last N)| ≤ η := by
        rw [hl, abs_of_neg (by linarith)]; linarith
      rw [hend _ (.inr rfl) p hp hd]
      exact (hZe _ (.inr rfl) r hr p.2 hp.2).2.2 p.1 (hwin hd hp.1) (by rw [hl]; exact h'.ne)
  · obtain ⟨k, hk, hkp⟩ := hpick p he
    rw [hend k hk p hp (by rw [hkp, sub_self, abs_zero]; exact hη.le),
      show p = (t k, p.2) from Prod.ext hkp.symm rfl]
    exact (hZe k hk r hr p.2 hp.2).1
  · obtain ⟨k, hk, hkp⟩ := hpick p he
    let J : Set ℝ := Icc (t k - η) (t k + η) ∩ Icc 0 1
    have hJ : UniqueDiffOn ℝ J := by
      simp only [J, Icc_inter_Icc]
      refine uniqueDiffOn_Icc (max_lt (lt_min (by linarith) ?_) (lt_min ?_ zero_lt_one))
      · linarith [(htI k).2]
      · linarith [(htI k).1]
    have hpJ : p ∈ J ×ˢ T := ⟨⟨⟨by linarith, by linarith⟩, hp.1⟩, hp.2⟩
    have hsl : ∀ {K : ℝ × ℝ × ℝ → F} {B : Set (ℝ × ℝ)},
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ K (Icc 0 1 ×ˢ B) → p ∈ B →
        MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => K (r, q)) B p := fun hK hpB =>
      (hK.comp (contDiff_prodMk_right r).contMDiff.contMDiffOn fun q hq =>
        ⟨hr, hq⟩).mdifferentiableOn (by simp) p hpB
    have hJW : J ⊆ Icc (t k - δ) (t k + δ) ∩ Icc 0 1 :=
      inter_subset_inter_left _ (Icc_subset_Icc (by linarith) (by linarith))
    rw [mfderivWithin_eq_of_eqOn (S := J ×ˢ T) (A := bandRect) (prod_mono_left inter_subset_right)
      (prod_mono_left hJW) hpJ ((hJ.prod hT) p hpJ)
      (fun q hq => hend k hk q ⟨hq.1.2, hq.2⟩
        (abs_le.2 ⟨by linarith [hq.1.1.1], by linarith [hq.1.1.2]⟩))
      (hsl hH hp) (hsl (hZ k) ⟨hJW hpJ.1, hp.2⟩), show p = (t k, p.2) from Prod.ext hkp.symm rfl]
    exact (hZe k hk r hr p.2 hp.2).2.1

/-- **A family of shadows between two rectangles with one walk.** -/
theorem IsArcPair.exists_family (o : Manifold.Orientation (𝓡 2) F)
    (ha : IsArcPair G colour t cell a) :
    ∃ (α : ℝ → ℝ × ℝ → F) (η : ℝ), 0 < η ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x : ℝ × ℝ × ℝ => α x.1 x.2) (univ ×ˢ bandRect) ∧
      (∀ q ∈ bandRect, α 0 q = a 0 q) ∧ (∀ q ∈ bandRect, α 1 q = a 1 q) ∧
      ∀ u, IsShadowMember G.pointSurface η (a 0) (α u) := by
  obtain ⟨η, κ₀, κ, H, hη, hη1, hκ₀, hκ, hκ₀η, hκ0, hH, hHβ, hHm⟩ := ha.exists_squeezed o
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  let sq : ℝ × ℝ × ℝ → ℝ × ℝ := fun x =>
    (x.2.1, squeeze (x.1 * κ₀ x.2.1) (squeeze (x.1 * κ x.2.1) x.2.2))
  have hsq : ContDiff ℝ ∞ sq := contDiff_snd.fst.prodMk (contDiff_squeeze.comp
    ((contDiff_fst.mul (hκ₀.comp contDiff_snd.fst)).prodMk (contDiff_squeeze.comp
      ((contDiff_fst.mul (hκ.comp contDiff_snd.fst)).prodMk contDiff_snd.snd))))
  have hrel : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => ((1 - x.1, x.2) : ℝ × ℝ × ℝ) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hsqm : ∀ x : ℝ × ℝ × ℝ, x.2 ∈ bandRect → sq x ∈ bandRect := fun x hx =>
    ⟨hx.1, squeeze_mem_Icc _ (squeeze_mem_Icc _ hx.2)⟩
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x => a 0 (sq x)) (Icc 0 1 ×ˢ bandRect) :=
    (ha.smooth 0 m0).comp hsq.contMDiff.contMDiffOn fun x hx => hsqm x hx.2
  have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x => a 1 (sq (1 - x.1, x.2)))
      (Icc 0 1 ×ˢ bandRect) :=
    (ha.smooth 1 (by simp)).comp (hsq.comp hrel).contMDiff.contMDiffOn fun x hx => hsqm _ hx.2
  obtain ⟨α, hα, hα0, hα1, hαu⟩ := exists_concat hf hH hh
    (fun q hq => by
      rw [hHβ 0 m0 q hq]
      simp [sq, squeezeMap])
    (fun q hq => by
      rw [hHβ 1 (by simp) q hq]
      simp [sq, squeezeMap])
  refine ⟨α, η, hη, hα, fun q hq => ?_, fun q hq => ?_, fun u => ?_⟩
  · simp [hα0, sq]
  · simp [hα1, sq]
  obtain ⟨r, hr, h | h | h⟩ := hαu u <;> rw [h]
  · exact ha.isShadowMember_squeeze m0 (κ₁ := fun s => r * κ₀ s) (κ₂ := fun s => r * κ s)
      (contDiff_const.mul hκ₀) (contDiff_const.mul hκ) hη hη1
      (fun s hs => by rw [hκ₀η s hs, mul_zero]) fun s hs => by rw [hκ0 s hs, mul_zero]
  · exact hHm r hr
  · exact ha.isShadowMember_squeeze (by simp) (κ₁ := fun s => (1 - r) * κ₀ s)
      (κ₂ := fun s => (1 - r) * κ s) (contDiff_const.mul hκ₀) (contDiff_const.mul hκ) hη hη1
      (fun s hs => by rw [hκ₀η s hs, mul_zero]) fun s hs => by rw [hκ0 s hs, mul_zero]

end FurtherTheory.ColouredRelUnique
