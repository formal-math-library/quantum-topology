/-
Lemmas only: the turns of lifts pass from the cores to a thin family.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.Spin.Proofs.ThinBands

/-!
# Turns along a thin family

For parameters of a thin slide, a lift over a compact part of the surface about the pants and the
bands, less a set about common points of the cores and the thin family, has the turns along the
sides of the thin family as soon as it has those along the sides of the cores (Ozsváth and Szabó,
Holomorphic disks, §8.3, §9.1).

## Main results

* `FloerTheory.Slide.exists_carriesTurns`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer HeegaardFloer.CurveFamily PoleDegree EulerVect
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy FloerAnalysis.SpinClass FarFloer.Signs

noncomputable section

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {ι : S → M}

/-- **Coordinates for a thin family which carry the turns**, in a compact set off the avoided
one. -/
theorem exists_carriesTurns (P : IsThinParam B ν η) (hη4 : η ≤ 1 / 4)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {top : Fin d → S}
    (htop : ∀ l, top l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l)) :
    ∃ (Γ' : Fin d → ℝ × ℝ → S) (f' : Fin d → ℝ → ℝ) (T : Set S),
      GraphCoordinates Γ' f' (thinFamily B ν η) ∧ IsCompact T ∧ Disjoint T K ∧
      (∀ l (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → B.shell l p ∈ T) ∧
      (∀ l (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Γ' l p ∈ T) ∧
      CarriesTurns ι B.shell Γ' f' T top := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos
  obtain ⟨zk, zo, hk, ho, hk₀, hk₁, hk₂, ho₀, ho₁⟩ := exists_cornerPoints P htop
  obtain ⟨δ', hδ'0, hδ'1, hw⟩ := exists_thinWidth P hk₂
  set c₀ := (B.shape.outLeft + B.shape.outRight) / 2 with hc₀
  set R₀ := (B.shape.outRight - B.shape.outLeft) / 2 with hR₀
  set ck := (B.shape.keptLeft + B.shape.keptRight) / 2 with hck
  set Rk := (B.shape.keptRight - B.shape.keptLeft) / 2 with hRk
  set co := (B.shape.oldLeft + B.shape.oldRight) / 2 with hco
  set Ro := (B.shape.oldRight - B.shape.oldLeft) / 2 with hRo
  set c := (B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2 with hc
  set R := (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2 with hR
  set E : Set ℂ := (B.shape.enlarge B.small).pants
  have hband : ∀ θ y : ℝ, |y| ≤ 2 →
      profileMap (slidProfile B ν η) (roundPoint c R δ' (θ, y)) ∈ E := fun θ y hy => by
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hw θ y hy
    exact mem_enlarge_of_dist B h1.le h2.le h3.le
  have hin : ∀ y : ℝ, |y| ≤ 2 →
      dist (profileMap (fun x => (slidProfile B ν η x)⁻¹) zk) (c : ℂ) < roundRadius R δ' y :=
    fun y hy => (hw 0 y hy).2
  set T : Set S := B.chart '' E ∪ ⋃ l, B.shell l '' (univ ×ˢ Icc (-(3 / 4)) (3 / 4))
  have hTc : IsCompact T := ((PantsShape.isCompact_pants _).image_of_continuousOn
    (B.isDisc.contMDiffOn.continuousOn.mono (B.enlarge_subset.trans B.window_subset))).union
    (isCompact_iUnion fun l => isCompact_image_band (B.isBandFamily_shell.isBand l) _)
  have hTK : Disjoint T K := by
    refine disjoint_left.2 ?_
    rintro p (⟨z, hz, rfl⟩ | h) hp
    · exact disjoint_left.1 B.disjoint_avoid (mem_image_of_mem _ (B.enlarge_subset hz)) hp
    · obtain ⟨l, q, hq, rfl⟩ := mem_iUnion.1 h
      exact B.isBandFamily_shell.notMem l q ((abs_le.2 hq.2).trans_lt (by norm_num)) hp
  have hshellT : ∀ l (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → B.shell l p ∈ T := fun l p hp =>
    Or.inr (mem_iUnion.2 ⟨l, p, ⟨mem_univ _, abs_le.1 (hp.trans (by norm_num))⟩, rfl⟩)
  refine ⟨thinBand B ν η δ', thinWave B η, T,
    graphCoordinates_thinBand P hδ'0 hδ'1 hband hη4, hTc, hTK, hshellT, fun l p hp => ?_, ?_⟩
  · unfold thinBand
    split_ifs with hs hk'
    · exact Or.inl ⟨_, hband p.1 _ (abs_heightClamp_le p.2), rfl⟩
    · exact Or.inl ⟨_,
        (roundPoint_mem_pants P hδ'0 hδ'1 p.1 (abs_heightClamp_le p.2)).2.2, rfl⟩
    · exact hshellT l p hp
  intro L V τ hLc hτ hsign ξ ξ' hξ1 hξ'1 hξ hξ'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with e₀ he
  obtain ⟨ε, U, hε0, hεδ, hεk, hεo, hfar, hU, htopU, hcore, hslid, hoff⟩ :=
    exists_offSet P hδ'0 hδ'1 hband hη4 htop hk ho hc hR hck hRk hco hRo hk₀ hk₁ ho₀ ho₁ hin
      he.1 he.2
  refine ⟨U, hU, htopU, hcore, hslid, fun r hr hrp hturn j => ?_⟩
  by_cases hj : j = B.slid ∨ j = B.kept
  swap
  · have hΓj : thinBand B ν η δ' j = B.shell j := by
      rw [thinBand, if_neg (not_or.1 hj).1, if_neg (not_or.1 hj).2]
    have hξj : ξ' j = ξ j := by
      have e1 := hξ j (0, 0) (by simp)
      have e2 := hξ' j (0, 0) (by simp)
      rw [hΓj] at e2
      rcases hξ1 j with e | e <;> rcases hξ'1 j with e' | e' <;> rw [e, e'] <;>
        rw [e] at e1 <;> rw [e'] at e2 <;> push_cast at e1 e2 <;> linarith
    rw [hΓj, hξj]
    exact hturn j
  set G : Set ℂ := E \ (ball zk ε ∪ ball zo ε) with hG
  have hGW : G ⊆ B.window := sdiff_subset.trans B.enlarge_subset
  have hmemG : ∀ {u : ℂ}, u ∈ E → ε ≤ dist u zk → ε ≤ dist u zo → u ∈ G := fun hu h1 h2 =>
    ⟨hu, fun h => h.elim (fun h => (mem_ball.1 h).not_ge h1) fun h => (mem_ball.1 h).not_ge h2⟩
  have hGP : ∀ u ∈ G, ι (B.chart u) ∈ ι '' (T \ U) := fun u hu =>
    mem_image_of_mem _ ⟨Or.inl (mem_image_of_mem _ hu.1), hoff u (hGW hu)
      (not_lt.1 fun h => hu.2 (Or.inl h)) (not_lt.1 fun h => hu.2 (Or.inr h))⟩
  set f : ℂ → ℂ := fun u => normal (r (ι (B.chart u))) (discVel ι L B.chart u 1)
  have hfc : ContinuousOn f G := by
    have h1 : ContinuousOn (fun u => r (ι (B.chart u))) G := hr.comp (g := r)
      (f := fun u => ι (B.chart u)) (hι.continuous.comp_continuousOn
        (B.isDisc.contMDiffOn.continuousOn.mono (hGW.trans B.window_subset))) hGP
    have h2 : ContinuousOn (fun u => discVel ι L B.chart u 1) G :=
      (continuousOn_discVel hι hLc B.isDisc 1).mono (hGW.trans B.window_subset)
    exact continuous_normal.comp_continuousOn
      (f := fun u => (r (ι (B.chart u)), discVel ι L B.chart u 1)) (h1.prodMk h2)
  have hf0 : ∀ u ∈ G, f u ≠ 0 := fun u hu => by
    have hw := discVel_sign hι B.isDisc hsign (B.window_subset (hGW hu)) (w := V)
    refine normal_ne_zero (fun e => ?_) (hrp _ (hGP u hu)).1 (hrp _ (hGP u hu)).2
      (ne_smul_of_triple_ne_zero (Y := discVel ι L B.chart u Complex.I) fun e => ?_)
    · change L (ι (B.chart u)) (V (ι (B.chart u))) = 0 at e
      rw [e] at hw
      simp [triple] at hw
    · change triple (L (ι (B.chart u)) (V (ι (B.chart u)))) _ _ = 0 at e
      rw [e, mul_zero] at hw
      exact lt_irrefl _ hw
  have hd1 : |e₀| < 1 := by rw [abs_of_pos he.1]; linarith [he.2]
  have habs : ∀ s : ℤ, s = 1 ∨ s = -1 → |(s : ℝ) * e₀| ≤ 2 := fun s hs => by
    rcases hs with rfl | rfl <;> simp [abs_of_pos he.1] <;> linarith [he.2]
  have hpants := fun t y hy => roundPoint_mem_pants P hδ'0 hδ'1 t (y := y) hy
  simp only [← hck, ← hRk, ← hco, ← hRo] at hpants
  -- the lines beside the four circles
  have hline : ∀ (t : ℝ) (s : ℤ), s = 1 ∨ s = -1 →
      roundPoint ck Rk B.δ (t, s * e₀) ∈ G ∧ roundPoint co Ro B.δ (t, s * e₀) ∈ G ∧
        roundPoint (ck + η / 2) Rk δ' (t, s * e₀) ∈ G ∧
        profileMap (slidProfile B ν η) (roundPoint c R δ' (t, s * e₀)) ∈ G := fun t s hs => by
    have h2 := habs s hs
    exact ⟨hmemG (hpants t _ h2).1 (hfar _ ⟨t, s, hs, Or.inl rfl⟩).1
        (hfar _ ⟨t, s, hs, Or.inl rfl⟩).2,
      hmemG (hpants t _ h2).2.1 (hfar _ ⟨t, s, hs, Or.inr (Or.inl rfl)⟩).1
        (hfar _ ⟨t, s, hs, Or.inr (Or.inl rfl)⟩).2,
      hmemG (hpants t _ h2).2.2 (hfar _ ⟨t, s, hs, Or.inr (Or.inr (Or.inl rfl))⟩).1
        (hfar _ ⟨t, s, hs, Or.inr (Or.inr (Or.inl rfl))⟩).2,
      hmemG (hband t _ h2) (hfar _ ⟨t, s, hs, Or.inr (Or.inr (Or.inr rfl))⟩).1
        (hfar _ ⟨t, s, hs, Or.inr (Or.inr (Or.inr rfl))⟩).2⟩
  have hsk : ∀ s : ℤ, s = 1 ∨ s = -1 →
      Winds (fun θ => f ((ck : ℂ) + roundRadius Rk B.δ (s * e₀) * rim θ)) ((s - 1) * τ) :=
    (hasSideTurns_roundBand_iff hι hLc B.isDisc hτ hsign (by linarith) hδ
      (fun θ y hy => B.window_subset (B.enlarge_subset (hpants θ y hy).1)) (hξ1 B.kept)
      (fun p hp => B.shell_kept ▸ hξ B.kept p hp) hd1 hr hrp
      fun t s hs => hGP _ (hline t s hs).1).1 (B.shell_kept ▸ hturn B.kept)
  have hso : ∀ s : ℤ, s = 1 ∨ s = -1 →
      Winds (fun θ => f ((co : ℂ) + roundRadius Ro B.δ (s * e₀) * rim θ)) ((s - 1) * τ) :=
    (hasSideTurns_roundBand_iff hι hLc B.isDisc hτ hsign (by linarith) hδ
      (fun θ y hy => B.window_subset (B.enlarge_subset (hpants θ y hy).2.1)) (hξ1 B.slid)
      (fun p hp => B.shell_slid ▸ hξ B.slid p hp) hd1 hr hrp
      fun t s hs => hGP _ (hline t s hs).2.1).1 (B.shell_slid ▸ hturn B.slid)
  -- the plane statement
  have hplane := fun (s : ℤ) (hs : s = 1 ∨ s = -1) =>
    winds_thin_sides P hc₀ hR₀ hck hRk hco hRo hc hR hk₀ hk₁ ho₀ ho₁ hδ'0 hδ'1 hin he.1 he.2
      hε0 hεδ hεk hεo (fun u h1 h2 h3 => hmemG (mem_enlarge_of_dist B h1 h2 h3)) hfc hf0 hsk hso hs
  have hholes : ∀ u, dist u (c₀ : ℂ) ≤ R₀ + 8 * B.δ → Rk - 8 * B.δ ≤ dist u (ck : ℂ) →
      Ro - 8 * B.δ ≤ dist u (co : ℂ) → ε ≤ dist u zk → ε ≤ dist u zo →
      u ∈ closedBall (c₀ : ℂ) (R₀ + 8 * B.δ) \ ⋃ i ∈ (Finset.univ : Finset (Fin 4)),
        ball (![(ck : ℂ), co, zk, zo] i) (![Rk - 8 * B.δ, Ro - 8 * B.δ, ε, ε] i) := by
    refine fun u h1 h2 h3 h4 h5 => ⟨h1, fun h => ?_⟩
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
    rw [mem_ball] at hi
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk] at hi <;> linarith
  have hdist : ∀ {u : ℂ}, u ∈ E → dist u (c₀ : ℂ) ≤ R₀ + 8 * B.δ ∧
      Rk - 8 * B.δ ≤ dist u (ck : ℂ) ∧ Ro - 8 * B.δ ≤ dist u (co : ℂ) := fun {u} hu => by
    obtain ⟨h1, h2, h3⟩ : roundForm (B.shape.outLeft - 8 * B.δ) (B.shape.outRight + 8 * B.δ) u ≤ 0 ∧
        0 ≤ roundForm (B.shape.oldLeft + 8 * B.δ) (B.shape.oldRight - 8 * B.δ) u ∧
        0 ≤ roundForm (B.shape.keptLeft + 8 * B.δ) (B.shape.keptRight - 8 * B.δ) u := hu
    rw [roundForm_eq_norm, ← dist_eq_norm] at h1 h2 h3
    rw [sub_nonpos] at h1
    rw [sub_nonneg] at h2 h3
    have g1 := (sq_le_sq₀ dist_nonneg (by linarith)).1 h1
    have g2 := (sq_le_sq₀ (by linarith) dist_nonneg).1 h2
    have g3 := (sq_le_sq₀ (by linarith) dist_nonneg).1 h3
    rw [show (B.shape.outLeft - 8 * B.δ + (B.shape.outRight + 8 * B.δ)) / 2 = c₀ by
      rw [hc₀]; ring] at g1
    rw [show (B.shape.oldLeft + 8 * B.δ + (B.shape.oldRight - 8 * B.δ)) / 2 = co by
      rw [hco]; ring] at g2
    rw [show (B.shape.keptLeft + 8 * B.δ + (B.shape.keptRight - 8 * B.δ)) / 2 = ck by
      rw [hck]; ring] at g3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hC : ∀ {u : ℂ}, u ∈ G → u ∈ closedBall (c₀ : ℂ) (R₀ + 8 * B.δ) \
      ⋃ i ∈ (Finset.univ : Finset (Fin 4)),
        ball (![(ck : ℂ), co, zk, zo] i) (![Rk - 8 * B.δ, Ro - 8 * B.δ, ε, ε] i) := fun {u} hu =>
    hholes u (hdist hu.1).1 (hdist hu.1).2.1 (hdist hu.1).2.2
      (not_lt.1 fun h => hu.2 (Or.inl h)) (not_lt.1 fun h => hu.2 (Or.inr h))
  rcases hj with rfl | rfl
  · have hΓ : thinBand B ν η δ' B.slid =
        roundBand (B.chart ∘ profileMap (slidProfile B ν η)) c R δ' := if_pos rfl
    rw [hΓ]
    refine (hasSideTurns_roundBand_iff hι hLc (isDisc_thinChart P) hτ hsign (by linarith) hδ'0
      (fun θ y hy => B.enlarge_subset (hband θ y hy)) (hξ'1 B.slid)
      (fun p hp => hΓ ▸ hξ' B.slid p hp) hd1 hr hrp
      fun t s hs => hGP _ (hline t s hs).2.2.2).2 fun s hs => ?_
    exact winds_normal_discVel_comp hι hLc B.isDisc hτ hsign P.contDiff_slidProfile
      P.slidProfile_pos hr hrp
      (ζ := fun t => roundPoint c R δ' (t, s * e₀))
      ((contDiff_roundPoint (by linarith)).continuous.comp (continuous_id.prodMk continuous_const))
      (fun t => roundPoint_add_period t _) (fun t => B.window_subset (hGW (hline t s hs).2.2.2))
      (fun t => hGP _ (hline t s hs).2.2.2)
      ((hplane s hs).2 fun θ => hC (hline θ s hs).2.2.2)
  · have hΓ : thinBand B ν η δ' B.kept = roundBand B.chart (ck + η / 2) Rk δ' := by
      rw [thinBand, if_neg B.kept_ne, if_pos rfl]
    rw [hΓ]
    exact (hasSideTurns_roundBand_iff hι hLc B.isDisc hτ hsign (by linarith) hδ'0
      (fun θ y hy => B.window_subset (B.enlarge_subset (hpants θ y hy).2.2)) (hξ'1 B.kept)
      (fun p hp => hΓ ▸ hξ' B.kept p hp) hd1 hr hrp
      fun t s hs => hGP _ (hline t s hs).2.2.1).2
      fun s hs => (hplane s hs).1 fun θ => hC (hline θ s hs).2.2.1

end FloerTheory.Slide

end
