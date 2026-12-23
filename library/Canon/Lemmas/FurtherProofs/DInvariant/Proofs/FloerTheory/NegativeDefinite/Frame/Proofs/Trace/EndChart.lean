import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.Proofs.Pieces.EndBlend
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Interior
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.MorsePostcomp
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.StableMappingClass.Bridge.CollarGermIsotopy

/-!
# Coordinates at an end

Near an end on which a non-negative function below one vanishes without being critical, the
function `g` in the coordinate `log g - log (1 - g)` and the projection of a collar are coordinates
of the interior, which fill a product with a half line.  In the coordinate `g / (1 - g)` they
extend to a collar of the end.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_endChart`: the coordinates and their
  inverse. -/

open Set Filter Function Topology Manifold FurtherProofs.DInvariant.Manifold

open FurtherProofs.DInvariant.HandleCalculus (endCoord)

open FurtherProofs.DInvariant.StableMappingClass (injective_mfderiv_prodMk_halfLineMk_iff)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {m : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (m + 1)) A]
  [IsManifold (𝓡∂ (m + 1)) ∞ A] {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) L] [IsManifold (𝓡 m) ∞ L]

/-- The odds of a function below one, with the projection, are coordinates of a collar at the
points of the bottom where the function is zero without being critical. -/
theorem isLocalDiffeomorphAt_oddsCoord {b : EuclideanHalfSpace 1 × L → ℝ}
    (hb : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ b) (hb1 : ∀ q, b q ∈ Ico (0 : ℝ) 1)
    (hb0 : ∀ y, b (halfLineMk 0, y) = 0)
    (hreg : ∀ y, ¬Manifold.IsCriticalPoint ((𝓡∂ 1).prod (𝓡 m)) b (halfLineMk 0, y))
    {c : EuclideanHalfSpace 1 × L → A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hi : Injective c) (hbd : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (c (halfLineMk 0, y))) (y : L) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun q => (halfLineMk (b q / (1 - b q)), q.2)) (halfLineMk 0, y) := by
  set B : EuclideanHalfSpace 1 × L → ℝ := fun q => b q / (1 - b q)
  have hodds : ∀ q, DifferentiableAt ℝ (fun z : ℝ => z / (1 - z)) (b q) := fun q =>
    differentiableAt_id.div (differentiableAt_id.const_sub 1) (sub_pos.2 (hb1 q).2).ne'
  have hB : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ B := fun q =>
    (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id)
      (sub_pos.2 (hb1 q).2).ne').contMDiffAt.comp q (hb q)
  have hnn : ∀ q, 0 ≤ B q := fun q => div_nonneg (hb1 q).1 (sub_pos.2 (hb1 q).2).le
  have hB0 : ∀ y, B (halfLineMk 0, y) = 0 := fun y => by simp [B, hb0]
  have hrate : 0 < halfLineRate (I := 𝓡 m) B (halfLineMk 0, y) := by
    refine halfLineRate_pos_of_bottom hB hnn hB0 fun h => hreg y ?_
    refine (isCriticalPoint_postcomp_iff (g := fun z : ℝ => z / (1 - z))
      (hb.mdifferentiableAt (by simp)) (hodds _) ?_).1 h
    have hd : HasDerivAt (fun z : ℝ => z / (1 - z)) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_sub 1)
        (by norm_num)).congr_deriv (by norm_num)
    rw [hb0, hd.deriv]
    exact one_ne_zero
  set G : EuclideanHalfSpace 1 × L → EuclideanHalfSpace 1 × L :=
    fun q => (halfLineMk (B q), q.2)
  have hG : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ G :=
    (contMDiff_halfLineMk_comp hB hnn).prodMk contMDiff_snd
  set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) G (halfLineMk 0, y)
  have hinj : Injective D := by
    refine (injective_mfderiv_prodMk_halfLineMk_iff hB hnn y).2 fun h => hrate.ne' ?_
    refine Eq.trans ?_ h
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => T (EuclideanSpace.single 0 1))
      (((hB.mdifferentiableAt (by simp)).hasMFDerivAt.comp (halfLineMk 0)
        ((hasMFDerivAt_id (halfLineMk 0)).prodMk
          (hasMFDerivAt_const y (halfLineMk 0)))).mfderiv)).symm
  have hbij : Bijective D :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩
  refine isLocalDiffeomorphAt_of_comp_left hi (hc _)
    (isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary
      (c := c ∘ G) (hc.contMDiff.comp hG) y ?_ (Eventually.of_forall fun y' => ?_))
  · rw [mfderiv_comp _ (hc.contMDiff.mdifferentiableAt (by simp))
      (hG.mdifferentiableAt (by simp))]
    have hcd : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (G (halfLineMk 0, y))) := by
      rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hc _) (by simp)]
      exact ((hc _).mfderivToContinuousLinearEquiv (by simp)).bijective
    exact hcd.comp hbij
  · show c (G (halfLineMk 0, y')) ∈ _
    rw [show G (halfLineMk 0, y') = (halfLineMk 0, y') by simp [G, hB0]]
    exact hbd y'

variable [T2Space A] [CompactSpace A] [CompactSpace L] [T2Space L] [Nonempty L] {U : Type}
  [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) U]
  [IsManifold (𝓡 (m + 1)) ∞ U] {ι : U → A}

omit [T2Space A] [T2Space L] [IsManifold (𝓡 (m + 1)) ∞ U] in
/-- **The coordinates at an end.**  Where the coordinate `log g - log (1 - g)` is low it is, with
a projection to the end, a coordinate system onto a product with a half line, and the inverse in
the coordinate `g / (1 - g)` extends to the end as a collar. -/
theorem exists_endChart {c : EuclideanHalfSpace 1 × L → A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hi : Injective c)
    (hbd : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (c (halfLineMk 0, y)))
    {g : A → ℝ} (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (hnn : ∀ x, 0 ≤ g x)
    (hg0 : ∀ y, g (c (halfLineMk 0, y)) = 0)
    (hzero : ∀ x, g x = 0 → ∃ y, c (halfLineMk 0, y) = x)
    (hreg : ∀ y, ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g (c (halfLineMk 0, y)))
    (hι : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ ι) (he : IsOpenEmbedding ι)
    (hr : range ι = (𝓡∂ (m + 1)).interior A) (hmem : ∀ u, g (ι u) ∈ Ioo (0 : ℝ) 1) :
    ∃ (θ : ℝ) (ρ : U → ℝ × L) (P : ℝ × L → U),
      (∀ u, (ρ u).1 = endCoord (g (ι u))) ∧
      (∀ u, (ρ u).1 < θ →
        IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ u ∧ P (ρ u) = u) ∧
      (∀ p : ℝ × L, p.1 < θ →
        ρ (P p) = p ∧ IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ P p) ∧
      ∀ y, ∃ Q : EuclideanHalfSpace 1 × L → A,
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ Q (halfLineMk 0, y) ∧
        ∀ᶠ q in 𝓝 (halfLineMk 0, y),
          (halfLineCoord q.1 = 0 → Q q = c (halfLineMk 0, q.2)) ∧
          (0 < halfLineCoord q.1 → Q q = ι (P (Real.log (halfLineCoord q.1), q.2))) := by
  set b : EuclideanHalfSpace 1 × L → ℝ := g ∘ c
  have hb : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ b := hg.comp hc.contMDiff
  have hbot : ∀ p : EuclideanHalfSpace 1 × L, halfLineCoord p.1 = 0 →
      p = (halfLineMk 0, p.2) := fun p hp => Prod.ext (by rw [← hp, halfLineMk_coord]) rfl
  have hint : ∀ p : EuclideanHalfSpace 1 × L, 0 < halfLineCoord p.1 → c p ∈ range ι :=
    fun p hp => by
    rw [hr]
    exact ((hc _).isInteriorPoint_iff (by simp)).1 (isInteriorPoint_of_halfLineCoord_pos hp)
  have hb1 : ∀ q, b q ∈ Ico (0 : ℝ) 1 := fun q => by
    refine ⟨hnn _, ?_⟩
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h | h
    · rw [hbot q h.symm]
      exact (hg0 _).trans_lt one_pos
    · obtain ⟨u, hu⟩ := hint q h
      show g (c q) < 1
      exact hu ▸ (hmem u).2
  have hregb : ∀ y, ¬Manifold.IsCriticalPoint ((𝓡∂ 1).prod (𝓡 m)) b (halfLineMk 0, y) :=
    fun y h => hreg y <| by
      refine ⟨hg.mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
      obtain ⟨w, rfl⟩ := ((hc (halfLineMk 0, y)).mfderivToContinuousLinearEquiv
        (by simp)).surjective v
      have e := mfderiv_comp (halfLineMk 0, y) (hg.mdifferentiableAt (by simp))
        ((hc (halfLineMk 0, y)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
      exact (DFunLike.congr_fun e w).symm.trans (DFunLike.congr_fun h.2 w)
  set G : EuclideanHalfSpace 1 × L → EuclideanHalfSpace 1 × L :=
    fun q => (halfLineMk (b q / (1 - b q)), q.2)
  have hbb0 : ∀ y, b (halfLineMk 0, y) = 0 := hg0
  -- a strip on which the coordinates are regular and increasing
  have hopen : IsOpen {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ G p} :=
    isOpen_iff_mem_nhds.2 fun p ⟨Φ, hx, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun z hz => ⟨Φ, hz, hΦ⟩
  obtain ⟨η₁, hη₁, hloc⟩ := exists_forall_halfLineCoord_lt_mem hopen fun y =>
    isLocalDiffeomorphAt_oddsCoord hb hb1 hbb0 hregb hc hi hbd y
  obtain ⟨η₂, hη₂, hmono⟩ := exists_strictMonoOn_halfLine hb fun y =>
    halfLineRate_pos_of_bottom hb (fun q => (hb1 q).1) hbb0 (hregb y)
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  -- away from the strip the function is bounded below
  have hK : IsCompact ((c '' {p | halfLineCoord p.1 < η})ᶜ) :=
    (hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const)).isClosed_compl.isCompact
  obtain ⟨μ, hμ, hμle⟩ := hK.exists_forall_le' hg.continuous.continuousOn fun x hx => by
    refine (hnn x).lt_of_ne fun h0 => hx ?_
    obtain ⟨y, rfl⟩ := hzero x h0.symm
    exact ⟨(halfLineMk 0, y), by simpa [halfLineCoord_mk_of_nonneg le_rfl] using hη, rfl⟩
  set r := min μ (1 / 2)
  have hr0 : 0 < r := lt_min hμ one_half_pos
  have hr1 : r < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ ∈ Ioo 0 r, ∀ y, δ < b (halfLineMk η, y) := by
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      ((hb.continuous.comp (Continuous.prodMk_right (halfLineMk η))).continuousOn
        (s := (univ : Set L)))
    have hpos : 0 < b (halfLineMk η, y₀) := (hbb0 y₀).symm.trans_lt
      (hmono y₀ (left_mem_Icc.2 hη₂.le) ⟨hη.le, min_le_right _ _⟩ hη)
    refine ⟨min r (b (halfLineMk η, y₀)) / 2, ⟨half_pos (lt_min hr0 hpos),
      (half_lt_self (lt_min hr0 hpos)).trans_le (min_le_left _ _)⟩, fun y => ?_⟩
    exact ((half_lt_self (lt_min hr0 hpos)).trans_le (min_le_right _ _)).trans_le (hy₀ (mem_univ y))
  have hδ1 : δ < 1 := hδ.2.trans hr1
  have hlt : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → (endCoord s < endCoord δ ↔ s < δ) := fun {s} hs => by
    rw [← Real.sigmoid_lt_iff, BordismB.sigmoid_endCoord hs,
      BordismB.sigmoid_endCoord ⟨hδ.1, hδ1⟩]
  set ρ : U → ℝ × L := fun u => (endCoord (g (ι u)), (invFun c (ι u)).2)
  -- the points of the strip
  have hstrip : ∀ u, g (ι u) < δ → ∃ p, c p = ι u ∧ 0 < halfLineCoord p.1 ∧
      halfLineCoord p.1 < η := fun u hu => by
    obtain ⟨p, hp, hpu⟩ := not_not.1 fun hn : ι u ∉ c '' {p | halfLineCoord p.1 < η} =>
      ((hu.trans hδ.2).trans_le (min_le_left _ _)).not_ge (hμle (ι u) hn)
    refine ⟨p, hpu, (halfLineCoord_nonneg _).lt_of_ne fun h0 => (hmem u).1.ne' ?_, hp⟩
    rw [← hpu, hbot p h0.symm]
    exact hg0 _
  have hsurj : ∀ p : ℝ × L, p.1 < endCoord δ → ∃ u, ρ u = p ∧ g (ι u) < δ := fun ⟨t, y⟩ ht => by
    have hs : Real.sigmoid t ∈ Icc (b (halfLineMk 0, y)) (b (halfLineMk η, y)) := by
      refine ⟨(hbb0 y).trans_le (Real.sigmoid_pos t).le, le_trans ?_ (hδb y).le⟩
      rw [← BordismB.sigmoid_endCoord ⟨hδ.1, hδ1⟩]
      exact (Real.sigmoid_lt_iff.2 ht).le
    obtain ⟨s, hs', e⟩ := intermediate_value_Icc hη.le
      ((hb.continuous.comp (continuous_halfLineMk.prodMk continuous_const)).continuousOn) hs
    have e' : b (halfLineMk s, y) = Real.sigmoid t := e
    have hs0 : 0 < s := hs'.1.lt_of_ne fun h => (Real.sigmoid_pos t).ne' (by
      rw [← e', ← h, hbb0])
    obtain ⟨u, hu⟩ := hint (halfLineMk s, y) (by
      show 0 < halfLineCoord (halfLineMk s)
      rwa [halfLineCoord_mk_of_nonneg hs'.1])
    have hgu : g (ι u) = Real.sigmoid t := by rw [hu]; exact e'
    refine ⟨u, ?_, ?_⟩
    · refine Prod.ext ?_ ?_
      · show endCoord (g (ι u)) = t
        rw [hgu, BordismB.endCoord_sigmoid]
      · simp only [ρ, hu, leftInverse_invFun hi _]
    · rw [hgu, ← BordismB.sigmoid_endCoord ⟨hδ.1, hδ1⟩]
      exact Real.sigmoid_lt_iff.2 ht
  have hinj : ∀ u v, g (ι u) < δ → g (ι v) < δ → ρ u = ρ v → u = v := fun u v hu hv e => by
    obtain ⟨p, hp, hp0, hpη⟩ := hstrip u hu
    obtain ⟨q, hq, hq0, hqη⟩ := hstrip v hv
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have hg' : g (ι u) = g (ι v) := by
      rw [← BordismB.sigmoid_endCoord (hmem u), ← BordismB.sigmoid_endCoord (hmem v)]
      exact congrArg Real.sigmoid e1
    simp only [ρ, ← hp, ← hq, leftInverse_invFun hi _] at e2
    rw [← hp, ← hq] at hg'
    have hη2 := min_le_right η₁ η₂
    have hs : halfLineCoord p.1 = halfLineCoord q.1 := by
      refine (hmono p.2).injOn ⟨hp0.le, hpη.le.trans hη2⟩ ⟨hq0.le, hqη.le.trans hη2⟩ ?_
      simp only [halfLineMk_coord, b, comp_apply]
      rw [hg', e2]
    refine he.injective ?_
    rw [← hp, ← hq]
    exact congrArg c (Prod.ext (by rw [← halfLineMk_coord p.1, hs, halfLineMk_coord]) e2)
  have hgι : Continuous fun u => g (ι u) := hg.continuous.comp hι.contMDiff.continuous
  have hρ : ∀ u, g (ι u) < δ →
      IsLocalDiffeomorphAt (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 m)) ∞ ρ u := fun u hu => by
    obtain ⟨p, hp, hp0, hpη⟩ := hstrip u hu
    have hBpos : 0 < halfLineCoord (G p).1 := by
      have hgp : 0 < b p := by
        show 0 < g (c p)
        rw [hp]
        exact (hmem u).1
      simp only [G, halfLineCoord_mk_of_nonneg (div_nonneg hgp.le (sub_pos.2 (hb1 p).2).le)]
      exact div_pos hgp (sub_pos.2 (hb1 p).2)
    have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞
        (fun q : EuclideanHalfSpace 1 × L => (id (Real.log (halfLineCoord q.1)), q.2)) (G p) :=
      isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := 𝓡 m) (N := L)
        isRealCoord_real (U := Ioi 0) (V := univ) isOpen_Ioi isOpen_univ
        (φ := Real.log) (ψ := Real.exp)
        (Real.contDiffOn_log.mono fun t ht => (ne_of_gt (mem_Ioi.1 ht) :))
        Real.contDiff_exp.contDiffOn (fun t _ _ => ⟨mem_univ _, mem_univ _⟩)
        (fun t _ _ => ⟨Real.exp_pos t, (Real.exp_pos t).le⟩)
        (fun t ht _ => Real.exp_log ht) (fun t _ _ => Real.log_exp t) hBpos
    have h1 := Manifold.isLocalDiffeomorphAt_invFun hc hi p
    rw [hp] at h1
    have hl : invFun c (ι u) = p := hp ▸ leftInverse_invFun hi p
    have h3 := ((hι u).comp _ _ h1).comp _ _
      (show IsLocalDiffeomorphAt _ _ ∞ G (invFun c (ι u)) from
        hl ▸ hloc p (hpη.trans_le (min_le_left _ _)))
    have h4 := h3.comp _ _ (show IsLocalDiffeomorphAt _ _ ∞ _ (G (invFun c (ι u))) from hl ▸ h2)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h4 ?_
    filter_upwards [(isOpen_lt hgι continuous_const).mem_nhds hu] with v hv
    obtain ⟨q, hq, -, -⟩ := hstrip v hv
    have hb' : b q = g (ι v) := congrArg g hq
    have hv' := hmem v
    simp only [comp_apply, ρ, G, ← hq, leftInverse_invFun hi _, id]
    refine Prod.ext ?_ rfl
    simp only [hb', hq]
    rw [halfLineCoord_mk_of_nonneg (div_nonneg hv'.1.le (sub_pos.2 hv'.2).le),
      Real.log_div hv'.1.ne' (sub_pos.2 hv'.2).ne']
    rfl
  -- the inverse
  have : Nonempty U := by
    obtain ⟨u, -⟩ := hsurj (endCoord δ - 1, Classical.arbitrary L) (sub_one_lt _)
    exact ⟨u⟩
  let P : ℝ × L → U := fun p => if h : p.1 < endCoord δ then (hsurj p h).choose
    else Classical.arbitrary U
  have hP : ∀ p : ℝ × L, p.1 < endCoord δ → ρ (P p) = p ∧ g (ι (P p)) < δ := fun p h => by
    simp only [P, dif_pos h]
    exact (hsurj p h).choose_spec
  have hPρ : ∀ u, g (ι u) < δ → P (ρ u) = u := fun u hu =>
    have h := hP (ρ u) ((hlt (hmem u)).2 hu)
    hinj _ _ h.2 hu h.1
  refine ⟨endCoord δ, ρ, P, fun u => rfl,
    fun u hu => ⟨hρ u ((hlt (hmem u)).1 hu), hPρ u ((hlt (hmem u)).1 hu)⟩,
    fun p hp => ⟨(hP p hp).1, ?_⟩, fun y => ?_⟩
  · obtain ⟨e, hlow⟩ := hP p hp
    have hd := hρ _ hlow
    have hinv : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ hd.localInverse p := by
      have h := hd.localInverse_isLocalDiffeomorphAt
      rwa [e] at h
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hinv ?_
    have h0 : hd.localInverse p = P p := by
      have h := hd.localInverse_left_inv hd.localInverse_mem_target
      rwa [e] at h
    have hright := hd.localInverse_eventuallyEq_right
    rw [e] at hright
    filter_upwards [hinv.contMDiffAt.continuousAt.preimage_mem_nhds
        ((isOpen_lt hgι continuous_const).mem_nhds (show g (ι (hd.localInverse p)) < δ by
          rw [h0]; exact hlow)),
      hright] with q hq hq'
    exact ((congrArg P (show ρ (hd.localInverse q) = q from hq')).symm.trans
      (hPρ _ hq)).symm
  · have hG0 : G (halfLineMk 0, y) = (halfLineMk 0, y) := by simp [G, hbb0]
    have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ G
        (halfLineMk 0, y) := isLocalDiffeomorphAt_oddsCoord hb hb1 hbb0 hregb hc hi hbd y
    have hinv : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ hd.localInverse
        (halfLineMk 0, y) := by
      have h := hd.localInverse_isLocalDiffeomorphAt
      rwa [hG0] at h
    have h0 : hd.localInverse (halfLineMk 0, y) = (halfLineMk 0, y) := by
      have h := hd.localInverse_left_inv hd.localInverse_mem_target
      rwa [hG0] at h
    refine ⟨c ∘ hd.localInverse, hinv.comp _ _ (hc _), ?_⟩
    have hsmall : {q : EuclideanHalfSpace 1 × L | halfLineCoord q.1 < η ∧ b q < δ} ∈
        𝓝 (hd.localInverse (halfLineMk 0, y)) := by
      rw [h0]
      refine (((isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
        (isOpen_lt hb.continuous continuous_const)).mem_nhds ⟨?_, ?_⟩)
      · simpa [halfLineCoord_mk_of_nonneg le_rfl] using hη
      · simpa [hbb0] using hδ.1
    have hright := hd.localInverse_eventuallyEq_right
    rw [hG0] at hright
    filter_upwards [hinv.contMDiffAt.continuousAt.preimage_mem_nhds hsmall, hright]
      with q ⟨hq1, hq2⟩ hq
    set z := hd.localInverse q
    have hqz : G z = q := hq
    have hz1 : halfLineCoord q.1 = b z / (1 - b z) := by
      rw [← hqz, halfLineCoord_mk_of_nonneg (div_nonneg (hb1 z).1 (sub_pos.2 (hb1 z).2).le)]
    have hz2 : q.2 = z.2 := by rw [← hqz]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show c z = c (halfLineMk 0, q.2)
      rw [hz2]
      refine congrArg c (hbot z ?_)
      by_contra hne
      have hm := hmono z.2 (left_mem_Icc.2 hη₂.le) ⟨halfLineCoord_nonneg _,
        hq1.le.trans (min_le_right _ _)⟩ ((halfLineCoord_nonneg z.1).lt_of_ne' hne)
      simp only [halfLineMk_coord, hbb0] at hm
      exact hm.ne' (((div_eq_zero_iff.1 (hz1.symm.trans h)).resolve_right
        (sub_pos.2 (hb1 z).2).ne'))
    · obtain ⟨u, hu⟩ := hint z ((halfLineCoord_nonneg z.1).lt_of_ne fun h0' => h.ne' (by
        rw [hz1, hbot z h0'.symm, hbb0, zero_div]))
      have hgu : g (ι u) = b z := congrArg g hu
      show c z = ι (P (Real.log (halfLineCoord q.1), q.2))
      rw [← hu]
      refine congrArg ι (((congrArg P ?_).trans (hPρ u (hgu ▸ hq2))).symm)
      refine Prod.ext ?_ ?_
      · have hv := hmem u
        simp only [ρ]
        rw [hz1, ← hgu, Real.log_div hv.1.ne' (sub_pos.2 hv.2).ne']
        rfl
      · simp only [ρ, hu, leftInverse_invFun hi _, hz2]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
