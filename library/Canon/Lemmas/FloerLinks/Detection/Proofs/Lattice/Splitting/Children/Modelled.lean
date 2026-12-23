/-
Lemmas only: in fine samplings the regions off the slab model the children.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Band
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.ChildFrames
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Heights
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.ParentModel
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.SampledFacts
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.SampledRaise
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Wiring

/-!
# Children of a placed sheet

In a fine sampling of a placed sheet choose the overlap small against the mesh, the width and the
bounds of the map.  Then the cut parent on the subdivided lattice, with the sign share near the
sheet, and the height of the regions off the slab are in the setting of the comparison, so the
regions off the slab model the children.

## Main results

* `FloerLinks.Lattice.childrenModelled`
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical FloerLinks.Detection
open Canon (SphereThree)
open FloerLinks.Sampling (point)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- The differential of a placed sheet is bounded inside every radius. -/
theorem IsPlacedSheet.exists_fderiv_bound (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) (R : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ openRegion N L.sheets c₀, ‖latticeCoords N y‖ ≤ R →
      ‖fderiv ℝ g y‖ ≤ B := by
  classical
  obtain ⟨G, hG⟩ := h.exists_extensions hN
  let I : Set (Vertex × Octant) :=
    {σ | ‖Sampling.vertexVector σ.1‖ ≤ R + 1 ∧ SameRegion L.sheets c₀ (octantCube σ.1 σ.2)}
  have : Fintype I := ((finite_sectors (R + 1)).subset fun σ hσ => hσ.1).fintype
  have hbound : ∀ σ : I, ∃ b, ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R,
      ‖fderiv ℝ (G σ.1.1 σ.1.2) (latticeSpace N x)‖ ≤ b := fun σ =>
    (isCompact_closedBall (0 : ℝ × ℝ × ℝ) R).exists_bound_of_continuousOn
      (((hG _ _ σ.2.2).1.continuous_fderiv (by simp)).comp
        contDiff_latticeSpace.continuous).continuousOn
  choose b hb using hbound
  refine ⟨∑ σ : I, |b σ|, Finset.sum_nonneg fun σ _ => abs_nonneg _, fun y hy hR => ?_⟩
  set c := cubeOf N y with hc
  have hc' : octantCube c (true, true, true) = c := by simp [octantCube]
  have hyc : latticeCoords N y ∈ closedCube c := mem_closedCube_cubeOf N y
  have hreg : SameRegion L.sheets c₀ c :=
    (hy _ _ (by simpa only [latticeSpace_latticeCoords hN] using
      (latticeSpace_mem_octantBox_iff hN).2 hyc)).1
  have hw : ‖Sampling.vertexVector c‖ ≤ R + 1 := by
    have := norm_sub_vertexVector_le (o := (true, true, true)) (hc'.symm ▸ hyc)
    linarith [norm_le_norm_add_norm_sub' (Sampling.vertexVector c) (latticeCoords N y),
      norm_sub_rev (latticeCoords N y) (Sampling.vertexVector c)]
  obtain ⟨hGs, hGeq⟩ := hG c (true, true, true) (by rwa [hc'])
  have heq : EqOn (G c (true, true, true)) g (latticeCoords N ⁻¹' openCube c) := fun z hz => by
    have hz' : latticeCoords N z ∈ closedCube (octantCube c (true, true, true)) :=
      hc'.symm ▸ fun q => ⟨(hz q).1.le, (hz q).2.le⟩
    have hzo : z ∈ openRegion N L.sheets c₀ := by
      rw [openRegion_eq hac]
      exact openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c}) hreg hz
    simpa only [latticeSpace_latticeCoords hN] using
      hGeq _ _ .refl hz' (by rwa [latticeSpace_latticeCoords hN])
  have hd : fderiv ℝ g y = fderiv ℝ (G c (true, true, true)) y :=
    (eq_of_eqOn_openCube hN (f := fderiv ℝ (G c (true, true, true))) (f' := fderiv ℝ g)
      (fun z hz => (eventuallyEq_of_mem ((isOpen_preimage_openCube c).mem_nhds hz) heq).fderiv_eq)
      hyc (hGs.continuous_fderiv (by simp)).continuousAt
      ((h.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_openRegion hac)
        (by simp)).continuousAt ((isOpen_openRegion hac).mem_nhds hy))).symm
  have hle := hb ⟨(c, (true, true, true)), hw, by rwa [hc']⟩ (latticeCoords N y)
    (mem_closedBall_zero_iff.2 hR)
  rw [latticeSpace_latticeCoords hN] at hle
  rw [hd]
  exact hle.trans ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun σ : I => |b σ|) (fun σ _ => abs_nonneg _) (Finset.mem_univ _)))

/-- **In fine samplings the regions off the slab model the children.** -/
theorem childrenModelled : ChildrenModelled := by
  intro P φ ε N κ₀ L c₀ e₀ g hi
  have hN := hi.pos
  have hac := hi.regular.acute
  obtain ⟨γ, hγ, hband⟩ := hi.placed.exists_signBand hN hac
  obtain ⟨ν, hν, hsmall⟩ := hi.placed.small
  obtain ⟨m, hm, hraise⟩ := hi.placed.raise_near_slab hN hac
  have hwidths : HoldsForFineSamplings N L c₀ g fun M R δ l =>
      0 < δ ∧ δ < min (1 / 131072) (γ / 64) ∧ IsGoodSampling N M L c₀ g R δ l :=
    ⟨0, fun R _ => ⟨min (1 / 131072) (γ / 64), lt_min (by norm_num) (by positivity), fun δ hδ =>
      ⟨1, one_pos, fun _ _ => ⟨0, fun M _ l _ _ hl => ⟨hδ.1, hδ.2, hl⟩⟩⟩⟩⟩
  refine ((((hband.and hraise).and (hi.placed.gauge_off_slab hN hac)).and
    (hi.placed.values_near_slab hN hac)).and hwidths).mono ?_
  rintro M R δ l ⟨⟨⟨⟨hband, hraise⟩, hgauge⟩, hvalues⟩, hδ, hδlt, hgood⟩
  rw [lt_min_iff] at hδlt
  have hM := hgood.pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set K := N * M
  have hK : 0 < K := Nat.mul_pos hN hM
  -- the overlap
  obtain ⟨B, hB, hBbound⟩ := hi.placed.exists_fderiv_bound hN hac R
  obtain ⟨κ, hκ, hκν, hκM, hκB⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ ν ∧ κ * M ≤ 1 ∧
      B * (κ * M / K) * 6336 ≤ δ / 8 := by
    refine ⟨min (min ν (1 / M)) (δ * N / (8 * 6336 * (B + 1))), lt_min (lt_min hν (by positivity))
      (by positivity), (min_le_left _ _).trans (min_le_left _ _),
      (le_div_iff₀ hM').1 ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
    set κ := min (min ν (1 / M)) (δ * N / (8 * 6336 * (B + 1)))
    have hκ₀ : 0 ≤ κ := le_min (le_min hν.le (by positivity)) (by positivity)
    have h : κ * (8 * 6336 * (B + 1)) ≤ δ * N :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have e : κ * M / K = κ / N := by
      rw [show (K : ℝ) = N * M from Nat.cast_mul N M, mul_div_mul_right _ _ hM'.ne']
    rw [e, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hN']
    nlinarith
  obtain ⟨e, Φ, hmodel, hΦ, hΦ0, hturn, hg⟩ := hsmall κ ⟨hκ, hκν⟩
  set slab := slabCubes N M L c₀ g R δ l
  set above := sheetAbove N M g l
  set S := (L.refined M).sheets
  have hκf : 0 < κ * M := mul_pos hκ hM'
  have hacr : ∀ w, IsAcuteAt S w := fun _ => (hac _).refine hM (Layout.mem_refined hM)
  have hfin : S.Finite := (L.refined M).squares.finite_toSet
  have hc₁ : coarseCube M (scaled M c₀) = c₀ := by
    simp [coarseCube, scaled, Int.mul_ediv_cancel_left _ (show (M : ℤ) ≠ 0 by omega)]
  -- the old height and the cut parent
  have hH := contMDiff_roundedHeight (c₀ := scaled M c₀) hK hκf hκM hacr hfin
  have hH0 : ∀ x, roundedHeight K (κ * M) S (scaled M c₀) x = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (roundedHeight K (κ * M) S (scaled M c₀)) x ≠ 0 := fun x hx =>
    mfderiv_roundedHeight_ne_zero hK hκf hκM hacr hfin hx
  have hside : {x | 0 ≤ roundedHeight K (κ * M) S (scaled M c₀) x} =
      roundedSide N κ L.sheets c₀ := by
    rw [setOf_roundedHeight_nonneg hκf hκM hacr, roundedSide_refined hM hac hκ hκM, hc₁]
  have hb := hband κ hκ hκM e hmodel _ hH hH0 hside
  obtain ⟨P₁, hP₁, hsheet, hread, hnear, hedge, δ₀, hδ₀, hwidth, hcuts⟩ := exists_parentModel hN hM
    hac hκ hκM hi.filled hi.sheet hi.width hmodel hΦ hΦ0 hg hi.placed.contDiffOn hH
    (contMDiff_roundedSign (neg := (L.refined M).neg) hK hκf hκM hacr hfin) hH0 hside hγ
    (fun y hy hG => ⟨(hb y hy hG).1, (hb y hy hG).2.1⟩)
    (fun y hy hG hn hp => (hb y hy hG).2.2 hn hp)
  set φ₁ := Φ 1 ∘ e.symm
  have hφ₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ₁ := hsheet.contMDiff
  -- the height of the regions off the slab
  obtain ⟨u, hu, hu0, hpole, hcover, hcomp, hpolepos, hnonneg, hpos, hbelow, hform, hzone,
      hzero⟩ := exists_childHeights (κ := κ * M) (c₀ := c₀) (slab := slab) (above := above)
    hN hM hκf hκM hac (hgood.isRegular hi.regular) hgood.line hgood.unate
  rw [← hP₁] at hread hpolepos hnonneg hpos hbelow hform hzone
  -- the facts at a point where the sector sees the slab
  have hsees : ∀ y a, 0 ≤ P₁.height (Canon.toSphereThree y) →
      SameSector S (vertexNear K y) (octantOf K y) a → octantCube (vertexNear K y) a ∈ slab →
      1 / 4 < (g y).re ∧ |(g y).im| ≤ 2 * δ ∧ ‖latticeCoords N y‖ ≤ R ∧
        y ∈ openRegion N L.sheets c₀ ∧
        ∀ b, SameSector S (vertexNear K y) (octantOf K y) b →
          octantCube (vertexNear K y) b ∉ slab → δ / 2 ≤ |(g y).im| ∧
            (above (octantCube (vertexNear K y) b) = true ↔ 0 < (g y).im) := by
    intro y a hy ha hs
    have hopen := (hform y hy).1
    obtain ⟨hre, him, hoff⟩ := hvalues y hopen _ _ a (mem_closedCube_cubeOf K y) ha hs
    refine ⟨hre, him, ?_, hopen, hoff⟩
    have h₁ := hgood.norm_le _ ((mem_slabCubes hM).1 hs)
    have h₂ := norm_sub_centre_le (N := N) hM (mem_closedCube_cubeOf K y) a
    have h₃ : (2 : ℝ) / M ≤ 2 :=
      div_le_self zero_le_two (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM.ne')
    linarith [norm_le_norm_add_norm_sub' (latticeCoords N y)
      (point (M : ℝ)⁻¹ (octantCube (vertexNear K y) a)), norm_sub_rev (latticeCoords N y)
      (point (M : ℝ)⁻¹ (octantCube (vertexNear K y) a))]
  have heq : ∀ y, 0 < P₁.height (Canon.toSphereThree y) →
      (fun z => φ₁ (Canon.toSphereThree z)) =ᶠ[𝓝 y] g := fun y hy =>
    (((P₁.continuous_height.comp Canon.contMDiff_toSphereThree.continuous).continuousAt
      (x := y)).eventually_mem (Ioi_mem_nhds hy)).mono fun z hz => hread z (le_of_lt hz)
  have hS : IsChildSetting K M L slab above (κ * M) δ P₁ φ₁ u := {
    mesh_pos := hK
    refine_pos := hM
    overlap_pos := hκf
    acute := hac
    acute_split := (hgood.isRegular hi.regular).acute
    still := hgood.line
    unate := hgood.unate
    side := fun v a b c ha hb hc => hgood.side v a b c ha hb hc
    width_pos := hδ
    isSheet := hsheet
    height_form := fun y hy => (hform y hy).2
    sign_form := fun y a hy ha hs => by
      obtain ⟨hre, him, -, hopen, -⟩ := hsees y a hy ha hs
      have hG : Piece.cutGauge φ₁ (Canon.toSphereThree y) < γ / 8 := by
        rw [Piece.cutGauge, hread y hy]
        refine (Canon.Sutured.normSq_sub_one_le_two_mul (hi.placed.norm_eq_one y hopen)
          (by linarith)).trans_lt ?_
        rw [← sq_abs]
        nlinarith [abs_nonneg (g y).im]
      refine EventuallyEq.trans ?_ (eventually_roundedSign_eq (neg := (L.refined M).neg) hκf hκM
        hacr (v := vertexNear K y) (o := octantOf K y) (isNear_nearestVertex _) ?_)
      · exact ((((Piece.contMDiff_cutGauge hφ₁).continuous.comp
          Canon.contMDiff_toSphereThree.continuous).continuousAt).eventually_mem
            (Iio_mem_nhds hG)).mono fun z hz => hnear _ hz
      · linarith [(hform y hy).2.eq_of_nhds]
    values := fun y a hy ha hs => by
      obtain ⟨hre, him, -, -, hoff⟩ := hsees y a hy.le ha hs
      rw [hread y hy.le]
      exact ⟨by linarith, by linarith, hoff⟩
    mesh := fun y a hy ha hs => by
      obtain ⟨-, -, hR, hopen, -⟩ := hsees y a hy.le ha hs
      rw [(heq y hy).fderiv_eq]
      refine le_trans ?_ hκB
      gcongr
      exact hBbound y hopen hR
    raise := fun y a hy ha hs => by
      obtain ⟨Z, hZ0, hZ, hcoarse, hinward⟩ :=
        hraise y (hform y hy.le).1 _ _ a (mem_closedCube_cubeOf K y) ha hs
      refine ⟨Z, ?_, hcoarse, hinward⟩
      rw [(show (fun z => (φ₁ (Canon.toSphereThree z)).im) =ᶠ[𝓝 y] fun z => (g z).im from
        (heq y hy).mono fun z hz => congrArg Complex.im hz).fderiv_eq]
      exact (mul_pos hm (norm_pos_iff.2 hZ0)).trans_le hZ
    edge := fun y hy => by
      obtain ⟨hn, hp, hmix⟩ := hedge y (hP₁ ▸ hy)
      refine ⟨hn, hp, fun h₁ h₂ => ?_⟩
      obtain ⟨w, hw, -, hwH, hwT⟩ := hmix h₁ h₂
      exact ⟨w, hw, by rw [hP₁]; exact hwH, hwT⟩
    contMDiff := hu
    pole := hpole
    pole_pos := hpolepos
    nonneg := fun x hx => by
      obtain ⟨hH, hcl⟩ := hnonneg x hx
      have hle : δ ^ 2 / 4 ≤ Piece.cutGauge φ₁ x := by
        refine closure_minimal ?_ (isClosed_le continuous_const
          (Piece.contMDiff_cutGauge hφ₁).continuous) hcl
        rintro _ ⟨y, ⟨hy, hoff⟩, rfl⟩
        show δ ^ 2 / 4 ≤ Complex.normSq (φ₁ (Canon.toSphereThree y) - 1)
        rw [hread y hy]
        exact (hgauge y (hform y hy).1 _ (mem_closedCube_cubeOf K y) hoff).le
      exact ⟨hH, by linarith [pow_pos hδ 2]⟩
    pos := hpos
    below := hbelow
    zone_form := hzone
    zero_form := hzero }
  -- a small width
  obtain ⟨δ₁, hδ₁, hvectors⟩ := hS.exists_width
  set δ' := min δ₁ δ₀
  have hδ' : δ' ∈ Ioc 0 δ₀ := ⟨lt_min hδ₁ hδ₀, min_le_right _ _⟩
  obtain ⟨D, hD, hkeep⟩ := hcuts δ' hδ'
  obtain ⟨hr, hf, hsame⟩ := hvectors δ' (min_le_left _ _)
  exact hasChildrenAt_of_sign hi.filled hi.sheet hi.width hsheet (hwidth.mono hδ')
    (g₀ := δ ^ 2 / 8) (by linarith [pow_pos hδ 2]) hD hu hS.contMDiff_childSign hκf hκM hu0
    hcover hcomp hS.nonneg hpos hr hf hsame
    (fun y hy hp => by simpa using hS.sign_of_pure hy hp)
    (fun y hy hp => by simpa using hS.sign_of_pure hy hp)
    (fun y hy hn hp => hS.exists_mixed hy hn hp) hread
    fun hne => ⟨fun x hx => by
      obtain ⟨x', hx', rfl⟩ := hmodel.side.ge (hside.le (show
        0 ≤ roundedHeight K (κ * M) S (scaled M c₀) x from hP₁ ▸ (show 0 ≤ P₁.height x from hx)))
      simpa [φ₁] using hturn hne 1 (right_mem_Icc.2 zero_le_one) x' hx',
      hkeep fun t ht x hx => hturn hne t ht x hx⟩

end FloerLinks.Lattice

end
