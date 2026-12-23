/-
The split path of a long neck and the cut-offs of the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckArea
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusBlend
import Canon.Lemmas.FloerAnalysis.Stab.ModelData
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# The split path of a long neck

The torus coordinate at the puncture is four times the centred lift, and the neighbourhood of
half-width `3/2` of the cross avoids it.  A cut-off `χ` of the torus that vanishes on the disc of
radius `7/2` gives the split path of the model.  It is `i` where a point of the old piece lies in
the fixed disc, so where a point is in a band or two points are inside a circle of the neck, and it
is the split path of every outer piece.

## Main definitions

* `FloerAnalysis.Stab.wideCore`: the compact core of the old piece, off the radius two.
* `FloerAnalysis.Stab.neckBasePath`: the split path.

## Main results

* `FloerAnalysis.Stab.exists_torusCutoff`, `FloerAnalysis.Stab.exists_punctureCutoff`.
* `FloerAnalysis.Stab.neckBasePath_eq_I`, `FloerAnalysis.Stab.neckBasePath_eq_I_of_two`,
  `FloerAnalysis.Stab.neckBasePath_eq_split`.
* `FloerAnalysis.Stab.isNearlySymmetric_neckBasePath`: it is nearly symmetric on the model.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open PairBlend

/-! ### The coordinate at the puncture and the cut-offs -/

/-- The coordinate at the puncture is four times the centred lift. -/
theorem torusCoord_symm_eq (w : ℂ) :
    (torusCoordinates.coord 0).symm w = centredProj (w / 4) := by
  show (chartAt ℂ torusCenter).symm ((4 : ℂ)⁻¹ * w + 0) = _
  show (AngleTorus.chart torusCenter).symm _ = _
  rw [AngleTorus.chart_symm_eq_proj, centredProj]
  refine congrArg AngleTorus.proj ?_
  have h : (((torusCenter.1 : ℂ).arg : ℝ) : ℂ) = π ∧ (((torusCenter.2 : ℂ).arg : ℝ) : ℂ) = π := by
    simp [torusCenter, AngleTorus.mk, Complex.arg_neg_one]
  rw [h.1, h.2]
  ring

/-- A point off the disc of radius `r` at the puncture has centred lift off the lattice by
`r / 4`. -/
theorem centredLift_mem_offLattice {e : AngleTorus} {r : ℝ}
    (he : e ∉ (torusCoordinates.coord 0).symm '' closedBall 0 r) :
    centredLift e ∈ offLattice torusPeriods (r / 4) := by
  refine mem_offLattice.2 fun m hm => le_of_lt (lt_of_not_ge fun h => he
    ⟨4 * (centredLift e - m), ?_, ?_⟩)
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
    linarith
  · rw [torusCoord_symm_eq, mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
    conv_rhs => rw [← centredProj_centredLift e]
    exact (centredProj_eq_iff _ _).2 (by simpa using hm)

/-- The neighbourhood of half-width less than two of the cross avoids the disc at the puncture. -/
theorem disjoint_torusCoord_source_crossNbhd {η : ℝ} (hη : η ≤ 2) :
    Disjoint (torusCoordinates.coord 0).source (crossNbhd η) := by
  refine disjoint_left.2 fun q hq ⟨z, hz, hzq⟩ => ?_
  have hw := (torusCoordinates.coord 0).map_source hq
  rw [torusCoordinates_target, mem_ball_zero_iff] at hw
  set w := torusCoordinates.coord 0 q
  have hq' : centredProj (w / 4) = centredProj (z - (π + π * Complex.I)) := by
    rw [← torusCoord_symm_eq, (torusCoordinates.coord 0).left_inv hq]
    simp [centredProj, hzq]
  have hlat := (centredProj_eq_iff _ _).1 hq'
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hlat
  have h4 : ‖w / 4‖ < 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
  have hre := congrArg Complex.re hmn
  have him := congrArg Complex.im hmn
  simp [torusPeriods] at hre him
  have hbnd : ∀ (x u : ℝ) (k : ℤ), |u| < 1 → (k : ℝ) * (2 * π) = x - π - u → η ≤ |x| := by
    intro x u k hu hk
    have hu' := abs_lt.1 hu
    have hpi := Real.pi_gt_three
    rcases le_or_gt 0 k with hk0 | hk0
    · have : (0 : ℝ) ≤ k * (2 * π) := mul_nonneg (by exact_mod_cast hk0) (by positivity)
      exact le_trans (by linarith) (le_abs_self x)
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : (k : ℝ) * (2 * π) ≤ -1 * (2 * π) := by
        exact mul_le_mul_of_nonneg_right hk1 (by positivity)
      exact le_trans (by linarith) (neg_le_abs x)
  rcases hz with hz | hz
  · exact (not_lt.2 (hbnd z.re (w / 4).re m ((Complex.abs_re_le_norm _).trans_lt h4)
      (by simpa using hre))) hz
  · exact (not_lt.2 (hbnd z.im (w / 4).im n ((Complex.abs_im_le_norm _).trans_lt h4)
      (by simpa using him))) hz

/-- A cut-off that vanishes on the disc of radius `7/2` at the puncture and is one near the
cross. -/
theorem exists_torusCutoff :
    ∃ χ : AngleTorus → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ e, χ e ∈ Icc (0 : ℝ) 1) ∧
      (∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0) ∧
      ∀ e ∈ crossNbhd (3 / 2), χ e = 1 := by
  set eT := torusCoordinates.coord 0 with heT
  have hcl : IsClosed (eT.symm '' closedBall 0 (7 / 2)) :=
    isClosed_disc torusCoordinates_target (by norm_num)
  have hA : closure (crossNbhd (3 / 2)) ⊆ interior (eT.symm '' ball 0 (7 / 2))ᶜ := by
    refine Subset.trans ?_ (interior_maximal
      (compl_subset_compl.2 (image_mono ball_subset_closedBall)) hcl.isOpen_compl)
    refine (closure_minimal ?_ eT.open_source.isClosed_compl).trans
      (compl_subset_compl.2 ?_)
    · exact (disjoint_torusCoord_source_crossNbhd (by norm_num)).subset_compl_left
    · rintro _ ⟨w, hw, rfl⟩
      exact eT.map_target (torusCoordinates_target ▸ closedBall_subset_ball (by norm_num) hw)
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_cutoff isClosed_closure hA
  exact ⟨χ, hχ, hχI, fun e he => hχ0 e (not_not.2 he),
    fun e he => hχ1.self_of_nhdsSet e (subset_closure he)⟩

/-- A cut-off that vanishes on the disc of radius `5/2` at the puncture and is one off that of
radius `11/4`. -/
theorem exists_punctureCutoff :
    ∃ κ : AngleTorus → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ κ ∧ (∀ e, κ e ∈ Icc (0 : ℝ) 1) ∧
      (∀ e ∈ (torusCoordinates.coord 0).symm '' closedBall 0 (5 / 2), κ e = 0) ∧
      ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 (11 / 4), κ e = 1 := by
  set eT := torusCoordinates.coord 0 with heT
  have ho : IsOpen (eT.symm '' closedBall 0 (5 / 2))ᶜ :=
    (isClosed_disc torusCoordinates_target (by norm_num)).isOpen_compl
  have hA : IsClosed (eT.symm '' ball 0 (11 / 4))ᶜ :=
    (eT.isOpen_image_symm_of_subset_target isOpen_ball
      (heT ▸ torusCoordinates_target ▸ ball_subset_ball (by norm_num))).isClosed_compl
  obtain ⟨κ, hκ, hκI, hκ0, hκ1⟩ := exists_cutoff hA
    (K := (eT.symm '' closedBall 0 (5 / 2))ᶜ)
    (by rw [ho.interior_eq]
        exact compl_subset_compl.2 (image_mono (closedBall_subset_ball (by norm_num))))
  exact ⟨κ, hκ, hκI, fun e he => hκ0 e (not_not.2 he),
    fun e he => hκ1.self_of_nhdsSet e he⟩

/-! ### The split path -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The core of the old piece: the surface off the open disc of radius two. -/
def wideCore (c : BoundaryCoordinates X 1) : Set X := ((c.coord 0).symm '' ball 0 2)ᶜ

variable {c c₀ : BoundaryCoordinates X 1}

/-- The core lies in the old piece. -/
theorem wideCore_subset (c : BoundaryCoordinates X 1) : wideCore c ⊆ (oldPiece c).source :=
  fun _ hx => mem_oldPiece_source_of_notMem_ball c hx

omit [RiemannSurface X] in
/-- The core is compact. -/
theorem isCompact_wideCore [CompactSpace X] (hc : (c.coord 0).target = ball 0 4) :
    IsCompact (wideCore c) :=
  ((c.coord 0).isOpen_image_symm_of_subset_target isOpen_ball
    (hc ▸ ball_subset_ball (by norm_num))).isClosed_compl.isCompact

omit [RiemannSurface X] in
/-- The torus band lies in the piece of the torus. -/
theorem torusBand_subset_target : torusBand c ⊆ (newMap c).target := by
  rintro _ ⟨y, hy, rfl⟩
  exact (newMap c).map_source hy.1

/-- The function of the torus read on the model is smooth and vanishes off the core. -/
theorem contMDiff_torusFunction [CompactSpace X] (hc : (c.coord 0).target = ball 0 4)
    {χ : AngleTorus → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (torusFunction c χ) ∧
      ∀ z ∉ torusCore c, torusFunction c χ z = 0 := by
  have hzero : ∀ z ∉ torusCore c, torusFunction c χ z = 0 := by
    intro z hz
    rw [torusFunction]
    split_ifs with h
    · refine hχ0 _ (not_not.1 fun hn => hz ⟨_, hn, (newMap c).right_inv h⟩)
    · rfl
  refine ⟨fun z => ?_, hzero⟩
  by_cases hz : z ∈ (newMap c).target
  · refine ((hχ.comp_contMDiffOn (contMDiffOn_real (contMDiffOn_newMap c).2)).congr
      fun w hw => ?_).contMDiffAt ((newMap c).open_target.mem_nhds hz)
    rw [torusFunction, if_pos hw]
    rfl
  · have hsub : torusCore c ⊆ (newMap c).target := by
      rintro _ ⟨y, hy, rfl⟩
      refine (newMap c).map_source ?_
      rw [newMap_source c hc]
      exact fun h => hy (image_mono (closedBall_subset_ball (by norm_num)) h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isCompact_torusCore c hc).isClosed.isOpen_compl.mem_nhds
      fun h => hz (hsub h)] with w hw
    exact hzero w hw

variable [Nonempty X] {d : ℕ}

/-- The split path of the long neck. -/
def neckBasePath (c : BoundaryCoordinates X 1) (χ : AngleTorus → ℝ)
    (J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y :=
  splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) (torusFunction c χ) J

variable {χ : AngleTorus → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X d,
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin d → ℂ, J s x v = Complex.I • v)

/-- The split path is `i` where a point of the old piece is off the band and the old path is `i`
on the tuples through it. -/
theorem neckBasePath_eq_I_of_point {s : ℝ}
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)} {a : X} (ha : a ∈ (oldMap c).source)
    (hay : oldMap c a ∈ points y) (hab : oldMap c a ∉ torusBand c)
    (hJa : ∀ x : SymmetricProductSpace X d, a ∈ points x → ∀ v : Fin d → ℂ,
      J s x v = Complex.I • v) (v : Fin (d + 1) → ℂ) :
    neckBasePath c χ J s y v = Complex.I • v := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  refine splitPath_apply_of_eq _ _ _ hf hf' (fun hy => ?_) v
  set Φ := splitChart (d := d) (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
  have hp := Φ.map_target hy
  have hsrc := (mem_splitChart_source _ _ _).1 hp
  have hpts : oldMap c a ∈ points (Φ (Φ.symm y)) := by rwa [Φ.right_inv hy]
  rw [splitChart_apply, points_appendPoint, points_map, Multiset.mem_cons] at hpts
  rcases hpts with h | h
  · exact absurd (h ▸ hsrc.2) hab
  · obtain ⟨b, hb, hba⟩ := Multiset.mem_map.1 h
    obtain rfl := (oldMap c).injOn (oldPiece_source_subset c (hsrc.1 b hb)) ha hba
    rw [show Scaling.modelMap (J s (Φ.symm y).1) = Scaling.mulI (Fin d → ℂ) from
      ContinuousLinearMap.ext (hJa _ hb), Scaling.scaleToI_mulI]

include hJI in
/-- The split path is `i` where a point of the old piece off the band is in the fixed disc. -/
theorem neckBasePath_eq_I {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)} {a : X} (ha : a ∈ (oldMap c).source)
    (ha₀ : a ∈ (c₀.coord 0).source) (hay : oldMap c a ∈ points y)
    (hab : oldMap c a ∉ torusBand c) (v : Fin (d + 1) → ℂ) :
    neckBasePath c χ J s y v = Complex.I • v :=
  neckBasePath_eq_I_of_point ha hay hab (fun x hx => hJI s hs x ⟨a, hx, ha₀⟩) v

variable {l : ℝ} (hl : IsShrunkCoordinate c c₀ l)

include hl in
omit [Nonempty X] in
/-- A point of the fixed disc above the radius `4 l` is off the band. -/
theorem oldMap_notMem_torusBand {x : X} (hx : x ∈ (oldMap c).source)
    (h : x ∈ (c₀.coord 0).source → 4 * l ≤ ‖c₀.coord 0 x‖) : oldMap c x ∉ torusBand c :=
  fun hb => by
    obtain ⟨h₀, hlt⟩ := hl.norm_lt_of_mem_newMap_target hx (torusBand_subset_target hb)
    exact not_lt.2 (h h₀) hlt

include hl hJI in
/-- The split path is `i` where a point is in a band above the radius `4 l`. -/
theorem neckBasePath_eq_I_of_band {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)} {a b : ℝ} (hla : 4 * l ≤ a)
    (h : ∃ z ∈ points y, z ∈ neckBand c c₀ a b) (v : Fin (d + 1) → ℂ) :
    neckBasePath c χ J s y v = Complex.I • v := by
  obtain ⟨_, hz, x, ⟨hx, hx₀, hxa⟩, rfl⟩ := h
  exact neckBasePath_eq_I hJI hs hx hx₀ hz
    (oldMap_notMem_torusBand hl hx fun _ => hla.trans hxa.1.le) v

include hl hJI in
open Classical in
/-- The split path is `i` where two points are inside a circle of the neck. -/
theorem neckBasePath_eq_I_of_two {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)} {ρ : ℝ} (hρ : 4 * l ≤ ρ)
    (h : 2 ≤ (points y).countP (· ∈ innerSide c c₀ ρ)) (v : Fin (d + 1) → ℂ) :
    neckBasePath c χ J s y v = Complex.I • v := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  by_cases hy : y ∈ (splitChart (d := d) (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c)).target
  swap
  · exact splitPath_apply_of_eq _ _ _ hf hf' (fun hy' => absurd hy' hy) v
  set Φ := splitChart (d := d) (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
  have hsrc := (mem_splitChart_source _ _ _).1 (Φ.map_target hy)
  have hpts : points y = (Φ.symm y).2 ::ₘ (points (Φ.symm y).1).map (oldPiece c) := by
    conv_lhs => rw [← Φ.right_inv hy, splitChart_apply, points_appendPoint, points_map]
  rw [hpts, Multiset.countP_cons] at h
  have hpos : 0 < ((points (Φ.symm y).1).map (oldPiece c)).countP (· ∈ innerSide c c₀ ρ) := by
    split_ifs at h <;> omega
  obtain ⟨_, hz, hzin⟩ := Multiset.countP_pos.1 hpos
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  have hxs := oldPiece_source_subset c (hsrc.1 x hx)
  refine neckBasePath_eq_I hJI hs hxs ((hl.oldMap_mem_innerSide_iff hρ hxs).1 hzin).1 ?_
    (disjoint_left.1 (disjoint_oldPiece_torusBand c) ((oldPiece c).map_source (hsrc.1 x hx))) v
  rw [hpts]
  exact Multiset.mem_cons_of_mem hz

/-- The split path is that of the piece outside a circle of the neck. -/
theorem neckBasePath_eq_split [CompactSpace X] (hc : (c.coord 0).target = ball 0 4)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
    {ρ : ℝ} (s : ℝ) {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hy : y ∈ (splitChart (d := d) (outerPiece c c₀ ρ) (isOpen_innerSide c c₀ ρ)
      (disjoint_outerPiece_innerSide c c₀ ρ)).target) (v : Fin (d + 1) → ℂ) :
    neckBasePath c χ J s y v = splitPath (outerPiece c c₀ ρ) (isOpen_innerSide c c₀ ρ)
      (disjoint_outerPiece_innerSide c c₀ ρ) (torusFunction c χ) J s y v := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  have hg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (outerPiece c c₀ ρ) (outerPiece c c₀ ρ).source :=
    (contMDiffOn_oldMap c).1.mono fun x hx => hx.1
  have hg' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (outerPiece c c₀ ρ).symm (outerPiece c c₀ ρ).target :=
    (contMDiffOn_oldMap c).2.mono fun x hx => hx.2
  set Ψ := splitChart (d := d) (outerPiece c c₀ ρ) (isOpen_innerSide c c₀ ρ)
    (disjoint_outerPiece_innerSide c c₀ ρ) with hΨ
  set p := Ψ.symm y with hp
  have hpy : Ψ p = y := Ψ.right_inv hy
  have hps : p ∈ Ψ.source := Ψ.map_target hy
  obtain ⟨hx, he⟩ := (mem_splitChart_source _ _ _).1 hps
  by_cases heb : p.2 ∈ torusBand c
  · -- the same point of the two product pieces
    have hxo : ∀ x ∈ points p.1, x ∈ (oldPiece c).source := by
      intro x hxp
      obtain ⟨hxs, hxout⟩ := hx x hxp
      rw [oldPiece_source]
      rintro ⟨w, hw, rfl⟩
      have hwt : w ∈ (c.coord 0).target := hc ▸ closedBall_subset_ball (by norm_num) hw
      exact hxout (subset_closure (Or.inl
        (Stab.oldMap_mem_newMap_target c hxs ((c.coord 0).map_target hwt))))
    have hps' : (p.1, p.2) ∈ (splitChart (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c)).source :=
      (mem_splitChart_source _ _ _).2 ⟨hxo, heb⟩
    obtain ⟨u, rfl⟩ := (bijective_mfderiv_gluePoint hg hg' (disjoint_outerPiece_innerSide c c₀ ρ)
      (q := p) (by rw [← splitChart_source _ (isOpen_innerSide c c₀ ρ)
        (disjoint_outerPiece_innerSide c c₀ ρ)]; exact hps)).2 v
    have key : ∀ (f : OpenPartialHomeomorph X (ModelSurface c)) {W : Set (ModelSurface c)}
        (hW : IsOpen W) (hd : Disjoint f.target W), ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source →
        ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target → ∀ G : SymmetricProductSpace X d × ModelSurface c →
          SymmetricProductSpace (ModelSurface c) (d + 1), ⇑(splitChart (d := d) f hW hd) = G →
        p ∈ (splitChart (d := d) f hW hd).source →
        splitPath f hW hd (torusFunction c χ) J s (G p)
          (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) G p u) =
          mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) G p
            (Scaling.scaleToI (torusFunction c χ p.2) (Scaling.modelMap (J s p.1)) u.1,
              Complex.I * u.2) := by
      rintro f W hW hd hf hf' _ rfl hp
      exact splitPath_apply f hW hd hf hf' s hp u.1 u.2
    have hpy' : gluePoint (outerPiece c c₀ ρ) p = y := hpy
    rw [← hpy']
    exact (key (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) hf hf' _
      (funext fun q => rfl) hps').trans (key (outerPiece c c₀ ρ) (isOpen_innerSide c c₀ ρ)
        (disjoint_outerPiece_innerSide c c₀ ρ) hg hg' _ (coe_splitChart _ _ _) hps).symm
  · -- both are `i`
    have hχp : torusFunction c χ p.2 = 0 := by
      rw [torusFunction]
      split_ifs with hn
      · refine hχ0 _ (not_not.1 fun h' => heb ⟨_, ⟨(newMap c).map_target hn, fun h3 => h' ?_⟩,
          (newMap c).right_inv hn⟩)
        exact image_mono (closedBall_subset_ball (by norm_num)) h3
      · rfl
    have hrhs := splitPath_apply_of_eq (χ := torusFunction c χ) (J := J) (outerPiece c c₀ ρ)
      (isOpen_innerSide c c₀ ρ) (disjoint_outerPiece_innerSide c c₀ ρ) hg hg' (s := s) (y := y)
      (fun _ => by rw [hχp, Scaling.scaleToI_zero]) v
    rw [hrhs]
    refine splitPath_apply_of_eq _ _ _ hf hf' (fun hy' => absurd ?_ heb) v
    set Φ := splitChart (d := d) (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c)
    have hq := (mem_splitChart_source _ _ _).1 (Φ.map_target hy')
    have hmem : (Φ.symm y).2 ∈ points (Ψ p) := by
      have hpts : points y = (Φ.symm y).2 ::ₘ (points (Φ.symm y).1).map (oldPiece c) := by
        conv_lhs => rw [← Φ.right_inv hy', splitChart_apply, points_appendPoint, points_map]
      rw [hpy, hpts]
      exact Multiset.mem_cons_self _ _
    rw [splitChart_apply, points_appendPoint, points_map, Multiset.mem_cons] at hmem
    rcases hmem with h | h
    · exact h ▸ hq.2
    · obtain ⟨x, hxp, hxe⟩ := Multiset.mem_map.1 h
      exact absurd (Or.inl (torusBand_subset_target hq.2)) fun hin : (Φ.symm y).2 ∈
        innerSide c c₀ ρ => (hx x hxp).2 (subset_closure (by rwa [← hxe] at hin))

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab

variable (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1)
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

/-- The open set of the split path of the long neck. -/
def neckNearDiagonal {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    (c : BoundaryCoordinates X 1) {d : ℕ} (V : Set (SymmetricProductSpace X d)) :
    Set (SymmetricProductSpace (ModelSurface c) (d + 1)) :=
  splitNearDiagonal (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) (wideCore c)
    (torusCore c) V

include hc hdis in
/-- **The split path of the long neck is nearly symmetric** on the model, for a metric that is
that of the diagram on the core. -/
theorem isNearlySymmetric_neckBasePath (A : AnalyticData D)
    (hAV : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (c.coord 0).source) → x ∈ A.nearDiagonal)
    {χ : AngleTorus → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg' : IsInvariantI g')
    (hgf : ∀ x ∈ wideCore c, ∀ v w : ℂ, g'.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v)
      (Stab.planeDeriv (oldMap c) x w) = A.metric.inner x v w)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c A.nearDiagonal) g'
        (neckBasePath c χ J) ∧
      IsNearlySymmetric.Data SymmetricProductSpace.mk
        (range ∘ modelCircles D c D.lower torusLower) (range ∘ modelCircles D c D.upper torusUpper)
        (modelMarked c A.marked) (neckNearDiagonal c A.nearDiagonal) g' ∧
      MeetsEveryRegion (range ∘ modelCircles D c D.lower torusLower)
        (range ∘ modelCircles D c D.upper torusUpper) (modelMarked c A.marked) ∧
      Disjoint (closure (neckNearDiagonal c A.nearDiagonal))
        (torus (range ∘ modelCircles D c D.lower torusLower) ∪
          torus (range ∘ modelCircles D c D.upper torusUpper)) := by
  obtain ⟨J₀, ⟨hBf, hBoff, hVo, hVd, hVB, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hdis₀ : Disjoint (c.coord 0).source (⋃ k, range (D.lower k) ∪ range (D.upper k)) := by
    rw [iUnion_union_distrib]
    exact hdis.mono_right fun x hx => Or.inl hx
  obtain ⟨hfh, hfh'⟩ := contMDiffOn_oldPiece c
  have hK₀ := isCompact_wideCore hc
  have hK₀f := wideCore_subset c
  have hK₁ := isCompact_torusCore c hc
  have hK₁W := torusCore_subset_band c hc
  have hTl : newMap c '' range torusLower ⊆ interior (torusCore c) :=
    image_subset_interior_torusCore c hc disjoint_torusCoord_source.1
  have hTu : newMap c '' range torusUpper ⊆ interior (torusCore c) :=
    image_subset_interior_torusCore c hc disjoint_torusCoord_source.2
  have hTs : Disjoint (torusCoordinates.coord 0).source (range torusLower ∪ range torusUpper) :=
    disjoint_union_right.2 disjoint_torusCoord_source
  have hVK : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∉ wideCore c) → x ∈ A.nearDiagonal := by
    rintro x ⟨a, ha, haK⟩
    obtain ⟨w, hw, rfl⟩ := not_not.1 haK
    exact hAV x ⟨_, ha, (c.coord 0).map_target (hc ▸ ball_subset_ball (by norm_num) hw)⟩
  have hfinite : (modelMarked c A.marked).Finite := ((hBf.sdiff).image _).insert _
  have hoff : Disjoint (modelMarked c A.marked)
      (⋃ k, (range ∘ modelCircles D c D.lower torusLower) k ∪
        (range ∘ modelCircles D c D.upper torusUpper) k) := by
    rw [iUnion_circles_model]
    exact disjoint_modelMarked c hc hdis₀ hBoff hTs
  have hB₀ : ∀ x : SymmetricProductSpace D.Surface D.d, (∀ p ∈ points x, p ∈ wideCore c) →
      (∃ p ∈ points x, oldPiece c p ∈ modelMarked c A.marked) → x ∈ A.nearDiagonal := by
    rintro x hx ⟨p, hp, h | ⟨b, hb, hbp⟩⟩
    · obtain ⟨⟨hos, hcs⟩, hval⟩ := neck_coord c hc
      have := (oldMap c).injOn (oldPiece_source_subset c (hK₀f (hx p hp))) hos h
      refine absurd ⟨c.coord 0 p, ?_, ?_⟩ (hx p hp)
      · rw [this, hval, mem_ball_zero_iff]
        norm_num
      · exact (c.coord 0).left_inv (this ▸ hcs)
    · have hbs : b ∈ (oldMap c).source := by rw [oldMap_source]; exact notMem_small_disc c hb.2
      have := (oldMap c).injOn hbs (oldPiece_source_subset c (hK₀f (hx p hp))) hbp
      subst this
      obtain ⟨q, rfl⟩ := mk_surjective x
      obtain ⟨k, hk⟩ := mem_points_mk.1 hp
      exact hVB ⟨q, ⟨k, by rw [hk]; exact hb.1⟩, rfl⟩
  have : CompactSpace (ModelSurface c) := (isOfType_modelSurface c D.isOfType).compactSpace
  obtain ⟨hχs, hχz⟩ := contMDiff_torusFunction hc hχ hχ0
  have hχI' : ∀ z, torusFunction c χ z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [torusFunction]
    split_ifs
    exacts [hχI _, ⟨le_rfl, zero_le_one⟩]
  obtain ⟨hns, hcl⟩ := isNearlySymmetric_splitPath (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hK₀f hK₁W hVd hVK hfh hfh' hK₀ hK₁ hVo hg hg' hgf hJ hχs
    hχI' hχz (a := fun i => range (D.lower i)) (b := fun i => range (D.upper i)) hTl hTu
    A.disjoint_closure hfinite
    (by rw [← range_comp_modelCircles, ← range_comp_modelCircles]; exact hoff)
    (disjoint_modelMarked_torusCore c hc A.marked) hB₀ (s := 0) ⟨le_rfl, zero_le_one⟩
  rw [← range_comp_modelCircles, ← range_comp_modelCircles] at hns hcl
  refine ⟨isNearlySymmetricPathFor_splitPath (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hfh hfh' hK₀ hK₀f hK₁ hK₁W hVd hVK hg hJ hχs hχI' hχz hg' hgf,
    hns.1, fun p hp => ?_, hcl⟩
  change p ∉ ⋃ k, (range ∘ modelCircles D c D.lower torusLower) k ∪
    (range ∘ modelCircles D c D.upper torusUpper) k at hp
  show ∃ z ∈ modelMarked c A.marked, z ∈ connectedComponentIn
    (⋃ k, (range ∘ modelCircles D c D.lower torusLower) k ∪
      (range ∘ modelCircles D c D.upper torusUpper) k)ᶜ p
  rw [iUnion_circles_model] at hp ⊢
  exact exists_modelMarked_mem_component c hc
    (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1.union (D.isClosed_circles i).2)
    hdis₀ (isClosed_torusCircles.1.union isClosed_torusCircles.2) hTs
    isPreconnected_compl_torusCircles A.meetsEveryRegion hp

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
