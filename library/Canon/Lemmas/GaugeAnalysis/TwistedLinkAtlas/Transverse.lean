/-
Two functions that cut out a link transversely, positively oriented.
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Straight

/-!
# Transverse functions of a link

A link in an oriented three-manifold is the transverse common zero, near itself, of two global
functions.  The first is a generic combination of cut-off transverse coordinates: those whose
differential vanishes somewhere on the link are the image of a space of smaller dimension.  The
second is glued by bump functions from the local functions whose differential is that of the
first turned by a right angle; positivity of the pair is linear in the second.

## Main results

* `GaugeAnalysis.TwistedLinkAtlas.exists_transverse`: the two functions.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Module

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The partial derivative of `f` in the coordinates `φ`. -/
def partialDeriv (f : Y → ℝ) (φ : OpenPartialHomeomorph Y (Coord 3)) (r : Coord 3) (b : Fin 3) :
    ℝ :=
  fderiv ℝ (f ∘ φ.symm) r (EuclideanSpace.single b 1)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A smooth function cut off inside the domain of smoothness of a second one times that one is
smooth. -/
theorem contMDiff_mul_of_tsupport {ρ h : Y → ℝ} {U : Set Y} (hU : IsOpen U)
    (hρ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ) (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ h U) (hs : tsupport ρ ⊆ U) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ρ y * h y := fun x => by
  by_cases hx : x ∈ U
  · exact (hρ x).mul (hh.contMDiffAt (hU.mem_nhds hx))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h' => hx (hs h')] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

theorem IsPosChart.contDiffOn_comp_symm {φ : OpenPartialHomeomorph Y (Coord 3)}
    (h : IsPosChart o φ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn h.smooth_symm)

/-- The partial derivatives are smooth functions. -/
theorem contDiffOn_partialDeriv {φ : OpenPartialHomeomorph Y (Coord 3)} (h : IsPosChart o φ)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (b : Fin 3) :
    ContDiffOn ℝ ∞ (fun r => partialDeriv f φ r b) φ.target :=
  ((h.contDiffOn_comp_symm hf).fderiv_of_isOpen φ.open_target (by simp)).clm_apply contDiffOn_const

/-- A linear function of three-space by its values on the basis. -/
theorem apply_eq_sum (L : Coord 3 →L[ℝ] ℝ) (v : Coord 3) :
    L v = v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1) +
      v 2 * L (EuclideanSpace.single 2 1) := by
  have e : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext k
    fin_cases k <;> simp
  conv_lhs => rw [e]
  simp

/-- The axis through a parameter. -/
theorem single_mem_target {K : Set Y} {ι : Type} {γ : ι → ℝ → Y}
    {φ : OpenPartialHomeomorph Y (Coord 3)} (h : IsStraightChart o K γ φ) {r : Coord 3}
    (hr : r ∈ φ.target) (h1 : r 1 = 0) (h2 : r 2 = 0) :
    EuclideanSpace.single 0 (r 0) = r ∧ φ.symm r ∈ K := by
  refine ⟨by ext k; fin_cases k <;> simp [h1, h2], ?_⟩
  rw [h.mem_iff _ (φ.map_target hr), φ.right_inv hr]
  exact ⟨h1, h2⟩

/-- A function vanishing on the link has no derivative along the axis. -/
theorem partialDeriv_zero {K : Set Y} {ι : Type} {γ : ι → ℝ → Y}
    {φ : OpenPartialHomeomorph Y (Coord 3)} (h : IsStraightChart o K γ φ) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hK : ∀ y ∈ K, f y = 0) {r : Coord 3} (hr : r ∈ φ.target)
    (h1 : r 1 = 0) (h2 : r 2 = 0) : partialDeriv f φ r 0 = 0 := by
  let l : ℝ → Coord 3 := fun t => t • EuclideanSpace.single 0 1
  have hl : ∀ t, l t = EuclideanSpace.single 0 t := fun t => by ext k; simp [l]
  have hlr : l (r 0) = r := (hl _).trans (single_mem_target h hr h1 h2).1
  have hld : HasDerivAt l (EuclideanSpace.single 0 1) (r 0) := by
    simpa [l] using (hasDerivAt_id (r 0)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hev : (f ∘ φ.symm) ∘ l =ᶠ[𝓝 (r 0)] fun _ => (0 : ℝ) := by
    filter_upwards [hld.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (hlr.symm ▸ hr))]
      with t ht
    exact hK _ (single_mem_target h ht (by simp [hl]) (by simp [hl])).2
  have hd := (((h.contDiffOn_comp_symm hf).differentiableOn (by simp)).differentiableAt
    (φ.open_target.mem_nhds hr)).hasFDerivAt
  unfold partialDeriv
  rw [← hlr] at hd ⊢
  exact ((hd.comp_hasDerivAt (r 0) hld).congr_of_eventuallyEq hev.symm).unique
    (hasDerivAt_const _ _)

/-- The chain rule between two charts. -/
theorem partialDeriv_change {φ φ' : OpenPartialHomeomorph Y (Coord 3)} (h : IsPosChart o φ)
    (h' : IsPosChart o φ') {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {r : Coord 3}
    (hr : r ∈ φ.target) (hr' : φ.symm r ∈ φ'.source) (b : Fin 3) :
    partialDeriv f φ r b = fderiv ℝ (f ∘ φ'.symm) (φ' (φ.symm r))
      (fderiv ℝ (φ' ∘ φ.symm) r (EuclideanSpace.single b 1)) := by
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' φ'.source) :=
    φ.isOpen_inter_preimage_symm φ'.open_source
  have hT : ContDiffOn ℝ ∞ (φ' ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' φ'.source) :=
    contMDiffOn_iff_contDiffOn.1
      (h'.smooth.comp (h.smooth_symm.mono inter_subset_left) fun q hq => hq.2)
  have hev : f ∘ φ.symm =ᶠ[𝓝 r] (f ∘ φ'.symm) ∘ (φ' ∘ φ.symm) := by
    filter_upwards [hO.mem_nhds ⟨hr, hr'⟩] with q hq
    simp [φ'.left_inv hq.2]
  unfold partialDeriv
  rw [hev.fderiv_eq, fderiv_comp r
    (((h'.contDiffOn_comp_symm hf).differentiableOn (by simp)).differentiableAt
      (φ'.open_target.mem_nhds (φ'.map_source hr')))
    ((hT.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ⟨hr, hr'⟩))]
  rfl

/-- A straight chart, a bump function in it and the open set on which this is one. -/
structure StraightBump (o : Manifold.Orientation (𝓡 3) Y) (K : Set Y) {ι : Type}
    (γ : ι → ℝ → Y) where
  /-- The chart. -/
  φ : OpenPartialHomeomorph Y (Coord 3)
  /-- The bump function. -/
  ρ : Y → ℝ
  /-- The open set. -/
  W : Set Y
  /-- The chart is straight. -/
  straight : IsStraightChart o K γ φ
  /-- The function is smooth. -/
  smooth_ρ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ
  /-- It is not negative. -/
  nonneg : ∀ y, 0 ≤ ρ y
  /-- Its support is in the chart. -/
  supp : tsupport ρ ⊆ φ.source
  /-- The set is open. -/
  isOpen_W : IsOpen W
  /-- It lies in the chart. -/
  subset : W ⊆ φ.source
  /-- The function is one there. -/
  eq_one : ∀ y ∈ W, ρ y = 1

/-- Finitely many bumps cover the link. -/
theorem exists_straightBumps [T2Space Y] [CompactSpace Y] {K : Set Y} {n : ℕ}
    {γ : Fin n → ℝ → Y} (hKc : IsCompact K)
    (hchart : ∀ p ∈ K, ∃ φ, IsStraightChart o K γ φ ∧ p ∈ φ.source) :
    ∃ (N : ℕ) (B : Fin N → StraightBump o K γ), ∀ p ∈ K, ∃ j, p ∈ (B j).W := by
  have h1 : ∀ p : K, ∃ B : StraightBump o K γ, (p : Y) ∈ B.W := by
    rintro ⟨p, hp⟩
    obtain ⟨φ, hφ, hpφ⟩ := hchart p hp
    obtain ⟨ρ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
      φ.open_source.isClosed_compl (isClosed_singleton (x := p))
      (disjoint_singleton_right.2 (fun h => h hpφ))
    obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhdsSet_iff_exists.1 h1 |>
      fun ⟨W, hWo, hsub, hW⟩ => (⟨W, hW, hWo, hsub rfl⟩ : ∃ W : Set Y,
        (∀ y ∈ W, ρ y = 1) ∧ IsOpen W ∧ p ∈ W)
    refine ⟨⟨φ, ρ, W ∩ φ.source, hφ, ρ.contMDiff, fun y => (h01 y).1, fun y hy => ?_,
      hWo.inter φ.open_source, inter_subset_right, fun y hy => hW y hy.1⟩, hpW, hpφ⟩
    by_contra hy'
    obtain ⟨U, hUo, hsub, hU⟩ := eventually_nhdsSet_iff_exists.1 h0
    exact (notMem_tsupport_iff_eventuallyEq.2
      (Filter.eventually_of_mem (hUo.mem_nhds (hsub hy')) hU)) hy
  choose B hB using h1
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun p : K => (B p).W) (fun p => (B p).isOpen_W)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hB ⟨p, hp⟩⟩
  refine ⟨t.card, fun j => B (t.equivFin.symm j).1, fun p hp => ?_⟩
  obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.1 (ht hp)
  exact ⟨t.equivFin ⟨q, hqt⟩, by simpa using hq⟩

variable {K : Set Y} {n N : ℕ} {γ : Fin n → ℝ → Y} (B : Fin N → StraightBump o K γ)

/-- The cut-off transverse coordinates. -/
def cutCoord (k : Fin N × Fin 2) (y : Y) : ℝ :=
  (B k.1).ρ y * (B k.1).φ y k.2.succ

theorem contMDiff_cutCoord (k : Fin N × Fin 2) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (cutCoord B k) :=
  contMDiff_mul_of_tsupport (B k.1).φ.open_source (B k.1).smooth_ρ
    ((EuclideanSpace.proj (k.2.succ : Fin 3)).contDiff.contMDiff.comp_contMDiffOn
      (B k.1).straight.smooth) (B k.1).supp

theorem cutCoord_eq_zero (k : Fin N × Fin 2) {y : Y} (hy : y ∈ K) : cutCoord B k y = 0 := by
  by_cases h : y ∈ (B k.1).φ.source
  · obtain ⟨h1, h2⟩ := ((B k.1).straight.mem_iff y h).1 hy
    unfold cutCoord
    obtain ⟨j, a⟩ := k
    fin_cases a <;> simp [h1, h2]
  · rw [cutCoord, image_eq_zero_of_notMem_tsupport fun h' => h ((B k.1).supp h'), zero_mul]

/-- The combination of the cut-off coordinates. -/
def combCoord (a : Fin N × Fin 2 → ℝ) (y : Y) : ℝ :=
  ∑ k, a k * cutCoord B k y

theorem contMDiff_combCoord (a : Fin N × Fin 2 → ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (combCoord B a) :=
  contMDiff_finsetSum (t := Finset.univ) fun k _ =>
    contMDiff_const.mul (contMDiff_cutCoord B k)

theorem partialDeriv_combCoord (a : Fin N × Fin 2 → ℝ) {φ : OpenPartialHomeomorph Y (Coord 3)}
    (h : IsPosChart o φ) {r : Coord 3} (hr : r ∈ φ.target) (b : Fin 3) :
    partialDeriv (combCoord B a) φ r b = ∑ k, a k * partialDeriv (cutCoord B k) φ r b := by
  have hd : ∀ k, DifferentiableAt ℝ (cutCoord B k ∘ φ.symm) r := fun k =>
    ((h.contDiffOn_comp_symm (contMDiff_cutCoord B k)).differentiableOn (by simp)).differentiableAt
      (φ.open_target.mem_nhds hr)
  have e : combCoord B a ∘ φ.symm = fun q => ∑ k, a k * (cutCoord B k ∘ φ.symm) q := rfl
  unfold partialDeriv
  rw [e, fderiv_fun_sum fun k _ => (hd k).const_mul (a k), sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_const_mul (hd k)]
  rfl

/-- Where the bump is one, the cut-off coordinates of its chart are coordinates. -/
theorem partialDeriv_cutCoord_self (j : Fin N) (a b : Fin 2) {r : Coord 3}
    (hr : r ∈ (B j).φ.target) (hW : (B j).φ.symm r ∈ (B j).W) :
    partialDeriv (cutCoord B (j, a)) (B j).φ r b.succ = if a = b then 1 else 0 := by
  have hev : cutCoord B (j, a) ∘ (B j).φ.symm =ᶠ[𝓝 r]
      ⇑(EuclideanSpace.proj (a.succ : Fin 3) : Coord 3 →L[ℝ] ℝ) := by
    filter_upwards [((B j).φ.isOpen_inter_preimage_symm (B j).isOpen_W).mem_nhds ⟨hr, hW⟩]
      with q hq
    simp [cutCoord, (B j).eq_one _ hq.2, (B j).φ.right_inv hq.1]
  unfold partialDeriv
  rw [hev.fderiv_eq, ContinuousLinearMap.fderiv]
  rcases eq_or_ne a b with rfl | hab
  · simp
  · simp [hab, Fin.succ_inj]

/-- Some combination has non-zero differential at every point of the link. -/
theorem exists_combination (hB : ∀ p ∈ K, ∃ j, p ∈ (B j).W) :
    ∃ a : Fin N × Fin 2 → ℝ, ∀ φ, IsStraightChart o K γ φ → ∀ r ∈ φ.target, r 1 = 0 → r 2 = 0 →
      partialDeriv (combCoord B a) φ r 1 ≠ 0 ∨ partialDeriv (combCoord B a) φ r 2 ≠ 0 := by
  classical
  let ext : ∀ j : Fin N, ({k : Fin N × Fin 2 // k.1 ≠ j} → ℝ) → Fin N × Fin 2 → ℝ :=
    fun j w k => if h : k.1 = j then 0 else w ⟨k, h⟩
  let G : ∀ j : Fin N, ℝ × ({k : Fin N × Fin 2 // k.1 ≠ j} → ℝ) → (Fin N × Fin 2 → ℝ) :=
    fun j x k => if h : k.1 = j then
        -∑ k', ext j x.2 k' *
          partialDeriv (cutCoord B k') (B j).φ (EuclideanSpace.single 0 x.1) k.2.succ
      else x.2 ⟨k, h⟩
  let s : ∀ j : Fin N, Set (ℝ × ({k : Fin N × Fin 2 // k.1 ≠ j} → ℝ)) :=
    fun j => {x | EuclideanSpace.single 0 x.1 ∈ (B j).φ.target}
  obtain ⟨a, ha⟩ : ∃ a, ∀ j, a ∉ G j '' s j := by
    by_cases hN : N = 0
    · subst hN
      exact ⟨0, fun j => j.elim0⟩
    have hdim : dimH (⋃ j, G j '' s j) < (finrank ℝ (Fin N × Fin 2 → ℝ) : ℕ) := by
      refine lt_of_le_of_lt (b := ((2 * N - 1 : ℕ) : ENNReal)) ?_ ?_
      · rw [dimH_iUnion]
        refine iSup_le fun j => ?_
        have hline : ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 3) t := by
          rw [show (fun t : ℝ => EuclideanSpace.single (0 : Fin 3) t) =
            fun t => t • EuclideanSpace.single 0 1 from funext fun t => by ext k; simp]
          exact contDiff_id.smul contDiff_const
        have hso : IsOpen (s j) :=
          (B j).φ.open_target.preimage (hline.continuous.comp continuous_fst)
        have hG : ContDiffOn ℝ ∞ (G j) (s j) := by
          refine contDiffOn_pi.2 fun k => ?_
          by_cases hk : k.1 = j
          · simp only [G, dif_pos hk]
            refine (ContDiffOn.sum fun k' _ => ?_).neg
            refine ContDiffOn.mul ?_ ?_
            · by_cases hk' : k'.1 = j
              · simp only [ext, dif_pos hk']
                exact contDiffOn_const
              · simp only [ext, dif_neg hk']
                exact ((contDiff_apply ℝ ℝ _).comp contDiff_snd).contDiffOn
            · exact (contDiffOn_partialDeriv (B j).straight.toIsPosChart
                (contMDiff_cutCoord B k') k.2.succ).comp
                ((hline.comp contDiff_fst).contDiffOn) fun x hx => hx
          · simp only [G, dif_neg hk]
            exact ((contDiff_apply ℝ ℝ _).comp contDiff_snd).contDiffOn
        refine ((dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans
          (dimH_mono (subset_univ (s j)))).trans ?_
        · obtain ⟨C, t, ht, hL⟩ := ((hG.contDiffAt (hso.mem_nhds hx)).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
          exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
        · rw [Real.dimH_univ_eq_finrank]
          refine Nat.cast_le.2 (le_of_eq ?_)
          rw [finrank_prod, finrank_self, finrank_fintype_fun_eq_card, Fintype.card_subtype_compl]
          have : Fintype.card {k : Fin N × Fin 2 // k.1 = j} = 2 := by
            rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun c _ => c = j))]
            simp [Fintype.card_sigma, Fintype.card_subtype, apply_ite]
          rw [this, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          omega
      · rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact Nat.cast_lt.2 (by omega)
    obtain ⟨a, ha⟩ := (dense_compl_of_dimH_lt_finrank hdim).nonempty
    exact ⟨a, fun j hj => ha (mem_iUnion.2 ⟨j, hj⟩)⟩
  refine ⟨a, fun φ hφ r hr h1 h2 => ?_⟩
  by_contra hzero
  push Not at hzero
  have hK := (single_mem_target hφ hr h1 h2).2
  obtain ⟨j, hj⟩ := hB _ hK
  have hjs := (B j).subset hj
  obtain ⟨e1, e2⟩ := ((B j).straight.mem_iff _ hjs).1 hK
  set r' := (B j).φ (φ.symm r)
  have hr' : r' ∈ (B j).φ.target := (B j).φ.map_source hjs
  have hback : (B j).φ.symm r' = φ.symm r := (B j).φ.left_inv hjs
  have hsing := (single_mem_target (B j).straight hr' e1 e2).1
  have hsm := contMDiff_combCoord B a
  have hvan : ∀ y ∈ K, combCoord B a y = 0 := fun y hy => by
    simp [combCoord, cutCoord_eq_zero B _ hy]
  have h0' : ∀ b, partialDeriv (combCoord B a) (B j).φ r' b = 0 := by
    intro b
    have hmem : (B j).φ.symm r' ∈ φ.source := hback ▸ φ.map_target hr
    rw [partialDeriv_change (B j).straight.toIsPosChart hφ.toIsPosChart hsm hr' hmem b, hback,
      φ.right_inv hr, apply_eq_sum]
    rw [show fderiv ℝ (combCoord B a ∘ φ.symm) r (EuclideanSpace.single 0 1) = 0 from
        partialDeriv_zero hφ hsm hvan hr h1 h2,
      show fderiv ℝ (combCoord B a ∘ φ.symm) r (EuclideanSpace.single 1 1) = 0 from hzero.1,
      show fderiv ℝ (combCoord B a ∘ φ.symm) r (EuclideanSpace.single 2 1) = 0 from hzero.2]
    ring
  refine ha j ⟨(r' 0, fun k => a k.1), by simpa [s, hsing] using hr', funext fun k => ?_⟩
  by_cases hk : k.1 = j
  · have hsum := h0' k.2.succ
    rw [partialDeriv_combCoord B a (B j).straight.toIsPosChart hr'] at hsum
    have hsplit : ∀ k', a k' = ext j (fun k => a k.1) k' + if k'.1 = j then a k' else 0 :=
      fun k' => by by_cases h : k'.1 = j <;> simp [ext, h]
    rw [Finset.sum_congr rfl fun k' _ => (congrArg (· * partialDeriv (cutCoord B k') (B j).φ r'
      k.2.succ) (hsplit k')).trans (add_mul _ _ _), Finset.sum_add_distrib] at hsum
    have hlast : ∑ k', (if k'.1 = j then a k' else 0) *
        partialDeriv (cutCoord B k') (B j).φ r' k.2.succ = a k := by
      rw [Finset.sum_eq_single k]
      · obtain ⟨c, b⟩ := k
        obtain rfl : c = j := hk
        simp [partialDeriv_cutCoord_self B c b b hr' (hback ▸ hj)]
      · rintro ⟨c, b⟩ - hne
        by_cases hc : c = j
        · subst hc
          obtain ⟨c', b'⟩ := k
          obtain rfl : c' = c := hk
          simp [partialDeriv_cutCoord_self B c' b b' hr' (hback ▸ hj),
            show b ≠ b' from fun e => hne (by rw [e])]
        · simp [hc]
      · simp
    rw [hlast] at hsum
    simp only [G, dif_pos hk, hsing]
    linarith
  · simp [G, hk]

/-- The projection to the axis is smooth. -/
theorem contDiff_axisProj :
    ContDiff ℝ ∞ fun r : Coord 3 => EuclideanSpace.single (0 : Fin 3) (r 0) := by
  rw [show (fun r : Coord 3 => EuclideanSpace.single (0 : Fin 3) (r 0)) =
    fun r => r 0 • EuclideanSpace.single 0 1 from funext fun r => by ext k; simp]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.smul contDiff_const

/-- The function turned by a right angle, cut off. -/
def turned (f : Y → ℝ) (j : Fin N) (y : Y) : ℝ :=
  (B j).ρ y *
    (-(partialDeriv f (B j).φ (EuclideanSpace.single 0 ((B j).φ y 0)) 2) * (B j).φ y 1 +
      partialDeriv f (B j).φ (EuclideanSpace.single 0 ((B j).φ y 0)) 1 * (B j).φ y 2)

theorem contMDiff_turned {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (j : Fin N) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (turned B f j) := by
  let P : Coord 3 → Coord 3 := fun r => EuclideanSpace.single 0 (r 0)
  have hP : ContDiff ℝ ∞ P := contDiff_axisProj
  have hin : ContDiffOn ℝ ∞ (fun r => -(partialDeriv f (B j).φ (P r) 2) * r 1 +
      partialDeriv f (B j).φ (P r) 1 * r 2) (B j).φ.target :=
    (((contDiffOn_partialDeriv (B j).straight.toIsPosChart hf 2).comp hP.contDiffOn
      (B j).straight.axis_mem).neg.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn).add
      (((contDiffOn_partialDeriv (B j).straight.toIsPosChart hf 1).comp hP.contDiffOn
        (B j).straight.axis_mem).mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn)
  exact contMDiff_mul_of_tsupport (B j).φ.open_source (B j).smooth_ρ
    ((contMDiffOn_iff_contDiffOn.2 hin).comp (B j).straight.smooth fun y hy =>
      (B j).φ.map_source hy) (B j).supp

theorem turned_eq_zero {f : Y → ℝ} (j : Fin N) {y : Y} (hy : y ∈ K) : turned B f j y = 0 := by
  by_cases h : y ∈ (B j).φ.source
  · obtain ⟨h1, h2⟩ := ((B j).straight.mem_iff y h).1 hy
    simp [turned, h1, h2]
  · rw [turned, image_eq_zero_of_notMem_tsupport fun h' => h ((B j).supp h'), zero_mul]

/-- The derivative of the turned function on the axis of its chart. -/
theorem fderiv_turned {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (j : Fin N) {r : Coord 3}
    (hr : r ∈ (B j).φ.target) (h1 : r 1 = 0) (h2 : r 2 = 0) (v : Coord 3) :
    fderiv ℝ (turned B f j ∘ (B j).φ.symm) r v = (B j).ρ ((B j).φ.symm r) *
      (-(partialDeriv f (B j).φ r 2) * v 1 + partialDeriv f (B j).φ r 1 * v 2) := by
  set φ := (B j).φ
  let P : Coord 3 → Coord 3 := fun q => EuclideanSpace.single 0 (q 0)
  have hPr : P r = r := (single_mem_target (B j).straight hr h1 h2).1
  have hP : ContDiff ℝ ∞ P := contDiff_axisProj
  have hβ : ∀ b, DifferentiableAt ℝ (fun q => partialDeriv f φ (P q) b) r := fun b =>
    DifferentiableAt.comp r
      ((((contDiffOn_partialDeriv (B j).straight.toIsPosChart hf b)).differentiableOn
      (by simp)).differentiableAt (φ.open_target.mem_nhds (hPr.symm ▸ hr)))
      (hP.differentiable (by simp) r)
  have hρ : DifferentiableAt ℝ ((B j).ρ ∘ φ.symm) r :=
    (((B j).straight.toIsPosChart.contDiffOn_comp_symm (B j).smooth_ρ).differentiableOn
      (by simp)).differentiableAt (φ.open_target.mem_nhds hr)
  have hev : turned B f j ∘ φ.symm =ᶠ[𝓝 r] fun q => ((B j).ρ ∘ φ.symm) q *
      (-(partialDeriv f φ (P q) 2) * EuclideanSpace.proj (1 : Fin 3) q +
        partialDeriv f φ (P q) 1 * EuclideanSpace.proj (2 : Fin 3) q) := by
    filter_upwards [φ.open_target.mem_nhds hr] with q hq
    simp [turned, φ, P, (B j).φ.right_inv hq]
  have hd := hρ.hasFDerivAt.mul
    (((hβ 2).neg.hasFDerivAt.mul (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt).add
      ((hβ 1).hasFDerivAt.mul (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt))
  rw [hev.fderiv_eq]
  refine (DFunLike.congr_fun hd.fderiv v).trans ?_
  simp [h1, h2, hPr]
  ring

variable (hcov : ∀ p ∈ K, ∃ i s, γ i s = p)
include hcov

/-- Each turned function is positive with the first one. -/
theorem turned_minor {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hK : ∀ y ∈ K, f y = 0)
    (j : Fin N) {φ : OpenPartialHomeomorph Y (Coord 3)} (hφ : IsStraightChart o K γ φ)
    {r : Coord 3} (hr : r ∈ φ.target) (h1 : r 1 = 0) (h2 : r 2 = 0) :
    0 ≤ partialDeriv f φ r 1 * partialDeriv (turned B f j) φ r 2 -
        partialDeriv f φ r 2 * partialDeriv (turned B f j) φ r 1 ∧
      (φ.symm r ∈ (B j).W → (partialDeriv f φ r 1 ≠ 0 ∨ partialDeriv f φ r 2 ≠ 0) →
        0 < partialDeriv f φ r 1 * partialDeriv (turned B f j) φ r 2 -
          partialDeriv f φ r 2 * partialDeriv (turned B f j) φ r 1) := by
  by_cases hy : φ.symm r ∈ (B j).φ.source
  · have hK' := (single_mem_target hφ hr h1 h2).2
    obtain ⟨e1, e2⟩ := ((B j).straight.mem_iff _ hy).1 hK'
    have hr' := (B j).φ.map_source hy
    have hfix := hφ.fderiv_change_axis hcov (B j).straight hr hy h1 h2
    have hpos := hφ.toIsPosChart.det_change_pos (B j).straight.toIsPosChart hr hy
    have hA : ∀ b, partialDeriv f φ r b =
        (fderiv ℝ ((B j).φ ∘ φ.symm) r (EuclideanSpace.single b 1)) 1 *
            partialDeriv f (B j).φ ((B j).φ (φ.symm r)) 1 +
          (fderiv ℝ ((B j).φ ∘ φ.symm) r (EuclideanSpace.single b 1)) 2 *
            partialDeriv f (B j).φ ((B j).φ (φ.symm r)) 2 := fun b => by
      rw [partialDeriv_change hφ.toIsPosChart (B j).straight.toIsPosChart hf hr hy, apply_eq_sum,
        show fderiv ℝ (f ∘ (B j).φ.symm) ((B j).φ (φ.symm r)) (EuclideanSpace.single 0 1) = 0 from
          partialDeriv_zero (B j).straight hf hK hr' e1 e2, mul_zero, zero_add]
      rfl
    have hB' : ∀ b, partialDeriv (turned B f j) φ r b = (B j).ρ (φ.symm r) *
        (-(partialDeriv f (B j).φ ((B j).φ (φ.symm r)) 2) *
            (fderiv ℝ ((B j).φ ∘ φ.symm) r (EuclideanSpace.single b 1)) 1 +
          partialDeriv f (B j).φ ((B j).φ (φ.symm r)) 1 *
            (fderiv ℝ ((B j).φ ∘ φ.symm) r (EuclideanSpace.single b 1)) 2) := fun b => by
      rw [partialDeriv_change hφ.toIsPosChart (B j).straight.toIsPosChart
        (contMDiff_turned B hf j) hr hy, fderiv_turned B hf j hr' e1 e2, (B j).φ.left_inv hy]
    set D := fderiv ℝ ((B j).φ ∘ φ.symm) r
    have hdet : D.det = (D (EuclideanSpace.single 1 1)) 1 * (D (EuclideanSpace.single 2 1)) 2 -
        (D (EuclideanSpace.single 1 1)) 2 * (D (EuclideanSpace.single 2 1)) 1 := by
      rw [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, hfix]
      ring
    set α := partialDeriv f (B j).φ ((B j).φ (φ.symm r)) 1
    set β := partialDeriv f (B j).φ ((B j).φ (φ.symm r)) 2
    have key : partialDeriv f φ r 1 * partialDeriv (turned B f j) φ r 2 -
        partialDeriv f φ r 2 * partialDeriv (turned B f j) φ r 1 =
          (B j).ρ (φ.symm r) * D.det * (α ^ 2 + β ^ 2) := by
      rw [hA, hA, hB', hB', hdet]
      ring
    rw [key]
    refine ⟨mul_nonneg (mul_nonneg ((B j).nonneg _) hpos.le) (by positivity), fun hW hne => ?_⟩
    rw [(B j).eq_one _ hW, one_mul]
    refine mul_pos hpos ?_
    by_contra hle
    have hα : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hβ : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    simp [hA, hα, hβ] at hne
  · have hz : ∀ b, partialDeriv (turned B f j) φ r b = 0 := fun b => by
      have hev : turned B f j ∘ φ.symm =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [(φ.continuousAt_symm hr).preimage_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h => hy ((B j).supp h))] with q hq
        simp [turned, image_eq_zero_of_notMem_tsupport hq]
      simp [partialDeriv, hev.fderiv_eq]
    simp only [hz, mul_zero, sub_zero]
    exact ⟨le_rfl, fun hW => absurd ((B j).subset hW) hy⟩

omit hcov
/-- **Transverse functions.**  Near a link two global functions have it as a positive transverse
common zero: at each of its points some straight chart gives their minor a positive value. -/
theorem exists_transverse [T2Space Y] [CompactSpace Y] {K : Set Y}
    (hK : InstantonFloer.IsSmoothLink K) :
    ∃ (f g : Y → ℝ) (n : ℕ) (γ : Fin n → ℝ → Y), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g ∧ (∀ y ∈ K, f y = 0 ∧ g y = 0) ∧
      ∀ p ∈ K, ∃ φ, IsStraightChart o K γ φ ∧ p ∈ φ.source ∧
        0 < partialDeriv f φ (φ p) 1 * partialDeriv g φ (φ p) 2 -
          partialDeriv f φ (φ p) 2 * partialDeriv g φ (φ p) 1 := by
  obtain ⟨n, γ, hcov, hchart⟩ := exists_straightCharts (o := o) hK
  have hKc : IsCompact K := by
    obtain ⟨m, e, he, -, hU⟩ := hK
    exact hU ▸ isCompact_iUnion fun i => isCompact_range (he i).isEmbedding.continuous
  obtain ⟨N, B, hB⟩ := exists_straightBumps hKc hchart
  obtain ⟨a, ha⟩ := exists_combination B hB
  set f := combCoord B a
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f := contMDiff_combCoord B a
  have hfK : ∀ y ∈ K, f y = 0 := fun y hy => by simp [f, combCoord, cutCoord_eq_zero B _ hy]
  let g : Y → ℝ := fun y => ∑ j, turned B f j y
  refine ⟨f, g, n, γ, hf,
    contMDiff_finsetSum (t := Finset.univ) fun j _ => contMDiff_turned B hf j,
    fun y hy => ⟨hfK y hy, by simp [g, turned_eq_zero B _ hy]⟩, fun p hp => ?_⟩
  obtain ⟨φ, hφ, hpφ⟩ := hchart p hp
  refine ⟨φ, hφ, hpφ, ?_⟩
  have hr := φ.map_source hpφ
  obtain ⟨h1, h2⟩ := (hφ.mem_iff p hpφ).1 hp
  have hsum : ∀ b, partialDeriv g φ (φ p) b = ∑ j, partialDeriv (turned B f j) φ (φ p) b := by
    intro b
    have hd : ∀ j, DifferentiableAt ℝ (turned B f j ∘ φ.symm) (φ p) := fun j =>
      ((hφ.toIsPosChart.contDiffOn_comp_symm (contMDiff_turned B hf j)).differentiableOn
        (by simp)).differentiableAt (φ.open_target.mem_nhds hr)
    unfold partialDeriv
    rw [show g ∘ φ.symm = fun q => ∑ j, (turned B f j ∘ φ.symm) q from rfl,
      fderiv_fun_sum fun j _ => hd j, sum_apply]
  rw [hsum, hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  obtain ⟨j, hj⟩ := hB p hp
  exact Finset.sum_pos' (fun i _ => (turned_minor B hcov hf hfK i hφ hr h1 h2).1)
    ⟨j, Finset.mem_univ _, (turned_minor B hcov hf hfK j hφ hr h1 h2).2
      (by rwa [φ.left_inv hpφ]) (ha φ hφ _ hr h1 h2)⟩

end GaugeAnalysis.TwistedLinkAtlas

end
