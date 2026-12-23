/-
Conformal models of the disc of a cell about a point.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.FloerTheory.BorderedNice.Classification
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.Proofs.CellCurve
import Canon.Lemmas.FloerTheory.BorderedNice.Planar.CornerPotential
import Canon.Lemmas.FloerAnalysis.NICE.ModelArcs

/-!
# Conformal models of a cell

The disc of a cell is, for each of its points, the image of the unit disc under a conformal map
that takes the centre to the point.  Off finitely many points the circle goes to the edges less
the corners, and there is a potential of the disc with limit one on the lower and zero on the
upper edges, whose differential is bounded by the inverse distances to these points.

## Main definitions

* `FloerTheory.BorderedNice.Cell.ConformalModel`: the data.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_conformalModel`: there is one about every point.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk BorderedFloer
open scoped Real Topology Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedNice

/-- The difference of two values of a factor of the disc. -/
theorem blaschke_sub_blaschke {a z c : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    (blaschke a z - blaschke a c) * ((1 - conj a * z) * (1 - conj a * c)) =
      (z - c) * (1 - conj a * a) := by
  have h1 := one_sub_conj_mul_ne_zero ha hz
  have h2 := one_sub_conj_mul_ne_zero ha hc
  rw [blaschke, blaschke, div_sub_div _ _ h1 h2, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]
  ring

/-- A factor of the disc is bi-Lipschitz on the closed disc. -/
theorem exists_inv_norm_blaschke_sub_le {a : ℂ} (ha : ‖a‖ < 1) : ∃ K : ℝ, 0 ≤ K ∧
    (∀ z c : ℂ, ‖z‖ ≤ 1 → ‖c‖ ≤ 1 → ‖blaschke a z - blaschke a c‖⁻¹ ≤ K * ‖z - c‖⁻¹) ∧
    ∀ z : ℂ, ‖z‖ < 1 → ‖fderiv ℝ (blaschke a) z‖ ≤ K := by
  have hpos : 0 < 1 - ‖a‖ := by linarith
  have hq : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hnum : ‖1 - conj a * a‖ = 1 - ‖a‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have hden : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - ‖a‖ ≤ ‖1 - conj a * z‖ ∧ ‖1 - conj a * z‖ ≤ 2 := by
    intro z hz
    have h1 : ‖conj a * z‖ ≤ ‖a‖ := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) hz
    constructor
    · have := norm_sub_norm_le (1 : ℂ) (conj a * z)
      rw [norm_one] at this
      linarith
    · have := norm_sub_le (1 : ℂ) (conj a * z)
      rw [norm_one] at this
      linarith
  refine ⟨max (4 / (1 - ‖a‖ ^ 2)) (1 / (1 - ‖a‖) ^ 2), le_max_of_le_right (by positivity),
    fun z c hz hc => ?_, fun z hz => ?_⟩
  · rcases eq_or_ne z c with rfl | hne
    · simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h := congrArg norm (blaschke_sub_blaschke ha hz hc)
    rw [norm_mul, norm_mul, norm_mul, hnum] at h
    set D := ‖blaschke a z - blaschke a c‖ with hD
    have hzc : 0 < ‖z - c‖ := norm_sub_pos_iff.2 hne
    have hle : ‖z - c‖ * (1 - ‖a‖ ^ 2) ≤ D * 4 := by
      rw [← h]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc _ ≤ (2 : ℝ) * 2 :=
            mul_le_mul (hden z hz).2 (hden c hc).2 (norm_nonneg _) zero_le_two
        _ = 4 := by norm_num
    have hD0 : 0 < D := by nlinarith [mul_pos hzc hq]
    rw [inv_le_iff_one_le_mul₀ hD0]
    field_simp
    linarith
  · have hne := one_sub_conj_mul_ne_zero ha hz.le
    have hd : HasDerivAt (blaschke a) ((1 - conj a * a) / (1 - conj a * z) ^ 2) z := by
      have h := ((hasDerivAt_id z).sub_const a).div
        (((hasDerivAt_id z).const_mul (conj a)).const_sub 1) hne
      exact h.congr_deriv (by simp only [id]; field_simp; ring)
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    refine le_trans ?_ (le_max_right _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, norm_mul, norm_div, norm_pow, hnum]
    rw [mul_comm]
    gcongr ?_ / (?_) ^ 2 * _
    · nlinarith
    · exact (hden z hz.le).1

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

namespace Cell

variable {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {n : H.Surface → ℤ} (C : Cell H x y ρs n)

/-- Cells with the same function have the same disc. -/
theorem disc_eq {x' y' : H.Generator} {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (C' : Cell H x' y' ρs' n) :
    C'.param '' ball 0 1 = C.param '' ball 0 1 ∧
      C'.param '' closedBall 0 1 = C.param '' closedBall 0 1 := by
  classical
  have key : ∀ {x y x' y' : H.Generator} {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
      (C : Cell H x y ρs n) (C' : Cell H x' y' ρs' n),
      C.param '' ball 0 1 ⊆ C'.param '' closedBall 0 1 := by
    rintro x y x' y' ρs ρs' C C' a ha
    by_contra hne
    obtain ⟨b, ⟨hb, hb'⟩, hbc⟩ := exists_notMem_curves_union
      (C.isOpen_image.inter C'.isClosed_closedDisc.isOpen_compl) ⟨a, ha, hne⟩
      (countable_empty (α := H.Surface))
    have hoff : b ∉ H.alphaSet ∪ H.betaSet := fun h => hbc (.inl h)
    refine hb' (image_mono ball_subset_closedBall ((C'.eq_one_iff hoff).1 ?_))
    exact (C.eq_one_iff hoff).2 hb
  have hcl : C'.param '' closedBall 0 1 = C.param '' closedBall 0 1 := subset_antisymm
    (C'.closure_disc ▸ closure_minimal (key C' C) C.isClosed_closedDisc)
    (C.closure_disc ▸ closure_minimal (key C C') C'.isClosed_closedDisc)
  exact ⟨by rw [← C'.interior_closedDisc, ← C.interior_closedDisc, hcl], hcl⟩

/-- A conformal parametrisation of the disc of a cell about a point, the finitely many points of
the circle off which it meets one edge only, and a potential of the disc. -/
structure ConformalModel (a₀ : H.Surface) where
  /-- The parametrisation. -/
  map : ℂ → H.Surface
  /-- It is continuous. -/
  continuousOn : ContinuousOn map (closedBall 0 1)
  /-- It is one to one. -/
  injOn : InjOn map (closedBall 0 1)
  /-- It maps the open disc onto that of the cell. -/
  image_ball : map '' ball 0 1 = C.param '' ball 0 1
  /-- It is holomorphic inside. -/
  mdifferentiableAt : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) map z
  /-- It is immersed there. -/
  mfderiv_ne_zero : ∀ z ∈ ball (0 : ℂ) 1, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) map z (1 : ℂ) : ℂ) ≠ 0
  /-- The centre goes to the point. -/
  map_zero : map 0 = a₀
  /-- The points left out. -/
  sing : Finset ℂ
  /-- They are on the circle. -/
  norm_sing : ∀ c ∈ sing, ‖c‖ = 1
  /-- The potential. -/
  potential : ℂ → ℝ
  /-- The constant of its bound. -/
  bound : ℝ
  /-- It is smooth. -/
  potential_contDiffOn : ContDiffOn ℝ 1 potential (ball 0 1)
  /-- Its values are between zero and one. -/
  potential_mem : ∀ z ∈ ball (0 : ℂ) 1, potential z ∈ Icc (0 : ℝ) 1
  /-- Its differential is bounded by the inverse distances. -/
  norm_fderiv_potential_le : ∀ z ∈ ball (0 : ℂ) 1,
    ‖fderiv ℝ potential z‖ ≤ bound * ∑ c ∈ sing, ‖z - c‖⁻¹
  /-- The other points of the circle go to one edge, where the potential has its limit. -/
  limit : ∀ c : ℂ, ‖c‖ = 1 → c ∉ sing →
    (map c ∈ C.alphaEdges ∧ map c ∉ C.betaEdges ∧ Tendsto potential (𝓝[ball 0 1] c) (𝓝 1)) ∨
      (map c ∈ C.betaEdges ∧ map c ∉ C.alphaEdges ∧ Tendsto potential (𝓝[ball 0 1] c) (𝓝 0))

/-- **Every point of the disc is the centre of a conformal model.** -/
theorem exists_conformalModel {a₀ : H.Surface} (ha₀ : a₀ ∈ C.param '' ball 0 1) :
    Nonempty (C.ConformalModel a₀) := by
  classical
  obtain ⟨x', y', ρs', C', ⟨hGd, F, hFd, hFG⟩⟩ : ∃ (x' y' : H.Generator) (ρs' : _)
      (C' : Cell H x' y' ρs' n), C'.IsHolomorphic := by
    rcases C.exists_isHolomorphic with ⟨C', h⟩ | ⟨C', h⟩ <;> exact ⟨_, _, _, C', h⟩
  obtain ⟨hball, hclosed⟩ := C.disc_eq C'
  obtain ⟨b, hb, hb₀⟩ : a₀ ∈ C'.param '' ball 0 1 := hball ▸ ha₀
  rw [mem_ball_zero_iff] at hb
  have hb' : ‖-b‖ < 1 := by rwa [norm_neg]
  set m : ℂ → ℂ := blaschke (-b)
  have hmb : MapsTo m (ball 0 1) (ball 0 1) := fun z hz => mem_ball_zero_iff.2
    (FloerAnalysis.NICE.norm_blaschke_lt_one hb' (mem_ball_zero_iff.1 hz))
  have hmc : MapsTo m (closedBall 0 1) (closedBall 0 1) := fun z hz => mem_closedBall_zero_iff.2
    (FloerAnalysis.NICE.norm_blaschke_le_one hb' (mem_closedBall_zero_iff.1 hz))
  have hinv : ∀ z : ℂ, ‖z‖ ≤ 1 → blaschke b (m z) = z := fun z hz => by
    simpa [m] using FloerAnalysis.NICE.blaschke_neg_blaschke hb' hz
  have hinv' : ∀ z : ℂ, ‖z‖ ≤ 1 → m (blaschke b z) = z := fun z hz =>
    FloerAnalysis.NICE.blaschke_neg_blaschke hb hz
  have hmd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ m z := fun z hz =>
    (FloerAnalysis.NICE.differentiableOn_blaschke hb').differentiableAt (isOpen_ball.mem_nhds hz)
  set G : ℂ → H.Surface := fun z => C'.param (m z)
  have hGin : InjOn G (closedBall 0 1) := fun z hz w hw e => by
    have h := C'.injOn (hmc hz) (hmc hw) e
    rw [← hinv z (mem_closedBall_zero_iff.1 hz), h, hinv w (mem_closedBall_zero_iff.1 hw)]
  have hGd' : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G z := fun z hz =>
    (hGd.mdifferentiableAt (isOpen_ball.mem_nhds (hmb hz))).comp z (hmd z hz).mdifferentiableAt
  -- the points left out
  set bad : Set ℂ := {c | ‖c‖ = 1 ∧ G c ∈ insert H.puncture (H.alphaSet ∩ H.betaSet)}
  have hbad : bad.Finite := Set.Finite.of_finite_image
    (((BorderedFloer.finite_crossings (H := H)).insert H.puncture).subset
      (image_subset_iff.2 fun c hc => hc.2))
    (hGin.mono fun c hc => mem_closedBall_zero_iff.2 hc.1.le)
  obtain ⟨P₀, C₀, hP, hPb, hPd, hPl⟩ :=
    exists_cornerPotential C'.sides C'.corner C'.corner_lt C'.corner_last
  set S' := (Finset.range (2 * C'.sides)).image fun i => circlePoint (C'.corner i)
  have hS'1 : ∀ c ∈ S', ‖c‖ = 1 := fun c hc => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact norm_circlePoint _
  set S := hbad.toFinset ∪ S'.image (blaschke b)
  have hS1 : ∀ c ∈ S, ‖c‖ = 1 := fun c hc => by
    rcases Finset.mem_union.1 hc with h | h
    · exact (hbad.mem_toFinset.1 h).1
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 h
      exact norm_blaschke_of_norm_eq_one hb (hS'1 c' hc')
  obtain ⟨K, hK0, hKinv, hKd⟩ := exists_inv_norm_blaschke_sub_le hb'
  refine ⟨{
    map := G
    continuousOn := C'.continuousOn.comp (FloerAnalysis.NICE.continuousOn_blaschke hb') hmc
    injOn := hGin
    image_ball := ?_
    mdifferentiableAt := hGd'
    mfderiv_ne_zero := ?_
    map_zero := by simp [G, m, blaschke, hb₀]
    sing := S
    norm_sing := hS1
    potential := P₀ ∘ m
    bound := |C₀| * K * K
    potential_contDiffOn := (hP.of_le (by exact_mod_cast le_top)).comp
      (fun z hz => (((FloerAnalysis.NICE.differentiableOn_blaschke hb').contDiffOn
        isOpen_ball).restrict_scalars ℝ z hz)) hmb
    potential_mem := fun z hz => hPb _ (hmb hz)
    norm_fderiv_potential_le := ?_
    limit := ?_ }⟩
  · rw [← hball]
    refine subset_antisymm (image_subset_iff.2 fun z hz => mem_image_of_mem _ (hmb hz)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨blaschke b z, mem_ball_zero_iff.2
      (FloerAnalysis.NICE.norm_blaschke_lt_one hb (mem_ball_zero_iff.1 hz)),
      congrArg C'.param (hinv' z (mem_ball_zero_iff.1 hz).le)⟩
  · intro z hz h0
    obtain ⟨-, h1⟩ := mfderiv_real_of_mdifferentiableAt (hGd' z hz)
    have hFat : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (G z) :=
      hFd.mdifferentiableAt (C'.isOpen_image.mem_nhds (mem_image_of_mem _ (hmb hz)))
    have hbl : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun a => blaschke b (F a)) (G z) := by
      refine MDifferentiableAt.comp (g := blaschke b) (I' := 𝓘(ℂ)) (G z) ?_ hFat
      rw [show F (G z) = m z from hFG _ (hmb hz)]
      exact ((FloerAnalysis.NICE.differentiableOn_blaschke hb).differentiableAt
        (isOpen_ball.mem_nhds (hmb hz))).mdifferentiableAt
    have hid : (fun a => blaschke b (F a)) ∘ G =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      show blaschke b (F (C'.param (m w))) = w
      rw [hFG _ (hmb hw), hinv w (mem_ball_zero_iff.1 hw).le]
    obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℂ] ℂ, M = mfderiv 𝓘(ℂ) 𝓘(ℂ) G z := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N : ℂ →L[ℂ] ℂ,
        N = mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun a => blaschke b (F a)) (G z) := ⟨_, rfl⟩
    have hNd : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (fun a => blaschke b (F a)) (G z) N :=
      hN ▸ hbl.hasMFDerivAt
    have hcomp := (hNd.comp z (hM ▸ (hGd' z hz).hasMFDerivAt :
      HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) G z M)).congr_of_eventuallyEq hid.symm
    have hone : N (M 1) = (1 : ℂ) :=
      DFunLike.congr_fun (hcomp.mfderiv.symm.trans mfderiv_id : _ = ContinuousLinearMap.id ℂ ℂ)
        (1 : ℂ)
    have h0' : M 1 = 0 := by rw [hM]; exact h1.symm.trans h0
    rw [h0', map_zero] at hone
    exact zero_ne_one hone
  · intro z hz
    have hdm : DifferentiableAt ℝ m z := (hmd z hz).restrictScalars ℝ
    rw [fderiv_comp z ((hP.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (hmb hz))) hdm]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul ((hPd _ (hmb hz)).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀)
      (Finset.sum_nonneg fun c _ => by positivity))) (hKd z (mem_ball_zero_iff.1 hz))
      (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun c _ => by positivity))).trans
        ?_
    have hsum : ∑ c ∈ S', ‖m z - c‖⁻¹ ≤ K * ∑ c ∈ S, ‖z - c‖⁻¹ := by
      have hinj : InjOn (blaschke b) S' := fun c hc c' hc' e => by
        rw [← hinv' c (hS'1 c hc).le, e, hinv' c' (hS'1 c' hc').le]
      calc ∑ c ∈ S', ‖m z - c‖⁻¹
          ≤ ∑ c ∈ S', K * ‖z - blaschke b c‖⁻¹ := Finset.sum_le_sum fun c hc => by
            have := hKinv z (blaschke b c) (mem_ball_zero_iff.1 hz).le
              (FloerAnalysis.NICE.norm_blaschke_le_one hb (hS'1 c hc).le)
            change ‖m z - m (blaschke b c)‖⁻¹ ≤ _ at this
            rwa [hinv' c (hS'1 c hc).le] at this
        _ = K * ∑ c ∈ S'.image (blaschke b), ‖z - c‖⁻¹ := by
            rw [Finset.mul_sum, Finset.sum_image hinj]
        _ ≤ K * ∑ c ∈ S, ‖z - c‖⁻¹ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
              fun c _ _ => by positivity) hK0
    calc |C₀| * (∑ c ∈ S', ‖m z - c‖⁻¹) * K ≤ |C₀| * (K * ∑ c ∈ S, ‖z - c‖⁻¹) * K := by gcongr
      _ = |C₀| * K * K * ∑ c ∈ S, ‖z - c‖⁻¹ := by ring
  · intro c hc hcS
    obtain ⟨hcbad, hcS'⟩ := not_or.1 (fun h => hcS (Finset.mem_union.2 h))
    have hmc1 : ‖m c‖ = 1 := norm_blaschke_of_norm_eq_one hb' hc
    have hncorner : m c ∉ (fun i => circlePoint (C'.corner i)) '' Iio (2 * C'.sides) := by
      rintro ⟨i, hi, e⟩
      exact hcS' (Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _
        (Finset.mem_range.2 (mem_Iio.1 hi)), (congrArg _ e).trans (hinv c hc.le)⟩)
    obtain ⟨l, hl, s, hs, hsc⟩ := C'.exists_edge_of_norm_eq_one hmc1 hncorner
    have hnot : ¬(G c ∈ H.alphaSet ∧ G c ∈ H.betaSet) := fun h =>
      hcbad (hbad.mem_toFinset.2 ⟨hc, .inr h⟩)
    have hedge : G c ∈ C.alphaEdges ∪ C.betaEdges := by
      have hcl : G c ∈ C.param '' closedBall 0 1 :=
        hclosed ▸ mem_image_of_mem C'.param (hmc (mem_closedBall_zero_iff.2 hc.le))
      refine (C.mem_edges_or_mem_disc hcl).resolve_left fun h => ?_
      rw [← hball] at h
      obtain ⟨z, hz, e⟩ := h
      have := C'.injOn (ball_subset_closedBall hz) (mem_closedBall_zero_iff.2 hmc1.le) e
      rw [this, mem_ball_zero_iff, hmc1] at hz
      exact lt_irrefl _ hz
    have hpot : ∀ v : ℝ, Tendsto P₀ (𝓝[ball 0 1] (m c)) (𝓝 v) →
        Tendsto (P₀ ∘ m) (𝓝[ball 0 1] c) (𝓝 v) := fun v h =>
      h.comp ((((FloerAnalysis.NICE.continuousOn_blaschke hb') c
        (mem_closedBall_zero_iff.2 hc.le)).mono ball_subset_closedBall).tendsto_nhdsWithin hmb)
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' l
    · have hα : G c ∈ H.alphaSet := by
        show C'.param (m c) ∈ _
        exact hsc ▸ C'.alpha_arc i (by omega) s (Ioo_subset_Icc_self hs)
      have hβ : G c ∉ C.betaEdges := fun h => hnot ⟨hα, C.betaEdges_spec.2 h⟩
      refine .inl ⟨hedge.resolve_right hβ, hβ, hpot 1 ?_⟩
      exact hsc ▸ (hPl i (by omega)).1 s hs
    · have hβ : G c ∈ H.betaSet := by
        show C'.param (m c) ∈ _
        exact hsc ▸ C'.beta_arc i (by omega) s (Ioo_subset_Icc_self hs)
      have hα : G c ∉ C.alphaEdges := fun h => hnot ⟨C.alphaEdges_spec.2 h, hβ⟩
      refine .inr ⟨hedge.resolve_left hα, hα, hpot 0 ?_⟩
      exact hsc ▸ (hPl i (by omega)).2 s hs

end Cell

end FloerTheory.BorderedNice
