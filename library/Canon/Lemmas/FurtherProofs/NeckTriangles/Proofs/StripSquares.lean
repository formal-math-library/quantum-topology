/-
Away from few squares a solution of a long neck on the strip is split, with the sum near the cross.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsBands
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeTuples
import Canon.Lemmas.FurtherProofs.NeckTriangles.NearAxes
import Canon.Lemmas.FurtherProofs.NeckTriangles.NearTimes

/-!
# The squares of a solution on the strip

Let a map of the closed strip, with edges in tori of the model of a long neck, solve in the open
strip the equation of structures of the neck.  Choose a point on the circle `‖ζ‖ = t ^ 12` and one
on `‖ζ‖ = t ^ 3`.  Farther than `δ` from the times at which their divisors are met the map is split
with the sum in the torus near the cross, if the bumps of both bands have small Dirichlet integrals
and so has the lift of the sum where it is away from the real axis.  The strip may be any chart of a
triangle, since the centres of the squares are the same points of the triangle in all charts.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckCoordinate.exists_near_band_time`: the times of a band.
* `FurtherProofs.NeckTriangles.IsNeckCoordinate.split_and_near_of_far`: the statement.
-/

open MeasureTheory Set Metric Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Pinch

/-- A number outside all cells is near the cross. -/
theorem proj_mem_crossNbhd_of_notMem_cell {w : ℂ} (h : ∀ m n : ℤ, w ∉ cell (1 / 4) m n) :
    AngleTorus.proj w ∈ crossNbhd (1 / 2) := by
  refine Stab.proj_mem_crossNbhd_of_notMem_cell fun m n hw => h n (-m - 1) ?_
  have hre : (Complex.I * w).re = -w.im := by simp
  have him : (Complex.I * w).im = w.re := by simp
  obtain ⟨h1, h2⟩ := hw
  simp only [mem_preimage, hre, him, mem_Ioo] at h1 h2
  refine ⟨h2, ?_⟩
  simp only [mem_preimage, mem_Ioo]
  push_cast
  constructor <;> linarith [h1.1, h1.2]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  [CompactSpace X] {d : ℕ} {c₀ c : BoundaryCoordinates X 1} {B t : ℝ} {β : ℂ → ℝ} {K : ℝ≥0}
  {χ : AngleTorus → ℝ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ × ℝ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ × ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
  {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (d + 1)} {E : Set AngleTorus} {k : ℕ}
  (hC : IsNeckCoordinate c₀ B t c β)
  (hJ : ∀ z ∈ openStrip, IsNeckStructure c₀ K χ t c β g (J z) (J' z))
  (hvc : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ)) (hv : IsStripSolution univ univ J' openStrip v)
  (hsq : ∀ z ∈ openStrip, ∀ ξ : Fin (d + 1) → ℂ, J' z (v z) (J' z (v z) ξ) = -ξ)
  (hdiag : {z ∈ openStrip | ¬ (points (v z)).Nodup}.Countable)
  (hedge : ∀ s : ℝ, IsEdgeTuple c c₀ E (v (0, s)) ∧ IsEdgeTuple c c₀ E (v (1, s)))
  (hcount : ∀ p ∈ neckBand c c₀ (t ^ 15) (t ^ 10) ∪ neckBand c c₀ (t ^ 4) 2,
    {z ∈ openStrip | p ∈ points (v z)}.Finite ∧ {z ∈ openStrip | p ∈ points (v z)}.ncard ≤ k)

omit [RiemannSurface X] [Nonempty X] [CompactSpace X] in
include hC in
/-- The factor of the neck is small against the powers of the parameter up to the eighteenth. -/
theorem IsNeckCoordinate.four_mul_le_pow {m : ℕ} (hm : m ≤ 18) : 4 * t ^ 20 ≤ t ^ m := by
  have ht := hC.pos
  have ht1 : t < 1 := hC.lt_half.trans (by norm_num)
  refine le_trans ?_ (pow_le_pow_of_le_one ht.le ht1.le hm)
  have h2 : 4 * t ^ 2 ≤ 1 := by nlinarith [hC.lt_half]
  nlinarith [pow_pos ht 18, mul_le_mul_of_nonneg_left h2 (pow_pos ht 18).le]

omit [CompactSpace X] in
include hC hJ hvc hv hdiag hedge hcount in
/-- **The times of a band.**  Every time with a point on the circle `‖ζ‖ = t ^ n` of a band is near
a time at which the divisor of the given point of the circle is met. -/
theorem IsNeckCoordinate.exists_near_band_time [CompactSpace (ModelSurface c)] {n : ℕ}
    (hn : n = 12 ∨ n = 3) {ψ : ModelSurface c → ℝ} {I δ : ℝ}
    (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψU : tsupport ψ ⊆ neckBand c c₀ (t ^ (n + 1)) (t ^ (n - 1)))
    (hψ1 : ∀ p ∈ neckCircle c c₀ (t ^ n), 1 ≤ ψ p) (hI0 : 0 ≤ I)
    (hI : ∫⁻ z in ((oldMap c).symm ≫ₕ c₀.coord 0) '' neckBand c c₀ (t ^ (n + 1)) (t ^ (n - 1)),
        ENNReal.ofReal (sqGrad (ψ ∘ ((oldMap c).symm ≫ₕ c₀.coord 0).symm) z) ≤ ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * ((d + 1 : ℕ) * k * I) < δ) {q : ModelSurface c}
    (hq : q ∈ neckCircle c c₀ (t ^ n)) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    {p : ModelSurface c} (hp : p ∈ points (v z)) (hpc : p ∈ neckCircle c c₀ (t ^ n)) :
    ∃ w ∈ openStrip, q ∈ points (v w) ∧ dist z w ≤ δ := by
  have ht := hC.pos
  have ht1 : t < 1 := hC.lt_half.trans (by norm_num)
  have hband : neckBand c c₀ (t ^ (n + 1)) (t ^ (n - 1)) ⊆
      neckBand c c₀ (t ^ 15) (t ^ 10) ∪ neckBand c c₀ (t ^ 4) 2 := by
    rintro _ ⟨x, ⟨hx, hx₀, h1, h2⟩, rfl⟩
    rcases hn with rfl | rfl
    · exact Or.inl ⟨x, ⟨hx, hx₀, (pow_le_pow_of_le_one ht.le ht1.le (by norm_num)).trans_lt h1,
        h2.trans_le (pow_le_pow_of_le_one ht.le ht1.le (by norm_num))⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, hx₀, by simpa using h1,
        h2.trans_le ((pow_le_one₀ ht.le ht1.le).trans (by norm_num))⟩, rfl⟩
  have hpos : t ^ 20 / 4 < t ^ n := by
    linarith [hC.four_mul_le_pow (m := n) (by omega), pow_pos ht 20]
  refine exists_near_time hvc hv hdiag oldMap_symm_trans_mem_maximalAtlas
    (isOpen_neckBand _ _) (neckBand_subset_chart _ _)
    (fun w hw x ⟨p', hp', hpU⟩ ξ => (hJ w hw).eq_I_band x ⟨p', hp', hband hpU⟩ ξ)
    (fun s => ⟨fun p' hp' => (hedge s).1.notMem_neckBand hC (hC.four_mul_le_pow (by omega)) hp',
      fun p' hp' => (hedge s).2.notMem_neckBand hC (hC.four_mul_le_pow (by omega)) hp'⟩)
    (fun p' hp' => hcount p' (hband hp')) hψ hψ0 hψU hI0 hI hδ hδ₁ hIδ
    (hC.shrunk.isPreconnected_neckCircle hpos ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)))
    hψ1 hq hz ⟨p, hp, hpc⟩

include hC hJ hvc hv hsq hdiag hedge hcount in
/-- **The squares.**  Farther than `δ` from the times at which the divisors of a point of each of
the two circles are met, the map is split at `‖ζ‖ = t ^ 3` with the sum in the torus near the
cross. -/
theorem IsNeckCoordinate.split_and_near_of_far {I D D' δ r δ' : ℝ} (hI0 : 0 ≤ I)
    (hbump : ∀ n : ℕ, n = 12 ∨ n = 3 → ∃ ψ : ModelSurface c → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
      tsupport ψ ⊆ neckBand c c₀ (t ^ (n + 1)) (t ^ (n - 1)) ∧
      (∀ p ∈ neckCircle c c₀ (t ^ n), 1 ≤ ψ p) ∧
      ∫⁻ z in ((oldMap c).symm ≫ₕ c₀.coord 0) '' neckBand c c₀ (t ^ (n + 1)) (t ^ (n - 1)),
        ENNReal.ofReal (sqGrad (ψ ∘ ((oldMap c).symm ≫ₕ c₀.coord 0).symm) z) ≤ ENNReal.ofReal I)
    {q₁ q₂ : ModelSurface c} (hq₁ : q₁ ∈ neckCircle c c₀ (t ^ 12))
    (hq₂ : q₂ ∈ neckCircle c c₀ (t ^ 3))
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ' : 0 < δ') (hδ'r : (4 * (2 * k : ℕ) + 5) * δ' ≤ r)
    (hrδ : 2 * r ≤ δ) (hIδ : 16 * ((d + 1 : ℕ) * k * I) < δ')
    {F : ℝ × ℝ → ℂ} {P : Set (ℝ × ℝ)} (hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hP : P.Countable) (hFd : ∀ q ∈ openStrip, q ∉ P → DifferentiableAt ℝ F q)
    (hF : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F z) =
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z))
    (hE : ∀ w : ℂ, AngleTorus.proj w ∈ E → crossFunction w ≤ (1 - Real.cos (1 / 4)) ^ 2 / 2)
    (hD0 : 0 ≤ D) (hD : ∫⁻ z in openStrip, ENNReal.ofReal (sqLength F z) ≤ ENNReal.ofReal D)
    (hD1 : D < 1) (hD'0 : 0 ≤ D')
    (hD' : ∫⁻ z in openStrip ∩ {z | (1 - Real.cos (1 / 4)) / 2 ≤ |(F z).im|},
      ENNReal.ofReal (sqLength F z) ≤ ENNReal.ofReal D')
    (hDr : 2 ^ 18 * D' < r * (1 - Real.cos (1 / 4)) ^ 8)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hfar : ∀ w ∈ openStrip, q₁ ∈ points (v w) ∨ q₂ ∈ points (v w) → δ < dist z w) :
    v z ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
        (disjoint_outerPiece_innerSide c c₀ _)).target ∧
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z) ∈ crossNbhd (1 / 2) := by
  classical
  have hsh := hC.shrunk
  have ht := hC.pos
  have ht1 : t < 1 := hC.lt_half.trans (by norm_num)
  have := compactSpace_modelSurface c hC.shrunk.target
  have hpow : ∀ m n : ℕ, m < n → 2 * t ^ n ≤ t ^ m := fun m n hmn => by
    have h := pow_le_pow_of_le_one ht.le ht1.le (Nat.succ_le_of_lt hmn)
    rw [pow_succ] at h
    nlinarith [pow_pos ht m, hC.lt_half]
  have h20 : ∀ m : ℕ, m ≤ 18 → 4 * t ^ 20 ≤ t ^ m := fun m hm => hC.four_mul_le_pow hm
  have hN : (1 : ℝ) ≤ 4 * (2 * k : ℕ) + 5 := by
    linarith [(Nat.cast_nonneg (2 * k) : (0 : ℝ) ≤ (2 * k : ℕ))]
  have hδ'1 : δ' ≤ 1 := (le_mul_of_one_le_left hδ'.le hN).trans (hδ'r.trans hr1)
  -- the times at which the two divisors are met
  have hcirc : ∀ n, n = 12 ∨ n = 3 → neckCircle c c₀ (t ^ n) ⊆
      neckBand c c₀ (t ^ 15) (t ^ 10) ∪ neckBand c c₀ (t ^ 4) 2 := by
    rintro n hn _ ⟨x, ⟨hx, hx₀, hxn⟩, rfl⟩
    rw [mem_preimage, mem_sphere_zero_iff_norm] at hxn
    rcases hn with rfl | rfl
    · refine Or.inl ⟨x, ⟨hx, hx₀, ?_, ?_⟩, rfl⟩ <;> rw [hxn]
      · linarith [hpow 12 15 (by norm_num), pow_pos ht 15]
      · linarith [hpow 10 12 (by norm_num), pow_pos ht 12]
    · refine Or.inr ⟨x, ⟨hx, hx₀, ?_, ?_⟩, rfl⟩ <;> rw [hxn]
      · linarith [hpow 3 4 (by norm_num), pow_pos ht 4]
      · exact (pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)
  set Z : Set (ℝ × ℝ) := {w ∈ openStrip | q₁ ∈ points (v w)} ∪ {w ∈ openStrip | q₂ ∈ points (v w)}
    with hZ
  obtain ⟨hf₁, hc₁⟩ := hcount q₁ (hcirc 12 (Or.inl rfl) hq₁)
  obtain ⟨hf₂, hc₂⟩ := hcount q₂ (hcirc 3 (Or.inr rfl) hq₂)
  have hZf : Z.Finite := hf₁.union hf₂
  have hZc : Nat.card Z ≤ 2 * k := by
    rw [Nat.card_coe_set_eq]
    exact (ncard_union_le _ _).trans (by omega)
  have := hZf.to_subtype
  have hZmem : ∀ w ∈ openStrip, q₁ ∈ points (v w) ∨ q₂ ∈ points (v w) → w ∈ Z :=
    fun w hw h => h.imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩
  have hfarZ : ∀ w : Z, δ < dist z w := fun w => hfar w
    (w.2.elim (fun h => h.1) fun h => h.1) (w.2.imp (fun h => h.2) fun h => h.2)
  have hfree : ∀ n, n = 12 ∨ n = 3 → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (∀ w : Z, δ' < dist q w) → ∀ p ∈ points (v q), p ∉ neckCircle c c₀ (t ^ n) := by
    intro n hn q hq hqfar p hp hpc
    obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := hbump n hn
    obtain ⟨q', hq', hqZ⟩ : ∃ q' ∈ neckCircle c c₀ (t ^ n), ∀ w ∈ openStrip, q' ∈ points (v w) →
        w ∈ Z := by
      rcases hn with rfl | rfl
      exacts [⟨q₁, hq₁, fun w hw h => hZmem w hw (Or.inl h)⟩,
        ⟨q₂, hq₂, fun w hw h => hZmem w hw (Or.inr h)⟩]
    obtain ⟨w, hw, hqw, hdw⟩ := hC.exists_near_band_time hJ hvc hv hdiag hedge hcount hn a1 a2 a3 a4
      hI0 a5 hδ' hδ'1 hIδ hq' hq hp hpc
    exact (hqfar ⟨w, hqZ w hw hqw⟩).not_ge hdw
  set π := pinchMap c (neckFunction c₀ β (t ^ 20)) with hπ
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  -- farther than `r` one point is inside each circle
  have hcnt : ∀ n : ℕ, n = 12 ∨ n = 3 → ∀ q ∈ T, (∀ w : Z, r < dist q w) →
      (points (v q)).countP (· ∈ innerSide c c₀ (t ^ n)) = 1 := by
    intro n hn q hq hqfar
    refine countP_eq_of_far hvc (isOpen_innerSide c c₀ _)
      (fun s => (hedge s).1.countP_innerSide hC (h20 n (by omega))) (c := fun w : Z => (w : ℝ × ℝ))
      (δ := δ') (N := 2 * k) hZc (fun w hw hwfar p hp hpf => ?_) hq fun w => hδ'r.trans_lt (hqfar w)
    exact hfree n hn w hw hwfar p hp (hsh.frontier_innerSide (h20 n (by omega))
      ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num)) hpf)
  -- and the map is split
  have hsplit : ∀ q ∈ T, (∀ w : Z, r < dist q w) →
      v q ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
        (disjoint_outerPiece_innerSide c c₀ _)).target := by
    intro q hq hqfar
    refine (mem_splitChart_target_iff _ _ _).2
      ⟨fun a ha => ?_, by convert hcnt 3 (Or.inr rfl) q hq hqfar⟩
    by_cases hin : a ∈ innerSide c c₀ (t ^ 3)
    · exact Or.inr hin
    refine Or.inl (mem_outerPiece_target.2 ⟨fun hcl => ?_, ?_⟩)
    · exact hfree 3 (Or.inr rfl) q hq
        (fun w => ((le_mul_of_one_le_left hδ'.le hN).trans hδ'r).trans_lt (hqfar w)) a ha
        (hsh.frontier_innerSide (h20 3 (by norm_num))
          ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num))
          (by rw [(isOpen_innerSide c c₀ _).frontier_eq]; exact ⟨hcl, hin⟩))
    · obtain ⟨x, hx, rfl⟩ := exists_oldMap_of_notMem_innerSide hin
      exact (oldMap c).map_source hx
  have hzfar : ∀ w : Z, r < dist z w := fun w => lt_of_le_of_lt
      ((le_mul_of_one_le_left hr.le one_le_two).trans hrδ) (hfarZ w)
  refine ⟨hsplit z hz hzfar, ?_⟩
  rw [← hF z hz]
  refine proj_mem_crossNbhd_of_notMem_cell ?_
  have hedge' : ∀ a s : ℝ, a = 0 ∨ a = 1 → crossFunction (F (a, s)) ≤
      (1 - Real.cos (1 / 4)) ^ 2 / 2 := by
    intro a s ha
    refine hE _ ?_
    rw [hF (a, s) ⟨by rcases ha with rfl | rfl <;> simp, mem_univ _⟩]
    rcases ha with rfl | rfl
    exacts [(hedge s).1.torusSum_mem hC, (hedge s).2.torusSum_mem hC]
  refine notMem_cell_of_dirichlet_le hP hFc hFd (by norm_num)
      (lt_of_le_of_lt (by norm_num) Real.pi_gt_three)
    (fun s => ⟨hedge' 0 s (Or.inl rfl), hedge' 1 s (Or.inr rfl)⟩) hD0 hD
    (hD1.trans_le (by nlinarith [Real.pi_gt_three])) hD'0 hD' hr hr1 hDr hz fun q hq hqb => ?_
  have hqT : q ∈ T := prod_mono Ioo_subset_Icc_self subset_rfl hq
  have hqfar : ∀ w : Z, r < dist q w := fun w => by
    have h1 := hfarZ w
    have h2 := dist_triangle z q w
    have h3 : dist z q ≤ r := by rw [dist_comm]; exact mem_closedBall.1 hqb
    linarith
  have he : Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm q) = q :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hTn : T ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
    (prod_mono Ioo_subset_Icc_self subset_rfl)
  -- one point is inside the cut-off
  obtain ⟨hsd, hhol⟩ := mdifferentiableAt_torusSum_splitPath hsh hC.cutoff (h20 5 (by norm_num))
    (hpow 3 5 (by norm_num)) ((pow_le_one₀ ht.le ht1.le).trans_lt (by norm_num))
    (torusFunction c χ) (fun _ => J q) 0 (hsplit q hqT hqfar) fun a ha hap ha₀ hlt => by
      by_contra hge
      have hlt5 : ¬ ‖c₀.coord 0 a‖ < t ^ 12 := fun h =>
        hge (h.trans_le (pow_le_pow_of_le_one ht.le ht1.le (by norm_num)))
      have h3 := hcnt 3 (Or.inr rfl) q hqT hqfar
      have h12 := hcnt 12 (Or.inl rfl) q hqT hqfar
      rw [← Multiset.cons_erase hap] at h3 h12
      rw [Multiset.countP_cons_of_pos _ ((hsh.oldMap_mem_innerSide_iff (h20 3 (by norm_num))
        ha).2 ⟨ha₀, hlt⟩)] at h3
      rw [Multiset.countP_cons_of_neg _ fun h => hlt5
        ((hsh.oldMap_mem_innerSide_iff (h20 12 (by norm_num)) ha).1 h).2] at h12
      have hsub : innerSide c c₀ (t ^ 12) ⊆ innerSide c c₀ (t ^ 3) :=
        union_subset_union_right _ (image_mono (inter_subset_inter_right _
          (inter_subset_inter_right _ (preimage_mono (ball_subset_ball
            (pow_le_pow_of_le_one ht.le ht1.le (by norm_num)))))))
      rw [Nat.add_eq_right, Multiset.countP_eq_zero] at h3
      rw [Multiset.countP_eq_zero.2 fun b hb hb' => h3 b hb (hsub hb')] at h12
      omega
  have hsol := solvesAt_of_isStripSolution hv (w := Complex.equivRealProdCLM.symm q)
    (by rw [he]; exact ⟨hq, hq⟩) (by rw [he]; exact hsq q hq)
  refine hsol.differentiableAt_lift (σ := torusSum π) ?_ ?_ ?_ ?_
  · exact ContinuousAt.comp (by rw [he]; exact hFc.continuousAt hTn)
      Complex.equivRealProdCLM.continuous.continuousAt
  · filter_upwards [Complex.equivRealProdCLM.continuous.continuousAt.preimage_mem_nhds
      (by rw [he]; exact hTn)] with w hw using hF _ hw
  · rw [Function.comp_apply, he]
    exact hsd
  · rw [Function.comp_apply, he]
    exact fun a => (congrArg _ ((hJ q hq).eq_split _ (hsplit q hqT hqfar) a)).trans (hhol a)

end FurtherProofs.NeckTriangles

end
