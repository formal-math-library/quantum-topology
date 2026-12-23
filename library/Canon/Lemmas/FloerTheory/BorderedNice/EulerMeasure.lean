/-
The Euler measure of a domain of a nice bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.BorderedFloer.EmbeddedDomain
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerField
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain

/-!
# Euler measures in nice bordered diagrams

The Euler measure of a domain is the sum over the regions of the coefficient times the measure of
the region.  In a nice bordered diagram a bigon off the puncture has measure one half, a square
there has measure zero, and so has a rectangle at the puncture, which contains one sector and has
two corners.  So a non-negative domain that misses the basepoint has for twice its Euler measure
a natural number.

## Main definitions

* `FloerTheory.BorderedNice.regionMeasure`: the Euler measure of a region.

## Main results

* `FloerTheory.BorderedNice.eulerMeasure_eq_sum`: the sum over the regions.
* `FloerTheory.BorderedNice.regionMeasure_eq`: one half or zero in a nice diagram.
* `FloerTheory.BorderedNice.exists_two_mul_eulerMeasure`: twice the measure is a natural number.
-/

open scoped Manifold Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

open Classical in
/-- The Euler measure of a region: its Euler characteristic less a quarter of its corners, those
at the ends of arcs included. -/
def regionMeasure (R : Set H.Surface) : ℚ :=
  (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) -
    (cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) R : ℚ) / 4 -
    (((Finset.univ.filter fun q : Fin (4 * k) => H.sectorPoint q.castSucc ∈ R).card : ℚ) +
      (Finset.univ.filter fun q : Fin (4 * k) => H.sectorPoint q.succ ∈ R).card) / 4

variable {H}

/-- The regions are the components of the complement of the two sets of curves. -/
theorem exists_eq_component {R : Set H.Surface}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)) :
    ∃ x ∉ H.alphaSet ∪ H.betaSet, R = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := by
  obtain ⟨x, hx, rfl⟩ := hR
  rw [BorderedFloer.offCurves_eq] at hx ⊢
  exact ⟨x, hx, rfl⟩

/-- **The sum over the regions.**  The Euler measure of a function constant on the regions. -/
theorem eulerMeasure_eq_sum {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) :
    H.eulerMeasure n = ∑ R ∈ (@BorderedFloer.finite_regions _ _ H).toFinset,
      (regionValue n R : ℚ) * regionMeasure H R := by
  classical
  have key : ∀ g : Fin (4 * k) → H.Surface, (∀ q, g q ∉ H.alphaSet ∪ H.betaSet) →
      ∑ R ∈ (BorderedFloer.finite_regions (H := H)).toFinset, (regionValue n R : ℚ) *
        ((Finset.univ.filter fun q => g q ∈ R).card : ℚ) = ∑ q, (n (g q) : ℚ) := by
    intro g hg
    have h := congrArg (fun z : ℤ => (z : ℚ))
      (Strips.Adjunction.sum_regions hn Finset.univ g (fun _ => 1) fun q _ => hg q)
    simpa using h
  rw [AnalyticBorderedDiagram.eulerMeasure, FloerAnalysis.eulerMeasure,
    finsum_mem_eq_finite_toFinset_sum _ (BorderedFloer.finite_regions (H := H)),
    Finset.sum_add_distrib, ← key _ fun q => H.sectorPoint_notMem q.castSucc,
    ← key _ fun q => H.sectorPoint_notMem q.succ, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun R _ => by rw [regionMeasure]; ring

/-- A region with `n` corners has `n` quarters at the crossings. -/
theorem cornerCount_of_hasCorners
    (hc : ∀ p ∈ H.alphaSet ∩ H.betaSet, ∃ c, IsCrossingChart univ H.alphaSet H.betaSet p c)
    {R : Set H.Surface}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet))
    {n : ℕ} (h : HasCorners H.alphaSet H.betaSet n R) :
    cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) R = n := by
  set a : Fin 1 → Set H.Surface := fun _ => H.alphaSet
  set b : Fin 1 → Set H.Surface := fun _ => H.betaSet
  choose c hcc using hc
  let e : {p : H.Surface // IsCrossing a b p} ≃ (H.alphaSet ∩ H.betaSet : Set H.Surface) :=
    Equiv.subtypeEquivRight fun p => ⟨fun hp => EmbeddedDomain.mem_of_isCrossing H hp,
      fun hp => EmbeddedDomain.isCrossing_of_chart H (hcc p hp)⟩
  have hh := h (fun p => c p.1 p.2) fun p => hcc p.1 p.2
  obtain ⟨y, -, hy⟩ := exists_eq_component hR
  rw [IND.cornerCount_eq_ncard hR (fun p => c (e p).1 (e p).2) fun p => by
      rw [(EmbeddedDomain.curveUnion_curves H).1, (EmbeddedDomain.curveUnion_curves H).2]
      exact hcc (e p).1 (e p).2,
    Set.ncard, ← ((e.prodCongr (Equiv.refl (ZMod 4))).injective).encard_image,
    ← ENat.toNat_natCast n, ← hh]
  refine congrArg (fun T => (Set.encard T).toNat) (ext fun d => ⟨?_, fun hd => ?_⟩)
  · rintro ⟨⟨p, j⟩, hq, rfl⟩
    show cornerSet (c (e p).1 (e p).2) j ⊆ R
    simp only [mem_ofPred_eq, hy] at hq ⊢
    rw [compl_eq_univ_sdiff] at hq ⊢
    exact ((hcc _ (e p).2).cornerSet_subset_iff j y).2
      ⟨_, ⟨_, CornerChart.middle_mem_sector j, rfl⟩, hq⟩
  · exact ⟨(e.symm d.1, d.2), by
      show quadrantPoint (c (e (e.symm d.1)).1 (e (e.symm d.1)).2) d.2 ∈ R
      simp only [Equiv.apply_symm_apply]
      exact hd ⟨_, CornerChart.middle_mem_sector d.2, rfl⟩, by simp⟩

variable (H) in
/-- The direction of a sector lies strictly between the bounding ends, and in the turn after the
basepoint. -/
theorem exists_sector_angle (j : Fin (4 * k + 1)) :
    ∃ φ : ℝ, φ ∈ Ioo (-(2 * π)) 0 ∧
      H.sectorPoint j = H.endChart.symm ((1 / 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ∧
      (∀ p : Fin (4 * k), (j : ℕ) ≤ p → H.angle p < φ) ∧
      ∀ p : Fin (4 * k), (p : ℕ) < j → φ < H.angle p := by
  obtain ⟨hanti, hIoo⟩ := H.angle_spec
  set U : ℝ := if h : (j : ℕ) = 0 then 0 else H.angle ⟨j - 1, by omega⟩ with hU
  set L : ℝ := if h : (j : ℕ) = 4 * k then -(2 * π) else H.angle ⟨j, by omega⟩ with hL
  have hUL : L < U := by
    rw [hU, hL]
    split_ifs with h1 h2
    · exact neg_lt_zero.2 (by positivity)
    · exact (hIoo _).1
    · exact (hIoo _).2
    · exact hanti (show (⟨j - 1, by omega⟩ : Fin (4 * k)) < ⟨j, by omega⟩ by
        simp only [Fin.mk_lt_mk]
        omega)
  have hU0 : U ≤ 0 := by
    rw [hU]
    split_ifs with h
    · exact le_rfl
    · exact (hIoo _).2.le
  have hL0 : -(2 * π) ≤ L := by
    rw [hL]
    split_ifs with h
    · exact le_rfl
    · exact (hIoo _).1.le
  refine ⟨(U + L) / 2, ⟨by linarith, by linarith⟩, rfl, fun p hp => ?_, fun p hp => ?_⟩
  · have hj : (j : ℕ) ≠ 4 * k := by have := p.2; omega
    have : H.angle p ≤ L := by
      rw [hL, dif_neg hj]
      exact hanti.antitone (show (⟨j, by omega⟩ : Fin (4 * k)) ≤ p from hp)
    linarith
  · have hj : (j : ℕ) ≠ 0 := by omega
    have : U ≤ H.angle p := by
      rw [hU, dif_neg hj]
      exact hanti.antitone (show (p : ℕ) ≤ (j : ℕ) - 1 by omega)
    linarith

/-- A rectangle at the puncture contains the sector between its two ends and no other. -/
theorem sectorPoint_mem_iff {q q' : Fin (4 * k)} (hq : q'.val = q.val + 1) {R : Set H.Surface}
    (hR : IsEndRectangle H q q' R) {j : Fin (4 * k + 1)} :
    H.sectorPoint j ∈ R ↔ j.val = q.val + 1 := by
  obtain ⟨h, -, -, himg, hpol⟩ := hR
  obtain ⟨φ, hφ, hpt, hle, hlt⟩ := exists_sector_angle H j
  have hnorm : ‖(1 / 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 / 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  constructor
  · intro hj
    rw [← himg] at hj
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hst⟩ := hj
    have ht34 : t ≤ 3 / 4 := by
      by_contra hcon
      refine (hpol s hs t ht).2 (not_le.1 hcon) ?_
      rw [hst, hpt]
      exact ⟨_, mem_closedBall_zero_iff.2 (by rw [hnorm]; norm_num), rfl⟩
    have hc := congrArg H.endChart (hst.symm.trans ((hpol s hs t ht).1 ht34))
    rw [hpt, H.endChart.right_inv (mem_endChart_target H (by rw [hnorm]; norm_num)),
      (endPoint_spec H q q' s ⟨ht.1.le, ht.2⟩).2] at hc
    have ht2 : t = 1 / 2 := by
      have := congrArg norm hc
      rw [hnorm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le] at this
      exact this.symm
    subst ht2
    have hexp := mul_left_cancel₀ (by norm_num : ((1 : ℂ) / 2) ≠ 0) (hc.trans (by push_cast; rfl))
    set ψ := (1 - s) * H.angle q + s * H.angle q'
    have hlt' : H.angle q' < H.angle q :=
      H.angle_spec.1 (show q < q' from Fin.lt_def.2 (by omega))
    have hψ : ψ ∈ Ioo (H.angle q') (H.angle q) := by
      constructor <;> nlinarith [hs.1, hs.2, hlt', mul_pos hs.1 (sub_pos.2 hlt'),
        mul_pos (sub_pos.2 hs.2) (sub_pos.2 hlt')]
    have hφψ : φ = ψ := by
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
      have hre : φ = ψ + m * (2 * π) := by
        have := congrArg Complex.im hm
        simpa using this
      have h1 := H.angle_spec.2 q
      have h2 := H.angle_spec.2 q'
      have hm1 : (-1 : ℤ) < m := by
        exact_mod_cast (show (-1 : ℝ) < m by
          nlinarith [Real.pi_pos, hφ.1, hψ.2, h1.2])
      have hm2 : m < 1 := by
        exact_mod_cast (show (m : ℝ) < 1 by
          nlinarith [Real.pi_pos, hφ.2, hψ.1, h2.1])
      obtain rfl : m = 0 := by omega
      simpa using hre
    rw [hφψ] at hle hlt
    rcases lt_trichotomy j.val (q.val + 1) with hj' | hj' | hj'
    · exact absurd (hle q (by omega)) (not_lt.2 hψ.2.le)
    · exact hj'
    · exact absurd (hlt q' (by omega)) (not_lt.2 hψ.1.le)
  · intro hj
    have hmem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      constructor <;> constructor <;> norm_num
    rw [← himg]
    refine ⟨_, hmem, ?_⟩
    rw [(hpol _ hmem.1 _ hmem.2).1 (by norm_num), endPoint, AnalyticBorderedDiagram.sectorPoint]
    simp only [dif_neg (show (j : ℕ) ≠ 0 by omega),
      dif_neg (show (j : ℕ) ≠ 4 * k by have := q'.2; omega)]
    have h1 : (⟨j - 1, by omega⟩ : Fin (4 * k)) = q := Fin.ext (by simp; omega)
    have h2 : (⟨j, by have := q'.2; omega⟩ : Fin (4 * k)) = q' := Fin.ext (by simp; omega)
    rw [h1, h2]
    congr 1
    push_cast
    ring_nf

variable (hnice : IsNiceBordered H)
include hnice

/-- A disc off the chart at the puncture with `j` corners has measure `1 - j / 4`. -/
theorem regionMeasure_of_disjoint {R : Set H.Surface} {j : ℕ}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet))
    (hd : Disjoint R H.endChart.source) (hball : Nonempty (R ≃ₜ ball (0 : ℂ) 1))
    (hj : HasCorners H.alphaSet H.betaSet j R) : regionMeasure H R = 1 - j / 4 := by
  classical
  have hnone : ∀ i, H.sectorPoint i ∉ R := fun i hi => by
    obtain ⟨φ, -, hpt, -⟩ := exists_sector_angle H i
    refine disjoint_left.1 hd hi ?_
    rw [hpt]
    exact H.endChart.map_target (mem_endChart_target H (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      norm_num))
  simp only [regionMeasure, hnone, Finset.filter_false, Finset.card_empty,
    Cells.eulerCharacteristic_of_homeomorph_ball hball, cornerCount_of_hasCorners hnice.1 hR hj]
  norm_num

/-- A rectangle at the puncture has measure zero. -/
theorem regionMeasure_of_rectangle {R : Set H.Surface} {q q' : Fin (4 * k)}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet))
    (hq : q'.val = q.val + 1) (hrect : IsEndRectangle H q q' R)
    (hcor : HasCorners H.alphaSet H.betaSet 2 R) : regionMeasure H R = 0 := by
  classical
  obtain ⟨h, hhc, hhi, himg, -⟩ := id hrect
  have hball := (nonempty_homeomorph_rectangle zero_lt_one zero_lt_one hhc hhi).2
  rw [himg] at hball
  have h1 : (Finset.univ.filter fun p : Fin (4 * k) => H.sectorPoint p.castSucc ∈ R) = {q'} := by
    ext p
    simp [sectorPoint_mem_iff hq hrect, Fin.ext_iff, hq]
  have h2 : (Finset.univ.filter fun p : Fin (4 * k) => H.sectorPoint p.succ ∈ R) = {q} := by
    ext p
    simp [sectorPoint_mem_iff hq hrect, Fin.ext_iff]
  simp only [regionMeasure, h1, h2, Finset.card_singleton,
    Cells.eulerCharacteristic_of_homeomorph_ball hball, cornerCount_of_hasCorners hnice.1 hR hcor]
  norm_num

/-- **The regions of a nice diagram.**  A region off the basepoint has measure one half or zero. -/
theorem regionMeasure_eq {R : Set H.Surface}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet))
    (hb : Disjoint R H.baseRay) : regionMeasure H R = 1 / 2 ∨ regionMeasure H R = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_eq_component hR
  rcases hnice.2 x hx hb with ⟨hd, hball, hcor⟩ | ⟨q, q', hq, hrect, hcor⟩
  · rcases hcor with hcor | hcor <;> rw [regionMeasure_of_disjoint hnice hR hd hball hcor]
    · left; norm_num
    · right; norm_num
  · exact .inr (regionMeasure_of_rectangle hnice hR hq hrect hcor)

/-- **Twice the Euler measure is a natural number** for a non-negative domain that vanishes along
the direction of the basepoint; it vanishes only if the domain does on all bigons. -/
theorem exists_two_mul_eulerMeasure {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hpos : ∀ a ∉ H.alphaSet ∪ H.betaSet, 0 ≤ n a) (hbase : ∀ a ∈ H.baseRay, n a = 0) :
    ∃ N : ℕ, 2 * H.eulerMeasure n = N := by
  classical
  rw [eulerMeasure_eq_sum hn, Finset.mul_sum]
  refine ⟨∑ R ∈ (BorderedFloer.finite_regions (H := H)).toFinset,
    if regionMeasure H R = 1 / 2 then (regionValue n R).toNat else 0, ?_⟩
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [Set.Finite.mem_toFinset] at hR
  obtain ⟨x, hx, hRx⟩ := exists_eq_component hR
  have hval : ∀ a ∈ R, regionValue n R = n a := fun a ha => by
    have hne : R.Nonempty := ⟨a, ha⟩
    have hsome := hne.some_mem
    rw [regionValue, dif_pos hne]
    generalize hne.some = b at hsome
    rw [hRx] at ha hsome
    rw [hn x hx b hsome, hn x hx a ha]
  have hv0 : 0 ≤ regionValue n R :=
    (hval x (hRx ▸ mem_connectedComponentIn hx)).symm ▸ hpos x hx
  by_cases hb : Disjoint R H.baseRay
  · rcases regionMeasure_eq hnice hR hb with he | he <;> rw [he]
    · rw [if_pos rfl, show ((regionValue n R).toNat : ℚ) = (((regionValue n R).toNat : ℤ) : ℚ)
        from (Int.cast_natCast _).symm, Int.toNat_of_nonneg hv0]
      ring
    · norm_num
  · obtain ⟨a, ha, hab⟩ := not_disjoint_iff.1 hb
    rw [hval a ha, hbase a hab]
    simp

end FloerTheory.BorderedNice
