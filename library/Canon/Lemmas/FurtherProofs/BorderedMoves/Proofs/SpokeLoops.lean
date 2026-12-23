/-
The loops along the cores generate the fundamental group of a polygon surface.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.BandStrips
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.CappedLoops
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.PolygonExtension
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.SpokeGerm

/-!
# The loops along the cores

For each point of a pointed matched circle a loop leaves the centre of the surface along its
radius, crosses its side and comes back along the radius of its partner.  The surface less the
vertex is cut open along the sides, so these loops generate its fundamental group, and a loop can
avoid the vertex.

## Main definitions

* `FurtherProofs.spokeLoop`: the loops.

## Main results

* `FurtherProofs.closure_spokeLoop`: they generate the fundamental group.
-/

open scoped Topology Real unitInterval
open Set Filter Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FurtherProofs

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- Half the radius of the side `q`. -/
theorem norm_sectorPoint_half (q : Fin (4 * k)) : ‖sectorPoint q (-Real.log 2 : ℝ)‖ = 1 / 2 := by
  rw [norm_sectorPoint, Complex.ofReal_re, Real.exp_neg, Real.exp_log two_pos, one_div]

/-- The path from the centre to half the radius of the side `q`. -/
def spokePath (q : Fin (4 * k)) :
    Path (Z.planePoint 0) (Z.planePoint (sectorPoint q (-Real.log 2 : ℝ))) where
  toFun t := Z.planePoint ((t : ℝ) * sectorPoint q (-Real.log 2 : ℝ))
  continuous_toFun := Z.continuousOn_planePoint.comp_continuous (by fun_prop) fun t => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_sectorPoint_half, Complex.norm_real,
      Real.norm_of_nonneg t.2.1]
    linarith [t.2.2]
  source' := by simp
  target' := by simp

/-- The core of the side `q`. -/
def corePath (q : Fin (4 * k)) :
    Path (Z.planePoint (sectorPoint q (-Real.log 2 : ℝ)))
      (Z.planePoint (sectorPoint (Z.partner q) (-Real.log 2 : ℝ))) where
  toFun t := Z.sideMap q (((2 * t - 1) * Real.log 2 : ℝ))
  continuous_toFun := by
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    exact (Z.continuous_sideEmb q).comp (Continuous.subtype_mk (by fun_prop) fun t : I =>
      ofReal_mem_sideBox q (abs_le.2 ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩))
  source' := by
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [sideMap, if_pos (by rw [Complex.ofReal_re, Icc.coe_zero]; linarith)]
    norm_num
  target' := by
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [sideMap, if_neg (by rw [Complex.ofReal_re, Icc.coe_one]; linarith)]
    norm_num

/-- The loop along the core of the side `q`. -/
def spokeLoop (q : Fin (4 * k)) : Path (Z.planePoint 0) (Z.planePoint 0) :=
  ((spokePath Z q).trans (corePath Z q)).trans (spokePath Z (Z.partner q)).symm

/-- An embedded convex set is simply connected. -/
theorem isSimplyConnected_range_of_convex {X : Type*} [TopologicalSpace X] {s : Set ℂ}
    (hs : Convex ℝ s) (hne : s.Nonempty) {e : s → X} (he : IsEmbedding e) :
    IsSimplyConnected (range e) := by
  have := hs.contractibleSpace hne
  exact he.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The strips are convex. -/
theorem convex_sideBox (k : ℕ) : Convex ℝ (sideBox k) := by
  have h : sideBox k = Complex.reLm ⁻¹' ball 0 1 ∩ Complex.imLm ⁻¹' ball 0 (π / (4 * k)) := by
    ext w
    simp [sideBox]
  rw [h]
  exact ((convex_ball _ _).linear_preimage _).inter ((convex_ball _ _).linear_preimage _)

/-- **The loops along the cores generate.** -/
theorem closure_spokeLoop (hk : 0 < k) {foot : Fin (2 * k) → Fin (4 * k)}
    (hfoot : ∀ i, Z.matching (foot i) = i) :
    Subgroup.closure (range fun i => FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (spokeLoop Z (foot i)))) = ⊤ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Y₀ : Set Z.Surface := range Z.discEmb
  set O : Fin (2 * k) → Set Z.Surface := fun i => range (Z.sideEmb (foot i))
  set Sm : Fin (2 * k) → Set Z.Surface := fun i => Z.sideEmb (foot i) '' {w | (w : ℂ).re < 0}
  set Sp : Fin (2 * k) → Set Z.Surface := fun i => Z.sideEmb (foot i) '' {w | 0 < (w : ℂ).re}
  have hc : Z.planePoint 0 ∈ Y₀ := ⟨⟨0, by simp⟩, rfl⟩
  have hbox : (sideBox k).Nonempty := ⟨0, by simp [sideBox, Real.pi_pos, hk]⟩
  have hre : Continuous fun w : sideBox k => (w : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have hdisc : ∀ x, x ∈ Y₀ ↔ ∃ z : ℂ, ‖z‖ < 1 ∧ Z.planePoint z = x := fun x =>
    ⟨fun ⟨z, hz⟩ => ⟨z, mem_ball_zero_iff.1 z.2, hz⟩, fun ⟨z, hz, h⟩ =>
      ⟨⟨z, mem_ball_zero_iff.2 hz⟩, h⟩⟩
  have hdesc : ∀ q, ∀ w : sideBox k, ∃ z : ℂ, ‖z‖ = Real.exp (-|(w : ℂ).re|) ∧
      Z.sideEmb q w = Z.planePoint z := fun q w => by
    rcases le_total (w : ℂ).re 0 with h | h
    · exact ⟨_, by rw [norm_sectorPoint, abs_of_nonpos h, neg_neg], (Z.sideEmb_eq_or q w).1 h⟩
    · exact ⟨_, by rw [norm_sectorPoint, abs_of_nonneg h, Complex.neg_re],
        (Z.sideEmb_eq_or q w).2 h⟩
  have hmem : ∀ q, ∀ w : sideBox k, Z.sideEmb q w ∈ Y₀ ↔ (w : ℂ).re ≠ 0 := fun q w => by
    obtain ⟨z, hz, hzw⟩ := hdesc q w
    rw [hdisc, hzw]
    constructor
    · rintro ⟨z', hz', h⟩ h0
      rw [h0, abs_zero, neg_zero, Real.exp_zero] at hz
      rw [Z.eq_of_planePoint_eq hz' hz.le h, hz] at hz'
      exact lt_irrefl _ hz'
    · exact fun h => ⟨z, by rw [hz, Real.exp_lt_one_iff, neg_lt_zero]; exact abs_pos.2 h, rfl⟩
  have hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i := fun i => by
    ext x
    constructor
    · rintro ⟨⟨w, rfl⟩, hw⟩
      exact (lt_or_gt_of_ne ((hmem _ w).1 hw)).imp (fun h => ⟨w, h, rfl⟩) fun h => ⟨w, h, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      exacts [⟨⟨w, rfl⟩, (hmem _ w).2 (ne_of_lt hw)⟩, ⟨⟨w, rfl⟩, (hmem _ w).2 (ne_of_gt hw)⟩]
  have hpc : ∀ (i : Fin (2 * k)) (T : Set ℝ), Convex ℝ T → (∃ t ∈ T, |t| < 1) →
      IsPathConnected (Z.sideEmb (foot i) '' {w | (w : ℂ).re ∈ T}) := by
    rintro i T hT ⟨t, ht, ht1⟩
    have h1 : Z.sideEmb (foot i) '' {w | (w : ℂ).re ∈ T} =
        Z.sideMap (foot i) '' (sideBox k ∩ Complex.reLm ⁻¹' T) := by
      ext x
      exact ⟨fun ⟨w, hw, h⟩ => ⟨w, ⟨w.2, hw⟩, h⟩, fun ⟨w, hw, h⟩ => ⟨⟨w, hw.1⟩, hw.2, h⟩⟩
    rw [h1]
    refine (((convex_sideBox k).inter (hT.linear_preimage _)).isPathConnected
      ⟨t, ⟨by simpa using ht1, ?_⟩, by simpa using ht⟩).image'
      ((continuousOn_iff_continuous_domRestrict.2 (Z.continuous_sideEmb _)).mono inter_subset_left)
    rw [Complex.ofReal_im, abs_zero]
    positivity
  obtain ⟨ψ, hψ⟩ := FundamentalGroup.exists_mulEquiv_freeGroup_of_sheets
    (Y₀ := Y₀) (O := O) (Sm := Sm) (Sp := Sp) Z.isOpenEmbedding_discEmb.isOpen_range
    (fun i => (Z.isOpenEmbedding_sideEmb _).isOpen_range)
    (isSimplyConnected_range_of_convex (convex_ball _ _) ⟨0, by simp⟩
      Z.isOpenEmbedding_discEmb.isEmbedding)
    (fun i => isSimplyConnected_range_of_convex (convex_sideBox k) hbox
      (Z.isOpenEmbedding_sideEmb _).isEmbedding)
    (fun i j hij => Z.disjoint_range_sideEmb (by rwa [hfoot, hfoot]))
    (fun i => (Z.isOpenEmbedding_sideEmb _).isOpenMap _ (isOpen_lt hre continuous_const))
    (fun i => (Z.isOpenEmbedding_sideEmb _).isOpenMap _ (isOpen_lt continuous_const hre))
    hside (fun i => (disjoint_image_iff (Z.isOpenEmbedding_sideEmb _).injective).2
      (disjoint_left.2 fun w (h : (w : ℂ).re < 0) (h' : 0 < (w : ℂ).re) => lt_asymm h h'))
    (fun i => hpc i (Iio 0) (convex_Iio 0) ⟨-1 / 2, by norm_num, by norm_num⟩)
    (fun i => hpc i (Ioi 0) (convex_Ioi 0) ⟨1 / 2, by norm_num, by norm_num⟩) hc
  set U := Y₀ ∪ ⋃ i, O i
  -- the loops lie off the vertex
  have hspoke : ∀ q t, spokePath Z q t ∈ Y₀ := fun q t => (hdisc _).2 ⟨_, by
    rw [norm_mul, norm_sectorPoint_half, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    linarith [t.2.2], rfl⟩
  have hcore : ∀ i t, corePath Z (foot i) t ∈ O i := fun i t =>
    ⟨⟨_, ofReal_mem_sideBox (foot i) (abs_le.2
      ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩)⟩, rfl⟩
  have hloop : ∀ i t, spokeLoop Z (foot i) t ∈ U := fun i => range_subset_iff.1 (by
    rw [spokeLoop, Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset (union_subset (range_subset_iff.2 fun t => Or.inl (hspoke _ t))
      (range_subset_iff.2 fun t => Or.inr (mem_iUnion.2 ⟨i, hcore i t⟩)))
      (range_subset_iff.2 fun t => Or.inl (hspoke _ t)))
  have hof : ∀ i, ψ (VanKampen.loopClass (mem_union_left _ hc) (spokeLoop Z (foot i)) (hloop i)) =
      FreeGroup.of i := fun i => by
    have hs : ∀ t ∈ Icc (-Real.log 2) (Real.log 2), (t : ℂ) ∈ sideBox k := fun t ht =>
      ofReal_mem_sideBox (foot i) (abs_le.2 ht)
    refine hψ i (spokePath Z (foot i)) (corePath Z (foot i)) (spokePath Z (Z.partner (foot i)))
      (hspoke _) (hcore i) (hspoke _) ⟨⟨_, hs (-Real.log 2) ⟨le_rfl, by linarith⟩⟩, ?_, ?_⟩
      ⟨⟨_, hs (Real.log 2) ⟨by linarith, le_rfl⟩⟩, ?_, ?_⟩ (hloop i)
    · show ((-Real.log 2 : ℝ) : ℂ).re < 0
      rw [Complex.ofReal_re]
      linarith
    · exact if_pos (by rw [Complex.ofReal_re]; linarith)
    · show 0 < ((Real.log 2 : ℝ) : ℂ).re
      rwa [Complex.ofReal_re]
    · refine (if_neg (by rw [Complex.ofReal_re]; linarith)).trans ?_
      rw [Complex.ofReal_neg]
  -- every loop avoids the vertex
  let inc : FundamentalGroup U ⟨_, mem_union_left _ hc⟩ →*
      FundamentalGroup Z.Surface (Z.planePoint 0) :=
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Z.Surface)) _
  have hinc : ∀ (l : Path (Z.planePoint 0) (Z.planePoint 0)) (hl : ∀ t, l t ∈ U),
      inc (VanKampen.loopClass (mem_union_left _ hc) l hl) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) := fun l hl => rfl
  set K := Subgroup.closure (range fun i => FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (spokeLoop Z (foot i))))
  have hgen : ∀ w, inc (ψ.symm w) ∈ K := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one, map_one]; exact one_mem K
    | of i =>
      rw [← hof i, MulEquiv.symm_apply_apply, hinc]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    | inv_of i h => simpa using h
    | mul x y hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy
  let v : Z.Surface := Z.planePoint (sidePoint (⟨0, by omega⟩ : Fin (4 * k)) 0)
  have hU : ∀ x, x ≠ v → x ∈ U := fun x hx => by
    induction x using Quot.ind with
    | mk z =>
      have hz := mem_closedBall_zero_iff.1 z.2
      have hzp : Z.planePoint z = Surface.mk z := Z.planePoint_of_le hz
      rcases hz.lt_or_eq with hz | hz
      · exact Or.inl ((hdisc _).2 ⟨z, hz, hzp⟩)
      obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff _).1 hz
      obtain ⟨q, u, hu, he⟩ := exists_sidePoint_eq_exp hk (t / (2 * π))
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht] at he
      rcases hu.1.eq_or_lt with rfl | hu0
      · exact absurd (hzp.symm.trans ((congrArg _ he).trans (Z.planePoint_sidePoint_zero _ _))) hx
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      set w : ℂ := ((u - 1 / 2) * (2 * π) / (4 * k) : ℝ) * Complex.I
      have hw0 : w.re = 0 := by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
      have hwi : w.im = (u - 1 / 2) * (2 * π) / (4 * k) := by
        rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have hw : w ∈ sideBox k := by
        refine ⟨by rw [hw0, abs_zero]; exact one_pos, ?_⟩
        rw [hwi, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * k), abs_mul,
          abs_of_pos Real.two_pi_pos]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        have : |u - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith [hu.2]⟩
        nlinarith [Real.pi_pos]
      have hxw : Surface.mk z = Z.planePoint (sectorPoint q w) := by
        rw [← hzp, he, sectorPoint_eq_sidePoint q hw0, hwi]
        congr 2
        field_simp
        ring
      refine Or.inr (mem_iUnion.2 ⟨Z.matching q, ?_⟩)
      rcases Z.eq_or_eq_partner (hfoot (Z.matching q)) with h | h
      · exact ⟨⟨w, hw⟩, by rw [h]; exact ((Z.sideEmb_eq_or q ⟨w, hw⟩).1 hw0.le).trans hxw.symm⟩
      · refine ⟨⟨-w, by simpa [sideBox] using hw⟩, Eq.trans ?_ hxw.symm⟩
        rw [h, (Z.sideEmb_eq_or _ _).2 (by simp [hw0]), Z.partner_partner, neg_neg]
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  have hv : Z.planePoint 0 ∉ ({v} : Set Z.Surface) := fun h => by
    have h1 := norm_sidePoint_eq (⟨0, by omega⟩ : Fin (4 * k)) 0
    rw [← Z.eq_of_planePoint_eq (by simp) h1.le h, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨q, hlq, hq⟩ := Sutured.Slides.exists_homotopic_off_finite
    (hasPlaneCharts_surface Z) (finite_singleton v) hv hv l
  have h := hgen (ψ (VanKampen.loopClass (mem_union_left _ hc) q fun t => hU _ (hq t)))
  rw [MulEquiv.symm_apply_apply, hinc] at h
  rwa [Path.Homotopic.Quotient.eq.2 hlq]

end FurtherProofs

end
