/-
A framed tangle near one of its points is a straight strand in a coordinate cube.
-/
import Canon.Lemmas.BareCurves.AxisCube
import Canon.Lemmas.Homfly.TanglePush

/-!
# Strands in coordinate cubes

Near a point where no arc ends a framed tangle consists of a piece of one curve. The tube
round this piece, with the field for its vertical direction, is an oriented coordinate cube in
which the tangle is the straight strand.

## Main results

* `Homfly.IsSurfaceTangle.exists_strand`: the piece of the curve.
* `Homfly.IsSurfaceTangle.exists_strandChart`: the cube.
-/

noncomputable section

namespace Homfly

open Set Function Skein BareCurves SkeinStructure.BandBridge
open Homfly.Writhe (axisStrand)
open scoped ContDiff Topology InnerProductSpace

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F Qin Qout : Set ℂ} {T : FramedCurves}

/-- The framed points of a closed curve are those over one period. -/
theorem framedPointsOn_univ_eq {γ f : ℝ → R3} (hγ : Periodic γ 1) (hf : Periodic f 1) (a : ℝ) :
    framedPointsOn γ f univ = framedPointsOn γ f (Icc a (a + 1)) := by
  have hg : Periodic (fun t => (γ t, deriv γ t, f t)) 1 := fun t => by
    simp only [hγ t, hf t, Reidemeister.periodic_deriv hγ t]
  refine Subset.antisymm ?_ fun q ⟨t, _, h⟩ => ⟨t, mem_univ _, h⟩
  rintro _ ⟨t, -, x, e, b, hx, he, rfl⟩
  obtain ⟨s, hs, h⟩ := hg.exists_mem_Ico one_pos t a
  simp only [Prod.mk.injEq] at h
  exact ⟨s, ⟨hs.1, hs.2.le⟩, x, e, b, hx, he, by rw [h.1, h.2.1, h.2.2]⟩

/-- Closed curves of a tangle meet only at parameters that differ by a period. -/
theorem IsSurfaceTangle.exists_int_of_circle_eq (hT : IsSurfaceTangle F Qin Qout T)
    {j j' : Fin T.2.1} {t t' : ℝ} (h : (T.2.2.2 j).1 t = (T.2.2.2 j').1 t') :
    j = j' ∧ ∃ k : ℤ, t - t' = k := by
  have hfr : ∀ j t, (T.2.2.2 j).1 (Int.fract t) = (T.2.2.2 j).1 t := fun j t => by
    have := (hT.2.1 j).2.2.1.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at this
  obtain ⟨hj, e⟩ := hT.2.2.2.1 j j' _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
    ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ (by rw [hfr, hfr, h])
  exact ⟨hj, Int.fract_eq_fract.1 e⟩

/-- A point of finitely many curves on compact sets of parameters, if it is taken only once, has a
neighbourhood that only a short piece of one curve meets. -/
theorem exists_nhds_of_unique {ι : Type*} [Finite ι] {γ : ι → ℝ → R3} {S : ι → Set ℝ}
    (hS : ∀ i, IsCompact (S i)) (hγ : ∀ i, Continuous (γ i)) {i₀ : ι} {t₀ : ℝ}
    (h : ∀ i, ∀ t ∈ S i, γ i t = γ i₀ t₀ → i = i₀ ∧ t = t₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 (γ i₀ t₀), ∀ i, ∀ t ∈ S i, γ i t ∈ U → i = i₀ ∧ |t - t₀| < δ := by
  have hc : ∀ i, IsCompact (S i \ {t | i = i₀ ∧ |t - t₀| < δ}) := fun i => (hS i).diff (by
    by_cases hi : i = i₀
    · simpa [hi] using isOpen_lt (continuous_abs.comp (continuous_sub_right t₀)) continuous_const
    · simp [hi])
  have hC : IsClosed (⋃ i, γ i '' (S i \ {t | i = i₀ ∧ |t - t₀| < δ})) :=
    isClosed_iUnion_of_finite fun i => ((hc i).image (hγ i)).isClosed
  refine ⟨_, hC.isOpen_compl.mem_nhds fun h0 => ?_, fun i t ht hU => ?_⟩
  · obtain ⟨i, t, ⟨ht, hn⟩, e⟩ := mem_iUnion.1 h0
    obtain ⟨rfl, rfl⟩ := h i t ht e
    exact hn ⟨rfl, by simpa using hδ⟩
  · by_contra hn
    exact hU (mem_iUnion.2 ⟨i, t, ⟨ht, hn⟩, rfl⟩)

/-- **A tangle near one of its points**, if no arc ends there, is a piece of one curve. -/
theorem IsSurfaceTangle.exists_strand (hT : IsSurfaceTangle F Qin Qout T) {p : R3}
    (hp : p ∈ Prod.fst '' T.points) (hend : p ∉ T.ends) :
    ∃ c f : ℝ → R3, ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ f ∧ c 0 = p ∧
      LinearIndependent ℝ ![deriv c 0, f 0] ∧
      (∃ δ > 0, framedPointsOn c f (Ioo (-δ) δ) ⊆ T.points) ∧
      ∀ δ > 0, ∃ U ∈ 𝓝 p, ∀ q ∈ T.points, q.1 ∈ U → q ∈ framedPointsOn c f (Ioo (-δ) δ) := by
  -- all curves, the closed ones over a period about `t₀`
  let γ : Fin T.1 ⊕ Fin T.2.1 → ℝ → R3 := Sum.elim (fun i => (T.2.2.1 i).1) fun j => (T.2.2.2 j).1
  let f : Fin T.1 ⊕ Fin T.2.1 → ℝ → R3 := Sum.elim (fun i => (T.2.2.1 i).2) fun j => (T.2.2.2 j).2
  let S : ℝ → Fin T.1 ⊕ Fin T.2.1 → Set ℝ := fun t₀ =>
    Sum.elim (fun _ => Icc 0 1) fun _ => Icc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1)
  have hγ : ∀ i, ContDiff ℝ ∞ (γ i) := Sum.rec (fun i => (hT.1 i).1) fun j => (hT.2.1 j).1
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := Sum.rec (fun i => (hT.1 i).2.1) fun j => (hT.2.1 j).2.1
  have hS : ∀ t₀ i, IsCompact (S t₀ i) := fun t₀ =>
    Sum.rec (fun i => isCompact_Icc) fun j => isCompact_Icc
  have hpts : ∀ t₀, T.points = ⋃ i, framedPointsOn (γ i) (f i) (S t₀ i) := fun t₀ => by
    rw [FramedCurves.points, iUnion_sum]
    exact congrArg _ (iUnion_congr fun j =>
      framedPointsOn_univ_eq (hT.2.1 j).2.2.1 (hT.2.1 j).2.2.2.1 _)
  have hind : ∀ i, ∀ t₀ ∈ S t₀ i, LinearIndependent ℝ ![deriv (γ i) t₀, f i t₀] :=
    Sum.rec (fun i t ht => (LinearIndependent.pair_iff' ((hT.1 i).2.2 t ht).1).2 fun a h =>
        ((hT.1 i).2.2 t ht).2 a h.symm)
      fun j t _ => (LinearIndependent.pair_iff' ((hT.2.1 j).2.2.2.2 t).1).2 fun a h =>
        ((hT.2.1 j).2.2.2.2 t).2 a h.symm
  -- the point lies inside the parameters of one curve and is taken once
  have hmain : ∃ i₀ t₀, γ i₀ t₀ = p ∧ S t₀ i₀ ∈ 𝓝 t₀ ∧
      ∀ i, ∀ t ∈ S t₀ i, γ i t = γ i₀ t₀ → i = i₀ ∧ t = t₀ := by
    rw [hpts 0, image_iUnion] at hp
    simp only [fst_image_framedPointsOn] at hp
    obtain ⟨i | j, t₀, ht₀, rfl⟩ := mem_iUnion.1 hp
    · have h0 : t₀ ≠ 0 := by
        rintro rfl
        exact hend (Or.inl ⟨i, rfl⟩)
      have h1 : t₀ ≠ 1 := by
        rintro rfl
        exact hend (Or.inr ⟨i, rfl⟩)
      refine ⟨Sum.inl i, t₀, rfl, Icc_mem_nhds (ht₀.1.lt_of_ne h0.symm) (ht₀.2.lt_of_ne h1), ?_⟩
      rintro (i' | j') t ht e
      · obtain ⟨rfl, rfl⟩ := hT.2.2.1 i' i t ht t₀ ht₀ e
        exact ⟨rfl, rfl⟩
      · exact absurd e.symm (hT.2.2.2.2.1 i j' t₀ ht₀ t)
    · refine ⟨Sum.inr j, t₀, rfl, Icc_mem_nhds (by linarith) (by linarith), ?_⟩
      rintro (i' | j') t ht e
      · exact absurd e (hT.2.2.2.2.1 i' j t ht t₀)
      · obtain ⟨rfl, k, hk⟩ := hT.exists_int_of_circle_eq e
        refine ⟨rfl, ?_⟩
        have h2 : |(k : ℝ)| < 1 := by
          rw [← hk, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        have h3 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
        rw [h3, Int.cast_zero] at hk
        linarith
  obtain ⟨i₀, t₀, rfl, hS₀, huniq⟩ := hmain
  have hd : ∀ t, deriv (fun s => γ i₀ (t₀ + s)) t = deriv (γ i₀) (t₀ + t) := fun t =>
    deriv_comp_const_add (γ i₀) t₀ t
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS₀
  refine ⟨fun s => γ i₀ (t₀ + s), fun s => f i₀ (t₀ + s),
    (hγ i₀).comp (contDiff_const.add contDiff_id), (hf i₀).comp (contDiff_const.add contDiff_id),
    by simp, ?_, ⟨δ, hδ, ?_⟩, fun η hη => ?_⟩
  · simpa only [hd, add_zero] using hind i₀ t₀ (mem_of_mem_nhds hS₀)
  · rintro _ ⟨t, ht, x, e, b, hx, he, rfl⟩
    rw [hpts t₀]
    refine mem_iUnion.2 ⟨i₀, t₀ + t, hδS ?_, x, e, b, hx, he, by rw [hd]⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_lt]
    exact ht
  · obtain ⟨U, hU, h⟩ := exists_nhds_of_unique (hS t₀) (fun i => (hγ i).continuous) huniq hη
    refine ⟨U, hU, fun q hq hqU => ?_⟩
    rw [hpts t₀] at hq
    obtain ⟨i, t, ht, x, e, b, hx, he, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨rfl, ht'⟩ := h i t ht hqU
    exact ⟨t - t₀, abs_lt.1 ht', x, e, b, hx, he, by simp only [hd, add_sub_cancel]⟩

/-- Two independent vectors are the first and the third of a positive frame. -/
theorem exists_det_pos {a b : R3} (h : LinearIndependent ℝ ![a, b]) :
    ∃ P, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, P, b] := by
  refine ⟨-Knot.cross a b, ?_⟩
  have h0 : Knot.cross a b ≠ 0 := fun h0 => by
    have h1 := Knot.cross_cross_self a b
    have h3 : Knot.cross a 0 = 0 := by ext k; fin_cases k <;> simp [Knot.cross]
    rw [h0, h3] at h1
    have h2 := LinearIndependent.pair_iff.1 h ⟪a, b⟫_ℝ (-⟪a, a⟫_ℝ) (by
      rw [neg_smul, ← sub_eq_add_neg, ← h1])
    exact h.ne_zero 0 (inner_self_eq_zero.1 (neg_eq_zero.1 h2.2))
  rw [basisFun_det_eq_inner_cross]
  have e : ⟪Knot.cross a (-Knot.cross a b), b⟫_ℝ = ⟪Knot.cross a b, Knot.cross a b⟫_ℝ := by
    simp only [Knot.inner_eq_three]
    simp [Knot.cross]
    ring
  rw [e]
  exact real_inner_self_pos.2 h0

/-- **The cube of a strand.** -/
theorem IsSurfaceTangle.exists_strandChart (hT : IsSurfaceTangle F Qin Qout T) {p : R3}
    (hp : p ∈ Prod.fst '' T.points) (hend : p ∉ T.ends) (hpF : p ∈ thickening F) :
    ∃ ψ, IsChartIn (thickening F) ψ ∧ ψ 0 = p ∧ ShowsPicture ψ (twistedStrand 0) T ∧
      Disjoint T.ends (ψ '' standardBall) := by
  obtain ⟨c, f, hc, hf, rfl, hi, ⟨δ₀, hδ₀, hsub⟩, hU⟩ := hT.exists_strand hp hend
  obtain ⟨P, hP⟩ := exists_det_pos hi
  have hψ := contDiff_curveTube hc (contDiff_const (c := P)) hf
  have hax : ∀ s, curveTube c (fun _ => P) f (axisStrand s) = c s := fun s => by
    simp [curveTube, axisStrand]
  have hz : axisStrand 0 = 0 := by
    ext k; fin_cases k <;> simp [axisStrand]
  have h0 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (curveTube c (fun _ => P) f) 0 := by
    have e : (fun k : Fin 3 => fderiv ℝ (curveTube c (fun _ => P) f) (axisStrand 0)
        (EuclideanSpace.single k (1 : ℝ))) = ![deriv c 0, P, f 0] := by
      funext k
      rw [fderiv_curveTube (hc.differentiable (by simp)) (differentiable_const P)
        (hf.differentiable (by simp))]
      fin_cases k <;> simp
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, ← hz, e]
    exact hP
  have hinj : Injective (fderiv ℝ (curveTube c (fun _ => P) f) 0) := by
    rw [← mfderiv_eq_fderiv]
    exact injective_mfderiv_of_preservesAt h0
  obtain ⟨V, hV, hVi⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt
    (hψ.contDiffAt.hasStrictFDerivAt (by simp)) hinj
  have hcont : Continuous axisStrand :=
    (Knot.BallCurve.contDiff_vec contDiff_id contDiff_const contDiff_const).continuous
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (axisStrand 0) by rwa [hz]))
  obtain ⟨U, hU, hUq⟩ := hU η hη
  have hfin : IsClosed T.ends := ((finite_range _).union (finite_range _)).isClosed
  have h00 : curveTube c (fun _ => P) f 0 = c 0 := by rw [← hz, hax]
  obtain ⟨l₀, hl₀, hl⟩ := exists_isChartIn_of_preservesAt hψ h0
    (Filter.inter_mem (Filter.inter_mem (show U ∈ 𝓝 (curveTube c (fun _ => P) f 0) by rwa [h00])
      (hfin.isOpen_compl.mem_nhds (by rwa [h00])))
      ((isOpen_thickening F).mem_nhds (by rwa [h00]))) hV hVi
  set l := min l₀ (δ₀ / 4)
  have hl0 : 0 < l := lt_min hl₀ (by positivity)
  obtain ⟨hφ, hφV⟩ := hl l hl0 (min_le_left _ _)
  set ψ := fun v => curveTube c (fun _ => P) f (l • ballCompress 1 v)
  have hψx : ∀ x ∈ Icc (-3 : ℝ) 3, ψ (axisStrand x) = c (l * x) := fun x hx =>
    axisChart_axisStrand hx
  have hψd : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ v, fderiv ℝ ψ (axisStrand x) v =
      l • (v 0 • deriv c (l * x) + v 1 • P + v 2 • f (l * x)) := fun x hx v =>
    fderiv_axisChart hc contDiff_const hf hx v
  have hline : (fun t : ℝ => (!₂[t, 0, 0] : R3)) = axisStrand :=
    funext fun t => AxisStrands.toLp_eq_vec t 0 0
  have hframe : twistFrame 0 = fun _ => vertical := by
    funext t
    simp [twistFrame, vertical]
  have hψ1 : ∀ x ∈ Icc (-3 : ℝ) 3, fderiv ℝ ψ (axisStrand x) (deriv axisStrand x) =
      l • deriv c (l * x) := fun x hx => by
    simp [hψd x hx, Writhe.deriv_axisStrand]
  have hψ3 : ∀ x ∈ Icc (-3 : ℝ) 3, fderiv ℝ ψ (axisStrand x) vertical = l • f (l * x) :=
    fun x hx => by
      simp [hψd x hx, vertical]
  refine ⟨ψ, ⟨hφ.1, hφ.2.trans inter_subset_right⟩, ?_, ?_, ?_⟩
  · rw [← hz, hψx 0 (by simp), mul_zero]
  · rw [ShowsPicture, twistedStrand, hline, hframe]
    ext q
    constructor
    · rintro ⟨hq, v, hv, hqv⟩
      obtain ⟨t, ht, a, e, b, ha, he, rfl⟩ := hUq q hq (hqv ▸ (hφ.2 ⟨v, hv, rfl⟩).1.1)
      have h1 := hVi (hφV v) (hηV (show t ∈ Metric.ball 0 η by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact ht)) (hqv.trans (hax t).symm)
      have hx : t / l ∈ Icc (-3 : ℝ) 3 := by
        have h2 := congrArg (fun w : R3 => w 0) h1
        rw [ballCompress_of_mem_standardBall one_pos hv] at h2
        have h3 : t = l * v 0 := by simpa [axisStrand] using h2.symm
        rw [h3, mul_div_cancel_left₀ _ hl0.ne']
        exact abs_le.1 (hv 0)
      have hlx : l * (t / l) = t := mul_div_cancel₀ t hl0.ne'
      refine ⟨(axisStrand (t / l), (a / l) • deriv axisStrand (t / l),
        (e / l) • vertical + (b / l) • deriv axisStrand (t / l)),
        ⟨⟨t / l, mem_univ _, _, _, _, div_pos ha hl0, div_pos he hl0, rfl⟩,
          (Writhe.axisStrand_mem_iff _).2 hx⟩, ?_⟩
      refine Prod.ext ((hψx _ hx).trans (by rw [hlx])) (Prod.ext ?_ ?_)
      · simp only [map_smul, hψ1 _ hx, smul_smul, div_mul_cancel₀ _ hl0.ne', hlx]
      · simp only [map_add, map_smul, hψ1 _ hx, hψ3 _ hx, smul_smul, div_mul_cancel₀ _ hl0.ne', hlx]
    · rintro ⟨_, ⟨⟨x, -, a, e, b, ha, he, rfl⟩, hpb⟩, rfl⟩
      have hx := (Writhe.axisStrand_mem_iff x).1 hpb
      refine ⟨hsub ⟨l * x, ?_, a * l, e * l, b * l, mul_pos ha hl0, mul_pos he hl0, ?_⟩,
        mem_image_of_mem _ hpb⟩
      · have h4 : |l * x| < δ₀ := by
          rw [abs_mul, abs_of_pos hl0]
          nlinarith [abs_le.2 hx, abs_nonneg x, min_le_right l₀ (δ₀ / 4)]
        exact abs_lt.1 h4
      · refine Prod.ext (hψx x hx) (Prod.ext ?_ ?_)
        · simp only [map_smul, hψ1 _ hx, smul_smul]
        · simp only [map_add, map_smul, hψ1 _ hx, hψ3 _ hx, smul_smul]
  · exact disjoint_left.2 fun x hx hx' => (hφ.2 hx').1.2 hx

end Homfly
