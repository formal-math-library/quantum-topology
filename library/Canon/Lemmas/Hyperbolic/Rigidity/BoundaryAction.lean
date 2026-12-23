/-
The action of the isometries of the upper half-space on its boundary.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryFilter
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The boundary action of the isometries of hyperbolic space

An isometry of `Uⁿ⁺¹` fixing `∞` is a similarity; any other one is a similarity after the
inversion after a horizontal translation. Hence every isometry extends to `ℝⁿ ∪ {∞}`.

* `Hyperbolic.HalfSpaceModel.exists_eq_similarity_or_inversion`: the normal form.
* `Hyperbolic.HalfSpaceModel.boundaryMap`: the action on the boundary, a continuous action.
* `Hyperbolic.HalfSpaceModel.eq_of_boundaryMap_eq`: it determines the isometry.
-/

open Filter Topology Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The numerator of the hyperbolic cosine of the distance to `y` is asymptotic to `|y|²`. -/
theorem tendsto_cosh_dist_mul_div {α : Type*} {l : Filter α} {y : α → HalfSpaceModel n}
    (hy : Tendsto (fun t => ‖(y t).1‖) l atTop) (x : HalfSpaceModel n) :
    Tendsto (fun t => cosh (dist x (y t)) * (2 * x.height * (y t).height) / ‖(y t).1‖ ^ 2) l
      (𝓝 1) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := ‖x.1‖ ^ 2 + 4 * ‖x.1‖)).div_atTop hy))
  filter_upwards [hy.eventually_ge_atTop 1] with t ht
  have hY := norm_coe_pos (y t)
  have hx := height_pos' x
  have hyt := height_pos' (y t)
  have h1 : cosh (dist x (y t)) * (2 * x.height * (y t).height) =
      ‖x.1 - (y t).1‖ ^ 2 + 2 * x.height * (y t).height := by
    rw [cosh_dist]
    field_simp
    ring
  have h2 := abs_norm_sub_norm_le x.1 (y t).1
  rw [abs_le] at h2
  have h3 := norm_sub_le x.1 (y t).1
  have hxh : x.height ≤ ‖x.1‖ := rad_zero x ▸ height_le_rad 0 x
  have hyh : (y t).height ≤ ‖(y t).1‖ := rad_zero (y t) ▸ height_le_rad 0 (y t)
  rw [h1, Real.norm_eq_abs, div_sub_one (pow_pos hY 2).ne', abs_div, abs_of_pos (pow_pos hY 2),
    div_le_div_iff₀ (pow_pos hY 2) hY, abs_sub_comm, abs_sub_comm]
  have hsq : ‖x.1 - (y t).1‖ ^ 2 ≤ (‖x.1‖ + ‖(y t).1‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hsq' : (‖x.1‖ - ‖(y t).1‖) ^ 2 ≤ ‖x.1 - (y t).1‖ ^ 2 := sq_le_sq' (by linarith) h2.2
  have key : |‖x.1 - (y t).1‖ ^ 2 + 2 * x.height * (y t).height - ‖(y t).1‖ ^ 2| ≤
      ‖x.1‖ ^ 2 + 4 * (‖x.1‖ * ‖(y t).1‖) := by
    have h4 : x.height * (y t).height ≤ ‖x.1‖ * ‖(y t).1‖ :=
      mul_le_mul hxh hyh hyt.le (norm_nonneg _)
    have h5 : 0 ≤ x.height * (y t).height := (mul_pos hx hyt).le
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg x.1, mul_nonneg (norm_nonneg x.1) hY.le]
  nlinarith [mul_le_mul_of_nonneg_right key hY.le, sq_nonneg ‖x.1‖, mul_nonneg (sq_nonneg ‖x.1‖)
    (sub_nonneg.2 ht)]

/-- Along a sequence tending to `∞` the hyperbolic cosines of the distances to two points are in
the inverse ratio of their heights. -/
theorem tendsto_cosh_dist_div {α : Type*} {l : Filter α} {y : α → HalfSpaceModel n}
    (hy : Tendsto (fun t => ‖(y t).1‖) l atTop) (x x' : HalfSpaceModel n) :
    Tendsto (fun t => cosh (dist x (y t)) / cosh (dist x' (y t))) l
      (𝓝 (x'.height / x.height)) := by
  have h := ((tendsto_cosh_dist_mul_div hy x).div (tendsto_cosh_dist_mul_div hy x')
    one_ne_zero).mul_const (x'.height / x.height)
  rw [div_one, one_mul] at h
  refine h.congr fun t => ?_
  have := norm_coe_pos (y t)
  have := height_pos' x
  have := height_pos' x'
  have := height_pos' (y t)
  have := cosh_pos (dist x' (y t))
  simp only [Pi.div_apply]
  field_simp

/-- An isometry that keeps some sequence tending to `∞` tending to `∞` multiplies all heights by
one factor. -/
theorem height_apply_mul (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) {α : Type*} {l : Filter α}
    [l.NeBot] {y : α → HalfSpaceModel n} (hy : Tendsto y l (boundaryNhds OnePoint.infty))
    (hgy : Tendsto (fun t => g (y t)) l (boundaryNhds OnePoint.infty))
    (x x' : HalfSpaceModel n) : (g x).height * x'.height = (g x').height * x.height := by
  have h1 := tendsto_cosh_dist_div (tendsto_boundaryNhds_infty.1 hy) x x'
  have h2 := tendsto_cosh_dist_div (tendsto_boundaryNhds_infty.1 hgy) (g x) (g x')
  simp only [g.isometry.dist_eq] at h2
  have h := tendsto_nhds_unique h1 h2
  rw [div_eq_div_iff (height_pos' x).ne' (height_pos' (g x)).ne'] at h
  linarith

/-- An isometry that keeps some sequence tending to `∞` tending to `∞` is a similarity. -/
theorem exists_eq_similarity_of_tendsto (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) {α : Type*}
    {l : Filter α} [l.NeBot] {y : α → HalfSpaceModel n}
    (hy : Tendsto y l (boundaryNhds OnePoint.infty))
    (hgy : Tendsto (fun t => g (y t)) l (boundaryNhds OnePoint.infty)) :
    ∃ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
        (b : EuclideanSpace ℝ (Fin n)), g = similarity s hs L b := by
  set e : HalfSpaceModel n := mk' 0 1 one_pos with he
  set c := (g e).height with hc
  set b := horiz (g e) with hb
  have hc0 : 0 < c := height_pos' _
  have hh : ∀ x, (g x).height = c * x.height := fun x => by
    have := height_apply_mul g hy hgy x e
    rwa [he, height_mk', mul_one] at this
  have hd : ∀ x x', ‖horiz (g x) - horiz (g x')‖ = c * ‖horiz x - horiz x'‖ := fun x x' => by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc0.le (norm_nonneg _))).1 ?_
    have h := congrArg cosh (g.isometry.dist_eq x x')
    rw [cosh_dist_horiz, cosh_dist_horiz, hh, hh] at h
    have := height_pos' x
    have := height_pos' x'
    field_simp at h
    linarith
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun a => c⁻¹ •
      (horiz (g (mk' a 1 one_pos)) - b) with hT
  have hT0 : T 0 = 0 := by simp [hT, hb, he]
  have hTd : Isometry T := Isometry.of_dist_eq fun a a' => by
    simp only [hT, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
      norm_of_nonneg hc0.le, hd, horiz_mk']
    rw [inv_mul_cancel_left₀ hc0.ne']
  have hTs : Function.Surjective T := fun a => by
    set x := g.symm (mk' (c • a + b) c hc0)
    have hx : g x = mk' (c • a + b) c hc0 := g.apply_symm_apply _
    have h1 : x.height = 1 := by
      have := hh x
      rw [hx, height_mk'] at this
      exact (mul_left_cancel₀ hc0.ne' (this.symm.trans (mul_one c).symm))
    have h2 : mk' (horiz x) 1 one_pos = x := ext_horiz (horiz_mk' _ _ _) (by simp [h1])
    refine ⟨horiz x, ?_⟩
    simp only [hT, h2, hx, horiz_mk', add_sub_cancel_right, inv_smul_smul₀ hc0.ne']
  refine ⟨c, hc0, (IsometryEquiv.mk (Equiv.ofBijective T ⟨hTd.injective, hTs⟩)
    hTd).toRealLinearIsometryEquivOfMapZero hT0, b, IsometryEquiv.ext fun x => ext_horiz ?_ ?_⟩
  · rw [horiz_similarity]
    have h2 : horiz (g (mk' (horiz x) 1 one_pos)) = horiz (g x) :=
      sub_eq_zero.1 (norm_eq_zero.1 (by rw [hd, horiz_mk', sub_self, norm_zero, mul_zero]))
    change horiz (g x) = c • T (horiz x) + b
    simp only [hT, h2, smul_inv_smul₀ hc0.ne', sub_add_cancel]
  · rw [height_similarity, hh]

/-- An isometry is a similarity, or sends a sequence tending to `∞` to a boundary point of `ℝⁿ`;
then it is the translation after the inversion after a similarity. -/
theorem exists_eq_similarity_or_trans_inversion (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    (∃ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
        (b : EuclideanSpace ℝ (Fin n)), g = similarity s hs L b) ∨
      ∃ (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) (hs : 0 < s)
          (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
          (b : EuclideanSpace ℝ (Fin n)),
        g = ((similarity s hs L b).trans inversion).trans (horizTranslation a) := by
  set o : ℕ → HalfSpaceModel n := fun k => mk' 0 ((k : ℝ) + 1) (by positivity) with ho
  have hon : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖(o k).1‖ := fun k => by
    simpa [ho, rad_zero] using height_le_rad 0 (o k)
  have hoi : ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun k => o (φ k)) atTop (boundaryNhds OnePoint.infty) := fun φ hφ =>
    tendsto_boundaryNhds_infty.2 <| tendsto_atTop_mono (fun k => by
      have := hon (φ k)
      have := (Nat.cast_le (α := ℝ)).2 (hφ.id_le k)
      simp only [id] at *
      linarith) tendsto_natCast_atTop_atTop
  by_cases hb : Bornology.IsBounded (Set.range fun k => (g (o k)).1)
  · right
    obtain ⟨p, -, φ, hφ, hp⟩ := tendsto_subseq_of_bounded hb fun k => Set.mem_range_self k
    set a : (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 fun i : Fin n => p i.castSucc with ha
    have hlim : Tendsto (fun k => (g (o (φ k))).height) atTop (𝓝 (p (Fin.last n))) :=
      ((EuclideanSpace.proj (Fin.last n)).continuous.tendsto p).comp hp
    have hp0 : p (Fin.last n) = 0 := by
      refine le_antisymm (le_of_not_gt fun hpos => ?_)
        (ge_of_tendsto' hlim fun k => (height_pos' _).le)
      set e : HalfSpaceModel n := mk' 0 1 one_pos with he
      have hge := height_pos' (g e)
      have h1 : Tendsto (fun k => cosh (dist (g e) (g (o (φ k))))) atTop
          (𝓝 (1 + ‖(g e).1 - p‖ ^ 2 / (2 * (g e).height * p (Fin.last n)))) := by
        simp only [cosh_dist]
        exact tendsto_const_nhds.add (((tendsto_const_nhds.sub hp).norm.pow 2).div
          (tendsto_const_nhds.mul hlim) (by positivity))
      refine not_tendsto_nhds_of_tendsto_atTop ?_ _ h1
      refine tendsto_atTop_mono' _ ?_ ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const
        (by norm_num : (0 : ℝ) < 8))
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (1 : ℝ) ≤ φ k := by
        exact_mod_cast hk.trans (hφ.id_le k)
      have hkk : (k : ℝ) ≤ φ k := Nat.cast_le.2 (hφ.id_le k)
      rw [g.isometry.dist_eq, cosh_dist_horiz]
      simp only [ho, he, horiz_mk', height_mk', sub_self, norm_zero]
      have h3 : (φ k : ℝ) / 8 ≤
          1 + (0 ^ 2 + (1 - ((φ k : ℝ) + 1)) ^ 2) / (2 * 1 * ((φ k : ℝ) + 1)) := by
        rw [add_div', div_le_div_iff₀ (by norm_num) (by positivity)]
        · nlinarith
        · positivity
      linarith
    have hlim2 : Tendsto (fun k => g (o (φ k))) atTop
        (boundaryNhds (a : OnePoint (EuclideanSpace ℝ (Fin n)))) := by
      refine tendsto_boundaryNhds_coe.2 ⟨?_, hp0 ▸ hlim⟩
      exact (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin n =>
        (EuclideanSpace.proj i.castSucc).continuous)).tendsto p).comp hp
    set h := (g.trans (horizTranslation (-a))).trans inversion with hh
    have hhy : Tendsto (fun k => h (o (φ k))) atTop (boundaryNhds OnePoint.infty) := by
      refine tendsto_boundaryNhds_infty.2 ?_
      have h0 : Tendsto (fun k => rad a (g (o (φ k)))) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => rad_pos _ _⟩
        obtain ⟨u1, u2⟩ := tendsto_boundaryNhds_coe.1 hlim2
        have := ((u1.sub_const a).norm.pow 2).add (u2.pow 2)
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, ← rad_sq] at this
        simpa [sqrt_sq (rad_pos _ _).le] using this.sqrt
      refine (tendsto_inv_nhdsGT_zero.comp h0).congr fun k => ?_
      simp only [hh, IsometryEquiv.trans_apply, norm_inversion, Function.comp_apply]
      rw [← rad_zero, rad_horizTranslation, sub_neg_eq_add, zero_add]
    obtain ⟨s, hs, L, b, hg⟩ := exists_eq_similarity_of_tendsto h (hoi φ hφ) hhy
    refine ⟨a, s, hs, L, b, ?_⟩
    rw [← hg, hh]
    refine IsometryEquiv.ext fun x => ?_
    simp only [IsometryEquiv.trans_apply]
    rw [show inversion (inversion (horizTranslation (-a) (g x))) = horizTranslation (-a) (g x)
      from inversion.symm_apply_apply _]
    exact (ext_horiz (by simp [horiz_horizTranslation]) (by simp [height_horizTranslation])).symm
  · left
    have hun : ∀ R : ℝ, ∀ N : ℕ, ∃ k, N ≤ k ∧ R < ‖(g (o k)).1‖ := by
      intro R N
      by_contra hc
      push Not at hc
      refine hb ((Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))).2
        ⟨max R (∑ k ∈ Finset.range N, ‖(g (o k)).1‖), ?_⟩)
      rintro _ ⟨k, rfl⟩
      rw [mem_closedBall_zero_iff]
      rcases le_or_gt N k with hk | hk
      · exact (hc k hk).trans (le_max_left _ _)
      · exact (Finset.single_le_sum (f := fun k => ‖(g (o k)).1‖) (fun i _ => norm_nonneg _)
          (Finset.mem_range.2 hk)).trans (le_max_right _ _)
    obtain ⟨φ, hφ, hφ'⟩ := Filter.extraction_forall_of_frequently
      (P := fun (j k : ℕ) => (j : ℝ) < ‖(g (o k)).1‖) fun j =>
      Filter.frequently_atTop.2 fun N => (hun j N).imp fun k hk => ⟨hk.1, hk.2⟩
    exact exists_eq_similarity_of_tendsto g (hoi φ hφ)
      (tendsto_boundaryNhds_infty.2
        (tendsto_atTop_mono (fun k => (hφ' k).le) tendsto_natCast_atTop_atTop))

/-- **Normal form of an isometry**: a similarity, or a similarity after the inversion after a
horizontal translation. -/
theorem exists_eq_similarity_or_inversion (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    (∃ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
        (b : EuclideanSpace ℝ (Fin n)), g = similarity s hs L b) ∨
      ∃ (q : EuclideanSpace ℝ (Fin n)) (s : ℝ) (hs : 0 < s)
          (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
          (b : EuclideanSpace ℝ (Fin n)),
        g = ((horizTranslation (-q)).trans inversion).trans (similarity s hs L b) := by
  rcases exists_eq_similarity_or_trans_inversion g.symm with
    ⟨s, hs, L, b, h⟩ | ⟨a, s, hs, L, b, h⟩
  · refine .inl ⟨s⁻¹, inv_pos.2 hs, L.symm, -(s⁻¹ • L.symm b), ?_⟩
    rw [← similarity_symm s hs, ← h, IsometryEquiv.symm_symm]
  · refine .inr ⟨a, s⁻¹, inv_pos.2 hs, L.symm, -(s⁻¹ • L.symm b), ?_⟩
    rw [← similarity_symm s hs]
    refine IsometryEquiv.ext fun x => ?_
    apply g.symm.injective
    rw [g.symm_apply_apply, h]
    simp only [IsometryEquiv.trans_apply, IsometryEquiv.apply_symm_apply]
    rw [show inversion (inversion (horizTranslation (-a) x)) = horizTranslation (-a) x
      from inversion.symm_apply_apply _]
    exact ext_horiz (by simp [horiz_horizTranslation]) (by simp [height_horizTranslation])

/-- The horizontal coordinate tends to the boundary point. -/
theorem tendsto_horiz_boundaryNhds (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto horiz (boundaryNhds (a : OnePoint (EuclideanSpace ℝ (Fin n)))) (𝓝 a) :=
  (tendsto_boundaryNhds_coe.1 tendsto_id).1

/-- The height tends to zero at a boundary point of `ℝⁿ`. -/
theorem tendsto_height_boundaryNhds (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto height (boundaryNhds (a : OnePoint (EuclideanSpace ℝ (Fin n)))) (𝓝 0) :=
  (tendsto_boundaryNhds_coe.1 tendsto_id).2

/-- A similarity at a boundary point of `ℝⁿ`. -/
theorem tendsto_similarity_coe (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
    (b a : EuclideanSpace ℝ (Fin n)) :
    Tendsto (similarity s hs L b) (boundaryNhds (a : OnePoint (EuclideanSpace ℝ (Fin n))))
      (boundaryNhds ((s • L a + b : EuclideanSpace ℝ (Fin n)) : OnePoint
          (EuclideanSpace ℝ (Fin n)))) := by
  refine tendsto_boundaryNhds_coe.2 ⟨?_, ?_⟩
  · simp only [horiz_similarity]
    exact (((L.continuous.tendsto a).comp (tendsto_horiz_boundaryNhds a)).const_smul s).add_const b
  · simp only [height_similarity]
    simpa using (tendsto_height_boundaryNhds a).const_mul s

/-- A similarity fixes `∞`. -/
theorem tendsto_similarity_infty (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n))
    :
    Tendsto (similarity s hs L b) (boundaryNhds OnePoint.infty)
      (boundaryNhds OnePoint.infty) := by
  refine tendsto_boundaryNhds_infty.2 (tendsto_atTop_mono (fun x => ?_)
    (tendsto_atTop_add_const_right _ (-‖b‖)
      ((tendsto_boundaryNhds_infty.1 tendsto_id).const_mul_atTop hs)))
  have h := abs_rad_sub_rad_le b 0 (similarity s hs L b x)
  rw [sub_zero, rad_zero, rad_similarity, abs_le] at h
  simp only [id]
  linarith [h.2]

/-- The inversion at a boundary point other than the centre and `∞`. -/
theorem tendsto_inversion_coe {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    Tendsto (inversion (n := n)) (boundaryNhds (a : OnePoint (EuclideanSpace ℝ (Fin n))))
      (boundaryNhds (((‖a‖ ^ 2)⁻¹ • a : EuclideanSpace ℝ (Fin n)) : OnePoint
          (EuclideanSpace ℝ (Fin n)))) := by
  have hn : Tendsto (fun x : HalfSpaceModel n => (‖x.1‖ ^ 2)⁻¹)
      (boundaryNhds (a : OnePoint (EuclideanSpace ℝ (Fin n))))
      (𝓝 (‖a‖ ^ 2)⁻¹) := by
    refine Tendsto.inv₀ ?_ (pow_ne_zero 2 (norm_ne_zero_iff.2 ha))
    have := ((tendsto_horiz_boundaryNhds a).norm.pow 2).add
      ((tendsto_height_boundaryNhds a).pow 2)
    simpa [← rad_zero, rad_sq] using this
  refine tendsto_boundaryNhds_coe.2 ⟨?_, ?_⟩
  · simp only [horiz_inversion]
    exact hn.smul (tendsto_horiz_boundaryNhds a)
  · simp only [height_inversion, div_eq_mul_inv]
    simpa using (tendsto_height_boundaryNhds a).mul hn

/-- The inversion takes its centre to `∞`. -/
theorem tendsto_inversion_zero :
    Tendsto (inversion (n := n)) (boundaryNhds ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint
        (EuclideanSpace ℝ (Fin n))))
      (boundaryNhds OnePoint.infty) := by
  refine tendsto_boundaryNhds_infty.2 ?_
  simp only [norm_inversion]
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
    ⟨?_, .of_forall fun x => norm_coe_pos x⟩)
  refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) (by
    simpa using (tendsto_horiz_boundaryNhds (0 : EuclideanSpace ℝ (Fin n))).norm.add
      (tendsto_height_boundaryNhds (0 : EuclideanSpace ℝ (Fin n))))
  have h := rad_sq 0 x
  rw [rad_zero, sub_zero] at h
  nlinarith [norm_nonneg (horiz x), height_pos' x, norm_nonneg x.1]

/-- The inversion takes `∞` to its centre. -/
theorem tendsto_inversion_infty :
    Tendsto (inversion (n := n)) (boundaryNhds OnePoint.infty)
      (boundaryNhds ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)))) := by
  have h : Tendsto (fun x : HalfSpaceModel n => ‖(inversion x).1‖) (boundaryNhds OnePoint.infty)
      (𝓝 0) := by
    simp only [norm_inversion]
    exact tendsto_inv_atTop_zero.comp (tendsto_boundaryNhds_infty.1 tendsto_id)
  refine tendsto_boundaryNhds_coe.2
    ⟨squeeze_zero_norm (fun x => ?_) h, squeeze_zero (fun x => (height_pos' _).le) (fun x => ?_) h⟩
  · simpa [rad_zero] using norm_horiz_sub_le_rad 0 (inversion x)
  · simpa [rad_zero] using height_le_rad 0 (inversion x)

/-- Every isometry has a limit at every boundary point. -/
theorem exists_tendsto_boundaryNhds (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    ∃ η : OnePoint (EuclideanSpace ℝ (Fin n)), Tendsto g (boundaryNhds ξ) (boundaryNhds η) := by
  have hsim : ∀ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n))
      (ξ : OnePoint (EuclideanSpace ℝ (Fin n))),
      ∃ η : OnePoint (EuclideanSpace ℝ (Fin n)), Tendsto (similarity s hs L b) (boundaryNhds ξ)
          (boundaryNhds η) := by
    intro s hs L b ξ
    induction ξ using OnePoint.rec with
    | infty => exact ⟨_, tendsto_similarity_infty s hs L b⟩
    | coe a => exact ⟨_, tendsto_similarity_coe s hs L b a⟩
  rcases exists_eq_similarity_or_inversion g with ⟨s, hs, L, b, rfl⟩ | ⟨q, s, hs, L, b, rfl⟩
  · exact hsim s hs L b ξ
  · obtain ⟨η, hη⟩ := hsim 1 one_pos (.refl ℝ _) (-q) ξ
    obtain ⟨ζ, hζ⟩ : ∃ ζ : OnePoint (EuclideanSpace ℝ (Fin n)),
        Tendsto (inversion (n := n)) (boundaryNhds η) (boundaryNhds ζ) := by
      induction η using OnePoint.rec with
      | infty => exact ⟨_, tendsto_inversion_infty⟩
      | coe a =>
        rcases eq_or_ne a 0 with rfl | ha
        · exact ⟨_, tendsto_inversion_zero⟩
        · exact ⟨_, tendsto_inversion_coe ha⟩
    obtain ⟨ω, hω⟩ := hsim s hs L b ζ
    rw [← horizTranslation_eq_similarity] at hη
    exact ⟨ω, hω.comp (hζ.comp hη)⟩

/-- The action of an isometry of the upper half-space on the boundary `ℝⁿ ∪ {∞}`. -/
def boundaryMap (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) : OnePoint (EuclideanSpace ℝ (Fin n)) :=
  (exists_tendsto_boundaryNhds g ξ).choose

/-- The defining property of the boundary action. -/
theorem tendsto_boundaryMap (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    Tendsto g (boundaryNhds ξ) (boundaryNhds (boundaryMap g ξ)) :=
  (exists_tendsto_boundaryNhds g ξ).choose_spec

/-- The boundary action is computed along any family of points tending to the boundary point. -/
theorem boundaryMap_eq_of_tendsto (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) {α : Type*}
    {l : Filter α} [l.NeBot] {y : α → HalfSpaceModel n} {ξ η : OnePoint (EuclideanSpace ℝ (Fin n))}
    (hy : Tendsto y l (boundaryNhds ξ)) (hgy : Tendsto (fun t => g (y t)) l (boundaryNhds η)) :
    boundaryMap g ξ = η :=
  eq_of_tendsto_boundaryNhds ((tendsto_boundaryMap g ξ).comp hy) hgy

/-- The boundary action is the limit. -/
theorem boundaryMap_eq (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    {ξ η : OnePoint (EuclideanSpace ℝ (Fin n))}
    (h : Tendsto g (boundaryNhds ξ) (boundaryNhds η)) : boundaryMap g ξ = η :=
  boundaryMap_eq_of_tendsto g tendsto_id h

/-- The boundary action of a composition. -/
@[simp] theorem boundaryMap_trans (g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    boundaryMap (g.trans h) ξ = boundaryMap h (boundaryMap g ξ) :=
  boundaryMap_eq _ ((tendsto_boundaryMap h _).comp (tendsto_boundaryMap g ξ))

/-- The identity acts trivially on the boundary. -/
@[simp] theorem boundaryMap_one (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    boundaryMap (1 : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ξ = ξ :=
  boundaryMap_eq _ tendsto_id

/-- The boundary action of a product. -/
theorem boundaryMap_mul (g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    boundaryMap (g * h) ξ = boundaryMap g (boundaryMap h ξ) :=
  boundaryMap_trans h g ξ

/-- The boundary action of the inverse undoes that of the isometry. -/
@[simp] theorem boundaryMap_symm_apply (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) : boundaryMap g.symm (boundaryMap g ξ) = ξ := by
  rw [← boundaryMap_trans]
  exact boundaryMap_eq _ (tendsto_id.congr fun x => (g.symm_apply_apply x).symm)

/-- The boundary action is bijective. -/
theorem boundaryMap_bijective (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    Function.Bijective (boundaryMap g) :=
  ⟨Function.LeftInverse.injective (boundaryMap_symm_apply g), fun ξ => ⟨boundaryMap g.symm ξ, by
    simpa using boundaryMap_symm_apply g.symm ξ⟩⟩

/-- The boundary action of a similarity on `ℝⁿ`. -/
@[simp] theorem boundaryMap_similarity_coe (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
    (b a : EuclideanSpace ℝ (Fin n)) :
    boundaryMap (similarity s hs L b) (a : OnePoint (EuclideanSpace ℝ (Fin n))) =
        ((s • L a + b : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) :=
  boundaryMap_eq _ (tendsto_similarity_coe s hs L b a)

/-- A similarity fixes `∞`. -/
@[simp] theorem boundaryMap_similarity_infty (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n))
    :
    boundaryMap (similarity s hs L b) OnePoint.infty = OnePoint.infty :=
  boundaryMap_eq _ (tendsto_similarity_infty s hs L b)

/-- The boundary action of the inversion outside its centre. -/
theorem boundaryMap_inversion_coe {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    boundaryMap inversion (a : OnePoint (EuclideanSpace ℝ (Fin n))) =
        (((‖a‖ ^ 2)⁻¹ • a : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) :=
  boundaryMap_eq _ (tendsto_inversion_coe ha)

/-- The inversion takes its centre to `∞`. -/
@[simp] theorem boundaryMap_inversion_zero :
    boundaryMap inversion ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) =
        OnePoint.infty :=
  boundaryMap_eq _ tendsto_inversion_zero

/-- The inversion takes `∞` to its centre. -/
@[simp] theorem boundaryMap_inversion_infty :
    boundaryMap inversion (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin n))) =
        ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) :=
  boundaryMap_eq _ tendsto_inversion_infty

/-- The boundary action of a horizontal translation on `ℝⁿ`. -/
@[simp] theorem boundaryMap_horizTranslation_coe (q a : EuclideanSpace ℝ (Fin n)) :
    boundaryMap (horizTranslation q) (a : OnePoint (EuclideanSpace ℝ (Fin n))) =
        ((a + q : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) := by
  simp [horizTranslation_eq_similarity]

/-- A horizontal translation fixes `∞`. -/
@[simp] theorem boundaryMap_horizTranslation_infty (q : EuclideanSpace ℝ (Fin n)) :
    boundaryMap (horizTranslation q) OnePoint.infty = OnePoint.infty := by
  simp [horizTranslation_eq_similarity]

/-- An isometry whose boundary action fixes `∞` is a similarity. -/
theorem exists_eq_similarity_of_boundaryMap_infty {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (h : boundaryMap g OnePoint.infty = OnePoint.infty) :
    ∃ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
        (b : EuclideanSpace ℝ (Fin n)), g = similarity s hs L b :=
  exists_eq_similarity_of_tendsto g (y := id) tendsto_id (by
    have := tendsto_boundaryMap g OnePoint.infty
    rw [h] at this
    exact this)

/-- An isometry whose boundary action moves `∞` is a similarity after the inversion after a
translation. -/
theorem exists_eq_inversion_of_boundaryMap_infty {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (h : boundaryMap g OnePoint.infty ≠ OnePoint.infty) :
    ∃ (q : EuclideanSpace ℝ (Fin n)) (s : ℝ) (hs : 0 < s)
        (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)))
        (b : EuclideanSpace ℝ (Fin n)),
      g = ((horizTranslation (-q)).trans inversion).trans (similarity s hs L b) :=
  (exists_eq_similarity_or_inversion g).resolve_left
    fun ⟨s, hs, L, b, hg⟩ => h (by simp [hg])

/-- The boundary action is continuous. -/
theorem continuous_boundaryMap (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    Continuous (boundaryMap g) := by
  have hsim : ∀ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n)),
      Continuous (boundaryMap (similarity s hs L b)) := by
    intro s hs L b
    convert ((L.toHomeomorph.trans (Homeomorph.smulOfNeZero s hs.ne')).trans
      (Homeomorph.addRight b)).onePointCongr.continuous using 1
    funext ξ
    induction ξ using OnePoint.rec with
    | infty => exact boundaryMap_similarity_infty s hs L b
    | coe a => exact boundaryMap_similarity_coe s hs L b a
  have hinv : Continuous (boundaryMap (inversion (n := n))) := by
    refine continuous_iff_continuousAt.2 fun ξ => ?_
    induction ξ using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty', boundaryMap_inversion_infty, coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact]
      refine ((OnePoint.continuous_coe.tendsto (0 : EuclideanSpace ℝ (Fin n))).comp
        (squeeze_zero_norm (fun a => ?_) (tendsto_inv_atTop_zero.comp
          tendsto_norm_cobounded_atTop) : Tendsto (fun a : (EuclideanSpace ℝ (Fin n)) =>
              (‖a‖ ^ 2)⁻¹ • a) _ (𝓝 0))).congr'
        ?_
      · rw [norm_smul, norm_inv, norm_pow, norm_norm, Function.comp_apply]
        rcases eq_or_ne ‖a‖ 0 with h0 | h0
        · simp [h0]
        · exact le_of_eq (by field_simp)
      · filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with a ha
        simp [boundaryMap_inversion_coe (norm_pos_iff.1 ha)]
    | coe a =>
      rw [OnePoint.continuousAt_coe]
      rcases eq_or_ne a 0 with rfl | ha
      · rw [ContinuousAt, Function.comp_apply, boundaryMap_inversion_zero, ← pure_sup_nhdsNE,
          tendsto_sup]
        refine ⟨tendsto_pure_left.2 fun t ht => by simpa using mem_of_mem_nhds ht, ?_⟩
        have h1 : Tendsto (fun a : (EuclideanSpace ℝ (Fin n)) => (‖a‖ ^ 2)⁻¹ • a) (𝓝[≠] 0)
            (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) := by
          refine tendsto_norm_atTop_iff_cobounded.1 ((tendsto_inv_nhdsGT_zero.comp
            (tendsto_norm_nhdsNE_zero (E := (EuclideanSpace ℝ (Fin n))))).congr' ?_)
          filter_upwards [self_mem_nhdsWithin] with a ha
          have := norm_pos_iff.2 ha
          rw [Function.comp_apply, norm_smul, norm_inv, norm_pow, norm_norm]
          field_simp
        rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact,
          ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a ha
        exact (boundaryMap_inversion_coe ha).symm
      · refine ContinuousAt.congr (f := fun a : (EuclideanSpace ℝ (Fin n)) =>
          (((‖a‖ ^ 2)⁻¹ • a : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))))
          (OnePoint.continuous_coe.continuousAt.comp
            (((continuous_norm.pow 2).continuousAt.inv₀ (by simpa using ha)).smul
              continuousAt_id)) ?_
        filter_upwards [isOpen_ne.mem_nhds ha] with x hx
        exact (boundaryMap_inversion_coe hx).symm
  rcases exists_eq_similarity_or_inversion g with ⟨s, hs, L, b, rfl⟩ | ⟨q, s, hs, L, b, rfl⟩
  · exact hsim s hs L b
  · convert (hsim s hs L b).comp (hinv.comp (hsim 1 one_pos (.refl ℝ _) (-q))) using 1
    funext ξ
    simp [horizTranslation_eq_similarity]

/-- An isometry with trivial boundary action is the identity (in dimension at least two). -/
theorem eq_one_of_boundaryMap_eq_self (hn : n ≠ 0) {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (h : ∀ ξ, boundaryMap g ξ = ξ) : g = 1 := by
  obtain ⟨s, hs, L, b, rfl⟩ := exists_eq_similarity_of_boundaryMap_infty (h OnePoint.infty)
  have hfix : ∀ a : EuclideanSpace ℝ (Fin n), s • L a + b = a := fun a =>
    OnePoint.coe_injective ((boundaryMap_similarity_coe s hs L b a).symm.trans (h a))
  have hb : b = 0 := by simpa using hfix 0
  have hL : ∀ a : EuclideanSpace ℝ (Fin n), s • L a = a := fun a => by simpa [hb] using hfix a
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hs1 : s = 1 := by
    have := congrArg (‖·‖) (hL (EuclideanSpace.single 0 (1 : ℝ)))
    simpa [norm_smul, L.norm_map, abs_of_pos hs] using this
  refine IsometryEquiv.ext fun x => ext_horiz ?_ ?_
  · rw [horiz_similarity, hL, hb, add_zero]
    rfl
  · rw [height_similarity, hs1, one_mul]
    rfl

/-- In dimension at least two an isometry is determined by its boundary action. -/
theorem eq_of_boundaryMap_eq (hn : n ≠ 0) {g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (H : ∀ ξ, boundaryMap g ξ = boundaryMap h ξ) : g = h := by
  have := eq_one_of_boundaryMap_eq_self hn (g := h⁻¹ * g) fun ξ => by
    rw [boundaryMap_mul, H]
    exact boundaryMap_symm_apply h ξ
  exact (inv_mul_eq_one.1 this).symm

end Hyperbolic.HalfSpaceModel
