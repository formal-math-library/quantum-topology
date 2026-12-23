/-
Composites of lines are lines.
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Composite
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Line

/-!
# Composites of lines

Two products of the line with a slice make up a third one: the line consists of two open half lines
and a point between them, and each half line is a line.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsLine.isPositive_prod`: the slices of a line have the same
  orientation.
* `FurtherProofs.MonopoleKnot.Bordism.IsLine.exists_isComposite`: composites of lines are lines.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

/-- The line as the half line of the positive numbers. -/
private def ray (s : ℝ) : ℝ := Real.exp (Real.arsinh s)

private theorem hasDerivAt_ray (s : ℝ) : HasDerivAt ray (ray s * (√(1 + s ^ 2))⁻¹) s :=
  (Real.hasDerivAt_arsinh s).exp

private theorem ray_pos (s : ℝ) : 0 < ray s := Real.exp_pos _

private theorem contDiff_ray : ContDiff ℝ ∞ ray := Real.contDiff_arsinh.exp

private theorem range_ray : range ray = Ioi 0 := by
  rw [show ray = Real.exp ∘ Real.arsinh from rfl, range_comp, Real.arsinh_surjective.range_eq,
    image_univ, Real.range_exp]

/-- The ends of the half lines are the two sides of zero. -/
private theorem ray_neg_one_div {t : ℝ} (ht : 0 < t) : ray (-(1 / t)) = t / (1 + √(1 + t ^ 2)) := by
  have h1 : √(1 + (1 / t) ^ 2) = √(1 + t ^ 2) / t := by
    rw [show 1 + (1 / t) ^ 2 = (1 + t ^ 2) / t ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity)
  rw [ray, Real.exp_arsinh, neg_sq, h1]
  field_simp
  linear_combination h2

private theorem isLocalDiffeomorphAt_neck :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => t / (1 + √(1 + t ^ 2))) 0 := by
  have h1 (t : ℝ) : ContDiffAt ℝ ∞ (fun t : ℝ => 1 + √(1 + t ^ 2)) t :=
    contDiffAt_const.add ((contDiffAt_const.add (contDiffAt_id.pow 2)).sqrt
      (by positivity : 1 + id t ^ 2 ≠ 0))
  have h2 := (hasDerivAt_id' (0 : ℝ)).fun_div ((h1 0).differentiableAt (by simp)).hasDerivAt
    (by positivity)
  norm_num at h2
  exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun t => contDiffAt_id.div (h1 t) (by positivity)) h2.hasFDerivAt
    ⟨fun a b h => by simpa using h, fun b => ⟨2 * b, by simp; ring⟩⟩

/-- The line whose ends are those of the two half lines. -/
private def whole (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((s + 1) / 2)) * -ray (-s) +
    Real.smoothTransition ((s + 1) / 2) * ray s

private theorem contDiff_whole : ContDiff ℝ ∞ whole := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition ((s + 1) / 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  exact ((contDiff_const.sub h1).mul (contDiff_ray.comp contDiff_neg).neg).add
    (h1.mul contDiff_ray)

private theorem deriv_whole_pos (s : ℝ) : 0 < deriv whole s := by
  set χ : ℝ → ℝ := fun s => Real.smoothTransition ((s + 1) / 2)
  have h1 : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have h2 := (h1.differentiable (by simp) s).hasDerivAt
  have h3 : 0 ≤ deriv χ s :=
    Monotone.deriv_nonneg fun s t h => Real.smoothTransition.monotone (by gcongr)
  have h4 : 0 ≤ χ s := Real.smoothTransition.nonneg _
  have h5 : χ s ≤ 1 := Real.smoothTransition.le_one _
  have h6 := ((hasDerivAt_ray (-s)).comp s (hasDerivAt_neg s)).fun_neg
  have h7 := ((h2.const_sub 1).fun_mul h6).fun_add (h2.fun_mul (hasDerivAt_ray s))
  refine h7.deriv.ge.trans_lt' ?_
  have h8 := mul_nonneg h3 (add_pos (ray_pos s) (ray_pos (-s))).le
  have h9 : 0 < ray (-s) * (√(1 + (-s) ^ 2))⁻¹ := mul_pos (ray_pos _) (by positivity)
  have h10 : 0 < ray s * (√(1 + s ^ 2))⁻¹ := mul_pos (ray_pos _) (by positivity)
  simp only [Function.comp_apply]
  rcases h4.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h5) h9.le, mul_pos h h10]

private theorem whole_of_lt {s : ℝ} (hs : s < -1) : whole s = -ray (-s) := by
  rw [whole, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem whole_of_gt {s : ℝ} (hs : 1 < s) : whole s = ray s := by
  rw [whole, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem range_whole : range whole = univ := by
  have h1 (s : ℝ) : s ≤ ray s := by
    rw [ray, Real.exp_arsinh]
    linarith [Real.sqrt_nonneg (1 + s ^ 2)]
  refine (contDiff_whole.continuous.surjective (tendsto_atTop_mono' _ ?_ tendsto_id)
    (tendsto_atBot_mono' _ ?_ tendsto_id)).range_eq
  · filter_upwards [eventually_gt_atTop 1] with s hs using (h1 s).trans_eq (whole_of_gt hs).symm
  · filter_upwards [eventually_lt_atBot (-1)] with s hs
    rw [whole_of_lt hs, id, neg_le]
    exact h1 _

/-- Changes of the time on a cylinder keep the orientation. -/
theorem exists_isPositive_prodMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [Nonempty N] {n : ℕ} (T : MetricFrame I N n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h : ∀ t, 0 < deriv f t) :
    ∃ e : OpenPartialHomeomorph (ℝ × N) (ℝ × N), T.cylinder.IsPositive T.cylinder e ∧
      e.source = univ ∧ e.target = range f ×ˢ univ ∧ ⇑e = Prod.map f id := by
  have hd (t : ℝ) := (hf.differentiable (by simp) t).hasDerivAt
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_openPartialHomeomorph_of_injOn
    (I := 𝓘(ℝ, ℝ).prod I) (J := 𝓘(ℝ, ℝ).prod I) (f := Prod.map f (id : N → N)) isOpen_univ
    ((strictMono_of_deriv_pos h).injective.prodMap injective_id).injOn fun p _ =>
      (isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => hf.contDiffAt)
        (hd p.1).hasFDerivAt ⟨fun a b hab => mul_right_cancel₀ (h p.1).ne' hab,
          fun b => ⟨b / deriv f p.1, div_mul_cancel₀ b (h p.1).ne'⟩⟩).prodMap
            ((Diffeomorph.refl I N ∞).isLocalDiffeomorph p.2)
  refine ⟨e, ⟨h4, h5, fun p _ => ⟨.diagonal (Fin.cons (deriv f p.1) 1), ?_, fun i => ?_⟩⟩, h1, ?_,
    h3⟩
  · simpa [Fin.prod_univ_succ] using h p.1
  · have h6 := ((hd p.1).hasFDerivAt.hasMFDerivAt.prodMap (hasMFDerivAt_id (I := I) p.2)).mfderiv
    rw [(hd p.1).hasFDerivAt.hasMFDerivAt.mfderiv, mfderiv_id] at h6
    have h7 : ∑ l, Matrix.diagonal (Fin.cons (deriv f p.1) 1) i l • T.cylinder.frame l (e p) =
        (Fin.cons (deriv f p.1) 1 : Fin (n + 1) → ℝ) i • T.cylinder.frame i (e p) := by
      simp [Matrix.diagonal_apply]
    rw [h7, h3]
    refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (cylinderFrame T.frame i p)) h6).trans ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext (mul_comm (1 : ℝ) _) (smul_zero (A := E) (deriv f p.1)).symm
    · exact Prod.ext ((zero_mul (deriv f p.1)).trans (mul_zero (1 : ℝ)).symm)
        (one_smul ℝ (T.frame i p.2 : E)).symm
  · rw [h2, image_univ, range_prodMap, range_id]

namespace IsLine

variable {Y Y' Y'' : FramedSlice} {X : Bordism (fun _ : Fin 1 => Y) fun _ : Fin 1 => Y'}
  {f : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.Slice} {c : OpenPartialHomeomorph (ℝ × Y.Slice) X.Space}

/-- The comparison of the slices keeps the orientation. -/
theorem isPositive_prod (h : X.IsLine f c) : Y'.metric.cylinder.IsPositive Y.metric.cylinder
    ((OpenPartialHomeomorph.refl ℝ).prod f.toHomeomorph.toOpenPartialHomeomorph) := by
  refine .of_forall (contMDiffOn_id.prodMap f.contMDiff.contMDiffOn)
    (contMDiffOn_id.prodMap f.symm.contMDiff.contMDiffOn) fun p _ => ?_
  set j := (translate Y'.Slice (1 - p.1)).trans (((X.outgoing 0).map.trans c.symm).trans
    (translate Y.Slice (p.1 - 2)))
  have hp {q : ℝ × Y'.Slice} (hq : p.1 - 1 < q.1) : q ∈ j.source ∧ j q = (q.1, f q.2) := by
    have h1 : 0 < q.1 + (1 - p.1) := by linarith
    refine ⟨⟨trivial, ⟨((X.outgoing 0).mem_source_map _).2 (h1.trans_eq (one_mul _).symm),
      h.target_eq.ge trivial⟩, trivial⟩, ?_⟩
    show translate Y.Slice (p.1 - 2) (c.symm ((X.outgoing 0).map (q.1 + (1 - p.1), q.2))) = _
    rw [h.outgoing _ h1, c.left_inv (h.source_eq ▸ mem_univ _)]
    exact Prod.ext (show q.1 + (1 - p.1) + 1 + (p.1 - 2) = q.1 by ring) rfl
  refine ⟨j, (hp (sub_one_lt _)).1, ?_, (Y'.metric.isIdentification_translate _).isPositive.trans
    (((X.outgoing 0).isIdentification.isPositive.trans h.toIsPositive.symm).trans
      (Y.metric.isIdentification_translate _).isPositive)⟩
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (sub_one_lt p.1)] with q hq
  exact (hp hq).2

/-- **Composites of lines are lines.** -/
theorem exists_isComposite (h : X.IsLine f c)
    {X' : Bordism (fun _ : Fin 1 => Y') fun _ : Fin 1 => Y''}
    {f' : Y''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.Slice} {c' : OpenPartialHomeomorph (ℝ × Y'.Slice) X'.Space}
    (h' : X'.IsLine f' c') : ∃ (Z : Bordism (fun _ : Fin 1 => Y) fun _ : Fin 1 => Y'') (j : _)
      (j' : _) (d : _), Z.IsComposite X X' j j' ∧ Z.IsLine (f'.trans f) d := by
  have hn : ContDiff ℝ ∞ fun s => -ray (-s) := (contDiff_ray.comp contDiff_neg).neg
  have hn' (s : ℝ) : 0 < deriv (fun s => -ray (-s)) s := by
    refine (((hasDerivAt_ray (-s)).comp s (hasDerivAt_neg s)).fun_neg.deriv).ge.trans_lt' ?_
    rw [mul_neg_one, neg_neg]
    exact mul_pos (ray_pos _) (by positivity)
  obtain ⟨e, he, hes, -, hef⟩ := exists_isPositive_prodMap Y.metric hn hn'
  obtain ⟨e', he', hes', -, hef'⟩ := exists_isPositive_prodMap Y.metric contDiff_ray fun s =>
    (hasDerivAt_ray s).deriv.ge.trans_lt' (mul_pos (ray_pos s) (by positivity))
  obtain ⟨b, hb, hbs, hbt, hbf⟩ := exists_isPositive_prodMap Y.metric contDiff_whole deriv_whole_pos
  obtain ⟨y⟩ := (inferInstance : Nonempty Y.Slice)
  have : Nonempty X.Space := ⟨c (0, y)⟩
  have : Nonempty X'.Space := ⟨c' (0, f.symm y)⟩
  set a := c.symm.trans e
  set a' := c'.symm.trans (((OpenPartialHomeomorph.refl ℝ).prod
    f.toHomeomorph.toOpenPartialHomeomorph).trans e')
  have hac (p : ℝ × Y.Slice) : a (c p) = (-ray (-p.1), p.2) := by
    show e (c.symm (c p)) = _
    rw [c.left_inv (h.source_eq.ge trivial), hef]
    rfl
  have hac' (p : ℝ × Y'.Slice) : a' (c' p) = (ray p.1, f p.2) := by
    show e' ((OpenPartialHomeomorph.refl ℝ).prod f.toHomeomorph.toOpenPartialHomeomorph
      (c'.symm (c' p))) = _
    rw [c'.left_inv (h'.source_eq.ge trivial), hef']
    rfl
  have has : a.source = univ := eq_univ_of_forall fun x => ⟨h.target_eq.ge trivial, hes.ge trivial⟩
  have has' : a'.source = univ :=
    eq_univ_of_forall fun x => ⟨h'.target_eq.ge trivial, ⟨trivial, trivial⟩, hes'.ge trivial⟩
  have hra : range a = Iio 0 ×ˢ univ := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun p hp => ?_
    · rw [← c.right_inv (h.target_eq.ge (mem_univ x)), hac]
      exact ⟨neg_lt_zero.2 (ray_pos _), trivial⟩
    · obtain ⟨s, hs⟩ := range_ray.ge (mem_Ioi.2 (neg_pos.2 hp.1))
      exact ⟨c (-s, p.2), by rw [hac, neg_neg, hs, neg_neg]⟩
  have hra' : range a' = Ioi 0 ×ˢ univ := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun p hp => ?_
    · rw [← c'.right_inv (h'.target_eq.ge (mem_univ x)), hac']
      exact ⟨ray_pos _, trivial⟩
    · obtain ⟨s, hs⟩ := range_ray.ge hp.1
      exact ⟨c' (s, f.symm p.2), by rw [hac', hs, f.apply_symm_apply]⟩
  have hp := h.toIsPositive.symm.trans he
  have hp' := h'.toIsPositive.symm.trans (h.isPositive_prod.trans he')
  have hJ : IsJoined (𝓘(ℝ, ℝ).prod (𝓡 3)) X.outgoingEnd X'.incomingEnd (fun _ => .refl Y'.Slice)
      a a' fun _ p => (p.1 / (1 + √(1 + p.1 ^ 2)), f p.2) :=
    { disjoint_left := Subsingleton.pairwise
      disjoint_right := Subsingleton.pairwise
      sign_eq := fun _ => rfl
      isIdentification := fun _ => ⟨contMDiffOn_id, contMDiffOn_id, fun i y _ =>
        congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y => L (Y'.frame i y))
          mfderiv_id⟩
      isLocalDiffeomorph_left := fun x => isLocalDiffeomorphAt_of_symm_contMDiffOn a
        hp.contMDiffOn hp.contMDiffOn_symm (has.ge trivial)
      isLocalDiffeomorph_right := fun x => isLocalDiffeomorphAt_of_symm_contMDiffOn a'
        hp'.contMDiffOn hp'.contMDiffOn_symm (has'.ge trivial)
      injective_left := fun x y hxy => a.injOn (has.ge trivial) (has.ge trivial) hxy
      injective_right := fun x y hxy => a'.injOn (has'.ge trivial) (has'.ge trivial) hxy
      disjoint := by
        rw [hra, hra']
        exact disjoint_left.2 fun p h1 h2 => lt_asymm (mem_Iio.1 h1.1) h2.1
      isLocalDiffeomorphAt_neck := fun k y =>
        isLocalDiffeomorphAt_neck.prodMap (f.isLocalDiffeomorph y)
      injective_neck := by
        rintro ⟨k, y⟩ ⟨l, z⟩ hyz
        obtain rfl := f.injective (Prod.ext_iff.1 hyz).2
        rw [Subsingleton.elim k l]
      compl_eq := by
        rw [hra, hra']
        ext ⟨t, z⟩
        simp only [mem_compl_iff, mem_union, mem_prod, mem_Iio, mem_univ, and_true, mem_Ioi,
          mem_iUnion, mem_range, zero_div, Prod.mk.injEq]
        refine ⟨fun ht => ⟨0, f.symm z, ?_, f.apply_symm_apply z⟩, ?_⟩
        · exact (not_or.1 ht).elim fun h1 h2 => le_antisymm (not_lt.1 h1) (not_lt.1 h2)
        · rintro ⟨-, -, rfl, -⟩
          simp
      neck_left := fun k t y h0 h1 => by
        obtain rfl := Subsingleton.elim k 0
        have h2 : 1 < 1 / t := (one_lt_div h0).2 h1
        have h3 : (X.outgoing 0).map (1 * (1 / t - 1), y) = c (1 / t, f y) := by
          rw [h.outgoing _ (by simpa using h2), one_mul, sub_add_cancel]
        refine Eq.trans ?_ (congrArg a h3).symm
        rw [hac, ray_neg_one_div h0]
        exact Prod.ext (show -1 * t / (1 + √(1 + (-1 * t) ^ 2)) = _ by
          rw [neg_one_mul, neg_sq, neg_div]) rfl
      neck_right := fun k t y h0 h1 => by
        obtain rfl := Subsingleton.elim k 0
        have h2 : 1 < 1 / t := (one_lt_div h0).2 h1
        have h3 : (X'.incoming 0).map (-1 * (1 / t - 1), y) = c' (-(1 / t), y) := by
          rw [h'.incoming _ (by simpa using h2), neg_one_mul, neg_sub, sub_sub_cancel_left]
        refine Eq.trans ?_ (congrArg a' h3).symm
        rw [hac', ray_neg_one_div h0]
        exact Prod.ext (show 1 * t / (1 + √(1 + (1 * t) ^ 2)) = _ by rw [one_mul]) rfl }
  have hM (x : ℝ × Y.Slice) : ∃ y ∈ connectedComponent x,
      (∃ i, y ∈ a '' (X.incoming i).map.target) ∨ ∃ i, y ∈ a' '' (X'.outgoing i).map.target := by
    refine ⟨a ((X.incoming 0).map (-1, y)), ?_, .inl ⟨0, _, (X.incoming 0).map.map_source
      (((X.incoming 0).mem_source_map _).2 (by norm_num)), rfl⟩⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  obtain ⟨Z, j, j', i, hZ, hi, his, hit, hj, hj'⟩ :=
    Bordism.exists_isComposite hp hp' has has' hJ hM
  refine ⟨Z, j, j', b.trans i, hZ, ⟨hb.trans hi, ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩⟩
  · exact eq_univ_of_forall fun p => ⟨hbs.ge trivial, his.ge trivial⟩
  · refine eq_univ_of_forall fun p => ⟨hit.ge trivial, hbt.ge ?_⟩
    rw [range_whole]
    exact ⟨trivial, trivial⟩
  · rw [hZ.incoming 0 p hp, hj, h.incoming p hp, hac]
    · show _ = i (b _)
      rw [hbf, Prod.map_apply, whole_of_lt (by linarith)]
      rfl
    · exact fun h1 => (mem_iUnion.1 h1).elim fun k => disjoint_left.1
        (X.isEndSystem.disjoint (i := .inl 0) (j := .inr k) (by simp))
          ((X.incoming 0).map.map_source (((X.incoming 0).mem_source_map p).2 (by linarith)))
  · rw [hZ.outgoing 0 p hp, hj', h'.outgoing p hp, hac']
    · show _ = i (b _)
      rw [hbf, Prod.map_apply, whole_of_gt (by linarith)]
      rfl
    · exact fun h1 => (mem_iUnion.1 h1).elim fun k => disjoint_left.1
        (X'.isEndSystem.disjoint (i := .inr 0) (j := .inl k) (by simp))
          ((X'.outgoing 0).map.map_source (((X'.outgoing 0).mem_source_map p).2 (by linarith)))

end IsLine

end FurtherProofs.MonopoleKnot.Bordism
