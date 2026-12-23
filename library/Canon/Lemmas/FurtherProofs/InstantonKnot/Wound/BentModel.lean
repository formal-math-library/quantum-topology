/-
Bent cylinders with product metrics.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.KeptMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Bend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull

/-!
# Bent cylinders with product metrics

A cylinder whose ends are given by isometries of its slice has the product metric, with all ends in
it.  The time of the cylinder is changed such that each end has its own time.

## Main definition

* `FurtherProofs.InstantonKnot.SliceIso.IsIsometric`: isometries of slices.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_regauge_forall`: frames for several isometries.
* `FurtherProofs.InstantonKnot.LineData.exists_model`: the cylinder with its product metric.
-/

open scoped Manifold ContDiff Matrix MeasureTheory Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I M n}

/-- **After one change of the frames disjoint isometries are identifications.** -/
theorem MetricFrame.exists_regauge_forall {κ : Type*} [Finite κ] {N : κ → Type*}
    [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold I' ∞ (N k)]
    {T' : ∀ k, MetricFrame I' (N k) n} {e : ∀ k, OpenPartialHomeomorph (N k) M}
    (h : ∀ k, (T' k).IsIsometry T (e k)) (hd : Pairwise (onFun Disjoint fun k => (e k).target)) :
    ∃ (S : M → Matrix (Fin n) (Fin n) ℝ)
      (hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel M] fun y => S y i l),
      ∀ k, (T' k).IsIdentification (T.regauge S hS hm) (e k) := by
  have := Fintype.ofFinite κ
  choose S hS hm hid h1 using fun k => (h k).exists_regauge
  let R : M → Matrix (Fin n) (Fin n) ℝ := fun y => 1 + ∑ k, (S k y - 1)
  have h2 (k : κ) {y : M} (hy : y ∈ (e k).target) : R y = S k y := by
    have h3 : ∑ l, (S l y - 1) = S k y - 1 := Fintype.sum_eq_single k fun l hl => by
      rw [h1 l y (disjoint_left.1 (hd hl.symm) hy), sub_self]
    show 1 + ∑ l, (S l y - 1) = _
    rw [h3, add_sub_cancel]
  have h3 {y : M} (hy : ∀ k, y ∉ (e k).target) : R y = 1 := by
    show 1 + ∑ l, (S l y - 1) = _
    simp [h1 _ y (hy _)]
  refine ⟨R, fun y => ?_, fun i l => ?_, fun k => ⟨(h k).contMDiffOn, (h k).contMDiffOn_symm,
    fun i x hx => ?_⟩⟩
  · by_cases hy : ∃ k, y ∈ (e k).target
    · obtain ⟨k, hk⟩ := hy
      rw [h2 k hk]
      exact hS k y
    · rw [h3 fun k hk => hy ⟨k, hk⟩]
      exact one_mem _
  · borelize M
    show Measurable fun y => (1 + ∑ k, (S k y - 1)) i l
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply]
    exact measurable_const.add (Finset.measurable_fun_sum _ fun k _ => (hm k i l).sub_const _)
  · refine ((hid k).mfderiv_frame i x hx).trans ?_
    show ∑ j, S k (e k x) i j • T.frame j (e k x) = ∑ j, R (e k x) i j • T.frame j (e k x)
    rw [h2 k ((e k).map_source hx)]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {T' : MetricFrame I' N n} {g : N ≃ₘ⟮I', I⟯ M}

/-- **Isometries of cylinders** which may turn the time round. -/
theorem MetricFrame.isIsometry_prod {c : ℝ} (hc : c * c = 1)
    (h : ∀ x, ∃ B ∈ Matrix.orthogonalGroup (Fin n) ℝ, c * B.det = 1 ∧
      ∀ i, mfderiv I' I g x (T'.frame i x) = ∑ l, B i l • T.frame l (g x)) :
    T'.cylinder.IsIsometry T.cylinder
      ((Homeomorph.mulLeft₀ c (left_ne_zero_of_mul_eq_one hc)).toOpenPartialHomeomorph.prod
        g.toHomeomorph.toOpenPartialHomeomorph) where
  contMDiffOn := (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn.prodMap
    g.contMDiff.contMDiffOn
  contMDiffOn_symm := (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn.prodMap
    g.symm.contMDiff.contMDiffOn
  exists_turn p _ := by
    obtain ⟨B, hB, hB', h1⟩ := h p.2
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of (Fin.cons (Fin.cons c 0) fun i => Fin.cons 0 (B i))
    have hC : C * Cᵀ = 1 := by
      ext i l
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases (Fin.cases ?_ (fun l => ?_) l) (fun i => Fin.cases ?_ (fun l => ?_) l) i
      · simp [C, hc]
      · simp [C, (Fin.succ_ne_zero l).symm]
      · simp [C]
      · have h2 := congrFun₂ ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hB) i l
        rw [Matrix.mul_apply] at h2
        simpa [C, Matrix.one_apply] using h2
    have hC' : C.det = 1 := by
      have h0 : C.submatrix Fin.succ (Fin.succAbove 0) = B := rfl
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h0]
      simpa [C] using hB'
    refine ⟨C, Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff _ ℝ).2 hC, hC'⟩, fun i => ?_⟩
    have h2 : DifferentiableAt ℝ (fun t => c * t) p.1 := differentiableAt_id.const_mul c
    have h3 := (h2.mdifferentiableAt.hasMFDerivAt.prodMap ((g.contMDiff.mdifferentiableAt
      (x := p.2) (by simp)).hasMFDerivAt)).mfderiv
    refine (congrArg (fun L : ℝ × E' →L[ℝ] ℝ × E => L (cylinderFrame T'.frame i p)) h3).trans ?_
    refine Eq.trans ?_ (sum_smul_cylinderFrame _ _).symm
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => c * t) p.1 (1 : ℝ) = c
      rw [mfderiv_eq_fderiv]
      exact deriv_const_mul_id c
    · show mfderiv I' I g p.2 0 = ∑ l, (0 : ℝ) • (T.frame l (g p.2) : E)
      rw [map_zero]
      simp
    · exact map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => c * t) p.1)
    · exact h1 i

end General

/-- A change of the time of the line in which both ends of a bent cylinder have their own time. -/
theorem exists_bentTime : ∃ ρ : OpenPartialHomeomorph ℝ ℝ, ρ.source = univ ∧ ρ.target = univ ∧
    StrictMono ρ ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ ρ.symm ∧ ρ 0 = 0 ∧
      ∀ b t, 1 ≤ t → ρ (sideSign b * EndTime.half.time t) = sideSign b * (1 + t) := by
  set χ : ℝ → ℝ := fun s => Real.smoothTransition ((s + 1) / 2) with hχ
  set f : ℝ → ℝ := fun s => χ s * positiveLine s - (1 - χ s) * positiveLine (-s) with hf
  have hχc : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hχm : Monotone χ := fun s t h => Real.smoothTransition.monotone (by gcongr)
  have h0 (s : ℝ) : 0 ≤ χ s := Real.smoothTransition.nonneg _
  have h1 (s : ℝ) : χ s ≤ 1 := Real.smoothTransition.le_one _
  have hfc : ContDiff ℝ ∞ f := (hχc.mul contDiff_positiveLine).sub
    ((contDiff_const.sub hχc).mul (contDiff_positiveLine.comp contDiff_neg))
  have hP (s : ℝ) : HasDerivAt positiveLine (deriv positiveLine s) s ∧ 0 < deriv positiveLine s :=
    ⟨(contDiff_positiveLine.differentiable (by simp) s).hasDerivAt, deriv_pos_of_strictMonoOn
      (strictMono_positiveLine.strictMonoOn _) contDiff_positiveLine.contDiffOn
        contDiffOn_positiveLine_symm (mem_univ s)⟩
  have hd (s : ℝ) : 0 < deriv f s := by
    have h2 := (hχc.differentiable (by simp) s).hasDerivAt
    have h3 := (hP (-s)).1.scomp s (hasDerivAt_neg s)
    have h4 : HasDerivAt f _ s := (h2.fun_mul (hP s).1).fun_sub ((h2.const_sub 1).fun_mul h3)
    rw [h4.deriv]
    have h5 : 0 ≤ deriv χ s := hχm.deriv_nonneg
    have h6 := mul_nonneg h5 (positiveLine_pos s).le
    have h7 := mul_nonneg h5 (positiveLine_pos (-s)).le
    have h8 : 0 < χ s * deriv positiveLine s + (1 - χ s) * deriv positiveLine (-s) := by
      rcases (h0 s).eq_or_lt with h | h
      · simpa [← h] using (hP (-s)).2
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hP s).2)
          (mul_nonneg (sub_nonneg.2 (h1 s)) (hP (-s)).2.le)
    simp only [smul_eq_mul]
    linarith
  have hb (b : Bool) (t : ℝ) (ht : 1 ≤ t) :
      f (sideSign b * EndTime.half.time t) = sideSign b * (1 + t) := by
    have ht' : 0 < t := by linarith
    have h2 : 1 ≤ EndTime.half.time t := by
      show 1 ≤ 1 + t - (1 + t)⁻¹
      linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + t)]
    cases b
    · have h3 : χ (-EndTime.half.time t) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [sideSign, hf, h3, EndTime.positiveLine_half ht']
    · have h3 : χ (EndTime.half.time t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp [sideSign, hf, h3, EndTime.positiveLine_half ht']
  obtain ⟨ρ, hs, ht, hρ, hρ'⟩ := PropertyP.exists_smooth_inverse isOpen_univ convex_univ
    hfc.contDiffOn fun s _ => hd s
  have ht' : ρ.target = univ := by
    rw [ht, image_univ]
    refine eq_univ_of_forall fun u => mem_range_of_exists_le_of_exists_ge hfc.continuous
      ⟨sideSign false * EndTime.half.time (|u| + 1), ?_⟩
      ⟨sideSign true * EndTime.half.time (|u| + 1), ?_⟩
    · rw [hb _ _ (by linarith [abs_nonneg u])]
      simp [sideSign]
      linarith [neg_abs_le u]
    · rw [hb _ _ (by linarith [abs_nonneg u])]
      simp [sideSign]
      linarith [le_abs_self u]
  refine ⟨ρ, hs, ht', hρ ▸ strictMono_of_deriv_pos hd, hρ ▸ hfc, ?_, ?_, hρ ▸ hb⟩
  · rwa [ht', contDiffOn_univ] at hρ'
  · have h2 : χ 0 = 1 / 2 := by
      have h3 := expNegInvGlue.pos_of_pos (one_half_pos (α := ℝ))
      simp only [hχ, zero_add, Real.smoothTransition]
      norm_num at h3 ⊢
      field_simp
      norm_num
    simp [hρ, hf, h2]
    norm_num

/-- The diffeomorphism of the slices is an isometry. -/
def SliceIso.IsIsometric {K N : FloerSlice} (e : SliceIso K N) : Prop :=
  ∀ y, ∃ B ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
    ∀ i, mfderiv (𝓡 3) (𝓡 3) e.map y (K.frame.frame i y) = ∑ l, B i l • N.frame.frame l (e.map y)

theorem SliceIso.isIsometric_refl (N : FloerSlice) : (refl N).IsIsometric := fun y => by
  refine ⟨1, one_mem _, fun i => ?_⟩
  show mfderiv (𝓡 3) (𝓡 3) id y _ = _
  rw [mfderiv_id]
  refine Eq.trans ?_ (Fintype.sum_eq_single i fun l hl => ?_).symm
  · rw [Matrix.one_apply_eq, one_smul]
    rfl
  · exact (congrArg (· • _) (Matrix.one_apply_ne hl.symm)).trans (zero_smul ℝ _)

/-- The isometry of the cylinders. -/
theorem SliceIso.IsIsometric.isIsometry_prod {K N : FloerSlice} {e : SliceIso K N}
    (h : e.IsIsometric) {b : Bool} (hb : e.HasSign b) :
    K.frame.cylinder.IsIsometry N.frame.cylinder ((Homeomorph.mulLeft₀ (sideSign b)
      (left_ne_zero_of_mul_eq_one (sideSign_mul_self b))).toOpenPartialHomeomorph.prod
        e.map.toHomeomorph.toOpenPartialHomeomorph) := by
  refine MetricFrame.isIsometry_prod (sideSign_mul_self b) fun y => ?_
  obtain ⟨B, hB, h1⟩ := h y
  obtain ⟨C, hC, h2⟩ := hb y
  obtain rfl : B = C := N.frame.eq_of_sum_smul_frame_eq fun i => (h1 i).symm.trans (h2 i)
  have h3 : B.det * B.det = 1 := by
    have h4 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hB)
    rwa [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at h4
  refine ⟨B, hB, (mul_self_eq_one_iff.1 ?_).resolve_right fun h4 => ?_, h1⟩
  · linear_combination B.det * B.det * sideSign_mul_self b + h3
  · linarith

namespace LineData

variable {N : FloerSlice} {ι κ : Type} {A : ι → FloerSlice} {B : κ → FloerSlice}
  (X : LineData N A B)

/-- The slices of all ends. -/
def sliceIso : ∀ e, SliceIso (Sum.elim A B e) N := Sum.rec X.incoming X.outgoing

theorem exists_hasSign_sliceIso (e : ι ⊕ κ) : ∃ b, (X.sliceIso e).HasSign b ∧
    sideSign b = sideSign (X.side e) * Bordism.endSign ι κ e := by
  rcases e with i | k
  · exact ⟨_, X.hasSign_incoming i, by simp [sideSign_not, Bordism.endSign]⟩
  · exact ⟨_, X.hasSign_outgoing k, by simp [Bordism.endSign]⟩

/-- The isomorphism of the fibres on the ends. -/
theorem turn_symm_sliceIso (e : ι ⊕ κ) {s : ℝ} (hs : X.time.start < sideSign (X.side e) * s)
    (y : (Sum.elim A B e).Space) :
    (X.turn (s, (X.sliceIso e).map y)).symm = (X.sliceIso e).turn y := by
  have h1 : sideSign (X.side e) * s ∈ X.time.time.target := X.time.target_eq ▸ hs
  have h2 : 0 < X.time.time.symm (sideSign (X.side e) * s) :=
    X.time.source_eq.subset (X.time.time.map_target h1)
  refine LinearIsometryEquiv.ext fun p => (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  rcases e with i | k
  · have h3 := X.turn_incoming i _ y p (neg_lt_zero.2 h2)
    rw [EndTime.incoming_apply, neg_neg, X.time.time.right_inv h1, ← mul_assoc, sideSign_mul_self,
      one_mul] at h3
    exact h3.symm
  · have h3 := X.turn_outgoing k _ y p h2
    rw [EndTime.outgoing_apply, X.time.time.right_inv h1, ← mul_assoc, sideSign_mul_self,
      one_mul] at h3
    exact h3.symm

/-- **Bent cylinders have product metrics.** -/
theorem exists_model (hX : X.time = .half) (hA : ∀ e, (X.sliceIso e).IsIsometric) :
    ∃ (m : X.toBordism.Model) (i : OpenPartialHomeomorph (ℝ × N.Space) (ℝ × N.Space)),
      i.source = univ ∧ i.target = univ ∧ m.frame.IsIsometry N.frame.cylinder i ∧
        m.bundle.IsCovered N.bundle.cylinder.toMetricBundle i (fun x => (X.turn x).symm) ∧
          ∀ (e : ι ⊕ κ) (t : ℝ) (y : (Sum.elim A B e).Space), 0 < t →
            i ((m.ends.endAt e).map (Bordism.endSign ι κ e * t, y)) =
                (sideSign (X.side e) * (t + 1), (X.sliceIso e).map y) ∧
              (X.turn ((m.ends.endAt e).map (Bordism.endSign ι κ e * t, y))).symm =
                (X.sliceIso e).turn y := by
  obtain ⟨ρ, hs, ht, hm, hρ, hρ', h0, h1⟩ := exists_bentTime
  have hX0 : X.time.start = 0 := hX ▸ rfl
  have hε (e : ι ⊕ κ) : Bordism.endSign ι κ e * Bordism.endSign ι κ e = 1 := by
    rcases e with i | k <;> simp [Bordism.endSign]
  choose b hb hb' using X.exists_hasSign_sliceIso
  let i : OpenPartialHomeomorph (ℝ × N.Space) (ℝ × N.Space) := ρ.prod (.refl N.Space)
  have his : i.source = univ := by
    show ρ.source ×ˢ univ = univ
    rw [hs, univ_prod_univ]
  have hit : i.target = univ := by
    show ρ.target ×ˢ univ = univ
    rw [ht, univ_prod_univ]
  have hi : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ i := fun x =>
    isLocalDiffeomorphAt_of_symm_contMDiffOn i (hρ.contMDiff.contMDiffOn.prodMap
      contMDiffOn_id) (hρ'.contMDiff.contMDiffOn.prodMap contMDiffOn_id) (his ▸ mem_univ x)
  let F := N.bundle.cylinder.pull hi
  have hF := N.bundle.cylinder.isIdentification_pull hi (e := i) fun _ _ => rfl
  -- the ends
  let e (k : ι ⊕ κ) : OpenPartialHomeomorph (ℝ × (Bordism.slice A B k).Slice) (ℝ × N.Space) :=
    (((Homeomorph.mulLeft₀ (sideSign (b k)) (left_ne_zero_of_mul_eq_one
      (sideSign_mul_self (b k)))).toOpenPartialHomeomorph.prod
        (X.sliceIso k).map.toHomeomorph.toOpenPartialHomeomorph).trans i.symm).restrOpen
          {p | 0 < Bordism.endSign ι κ k * p.1} (isOpen_lt continuous_const (by fun_prop))
  have hie (k : ι ⊕ κ) (p : ℝ × (Bordism.slice A B k).Slice) :
      i (e k p) = (sideSign (b k) * p.1, (X.sliceIso k).map p.2) := i.right_inv (hit ▸ mem_univ _)
  have hes (k : ι ⊕ κ) (p : ℝ × (Bordism.slice A B k).Slice) :
      p ∈ (e k).source ↔ 0 < Bordism.endSign ι κ k * p.1 :=
    ⟨fun h => h.2, fun h => ⟨⟨⟨mem_univ _, mem_univ _⟩, (hit ▸ mem_univ _ : _ ∈ i.target)⟩, h⟩⟩
  have hside (k : ι ⊕ κ) (t : ℝ) :
      sideSign (X.side k) * (sideSign (b k) * t) = Bordism.endSign ι κ k * t := by
    rw [hb', ← mul_assoc, ← mul_assoc, sideSign_mul_self, one_mul]
  have him (k : ι ⊕ κ) (Q : ℝ → Prop) : e k '' {p | Q (Bordism.endSign ι κ k * p.1)} =
      {x | Q (sideSign (X.side k) * (i x).1)} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      show Q _
      rw [hie, hside]
      exact hp
    · intro (hx : Q _)
      refine ⟨(sideSign (b k) * (i x).1, (X.sliceIso k).map.symm (i x).2), ?_, ?_⟩
      · show Q _
        rw [← hside, ← mul_assoc (sideSign (b k)), sideSign_mul_self, one_mul]
        exact hx
      · refine (i.left_inv (his ▸ mem_univ _)).symm.trans (Eq.trans ?_
          (i.left_inv (his ▸ mem_univ x)))
        rw [hie, ← mul_assoc, sideSign_mul_self, one_mul, Diffeomorph.apply_symm_apply]
  have hd : Pairwise (onFun Disjoint fun k => (e k).target) := fun k l hkl => by
    have h2 (k : ι ⊕ κ) {x} (hx : x ∈ (e k).target) : 0 < sideSign (X.side k) * (i x).1 := by
      refine (him k fun t => 0 < t).subset ?_
      rw [← (e k).image_source_eq_target] at hx
      exact image_mono (fun p hp => (hes k p).1 hp) hx
    refine disjoint_left.2 fun x hx hx' => ?_
    have h3 := h2 k hx
    have h4 := h2 l hx'
    have h5 := X.side.injective.ne hkl
    revert h3 h4 h5
    cases X.side k <;> cases X.side l <;> simp [sideSign] <;> intros <;> linarith
  have hiso (k : ι ⊕ κ) : (Bordism.slice A B k).frame.cylinder.IsIsometry
      (N.frame.cylinder.pull hi) (e k) :=
    (((hA k).isIsometry_prod (hb k)).trans hF.toIsIdentification.isIsometry.symm).restrOpen _
  have : Finite (ι ⊕ κ) := .of_equiv Bool X.side.symm
  obtain ⟨S, hS, hmS, hid⟩ := MetricFrame.exists_regauge_forall hiso hd
  let F₂ : QuaternionBundle ((N.frame.cylinder.pull hi).regauge S hS hmS) :=
    F.regauge hS hmS X.turn (fun k p => by
      borelize (ℝ × N.Space) ℍ[ℝ]
      exact (F.stronglyMeasurable_turn k (X.measurable_turn p).stronglyMeasurable).measurable)
        X.turn_mul
  have hc : N.bundle.cylinder.IsCovered F₂.toMetricBundle i.symm fun q => X.turn (i.symm q) :=
    (hF.isCovered.symm hF.contMDiffOn_symm).regauge _ _ _
  have hturn (k : ι ⊕ κ) (p : ℝ × (Bordism.slice A B k).Slice)
      (hp : 0 < Bordism.endSign ι κ k * p.1) :
      (X.turn (e k p)).symm = (X.sliceIso k).turn p.2 := by
    refine X.turn_symm_sliceIso k (s := ρ.symm (sideSign (b k) * p.1)) ?_ p.2
    have h2 : ρ (ρ.symm (sideSign (b k) * p.1)) = sideSign (b k) * p.1 :=
      ρ.right_inv (ht ▸ mem_univ _)
    rw [← hside, ← h2] at hp
    generalize ρ.symm (sideSign (b k) * p.1) = s at hp ⊢
    rw [hX0]
    have h3 := hm.lt_iff_lt (a := s) (b := 0)
    have h4 := hm.lt_iff_lt (a := 0) (b := s)
    rw [h0] at h3 h4
    revert hp
    cases X.side k <;> simp [sideSign, h3, h4]
  have hag (k : ι ⊕ κ) :
      (Bordism.slice A B k).bundle.cylinder.AgreesAlong F₂.toMetricBundle (e k) := by
    refine ⟨(hid k).isPositive, ?_⟩
    have h2 := ((X.sliceIso k).isCovered.prod (Homeomorph.mulLeft₀ (sideSign (b k))
      (left_ne_zero_of_mul_eq_one (sideSign_mul_self (b k)))).toOpenPartialHomeomorph).trans hc
        (((hA k).isIsometry_prod (hb k)).contMDiffOn)
    have h3 : (Bordism.slice A B k).bundle.cylinder.IsCovered F₂.toMetricBundle (e k) _ :=
      fun l m x hx => h2 l m x (inter_subset_left hx)
    refine h3.congr fun p hp => ?_
    rw [← hturn k p ((hes k p).1 hp)]
    exact (LinearIsometryEquiv.symm_trans_self _).symm
  have hC (k : ι ⊕ κ) : IsClosed (e k '' {p | 1 ≤ Bordism.endSign ι κ k * p.1}) := by
    rw [him k fun t => 1 ≤ t]
    exact isClosed_le continuous_const
      (continuous_const.mul (continuous_fst.comp hi.contMDiff.continuous))
  have hK (r : ℝ) (hr : 0 < r) :
      IsCompact (⋃ k, e k '' {p | r < Bordism.endSign ι κ k * p.1})ᶜ := by
    simp only [him _ fun t => r < t]
    have h1 : IsCompact (i.symm '' Icc (-r) r ×ˢ univ) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (hF.contMDiffOn_symm.continuousOn.mono fun _ _ => hit ▸ mem_univ _)
    refine h1.of_isClosed_subset (isClosed_compl_iff.2 (isOpen_iUnion fun k =>
      isOpen_lt continuous_const (continuous_const.mul (continuous_fst.comp
        hi.contMDiff.continuous)))) fun x hx => ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
    have h2 := hx (X.side.symm true)
    have h3 := hx (X.side.symm false)
    simp [sideSign] at h2 h3
    exact ⟨i x, ⟨⟨by linarith, h2⟩, mem_univ _⟩, i.left_inv (his ▸ mem_univ x)⟩
  have hpos : N.lineFrame.IsPositive ((N.frame.cylinder.pull hi).regauge S hS hmS) (.refl _) := by
    refine .of_forall contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn fun x _ => ⟨_, ?_, ?_,
      (N.isPositive_prod hρ.contDiffOn hρ'.contDiffOn (hm.strictMonoOn _)).trans
        ((N.isPositive_lineFrame.symm.trans hF.toIsIdentification.symm.isPositive).trans
          (MetricFrame.isPositive_regauge hS hmS))⟩
    · exact ⟨(his ▸ mem_univ x : x ∈ i.source),
        ⟨trivial, (hit ▸ mem_univ _ : i x ∈ i.target)⟩, trivial⟩
    · exact .of_forall fun x => i.left_inv (his ▸ mem_univ x)
  have hcov : X.toBordism.bundle.IsCovered F₂.toMetricBundle (.refl _) fun _ => .refl ℝ ℍ[ℝ] := by
    have h2 : N.bundle.cylinder.IsCovered F.toMetricBundle (.refl _) fun _ => .refl ℝ ℍ[ℝ] :=
      fun k l x hx hk hl =>
        N.bundle.cylinder.toMetricBundle.isIdentification_refl.isCovered k l x hx hk hl
    exact (h2.regauge_regauge _ _ _ _ _ _).congr fun x _ =>
      (LinearIsometryEquiv.symm_trans_self _).symm
  obtain ⟨G, W, hG, hGF, hW⟩ := QuaternionBundle.exists_ends_of_isIdentification hε hes hid hag hC
    hd hK
  have hmod : X.toBordism.bundle.AgreesAlong G.toMetricBundle (.refl _) := by
    have h2 := MetricBundle.AgreesAlong.trans ⟨hpos, hcov⟩ hGF
    rwa [OpenPartialHomeomorph.refl_trans] at h2
  have hiW (k : ι ⊕ κ) (p : ℝ × (Bordism.slice A B k).Slice) : i ((W.endAt k).map p) =
      (sideSign (b k) * (p.1 + Bordism.endSign ι κ k), (X.sliceIso k).map p.2) := by
    rw [hW, hie]
  have hinj : Injective i := injOn_univ.1 (his ▸ i.injOn)
  refine ⟨⟨_, G, hmod, W, fun k => ⟨1, fun p hp => ?_⟩, fun k => ⟨1, fun p hp => ?_⟩⟩, i, his, hit,
    ?_, ?_, fun k t y ht => ⟨?_, ?_⟩⟩
  · refine hinj ((hiW (.inl k) p).trans (Prod.ext ?_ rfl))
    show sideSign (b (.inl k)) * (p.1 + -1) = ρ (X.time.incoming (X.side (.inl k)) p.1)
    rw [EndTime.incoming_apply, hX, h1 _ _ (by linarith), hb']
    show sideSign _ * -1 * _ = _
    ring
  · refine hinj ((hiW (.inr k) p).trans (Prod.ext ?_ rfl))
    show sideSign (b (.inr k)) * (p.1 + 1) = ρ (X.time.outgoing (X.side (.inr k)) p.1)
    rw [EndTime.outgoing_apply, hX, h1 _ _ (by linarith), hb']
    show sideSign _ * 1 * _ = _
    ring
  · have h2 := (MetricFrame.isIsometry_regauge hS hmS).trans hF.toIsIdentification.isIsometry
    rwa [OpenPartialHomeomorph.refl_trans] at h2
  · have h2 := (hc.trans hGF.isCovered hF.contMDiffOn_symm).symm (by
      rw [OpenPartialHomeomorph.trans_refl]
      exact hF.contMDiffOn)
    rw [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.symm_symm] at h2
    refine h2.congr fun x hx => ?_
    rw [i.left_inv hx]
    rfl
  · refine (hiW k _).trans (Prod.ext ?_ rfl)
    show sideSign (b k) * (Bordism.endSign ι κ k * t + Bordism.endSign ι κ k) = _
    rw [hb']
    linear_combination sideSign (X.side k) * (t + 1) * hε k
  · show (X.turn ((W.endAt k).map (Bordism.endSign ι κ k * t, y))).symm = _
    rw [hW]
    refine hturn k _ ?_
    show 0 < Bordism.endSign ι κ k * (Bordism.endSign ι κ k * t + Bordism.endSign ι κ k)
    nlinarith [hε k]

end LineData

end FurtherProofs.InstantonKnot
