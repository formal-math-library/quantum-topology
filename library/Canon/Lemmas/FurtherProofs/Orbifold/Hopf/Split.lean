/-
Split coordinates of the orbifold of two complex functions.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Flat
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Lengths
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Roots
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Unique
import Canon.Lemmas.FurtherProofs.SplitCircles.AngleRoot
import Canon.Lemmas.FurtherProofs.SplitCircles.Slice

/-!
# Split coordinates from two complex functions

If a manifold has two angles and a height as coordinates off the zeros of two complex functions,
then the orbifold of the functions with its flat bundle has split coordinates.

## Main result

* `FurtherProofs.Orbifold.IsSplitMap.exists_isSplit`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Module Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val)

/-- Positive factors do not change the sign of a square root. -/
private theorem rootSign_ofReal_mul {c : ℝ} (hc : 0 < c) (u : ℂ) :
    rootSign (c * u) = rootSign u := by
  simp only [rootSign, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_pos_iff_of_pos_left hc,
    mul_nonneg_iff_of_pos_left hc, mul_eq_zero, hc.ne', false_or]

private theorem components_signTurn (a b : ℤˣ) (p : ℍ[ℝ]) : (signTurn a b p).re = p.re ∧
    (signTurn a b p).imI = (b : ℤ) * p.imI ∧ (signTurn a b p).imJ = (a : ℤ) * p.imJ ∧
      (signTurn a b p).imK = (a : ℤ) * (b : ℤ) * p.imK := ⟨rfl, rfl, rfl, rfl⟩

/-- The conjugation by `i`. -/
private theorem signTurn_neg_left (a b : ℤˣ) (p : ℍ[ℝ]) :
    signTurn (-a) b p = star ⟨0, 1, 0, 0⟩ * signTurn a b p * ⟨0, 1, 0, 0⟩ := by
  obtain ⟨i, hi, h⟩ : ∃ i : ℍ[ℝ], i = ⟨0, 1, 0, 0⟩ ∧
      i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hi]
  ext <;> simp [components_signTurn, h]

/-- The conjugation by `j`. -/
private theorem signTurn_neg_right (a b : ℤˣ) (p : ℍ[ℝ]) :
    signTurn a (-b) p = star ⟨0, 0, 1, 0⟩ * signTurn a b p * ⟨0, 0, 1, 0⟩ := by
  obtain ⟨j, hj, h⟩ : ∃ j : ℍ[ℝ], j = ⟨0, 0, 1, 0⟩ ∧
      j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hj]
  ext <;> simp [components_signTurn, h]

private theorem rootSign_neg {u v : ℂ} (h : u ^ 2 = v) (hv : v ≠ 0) :
    rootSign (-u) = -rootSign u := by
  have hu : u ≠ 0 := fun h0 => hv (by rw [← h, h0, zero_pow two_ne_zero])
  simpa using rootSign_mul (a := -1) (.inr hu)

/-- Where the boundary of `D` does not matter. -/
private theorem mem_Ioo_or_ne {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hD : IsOpen D)
    (h1 : ∀ x ∈ D, 1 < g x) (h2 : ∀ x ∉ closure D, g x < 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) :
    p.1 ∈ Ioo 0 (2 * Real.pi) ∨ g p.2 ≠ 1 := by
  refine hp.imp And.left fun h => ?_
  by_cases h3 : p.2 ∈ closure D
  · exact (h1 _ (by_contra fun h4 => h ⟨h3, by rwa [hD.interior_eq]⟩)).ne'
  · exact (h2 _ h3).ne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M]
  {o : Manifold.Orientation I M} {ψ : M → ℂ × ℂ} {D : Set (ℝ × ℝ)} {q : ℝ × ℝ × ℝ → M}

/-- **Split coordinates from a Hopf map.** -/
theorem IsSplitMap.exists_isSplit (hq : IsSplitMap o ψ D q) (hψ : IsHopfMap I ψ)
    (h : IsHopfSpace I ψ) (hD : IsOpen D) {T : MetricFrame I M 3} (hT : T.IsOver o)
    {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF : F.IsHopfBy ψ U)
    (hF' : F.IsFlatBy ψ U) : ∃ q' U', F.IsSplit D q' U' ∧ ∀ p ∈ wide D, (q' p).val = q p := by
  obtain ⟨g, c, hg, hc, hg0, hgD, hgf, hgc, hc0, h1⟩ := hq.exists_fst_eq
  have hreg {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) : lift (q p) ∈ (regular : Set (Cover I M)) := by
    obtain ⟨d, hd, h2⟩ := hq.exists_snd_eq p
    rw [h.mem_regular_iff, proj_lift, h1, h2]
    exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (hc0 _).ne')
      (exp_sub_ne_zero (hg0 _) (mem_Ioo_or_ne hD hgD hgc hp)),
        mul_ne_zero (Complex.ofReal_ne_zero.2 hd.ne') (Complex.exp_ne_zero _)⟩
  have hne (x : RegularPart I M) : (ψ x.val).1 ≠ 0 ∧ (ψ x.val).2 ≠ 0 := by
    have h2 := h.mem_regular_iff.1 x.2
    rwa [proj_lift] at h2
  have hex (p : ℝ × ℝ × ℝ) : ∃ x : RegularPart I M, p ∈ wide D → x.val = q p := by
    by_cases hp : p ∈ wide D
    · exact ⟨⟨q p, hreg hp⟩, fun _ => rfl⟩
    · exact ⟨⟨q (Real.pi, 0), hreg (.inl ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, trivial⟩)⟩,
        fun h => absurd h hp⟩
  choose q' hq' using hex
  have hO : IsOpen (wide D) := (isOpen_Ioo.prod isOpen_univ).union
    (isClosed_frontier.isOpen_compl.preimage continuous_snd)
  have hev {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) : val ∘ q' =ᶠ[𝓝 p] q :=
    eventually_of_mem (hO.mem_nhds hp) hq'
  have hs {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ q' p := by
    refine Manifold.contMDiffAt_of_comp_immersion h.contMDiff_val
      (h.injective_mfderiv_val hψ.contMDiff _) ?_ ((hq.contMDiff p).congr_of_eventuallyEq (hev hp))
    rw [RegularPart.isOpenEmbedding_val.isInducing.continuousAt_iff]
    exact (hq.contMDiff.continuous.continuousAt).congr (hev hp).symm
  have hd {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) (v : ℝ × ℝ × ℝ) :
      (mfderiv I I val (q' p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q' p v) : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p v := by
    have h2 := mfderiv_comp p (h.contMDiff_val.mdifferentiableAt (by simp))
      ((hs hp).mdifferentiableAt (by simp))
    rw [(hev hp).mfderiv_eq] at h2
    exact congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] E => L v) h2.symm
  obtain ⟨h3, hT⟩ := hT
  have hb {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) :
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q' p) := by
    obtain ⟨b, hb, -⟩ := InstantonKnot.exists_basis_of_frameSign_eq_one (hq.frameSign_eq h3 p)
    have h4 : finrank ℝ (ℝ × ℝ × ℝ) = finrank ℝ E := by simp [h3]
    let L : ℝ × ℝ × ℝ →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p).toLinearMap
    have h5 : Injective L := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h4).2
        (LinearMap.range_eq_top.1 (top_le_iff.1 (b.span_eq ▸ Submodule.span_le.2 ?_)))
      rw [hb]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    have h6 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q' p) := fun v w hvw =>
      h5 ((hd hp v).symm.trans ((congrArg (mfderiv I I val (q' p)) hvw).trans (hd hp w)))
    exact ⟨h6, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q' p).toLinearMap) h4).1 h6⟩
  have hdet {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) : 0 < Matrix.det (.of fun i j : Fin 3 =>
      T.onRegular.coeff i (q' p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q' p
        (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j))) := by
    let w (i : Fin 3) : E := mfderiv I I proj (lift (q' p).1) (T.cover.frame i (lift (q' p).1))
    have h4 : Manifold.frameSign (V := E) (o.toFun (q p)) (fun i => w (finCongr h3 i)) = 1 :=
      (congrArg (fun z => Manifold.frameSign (V := E) (o.toFun z) fun i => w (finCongr h3 i))
        ((proj_lift (I := I) (q' p).1).trans (hq' p hp))).symm.trans (hT _ (q' p).2)
    obtain ⟨B, hB, hB'⟩ := InstantonKnot.exists_matrix_of_frameSign (hq.frameSign_eq h3 p) h4
    obtain ⟨b, hb, -⟩ := InstantonKnot.exists_basis_of_frameSign_eq_one h4
    set A : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j => T.onRegular.coeff i (q' p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q' p (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j))
    have h5 (j : Fin 3) : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p
        (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j) : E) = ∑ l, A l j • w l := by
      refine (hd hp _).symm.trans ((h.mfderiv_val _ _).trans ?_)
      refine (congrArg (mfderiv I I proj (lift (q' p).1))
        (T.onRegular.sum_coeff_smul (q' p) _).symm).trans ?_
      exact (map_sum (mfderiv I I proj (lift (q' p).1)) _ _).trans
        (Finset.sum_congr rfl fun l _ => map_smul (mfderiv I I proj (lift (q' p).1)) _ _)
    have h6 : A.transpose.submatrix (finCongr h3) (finCongr h3) = B := funext fun i =>
      b.equivFun.symm.injective (by
        rw [b.equivFun_symm_apply, b.equivFun_symm_apply, hb]
        exact (Fintype.sum_equiv (finCongr h3) _ (fun l => A l (finCongr h3 i) • w l)
          fun l => rfl).trans ((h5 _).symm.trans (hB' i)))
    rwa [← h6, Matrix.det_submatrix_equiv_self, Matrix.det_transpose] at hB
  have ht (t : ℝ) (x : ℝ × ℝ) : q (t + 2 * Real.pi, x) = q (t, x) :=
    (hq.eq_iff.2 ⟨1, 0, by simp⟩).symm
  have hy (t y z : ℝ) : q (t, y + 2 * Real.pi, z) = q (t, y, z) :=
    (hq.eq_iff.2 ⟨0, 1, by simp⟩).symm
  have hgy (y z : ℝ) : g (y + 2 * Real.pi, z) = g (y, z) := by
    have h4 := congrArg (fun x => (ψ x).1) (hy (Real.pi / 2) y z)
    simp only [h1] at h4
    have h5 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      push_cast
      exact Complex.exp_pi_div_two_mul_I
    rw [h5] at h4
    have h6 : c (Real.pi / 2, y + 2 * Real.pi, z) * g (y + 2 * Real.pi, z) =
        c (Real.pi / 2, y, z) * g (y, z) := by simpa using congrArg Complex.re h4
    have h7 : c (Real.pi / 2, y + 2 * Real.pi, z) = c (Real.pi / 2, y, z) := by
      simpa using congrArg Complex.im h4
    exact mul_left_cancel₀ (hc0 _).ne' (h7 ▸ h6)
  let w (p : ℝ × ℝ × ℝ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    signTurn (rootSign (angleRoot p.1 (g p.2))) (rootSign (angleRoot p.2.1 0))
  refine ⟨q', fun p => ((w p).trans (U (q p))).symm, ⟨⟨hO, fun p hp => (hs hp).contMDiffWithinAt,
    hb, fun {p} a b hp => ?_, ?_⟩, fun x => ?_, fun {p p'} hp hp' => ?_, fun {t x} a hx => ?_,
      fun {t x} a hx => ?_, fun {t y z} a hp => ?_, hdet, fun {C} hC => ?_⟩, hq'⟩
  · refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    simp only [LinearIsometryEquiv.trans_apply, signTurn_map_mul, hF.map_mul, w,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.apply_symm_apply]
  · rintro a ⟨p, hp⟩
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ q' p :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (eventually_of_mem (hO.mem_nhds hp) fun z => hs)
          (hb hp)
    set j := hl.localInverse
    let r (z : RegularPart I M) : ℂ × ℂ :=
      (√(c (j z)) * angleRoot (j z).1 (g (j z).2), √‖(ψ z.val).2‖ * angleRoot (j z).2.1 0)
    have hj : ContinuousOn j j.source := hl.contmdiffOn_localInverse.continuousOn
    have hW : IsOpen (j.source ∩ j ⁻¹' wide D) := hj.isOpen_inter_preimage j.open_source hO
    have hjp : j (q' p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
    have hr : ContinuousOn r (j.source ∩ j ⁻¹' wide D) := fun y hy => by
      have hjy := hj.continuousAt (j.open_source.mem_nhds hy.1)
      have h4 := continuousAt_angleRoot hjy.fst (hg.continuousAt.comp hjy.snd) (hg0 _)
        (mem_Ioo_or_ne hD hgD hgc hy.2)
      have h5 := continuousAt_angleRoot hjy.snd.fst continuousAt_const le_rfl (.inr zero_ne_one)
      have h6 : ContinuousAt (fun z : RegularPart I M => (ψ z.val).2) y :=
        (hψ.contMDiff.continuous.comp continuous_subtype_val).snd.continuousAt
      exact (((Complex.continuous_ofReal.continuousAt.comp
        (hc.continuousAt.comp hjy).sqrt).mul h4).prodMk
          ((Complex.continuous_ofReal.continuousAt.comp h6.norm.sqrt).mul h5)).continuousWithinAt
    have hr' : ∀ y ∈ j.source ∩ j ⁻¹' wide D, ((r y).1 ^ 2, (r y).2 ^ 2) = ψ y.val := by
      intro y hy
      have h4 : y.val = q (j y) := by
        rw [← hq' _ hy.2, hl.localInverse_right_inv hy.1]
      obtain ⟨d, hd, h5⟩ := hq.exists_snd_eq (j y)
      refine Prod.ext ?_ ?_
      · rw [h4, h1 (j y).1 (j y).2, mul_pow, angleRoot_sq, ← Complex.ofReal_pow,
          Real.sq_sqrt (hc0 _).le]
      · show (√‖(ψ y.val).2‖ * angleRoot (j y).2.1 0) ^ 2 = (ψ y.val).2
        rw [mul_pow, angleRoot_sq, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), h4, h5,
          norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hd.le]
        simp
    refine ⟨fun z => U z.val (signTurn (rootSign (r z).1) (rootSign (r z).2) a), ?_, ?_⟩
    · filter_upwards [hW.mem_nhds ⟨hl.localInverse_mem_source, by rwa [mem_preimage, hjp]⟩]
        with y hy using hF' _ r hW hr hr' a y hy
    · filter_upwards [continuousAt_subtype_val.eventually hl.localInverse_eventuallyEq_left]
        with z hz
      have hz : j (q' z) = z := hz
      have h4 : rootSign (r (q' z)).1 = rootSign (angleRoot z.1.1 (g z.1.2)) := by
        simp only [r, hz]
        exact rootSign_ofReal_mul (Real.sqrt_pos.2 (hc0 _)) _
      have h5 : rootSign (r (q' z)).2 = rootSign (angleRoot z.1.2.1 0) := by
        simp only [r, hz]
        exact rootSign_ofReal_mul (Real.sqrt_pos.2 (norm_pos_iff.2 (hne _).2)) _
      rw [h4, h5, hq' z z.2]
      rfl
  · obtain ⟨⟨t, y⟩, hp⟩ := hq.exists_eq (hne x).1 (hne x).2
    by_cases hy : y ∈ frontier D
    · have h4 : q (toIcoMod Real.two_pi_pos 0 t, y) = x.val := by
        rw [← hp, hq.eq_iff]
        refine ⟨toIcoDiv Real.two_pi_pos 0 t, 0, ?_⟩
        have h5 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
        rw [zsmul_eq_mul] at h5
        simp [h5]
      have h5 := toIcoMod_mem_Ico' Real.two_pi_pos t
      have h6 : toIcoMod Real.two_pi_pos 0 t ≠ 0 := fun h0 => (hne x).1 (by
        rw [← h4, h0, h1, hgf y hy]
        simp)
      have h7 : (toIcoMod Real.two_pi_pos 0 t, y) ∈ wide D :=
        .inl ⟨⟨h5.1.lt_of_ne h6.symm, h5.2⟩, trivial⟩
      exact ⟨_, h7, Subtype.ext ((hq' _ h7).trans h4)⟩
    · exact ⟨(t, y), .inr hy, Subtype.ext ((hq' _ (.inr hy)).trans hp)⟩
  · rw [← hq.eq_iff, ← hq' p hp, ← hq' p' hp']
    exact Subtype.val_injective.eq_iff.symm
  · show w (t + 2 * Real.pi, x) ((U (q (t + 2 * Real.pi, x))).symm a) =
      w (t, x) ((U (q (t, x))).symm a)
    simp only [w, ht, angleRoot_add_of_lt (hgD x hx)]
  · show w (t + 2 * Real.pi, x) ((U (q (t + 2 * Real.pi, x))).symm a) =
      star ⟨0, 1, 0, 0⟩ * w (t, x) ((U (q (t, x))).symm a) * ⟨0, 1, 0, 0⟩
    simp only [w, ht, angleRoot_add_of_le (hgc x hx).le]
    rw [rootSign_neg (angleRoot_sq _ _) (exp_sub_ne_zero (hg0 x) (.inr (hgc x hx).ne)),
      signTurn_neg_left]
  · show w (t, y + 2 * Real.pi, z) ((U (q (t, y + 2 * Real.pi, z))).symm a) =
      star ⟨0, 0, 1, 0⟩ * w (t, y, z) ((U (q (t, y, z))).symm a) * ⟨0, 0, 1, 0⟩
    simp only [w, hy, hgy, angleRoot_add_of_le zero_le_one]
    rw [rootSign_neg (angleRoot_sq _ _) (exp_sub_ne_zero le_rfl (.inr zero_ne_one)),
      signTurn_neg_right]
  · let B (t : ℝ) : ℝ := (√t)⁻¹ + (√(2 * Real.pi - t))⁻¹
    have hB (t : ℝ) : 0 ≤ B t := by positivity
    let P (s : Set (ℝ × ℝ × ℝ)) : Prop := ∃ K, ∀ p ∈ s, p ∈ slab → ∀ i, ∀ v : ℝ × ℝ × ℝ,
      |T.onRegular.coeff i (q' p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q' p v)| ≤ K * B p.1 * ‖v‖
    have h4 {s s' : Set (ℝ × ℝ × ℝ)} : P s → P s' → P (s ∪ s') := by
      rintro ⟨K, hK⟩ ⟨K', hK'⟩
      refine ⟨max K K', fun p hp hp' i v => ?_⟩
      have h4 := hB p.1
      obtain hp | hp := hp
      · exact (hK p hp hp' i v).trans (by gcongr; exact le_max_left _ _)
      · exact (hK' p hp hp' i v).trans (by gcongr; exact le_max_right _ _)
    have h5 (p₀ : ℝ × ℝ × ℝ) : ∃ s ∈ 𝓝 p₀, P s := by
      obtain ⟨K, hK, h5⟩ := h.exists_abs_coeff_le hψ T hq.contMDiff p₀
      obtain ⟨d, hd, h6⟩ := hq.exists_snd_eq p₀
      have h7 : 0 < ‖(ψ (q p₀)).2‖ := norm_pos_iff.2 (by
        rw [h6]
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 hd.ne') (Complex.exp_ne_zero _))
      have h8 := continuousAt_const.eventually_lt hc.continuousAt (half_lt_self (hc0 p₀))
      have h9 := continuousAt_const.eventually_lt
        (hψ.contMDiff.continuous.comp hq.contMDiff.continuous).snd.norm.continuousAt
          (half_lt_self h7)
      refine ⟨_, h5.and (h8.and h9),
        K * (2 + 2 * (√(c p₀ / 2))⁻¹ + 2 * (√(‖(ψ (q p₀)).2‖ / 2))⁻¹), ?_⟩
      rintro p ⟨hp1, hp2, hp3⟩ hp i v
      refine (hp1 q' ((hs (.inl hp)).mdifferentiableAt (by simp)) (hev (.inl hp)) i v).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK
      have h10 : 0 < Real.sin (p.1 / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.1.1]) (by linarith [hp.1.2])
      have h11 : (√(Real.sin (p.1 / 2)))⁻¹ ≤ 2 * B p.1 := inv_sqrt_sin_half_le hp.1
      have h12 : 1 ≤ (√(Real.sin (p.1 / 2)))⁻¹ :=
        (one_le_inv₀ (Real.sqrt_pos.2 h10)).2 (Real.sqrt_le_one.2 (Real.sin_le_one _))
      have h13 : (√‖(ψ (q p)).1‖)⁻¹ ≤ (√(c p₀ / 2))⁻¹ * (√(Real.sin (p.1 / 2)))⁻¹ := by
        have h14 : (ψ (q p)).1 = c p * (Complex.exp (p.1 * Complex.I) - g p.2) := h1 p.1 p.2
        rw [← mul_inv, ← Real.sqrt_mul (half_pos (hc0 p₀)).le, h14, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hc0 _).le]
        exact inv_anti₀ (Real.sqrt_pos.2 (mul_pos (half_pos (hc0 p₀)) h10)) (Real.sqrt_le_sqrt
          (mul_le_mul hp2.le (sin_half_le_norm (hg0 _)) h10.le (hc0 _).le))
      have h14 : (√‖(ψ (q p)).2‖)⁻¹ ≤ (√(‖(ψ (q p₀)).2‖ / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 (half_pos h7)) (Real.sqrt_le_sqrt hp3.le)
      have h15 : 0 ≤ (√(c p₀ / 2))⁻¹ := by positivity
      have h16 : 0 ≤ (√(‖(ψ (q p₀)).2‖ / 2))⁻¹ := by positivity
      linarith [mul_le_mul_of_nonneg_left h11 h15, mul_le_mul_of_nonneg_left (h12.trans h11) h16]
    obtain ⟨K, hK⟩ : P (Icc 0 (2 * Real.pi) ×ˢ C) := (isCompact_Icc.prod hC).induction_on
      ⟨0, by simp⟩ (fun s s' hs ⟨K, hK⟩ => ⟨K, fun p hp => hK p (hs hp)⟩) (fun _ _ => h4)
        fun p₀ _ => (h5 p₀).imp fun s hs => ⟨mem_nhdsWithin_of_mem_nhds hs.1, hs.2⟩
    exact ⟨K, fun t ht x hx => hK (t, x) ⟨Ioo_subset_Icc_self ht, hx⟩ ⟨ht, trivial⟩⟩

end FurtherProofs.Orbifold
