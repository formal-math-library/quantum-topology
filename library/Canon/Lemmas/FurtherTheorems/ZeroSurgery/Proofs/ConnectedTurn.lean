/-
Maps to the circle with connected level one in the upper part of the edge.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.TurningInClass
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet

/-!
# Maps with connected level in the upper part of the edge

The rim of a sheet has finitely many components in `R₊`.  For each of them there is a map to the
circle that turns once across this component and is minus one elsewhere.  The sheet map is their
product up to a turn, so if it is not zero on `R₊`, then one of them is not.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_connectedTurn`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real ComplexConjugate

namespace FurtherTheorems.ZeroSurgery

/-- A smooth odd angle from minus a half turn to a half turn, reached off a short interval. -/
private theorem exists_snap {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ Monotone s ∧ s 0 = 0 ∧ deriv s 0 ≠ 0 ∧ (∀ t, |s t| ≤ π) ∧
      (∀ t, s t = 0 → t = 0) ∧ ∀ t, ρ ≤ |t| → |s t| = π := by
  set s : ℝ → ℝ := fun u => π * (2 * Real.smoothTransition ((u / ρ + 1) / 2) - 1)
  have hπ := Real.pi_pos
  have hm : Monotone s := fun a b hab => by
    have := Real.smoothTransition.monotone (show (a / ρ + 1) / 2 ≤ (b / ρ + 1) / 2 by gcongr)
    exact mul_le_mul_of_nonneg_left (by linarith) hπ.le
  have h0 : s 0 = 0 := by
    show π * (2 * Real.smoothTransition (((0 : ℝ) / ρ + 1) / 2) - 1) = 0
    rw [zero_div, zero_add, smoothTransition_half]
    ring
  refine ⟨s, contDiff_const.mul ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_id.div_const _).add contDiff_const).div_const _))).sub contDiff_const), hm, h0, ?_,
    fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have h1 : HasDerivAt (fun u : ℝ => (u / ρ + 1) / 2) ((1 / ρ) / 2) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).div_const ρ).add_const 1).div_const 2
    have h2 : HasDerivAt s (π * (2 * (2 * ((1 / ρ) / 2)))) 0 :=
      (((smoothTransition_hasDerivAt_half.comp_of_eq (0 : ℝ) h1 (by simp)).const_mul 2).sub_const
        1).const_mul π
    rw [h2.deriv]
    positivity
  · rw [abs_mul, abs_of_pos hπ]
    refine mul_le_of_le_one_right hπ.le (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [Real.smoothTransition.nonneg ((u / ρ + 1) / 2),
        Real.smoothTransition.le_one ((u / ρ + 1) / 2)]
  · have he : Real.smoothTransition ((u / ρ + 1) / 2) = 1 / 2 := by
      have : 2 * Real.smoothTransition ((u / ρ + 1) / 2) - 1 = 0 :=
        (mul_eq_zero.1 hu).resolve_left hπ.ne'
      linarith
    rcases le_or_gt ((u / ρ + 1) / 2) 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h] at he; norm_num at he
    rcases le_or_gt 1 ((u / ρ + 1) / 2) with h' | h'
    · rw [Real.smoothTransition.one_of_one_le h'] at he; norm_num at he
    have := smoothTransition_strictMonoOn.injOn ⟨h.le, h'.le⟩ ⟨by norm_num, by norm_num⟩
      (he.trans smoothTransition_half.symm)
    have h3 : u / ρ = 0 := by linarith
    simpa [hρ.ne'] using h3
  · rcases le_abs'.1 hu with h | h
    · have h1 : u / ρ ≤ -1 := by rw [div_le_iff₀ hρ]; linarith
      simp [s, Real.smoothTransition.zero_of_nonpos (show (u / ρ + 1) / 2 ≤ 0 by linarith),
        abs_of_pos hπ]
    · have h1 : 1 ≤ u / ρ := by rw [le_div_iff₀ hρ]; linarith
      norm_num [s, Real.smoothTransition.one_of_one_le (show 1 ≤ (u / ρ + 1) / 2 by linarith),
        abs_of_pos hπ]

/-- A set that is convex in a chart is a neighbourhood of a point within its component. -/
private theorem connectedComponentIn_mem_nhdsWithin {N V : Type*} [TopologicalSpace N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A O : Set N} {C : Set V} (hC : Convex ℝ C)
    (e : OpenPartialHomeomorph N V) {x : N} (hx : x ∈ e.source) (hO : O ∈ 𝓝 x) (hxA : x ∈ A)
    (h : ∀ y ∈ e.source, y ∈ O → (y ∈ A ↔ e y ∈ C)) : connectedComponentIn A x ∈ 𝓝[A] x := by
  have h1 : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx)) ((e.symm.continuousAt
      (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 h1
  have h2 : IsPreconnected (e.symm '' (C ∩ ball (e x) ε)) :=
    (hC.inter (convex_ball _ _)).isPreconnected.image _ (e.symm.continuousOn.mono fun v hv =>
      (hεO hv.2).1)
  have h3 : e.symm '' (C ∩ ball (e x) ε) ⊆ A := by
    rintro _ ⟨v, hv, rfl⟩
    exact (h _ (e.map_target (hεO hv.2).1) (hεO hv.2).2).2 (by
      rw [e.right_inv (hεO hv.2).1]
      exact hv.1)
  have h4 (y) (hy : y ∈ e.source) (hyB : e y ∈ ball (e x) ε) (hyA : y ∈ A) :
      y ∈ e.symm '' (C ∩ ball (e x) ε) :=
    ⟨e y, ⟨(h y hy (by simpa [e.left_inv hy] using (hεO hyB).2)).1 hyA, hyB⟩, e.left_inv hy⟩
  refine mem_nhdsWithin.2 ⟨_, e.isOpen_inter_preimage isOpen_ball, ⟨hx, mem_ball_self hε⟩,
    fun y hy => h2.subset_connectedComponentIn (h4 x hx (mem_ball_self hε) hxA) h3
      (h4 y hy.1.1 hy.1.2 hy.2)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {Q : Piece M} {φ : M → ℂ}

/-- The rim of a sheet has finitely many components in the upper part of the edge. -/
private theorem finite_components (hφ : Q.IsSheet φ) :
    (connectedComponentIn (Q.rim φ ∩ Q.rPlus) '' (Q.rim φ ∩ Q.rPlus)).Finite := by
  have hA : IsCompact (Q.rim φ ∩ Q.rPlus) := hφ.isCompact_rim.inter_right
    ((isClosed_eq Q.continuous_height continuous_const).inter
      (isClosed_le continuous_const Q.contMDiff_sign.continuous))
  obtain ⟨t, ht, htA⟩ := hA.elim_nhdsWithin_subcover (connectedComponentIn (Q.rim φ ∩ Q.rPlus))
    fun x hx => by
      have hre : {y | 0 < (φ y).re} ∈ 𝓝 x :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
          (by simp [hx.1.2])
      have hφ1 (y) (hy : 0 < (φ y).re) (h0 : Q.height y = 0) : φ y = 1 ↔ (φ y).im = 0 :=
        ⟨fun h => by simp [h], fun h => hφ.eq_one_of_im_eq_zero h0.ge h hy.le⟩
      rcases hx.2.2.eq_or_lt with h0 | h0
      · obtain ⟨e, hxe, he⟩ := exists_submersionChart
          (Q.isCompactSide.contMDiff.prodMk_space (Q.contMDiff_sign.prodMk_space hφ.contMDiff_im))
          (hφ.transverse_sutures x hx.1.1 h0.symm hx.1.2) (k := 0) (by simp)
        refine connectedComponentIn_mem_nhdsWithin
          (C := {v | v.1.1 = 0 ∧ 0 ≤ v.1.2.1 ∧ v.1.2.2 = 0}) (fun v hv w hw a b ha hb _ => ?_) e hxe
          hre hx fun y hy hyO => ?_
        · simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hv hw ⊢
          rw [hv.1, hw.1, hv.2.2, hw.2.2]
          exact ⟨by simp, add_nonneg (mul_nonneg ha hv.2.1) (mul_nonneg hb hw.2.1), by simp⟩
        · rw [mem_ofPred_eq, he y hy]
          exact ⟨fun h => ⟨h.1.1, h.2.2, (hφ1 y hyO h.1.1).1 h.1.2⟩,
            fun h => ⟨⟨h.1, (hφ1 y hyO h.1).2 h.2.2⟩, h.1, h.2.1⟩⟩
      · obtain ⟨e, hxe, he⟩ := exists_submersionChart
          (Q.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im)
          (hφ.transverse x hx.1.1 hx.1.2) (k := 1) (by simp)
        refine connectedComponentIn_mem_nhdsWithin (C := {v | v.1 = 0})
          (fun v hv w hw a b _ _ _ => by
            simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst] at hv hw ⊢
            simp [hv, hw]) e hxe (inter_mem hre ((isOpen_lt continuous_const
            Q.contMDiff_sign.continuous).mem_nhds h0)) hx fun y hy hyO => ?_
        rw [mem_ofPred_eq, he y hy, Prod.mk_eq_zero]
        exact ⟨fun h => ⟨h.1.1, (hφ1 y hyO.1 h.1.1).1 h.1.2⟩,
          fun h => ⟨⟨h.1, (hφ1 y hyO.1 h.1).2 h.2⟩, h.1, hyO.2.le⟩⟩
  refine (t.finite_toSet.image (connectedComponentIn (Q.rim φ ∩ Q.rPlus))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htA hx)
  exact ⟨y, hy, connectedComponentIn_eq hxy⟩

/-- Near each point of `R₊` the map `g` is `φ` followed by the turn `s` if the point lies in `O` and
has value near one, and minus one if not. -/
private structure IsPartTurn (Q : Piece M) (φ : M → ℂ) (r : ℝ) (s : ℝ → ℝ) (O : Set M)
    (g : M → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g
  isOpen : IsOpen O
  isClosed : IsClosed ({x ∈ Q.rPlus | r ≤ (φ x).re} ∩ O)
  near : ∀ x ∈ Q.rPlus,
    (x ∈ O ∧ r ≤ (φ x).re) ∧ g =ᶠ[𝓝 x] (fun y => (Circle.exp (s (φ y).im) : ℂ)) ∨
    ¬ (x ∈ O ∧ r ≤ (φ x).re) ∧ g =ᶠ[𝓝 x] fun _ => -1

/-- A sheet gives such a map for each component of its rim in `R₊`. -/
private theorem exists_isPartTurn [T2Space M] [SigmaCompactSpace M] (hφ : Q.IsSheet φ) :
    ∃ (r : ℝ) (s : ℝ → ℝ) (O : Set M → Set M) (g : Set M → M → ℂ), r ∈ Ioo 0 1 ∧ ContDiff ℝ ∞ s ∧
      Monotone s ∧ s 0 = 0 ∧ deriv s 0 ≠ 0 ∧ (∀ t, |s t| ≤ π) ∧ (∀ t, s t = 0 → t = 0) ∧
      (connectedComponentIn (Q.rim φ ∩ Q.rPlus) '' (Q.rim φ ∩ Q.rPlus)).PairwiseDisjoint O ∧
      (∀ C ∈ connectedComponentIn (Q.rim φ ∩ Q.rPlus) '' (Q.rim φ ∩ Q.rPlus), C ⊆ O C ∧
        IsPartTurn Q φ r s (O C) (g C)) ∧
      ∀ x ∈ Q.rPlus, r ≤ (φ x).re →
        ∃ C ∈ connectedComponentIn (Q.rim φ ∩ Q.rPlus) '' (Q.rim φ ∩ Q.rPlus), x ∈ O C := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  set A := Q.rim φ ∩ Q.rPlus
  set 𝒞 := connectedComponentIn A '' A
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have hRc : IsCompact Q.rPlus := Q.isCompact_edge.inter_right
    (isClosed_le continuous_const Q.contMDiff_sign.continuous)
  have hA : IsCompact A := hφ.isCompact_rim.inter_right hRc.isClosed
  have hfin : 𝒞.Finite := finite_components hφ
  have hCc (C) (hC : C ∈ 𝒞) : IsCompact C := by
    obtain ⟨x, hx, rfl⟩ := hC
    exact hA.of_isClosed_subset (isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset _ _) hA.isClosed)))
      (connectedComponentIn_subset _ _)
  have hdis : 𝒞.PairwiseDisjoint (𝓝ˢ : Set M → Filter M) := fun C hC D hD hCD => by
    refine separatedNhds_iff_disjoint.1 (.of_isCompact_isCompact (hCc C hC) (hCc D hD) ?_)
    obtain ⟨x, hx, rfl⟩ := hC
    obtain ⟨y, hy, rfl⟩ := hD
    exact disjoint_left.2 fun z hz hz' =>
      hCD ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  obtain ⟨O, hO, hOd⟩ := hdis.exists_mem_filter_basis hfin fun C => hasBasis_nhdsSet C
  have hnorm (x) (hx : x ∈ Q.rPlus) : (φ x).re ^ 2 + (φ x).im ^ 2 = 1 := by
    have h := Complex.sq_norm (φ x)
    rw [hφ.norm_eq_one x hx.1.ge, Complex.normSq_apply] at h
    linarith
  obtain ⟨r, hr, hr1⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Q.rPlus, r ≤ (φ x).re → ∃ C ∈ 𝒞, x ∈ O C := by
    have hOu : IsOpen (⋃ C ∈ 𝒞, O C) := isOpen_biUnion fun C _ => (hO C).1
    obtain ⟨m, hm, hmK⟩ := (hRc.diff hOu).exists_forall_le' (f := fun x => 1 - (φ x).re) (a := 0)
      (continuous_const.sub hre).continuousOn fun x hx => by
        by_contra! h0
        have h1 := hnorm x hx.1
        have h2 : φ x = 1 := Complex.ext (by rw [Complex.one_re]; nlinarith)
          (by rw [Complex.one_im]; nlinarith)
        have h3 : x ∈ A := ⟨⟨hx.1.1, h2⟩, hx.1⟩
        exact hx.2 (mem_biUnion (mem_image_of_mem _ h3) ((hO _).2 (mem_connectedComponentIn h3)))
    refine ⟨max (1 / 2) (1 - m / 2), ⟨by positivity, max_lt (by norm_num) (by linarith)⟩,
      fun x hx hxr => by_contra fun h => ?_⟩
    have h1 := hmK x ⟨hx, by simpa using h⟩
    linarith [(le_max_right _ _).trans hxr]
  obtain ⟨s, hs, hsm, hs0, hsd, hsπ, hs1, hsρ⟩ := exists_snap (show 0 < 1 - r by linarith [hr.2])
  have hT : IsClosed {x ∈ Q.rPlus | r ≤ (φ x).re} :=
    hRc.isClosed.inter (isClosed_le continuous_const hre)
  have hg (C) (hC : C ∈ 𝒞) : ∃ g, IsPartTurn Q φ r s (O C) g := by
    have hK : {x ∈ Q.rPlus | r ≤ (φ x).re} ∩ O C =
        {x ∈ Q.rPlus | r ≤ (φ x).re} \ ⋃ D ∈ 𝒞 \ {C}, O D := by
      ext x
      refine and_congr_right fun hx => ⟨fun h h' => ?_, fun h => ?_⟩
      · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 h'
        exact disjoint_left.1 (hOd hC hD.1 (Ne.symm hD.2)) h hxD
      · obtain ⟨D, hD, hxD⟩ := hr1 x hx.1 hx.2
        by_cases hDC : D = C
        · exact hDC ▸ hxD
        · exact (h (mem_biUnion ⟨hD, hDC⟩ hxD)).elim
    have hK₁ : IsClosed ({x ∈ Q.rPlus | r ≤ (φ x).re} ∩ O C) :=
      hK ▸ hT.sdiff (isOpen_biUnion fun D _ => (hO D).1)
    have hK₂ : IsClosed ({x ∈ Q.rPlus | r ≤ (φ x).re} \ O C ∪ {x ∈ Q.rPlus | (φ x).re ≤ 0}) :=
      (hT.sdiff (hO C).1).union (hRc.isClosed.inter (isClosed_le hre continuous_const))
    obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3) hK₂ hK₁
      (disjoint_left.2 fun x hx hx' => hx.elim (fun h => h.2 hx'.2) fun h => by
        linarith [h.2, hx'.1.2, hr.1])
    rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
    refine ⟨fun x => -1 + (χ x : ℂ) * ((Circle.exp (s (φ x).im) : ℂ) + 1), ?_, (hO C).1, hK₁,
      fun x hx => ?_⟩
    · exact (show ContDiff ℝ ∞ fun q : ℝ × ℂ =>
          -1 + (q.1 : ℂ) * ((Circle.exp (s q.2.im) : ℂ) + 1) by
        simp only [Circle.coe_exp]
        exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
          (((Complex.ofRealCLM.contDiff.comp (hs.comp (Complex.imCLM.contDiff.comp
            contDiff_snd))).mul contDiff_const).cexp.add contDiff_const))).contMDiff.comp
              (χ.contMDiff.prodMk_space hφ.contMDiff)
    · by_cases h : x ∈ O C ∧ r ≤ (φ x).re
      · refine .inl ⟨h, ?_⟩
        filter_upwards [hχ1 x ⟨⟨hx, h.2⟩, h.1⟩] with y hy
        simp [hy]
      refine .inr ⟨h, ?_⟩
      rcases le_or_gt (φ x).re 0 with h0 | h0
      · filter_upwards [hχ0 x (.inr ⟨hx, h0⟩)] with y hy
        simp [hy]
      rcases le_or_gt r (φ x).re with h1 | h1
      · filter_upwards [hχ0 x (.inl ⟨⟨hx, h1⟩, fun h' => h ⟨h', h1⟩⟩)] with y hy
        simp [hy]
      have h2 : 1 - r < |(φ x).im| := by
        have h3 := hnorm x hx
        nlinarith [sq_abs (φ x).im, abs_nonneg (φ x).im]
      filter_upwards [((Complex.continuous_im.comp hφ.contMDiff.continuous).abs.continuousAt
        (x := x)).eventually (lt_mem_nhds h2)] with y hy
      have h4 := hsρ (φ y).im hy.le
      have h5 : (Circle.exp (s (φ y).im) : ℂ) = -1 := by
        rcases (abs_eq Real.pi_pos.le).1 h4 with h6 | h6 <;> simp [h6]
      simp [h5]
  choose! g hg using hg
  exact ⟨r, s, O, g, hr, hs, hsm, hs0, hsd, hsπ, hs1, hOd, fun C hC => ⟨(hO C).2, hg C hC⟩, hr1⟩

/-- A turn by at most a half turn to the side of the imaginary part does not reach the antipode. -/
private theorem exp_ne_neg {s : ℝ → ℝ} (hs : Monotone s) (hs0 : s 0 = 0) (hsπ : ∀ t, |s t| ≤ π)
    {z : ℂ} (hz : 0 < z.re) : (Circle.exp (s z.im) : ℂ) ≠ -z := fun h => by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.neg_im] at h1
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.neg_re] at h2
  obtain ⟨hlo, hhi⟩ := abs_le.1 (hsπ z.im)
  have h3 : z.im = 0 := by
    rcases le_total z.im 0 with h' | h'
    · linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (hs0 ▸ hs h') hlo]
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi (hs0 ▸ hs h') hhi]
  rw [h3, hs0, Real.cos_zero] at h2
  linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- If the sheet map has no lift on `R₊`, that of some component has none. -/
private theorem exists_not_lift (hφ : Q.IsSheet φ) {r : ℝ} {s : ℝ → ℝ} {𝒞 : Set (Set M)}
    {O : Set M → Set M} {g : Set M → M → ℂ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : Monotone s)
    (hs0 : s 0 = 0) (hsπ : ∀ t, |s t| ≤ π) (h𝒞 : 𝒞.Finite) (hO : 𝒞.PairwiseDisjoint O)
    (hg : ∀ C ∈ 𝒞, IsPartTurn Q φ r s (O C) (g C))
    (hcov : ∀ x ∈ Q.rPlus, r ≤ (φ x).re → ∃ C ∈ 𝒞, x ∈ O C)
    (hl : ¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rPlus ∧ ∀ x ∈ Q.rPlus, (Circle.exp (θ x) : ℂ) = φ x) :
    ∃ C ∈ 𝒞, ¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rPlus ∧
      ∀ x ∈ Q.rPlus, (Circle.exp (θ x) : ℂ) = g C x := by
  classical
  by_contra! hall
  choose! θ hθ hθg using hall
  set a : M → ℝ := fun x => π + ∑ C ∈ h𝒞.toFinset, (θ C x + π)
  have ha : ContinuousOn a Q.rPlus := continuousOn_const.add (continuousOn_finsetSum _ fun C hC =>
    (hθ C (h𝒞.mem_toFinset.1 hC)).add continuousOn_const)
  have hexp (x) (hx : x ∈ Q.rPlus) :
      (Circle.exp (a x) : ℂ) = -∏ C ∈ h𝒞.toFinset, -g C x := by
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      neg_one_mul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine congrArg Neg.neg (Finset.prod_congr rfl fun C hC => ?_)
    rw [← hθg C (h𝒞.mem_toFinset.1 hC) x hx, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I, Circle.coe_exp, mul_neg_one]
  have hne (x) (hx : x ∈ Q.rPlus) : (Circle.exp (a x) : ℂ) ≠ -φ x := by
    rw [hexp x hx]
    by_cases h : r ≤ (φ x).re
    · obtain ⟨C, hC, hxC⟩ := hcov x hx h
      rw [Finset.prod_eq_single_of_mem C (h𝒞.mem_toFinset.2 hC) fun D hD hDC => ?_, neg_neg]
      · rcases (hg C hC).near x hx with h1 | h1
        · rw [h1.2.eq_of_nhds]
          exact exp_ne_neg hs hs0 hsπ (hr.1.trans_le h)
        · exact (h1.1 ⟨hxC, h⟩).elim
      · rcases (hg D (h𝒞.mem_toFinset.1 hD)).near x hx with h1 | h1
        · exact (disjoint_left.1 (hO (h𝒞.mem_toFinset.1 hD) hC hDC) h1.1.1 hxC).elim
        · rw [h1.2.eq_of_nhds, neg_neg]
    · rw [Finset.prod_eq_one fun D hD => ?_]
      · exact fun h1 => h (by rw [← neg_injective h1]; simpa using hr.2.le)
      · rcases (hg D (h𝒞.mem_toFinset.1 hD)).near x hx with h1 | h1
        · exact (h h1.1.2).elim
        · rw [h1.2.eq_of_nhds, neg_neg]
  have hn (x) (hx : x ∈ Q.rPlus) : ‖φ x * conj (Circle.exp (a x) : ℂ)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, hφ.norm_eq_one x hx.1.ge, one_mul]
  have hmul (x) : φ x * conj (Circle.exp (a x) : ℂ) * (Circle.exp (a x) : ℂ) = φ x := by
    rw [mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have hslit (x) (hx : x ∈ Q.rPlus) : φ x * conj (Circle.exp (a x) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! h0
    have hsq := Complex.sq_norm (φ x * conj (Circle.exp (a x) : ℂ))
    rw [hn x hx, Complex.normSq_apply, h0.2] at hsq
    have h1 : φ x * conj (Circle.exp (a x) : ℂ) = -1 :=
      Complex.ext (by rw [Complex.neg_re, Complex.one_re]; nlinarith [h0.1])
        (by rw [h0.2, Complex.neg_im, Complex.one_im, neg_zero])
    have h2 := hmul x
    rw [h1, neg_one_mul] at h2
    exact hne x hx (by rw [← h2, neg_neg])
  refine hl ⟨fun x => Complex.arg (φ x * conj (Circle.exp (a x) : ℂ)) + a x,
    ContinuousOn.add (fun x hx => (Complex.continuousAt_arg (hslit x hx)).comp_continuousWithinAt
      (f := fun y => φ y * conj (Circle.exp (a y) : ℂ)) ((hφ.contMDiff.continuous.continuousOn.mul
        (Complex.continuous_conj.comp_continuousOn (continuous_subtype_val.comp_continuousOn
          (Circle.exp.continuous.comp_continuousOn ha)))) x hx)) ha, fun x hx => ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I (φ x * conj (Circle.exp (a x) : ℂ))
  rw [hn x hx, Complex.ofReal_one, one_mul] at h1
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp (Complex.arg _), h1, hmul]

/-- Two angles of one map on a connected set differ by a constant. -/
private theorem sub_eq_sub {h k : ℝ → ℝ} {V : Set ℝ} (hV : IsPreconnected V)
    (hh : ContinuousOn h V) (hk : ContinuousOn k V)
    (he : ∀ t ∈ V, (Circle.exp (h t) : ℂ) = Circle.exp (k t)) {a b : ℝ} (ha : a ∈ V) (hb : b ∈ V) :
    h a - k a = h b - k b :=
  hV.constant_of_mapsTo (T := Circle.exp ⁻¹' {1}) ⟨(Circle.isCoveringMap_exp 1).1⟩ (hh.sub hk)
    (fun t ht => by simp [Circle.exp_sub, Subtype.ext (he t ht)]) ha hb

namespace IsPartTurn

variable {r : ℝ} {s : ℝ → ℝ} {O : Set M} {g : M → ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
private theorem norm_eq_one (hg : IsPartTurn Q φ r s O g) {x : M} (hx : x ∈ Q.rPlus) :
    ‖g x‖ = 1 := by
  rcases hg.near x hx with h | h
  · rw [h.2.eq_of_nhds, Circle.norm_coe]
  · rw [h.2.eq_of_nhds, norm_neg, norm_one]

omit [IsManifold (𝓡 3) ∞ M] in
private theorem eq_one_iff (hg : IsPartTurn Q φ r s O g) (hφ : Q.IsSheet φ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs0 : s 0 = 0) (hsπ : ∀ t, |s t| ≤ π) (hs1 : ∀ t, s t = 0 → t = 0) {x : M}
    (hx : x ∈ Q.rPlus) : g x = 1 ↔ φ x = 1 ∧ x ∈ O := by
  rcases hg.near x hx with h | h
  · rw [h.2.eq_of_nhds, and_iff_left h.1.1, Circle.coe_eq_one, Circle.exp_eq_one]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun h1 => ⟨0, by simp [h1, hs0]⟩⟩
    obtain ⟨h1, h2⟩ := abs_le.1 (hsπ (φ x).im)
    have h3 := Real.pi_pos
    have h4 : (-1 : ℝ) < n := by nlinarith
    have h5 : (n : ℝ) < 1 := by nlinarith
    have h6 : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩
    obtain rfl : n = 0 := by omega
    exact hφ.eq_one_of_im_eq_zero hx.1.ge (hs1 _ (by simpa using hn)) (hr.1.le.trans h.1.2)
  · rw [h.2.eq_of_nhds]
    exact ⟨fun h1 => by norm_num at h1, fun h1 => (h.1 ⟨h1.2, by simpa [h1.1] using hr.2.le⟩).elim⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Along a suture the angle is monotone if that of the sheet map is. -/
private theorem exists_monotone (hg : IsPartTurn Q φ r s O g) (hφ : Continuous φ) (hr : 0 < r)
    (hs : Monotone s) (hsc : Continuous s) {p : ℝ → M} (hp : Continuous p)
    (hpR : ∀ t, p t ∈ Q.rPlus) {θ : ℝ → ℝ} (hθ : Continuous θ) (hθm : Monotone θ)
    (hθφ : ∀ t, (Circle.exp (θ t) : ℂ) = φ (p t)) :
    ∃ η : ℝ → ℝ, Continuous η ∧ Monotone η ∧ ∀ t, (Circle.exp (η t) : ℂ) = g (p t) := by
  obtain ⟨L, hL, hLe⟩ := exists_circleExp_lift (X := ℝ)
    (f := fun t => (⟨g (p t), mem_sphere_zero_iff_norm.2 (hg.norm_eq_one (hpR t))⟩ : Circle))
    ((hg.contMDiff.continuous.comp hp).subtype_mk _) 0
  have hηe (t) : (Circle.exp (2 * π * L t) : ℂ) = g (p t) := congrArg Subtype.val (hLe t)
  have hη : Continuous fun t => 2 * π * L t := continuous_const.mul hL
  refine ⟨fun t => 2 * π * L t, hη, monotone_of_forall_monotoneOn_nhds fun t => ?_, hηe⟩
  rcases hg.near _ (hpR t) with h | h
  · have hev : ∀ᶠ u in 𝓝 t, g (p u) = Circle.exp (s (φ (p u)).im) ∧ 0 < (φ (p u)).re :=
      (hp.continuousAt.eventually h.2).and (((Complex.continuous_re.comp
        (hφ.comp hp)).continuousAt (x := t)).eventually (lt_mem_nhds (hr.trans_le h.1.2)))
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hev
    refine ⟨_, ball_mem_nhds t hε, fun a ha b hb hab => ?_⟩
    have hsub : Icc a b ⊆ ball t ε := (convex_ball t ε).ordConnected.out ha hb
    have hsin : Real.sin (θ a) ≤ Real.sin (θ b) := by
      refine (strictMonoOn_of_deriv_pos (convex_Icc (θ a) (θ b)) Real.continuous_sin.continuousOn
        fun z hz => ?_).monotoneOn ⟨le_rfl, hθm hab⟩ ⟨hθm hab, le_rfl⟩ (hθm hab)
      rw [interior_Icc] at hz
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hab hθ.continuousOn ⟨hz.1.le, hz.2.le⟩
      rw [Real.deriv_sin]
      simpa [← hθφ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using (hεV (hsub hu)).2
    have key := sub_eq_sub (h := fun t => 2 * π * L t) (k := fun u => s (Real.sin (θ u)))
      (convex_ball t ε).isPreconnected hη.continuousOn
      (hsc.comp (Real.continuous_sin.comp hθ)).continuousOn (fun u hu => by
        rw [hηe, (hεV hu).1, ← hθφ, Circle.coe_exp (θ u), Complex.exp_ofReal_mul_I_im]) ha hb
    dsimp only at key ⊢
    linarith [hs hsin]
  · obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (hp.continuousAt.eventually h.2)
    refine ⟨_, ball_mem_nhds t hε, fun a ha b hb _ => le_of_eq ?_⟩
    have key := sub_eq_sub (h := fun t => 2 * π * L t) (k := fun _ => π)
      (convex_ball t ε).isPreconnected hη.continuousOn continuousOn_const (fun u hu => by
        rw [hηe, hεV hu, Circle.coe_exp, Complex.exp_pi_mul_I]) ha hb
    exact sub_left_injective key

omit [IsManifold (𝓡 3) ∞ M] in
/-- On a suture on which it misses one it is minus one, if the sheet map is. -/
private theorem eq_neg_one (hg : IsPartTurn Q φ r s O g) (hr : r ∈ Ioo (0 : ℝ) 1) (hs0 : s 0 = 0)
    {p : ℝ → M} (hp : Continuous p) (hpR : ∀ t, p t ∈ Q.rPlus) (hp2 : Periodic p (2 * π))
    {θ : ℝ → ℝ} (hθ : Continuous θ) (hθm : Monotone θ) (hθφ : ∀ t, (Circle.exp (θ t) : ℂ) = φ (p t))
    (hmiss : (∀ t, φ (p t) ≠ 1) → ∀ t, φ (p t) = -1) (h1 : ∀ t, g (p t) ≠ 1) (t : ℝ) :
    g (p t) = -1 := by
  have hcos (u) : (φ (p u)).re = Real.cos (θ u) := by
    rw [← hθφ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rcases hg.near _ (hpR t) with ⟨h, -⟩ | h
  swap
  · exact h.2.eq_of_nhds
  exfalso
  -- a value over one next to the angle at `t`
  set m : ℤ := round (θ t / (2 * π))
  have hm : |θ t - m * (2 * π)| ≤ π := by
    have h2 := abs_sub_round (θ t / (2 * π))
    rw [show θ t - m * (2 * π) = (θ t / (2 * π) - m) * (2 * π) by field_simp, abs_mul,
      abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_pos]
  obtain ⟨t', ht'⟩ : ∃ t', θ t' = m * (2 * π) := by
    have hper (a b : ℝ) : θ (a + 2 * π) - θ a = θ (b + 2 * π) - θ b :=
      sub_eq_sub (h := fun u => θ (u + 2 * π)) isPreconnected_univ
        (hθ.comp (continuous_add_const _)).continuousOn hθ.continuousOn
        (fun u _ => by rw [hθφ, hθφ, hp2]) (mem_univ a) (mem_univ b)
    obtain ⟨δ, hδ⟩ : ∃ δ, ∀ u, θ (u + 2 * π) = θ u + δ :=
      ⟨θ (0 + 2 * π) - θ 0, fun u => by linarith [hper u 0]⟩
    have hδ0 : 0 ≤ δ := by linarith [hδ 0, hθm (show (0 : ℝ) ≤ 0 + 2 * π by positivity)]
    rcases hδ0.eq_or_lt with h0 | h0
    · -- a constant angle
      obtain ⟨t₁, ht₁⟩ : ∃ t₁, φ (p t₁) = 1 := by
        by_contra! h2
        have h3 := h.2
        rw [hmiss h2 t] at h3
        norm_num at h3
        linarith [hr.1]
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (Subtype.ext ((hθφ t₁).trans ht₁) :
        Circle.exp (θ t₁) = 1)
      have h2 : θ t = θ t₁ := by
        have h3 := eq_of_monotone_of_periodic (h := fun u => θ (2 * π * u))
          (fun a b hab => hθm (by gcongr)) (fun u => by
            have h3 := hδ (2 * π * u)
            rw [← h0, add_zero] at h3
            simpa only [mul_add, mul_one] using h3) (t / (2 * π)) (t₁ / (2 * π))
        simpa only [mul_div_cancel₀ _ Real.two_pi_pos.ne'] using h3
      rw [h2, hk, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hm
      have h3 : |((k - m : ℤ) : ℝ)| < 1 := by
        push_cast
        nlinarith [Real.pi_pos]
      rw [← Int.cast_abs] at h3
      have h4 : |k - m| < 1 := by exact_mod_cast h3
      exact ⟨t₁, by rw [hk, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h4)]⟩
    · -- an angle that grows
      have hn (n : ℕ) : θ (n * (2 * π)) = θ 0 + n * δ ∧ θ (-(n * (2 * π))) = θ 0 - n * δ := by
        induction n with
        | zero => simp
        | succ n ih =>
          have h2 := hδ (n * (2 * π))
          have h3 := hδ (-((n + 1) * (2 * π)))
          rw [show -((n + 1) * (2 * π)) + 2 * π = -(n * (2 * π)) by ring, ih.2] at h3
          push_cast
          exact ⟨by rw [add_mul, one_mul, h2, ih.1]; ring, by linarith⟩
      obtain ⟨n, hn'⟩ := exists_nat_ge (|m * (2 * π) - θ 0| / δ)
      rw [div_le_iff₀ h0] at hn'
      exact mem_range_of_exists_le_of_exists_ge hθ
        ⟨_, (hn n).2.le.trans (by linarith [neg_abs_le (m * (2 * π) - θ 0)])⟩
        ⟨_, (by linarith [le_abs_self (m * (2 * π) - θ 0)] : _ ≤ _).trans (hn n).1.ge⟩
  -- between the two times the values stay near one
  have hT (u) (hu : u ∈ uIcc t t') : r ≤ (φ (p u)).re := by
    have h2 : |θ u - m * (2 * π)| ≤ |θ t - m * (2 * π)| := by
      rcases le_total t t' with h' | h'
      · rw [uIcc_of_le h'] at hu
        rw [← ht', abs_of_nonpos (sub_nonpos.2 (hθm hu.2)), abs_of_nonpos (sub_nonpos.2 (hθm h'))]
        linarith [hθm hu.1]
      · rw [uIcc_of_ge h'] at hu
        rw [← ht', abs_of_nonneg (sub_nonneg.2 (hθm hu.1)), abs_of_nonneg (sub_nonneg.2 (hθm h'))]
        linarith [hθm hu.2]
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hm h2
    rw [Real.cos_abs, Real.cos_abs, Real.cos_sub_int_mul_two_pi, Real.cos_sub_int_mul_two_pi,
      ← hcos, ← hcos] at h3
    exact h.2.trans h3
  have hO : uIcc t t' ⊆ p ⁻¹' O := by
    have h2 := isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_uIcc (a := t) (b := t'))
      (p ⁻¹' O) (p ⁻¹' ({x ∈ Q.rPlus | r ≤ (φ x).re} ∩ O)ᶜ) (hg.isOpen.preimage hp)
      (hg.isClosed.isOpen_compl.preimage hp) (fun u _ => or_iff_not_imp_left.2 fun h' h2 => h' h2.2)
      (eq_empty_of_forall_notMem fun u hu => hu.2.2 ⟨⟨hpR u, hT u hu.1⟩, hu.2.1⟩)
    exact h2.resolve_right fun h' => h' left_mem_uIcc ⟨⟨hpR t, h.2⟩, h.1⟩
  rcases hg.near _ (hpR t') with h' | h'
  · refine h1 t' (h'.2.eq_of_nhds.trans ?_)
    rw [← hθφ, ht', Circle.coe_exp (m * (2 * π)), Complex.exp_ofReal_mul_I_im,
      show Real.sin (m * (2 * π)) = 0 by
        simpa using Real.sin_add_int_mul_two_pi 0 m, hs0, Circle.exp_zero, Circle.coe_one]
  · exact h'.1 ⟨hO right_mem_uIcc, hT t' right_mem_uIcc⟩

end IsPartTurn

omit [IsManifold (𝓡 3) ∞ M] in
/-- Turning one coordinate by a regular function keeps a map submersive. -/
private theorem surjective_turn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V}
    {x : M} (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F x)
    (hFs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) F x)) (ℓ : V →L[ℝ] ℝ) {e : V} (he : ℓ e = 1)
    (hx : ℓ (F x) = 0) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hs0 : s 0 = 0) (hsd : deriv s 0 ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V)
      (fun y => F y + (Real.sin (s (ℓ (F y))) - ℓ (F y)) • e) x) := by
  have h1 : HasDerivAt (fun u => Real.sin (s u)) (deriv s 0) (ℓ (F x)) := by
    rw [hx]
    simpa [hs0] using ((hs.differentiable (by simp)) 0).hasDerivAt.sin
  have h2 : HasFDerivAt (fun v => v + (Real.sin (s (ℓ v)) - ℓ v) • e)
      (ContinuousLinearMap.id ℝ V + (deriv s 0 • ℓ - ℓ).smulRight e) (F x) :=
    (hasFDerivAt_id _).add (((h1.comp_hasFDerivAt (F x) ℓ.hasFDerivAt).sub
      ℓ.hasFDerivAt).smul_const e)
  refine Piece.surjective_mfderiv_comp h2.differentiableAt hF ?_ hFs
  rw [h2.fderiv]
  refine fun w => ⟨w + ((deriv s 0)⁻¹ * ℓ w - ℓ w) • e, ?_⟩
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    sub_apply, FunLike.coe_smul, Pi.smul_apply, map_add, map_smul, he, smul_eq_mul, mul_one]
  match_scalars
  · ring
  · field_simp
    ring

variable [T2Space M] [SigmaCompactSpace M]

/-- **A connected level.**  A class of an unfilled piece that is not zero on `R₊` gives a map to the
circle that is not zero on `R₊` either and has connected, transversal level one there. -/
theorem exists_connectedTurn (hQ : Q.filled = ∅) {β : M → Circle} (hβ : ContinuousOn β Q.side)
    (hβl : ¬ HasLiftOn β Q.rPlus) :
    ∃ g : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ x ∈ Q.rPlus, ‖g x‖ = 1) ∧
      (∀ x ∈ Q.rPlus, g x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (Q.height y, (g y).im)) x)) ∧
      (∀ x ∈ Q.sutures, g x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (Q.height y, Q.sign y, (g y).im)) x)) ∧
      IsConnected {x ∈ Q.rPlus | g x = 1} ∧
      (¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rPlus ∧ ∀ x ∈ Q.rPlus, (Circle.exp (θ x) : ℂ) = g x) ∧
      Q.IsTurningOnSutures g ∧
      ∀ x ∈ Q.sutures, ((∀ y ∈ connectedComponentIn Q.sutures x, g y ≠ 1) →
          ∀ y ∈ connectedComponentIn Q.sutures x, g y = -1) ∧
        ∃ (c : connectedComponentIn Q.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
          ∀ t, (Circle.exp (θ t) : ℂ) = g (c.symm (Circle.exp t)) := by
  have hRs : Q.rPlus ⊆ Q.side := fun x hx => hx.1.ge
  obtain ⟨φ, -, D, hφ, -, -, hD, hφβ, hφm⟩ := Piece.exists_turning_sheet_of_not_hasLiftOn hβ
    (by rw [hQ]; exact ⟨0, continuousOn_empty _, fun x hx => hx.elim⟩) fun h => hβl (h.mono hRs)
  obtain ⟨r, s, O, g, hr, hs, hsm, hs0, hsd, hsπ, hs1, hO, hg, hcov⟩ := exists_isPartTurn hφ
  obtain ⟨C, hC, hCl⟩ := exists_not_lift hφ hr hsm hs0 hsπ (finite_components hφ) hO
    (fun C hC => (hg C hC).2) hcov fun ⟨θ, hθ, hθφ⟩ => hβl ⟨fun x => θ x - D x,
      hθ.sub (hD.mono hRs), fun x hx => Subtype.ext (by
        rw [Circle.exp_sub, Circle.coe_div, hθφ x hx, hφβ x (hRs hx),
          mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)])⟩
  obtain ⟨hCO, hgC⟩ := hg C hC
  have hone {x} (hx : x ∈ Q.rPlus) := hgC.eq_one_iff hφ hr hs0 hsπ hs1 hx
  have hnear {x} (hx : x ∈ Q.rPlus) (h1 : g C x = 1) : (φ x).im = 0 ∧
      ∀ᶠ y in 𝓝 x, (g C y).im = Real.sin (s (φ y).im) := by
    have h2 := (hone hx).1 h1
    refine ⟨by simp [h2.1], ?_⟩
    rcases hgC.near x hx with h | h
    · exact h.2.mono fun y hy => (congrArg Complex.im hy).trans (Complex.exp_ofReal_mul_I_im _)
    · exact (h.1 ⟨h2.2, by simpa [h2.1] using hr.2.le⟩).elim
  have hSR : Q.sutures ⊆ Q.rPlus := fun x hx => ⟨hx.1, hx.2.ge⟩
  have hh := Q.isCompactSide.contMDiff
  have hm (x) (hx : x ∈ Q.sutures) : ((∀ y ∈ connectedComponentIn Q.sutures x, g C y ≠ 1) →
      ∀ y ∈ connectedComponentIn Q.sutures x, g C y = -1) ∧
      ∃ (c : connectedComponentIn Q.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = g C (c.symm (Circle.exp t)) := by
    obtain ⟨h1, c, θ, hθ, hθm, hθφ⟩ := hφm x hx
    have hp : Continuous fun t => (c.symm (Circle.exp t) : M) :=
      continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
    have hpR (t) : (c.symm (Circle.exp t) : M) ∈ Q.rPlus :=
      hSR (connectedComponentIn_subset _ _ (c.symm (Circle.exp t)).2)
    have hall {q : M → Prop} : (∀ y ∈ connectedComponentIn Q.sutures x, q y) ↔
        ∀ t, q (c.symm (Circle.exp t)) :=
      ⟨fun h t => h _ (c.symm (Circle.exp t)).2, fun h y hy => by
        obtain ⟨t, ht⟩ := Circle.exp_surjective (c ⟨y, hy⟩)
        simpa [ht] using h t⟩
    refine ⟨?_, c, hgC.exists_monotone hφ.contMDiff.continuous hr.1 hsm hs.continuous hp hpR hθ hθm
      hθφ⟩
    rw [hall, hall]
    rw [hall, hall] at h1
    exact hgC.eq_neg_one hr hs0 hp hpR (fun t => by simp only [Circle.exp_add_two_pi]) hθ hθm hθφ h1
  refine ⟨g C, hgC.contMDiff, fun x => hgC.norm_eq_one, fun x hx h1 => ?_, fun x hx h1 => ?_, ?_,
    hCl, ?_, hm⟩
  · obtain ⟨h2, h3⟩ := hnear hx h1
    rw [Filter.EventuallyEq.mfderiv_eq (h3.mono fun y hy => Prod.ext ?_ ?_)]
    · exact surjective_turn ((hh.prodMk_space hφ.contMDiff_im) x |>.mdifferentiableAt (by simp))
        (hφ.transverse x hx.1 ((hone hx).1 h1).1) (.snd ℝ ℝ ℝ) (e := (0, 1)) rfl h2 hs hs0 hsd
    · simp
    · simp [hy]
  · obtain ⟨h2, h3⟩ := hnear (hSR hx) h1
    rw [Filter.EventuallyEq.mfderiv_eq (h3.mono fun y hy => Prod.ext ?_ (Prod.ext ?_ ?_))]
    · exact surjective_turn ((hh.prodMk_space (Q.contMDiff_sign.prodMk_space hφ.contMDiff_im)) x
        |>.mdifferentiableAt (by simp)) (hφ.transverse_sutures x hx.1 hx.2 ((hone (hSR hx)).1 h1).1)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) (e := (0, 0, 1)) rfl h2 hs hs0 hsd
    · simp
    · simp
    · simp [hy]
  · obtain ⟨x, hx, rfl⟩ := hC
    convert isConnected_connectedComponentIn_iff.2 hx using 1
    ext y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨h1, h2⟩ := (hone hy.1).1 hy.2
      have hyA : y ∈ Q.rim φ ∩ Q.rPlus := ⟨⟨hy.1.1, h1⟩, hy.1⟩
      by_contra h3
      refine disjoint_left.1
        (hO (mem_image_of_mem _ hx) (mem_image_of_mem _ hyA) fun h4 => h3 ?_) h2
        ((hg _ (mem_image_of_mem _ hyA)).1 (mem_connectedComponentIn hyA))
      exact h4 ▸ mem_connectedComponentIn hyA
    · have hyA := connectedComponentIn_subset _ _ hy
      exact ⟨hyA.2, (hone hyA.2).2 ⟨hyA.1.2, hCO hy⟩⟩
  · intro x hx
    obtain ⟨-, c, θ, hθ, hθm, hθg⟩ := hm x hx.1
    have hp : Continuous fun t => (c.symm (Circle.exp t) : M) :=
      continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
    have hpS (t) : (c.symm (Circle.exp t) : M) ∈ Q.sutures :=
      connectedComponentIn_subset _ _ (c.symm (Circle.exp t)).2
    have key (a b) (hab : a < b) (he : θ a = θ b) (h1 : g C (c.symm (Circle.exp a)) = 1) :
        False := by
      -- the points between lie in a finite set
      have := hφ.finite_rim_inter_sutures.to_subtype
      have hb : a < min b (a + 1) := lt_min hab (by linarith)
      have h2 := isPreconnected_Icc.constant_of_mapsTo (S := Icc a (min b (a + 1)))
        (T := Q.rim φ ∩ Q.sutures) ⟨inferInstance⟩ hp.continuousOn (fun t ht => by
          refine ⟨⟨(hpS t).1, ((hone (hSR (hpS t))).1 ?_).1⟩, hpS t⟩
          rw [← hθg, le_antisymm ((hθm (ht.2.trans (min_le_left _ _))).trans he.ge) (hθm ht.1), hθg,
            h1]) (left_mem_Icc.2 hb.le) (right_mem_Icc.2 hb.le)
      obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 (c.symm.injective (Subtype.ext h2.symm))
      have h3 := min_le_right b (a + 1)
      have hlo : (0 : ℝ) < m := by nlinarith [Real.pi_gt_three]
      have hhi : (m : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
      have : 0 < m ∧ m < 1 := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      omega
    refine .inr ⟨c, θ, hθ, hθg, fun a b hab ha => ?_⟩
    rcases lt_trichotomy a b with h | h | h
    · exact (key a b h hab ha).elim
    · exact h
    · exact (key b a h hab.symm (by rw [← hθg, ← hab, hθg, ha])).elim

end FurtherTheorems.ZeroSurgery
