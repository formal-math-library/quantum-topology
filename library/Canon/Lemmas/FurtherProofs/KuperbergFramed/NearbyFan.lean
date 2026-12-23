/-
Fans up to homotopy which are given near a handlebody only.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanTwist
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StartSetPath

/-!
# Fans up to homotopy near a handlebody

Whether a framing has a fan up to homotopy is seen near the handlebody: a path of frames which are
defined there is enough.  And the last two vectors of the framing do not matter where the first one
points out of the handlebody.

## Main results

* `FurtherProofs.KuperbergFramed.exists_homotopy_extension`: a homotopy over an open set which is
  constant at the start is continued from a compact subset.
* `FurtherProofs.KuperbergFramed.hasLooseFan_of_near`: the fans.
-/

open Set Filter Module Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan)
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

/-- **A homotopy over an open set**, constant at the start, is continued from a compact subset to
the whole space. -/
theorem exists_homotopy_extension {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TopologicalSpace Y] {V Q : Set X} (hV : IsOpen V) (hQ : IsCompact Q)
    (hQV : Q ⊆ V) {E : unitInterval × V → Y} (hE : Continuous E) {y : Y} (h0 : ∀ x, E (0, x) = y) :
    ∃ A : unitInterval × X → Y, Continuous A ∧ (∀ x, A (0, x) = y) ∧
      (∀ t (x : V), x.1 ∈ Q → A (t, x) = E (t, x)) ∧ ∀ z, A z = y ∨ ∃ w, A z = E w := by
  classical
  obtain ⟨K, hK, hQK, hKV⟩ := exists_compact_between hQ hV hQV
  obtain ⟨f, hf1, hf0, -, hf⟩ := exists_continuous_one_zero_of_isCompact hQ
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hQK)
  let r : X → unitInterval := fun x => ⟨f x, hf x⟩
  have hr : Continuous r := f.continuous.subtype_mk _
  let A : unitInterval × X → Y := fun z =>
    if hz : z.2 ∈ V then E (z.1 * r z.2, ⟨z.2, hz⟩) else y
  have hAV (t) (x : V) : A (t, x) = E (t * r x, x) := dif_pos x.2
  refine ⟨A, continuous_iff_continuousAt.2 fun z => ?_, fun x => ?_, fun t x hx => ?_, fun z => ?_⟩
  · by_cases hz : z.2 ∈ V
    · have h1 : Topology.IsOpenEmbedding
          (Prod.map id Subtype.val : unitInterval × V → unitInterval × X) :=
        .prodMap .id hV.isOpenEmbedding_subtypeVal
      refine (h1.continuousAt_iff (x := (z.1, ⟨z.2, hz⟩))).1 ?_
      have h2 : Continuous fun w : unitInterval × V => E (w.1 * r w.2, w.2) :=
        hE.comp (by fun_prop)
      exact (h2.congr fun w => (hAV w.1 w.2).symm).continuousAt
    · refine (continuousAt_const (y := y)).congr ?_
      filter_upwards [continuousAt_snd.eventually (hK.isClosed.isOpen_compl.eventually_mem
        fun h => hz (hKV h))] with w hw
      by_cases hw' : w.2 ∈ V
      · have h1 : r w.2 = 0 := Subtype.ext (hf0 fun h => hw (interior_subset h))
        rw [show A w = E (w.1 * r w.2, ⟨w.2, hw'⟩) from dif_pos hw', h1, mul_zero, h0]
      · exact (dif_neg hw' : A w = y).symm
  · by_cases hx : x ∈ V
    · rw [show A (0, x) = E (0 * r x, ⟨x, hx⟩) from dif_pos hx, zero_mul, h0]
    · exact dif_neg hx
  · rw [hAV, show r x = 1 from Subtype.ext (hf1 hx), mul_one]
  · by_cases hz : z.2 ∈ V
    exacts [.inr ⟨_, dif_pos hz⟩, .inl (dif_neg hz)]

/-- A rotation that keeps the first coordinate vector is a turn in the plane of the last two. -/
theorem exists_planeTurn_of_inner {B : EndThree} (hdet : 0 < B.det)
    (hB : ∀ u v, inner ℝ (B u) (B v) = inner ℝ u v)
    (h0 : B (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) :
    ∃ a : ℝ, (∀ v, planeTurn a v = B v) ∧ (Circle.exp (2 * π * a) : ℂ) =
      B (EuclideanSpace.single 1 1) 1 + B (EuclideanSpace.single 1 1) 2 * Complex.I := by
  set z : ℂ := B (EuclideanSpace.single 1 1) 1 + B (EuclideanSpace.single 1 1) 2 * Complex.I with hz
  have h1 : ‖z‖ = 1 := by
    have h2 := hB (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    rw [PiLp.inner_apply, Fin.sum_univ_three, apply_zero_of_inner hB h0] at h2
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [hz, sq] using h2
  have h3 : 2 * π * (z.arg / (2 * π)) = z.arg := mul_div_cancel₀ _ (by positivity)
  have h4 : (Circle.exp (2 * π * (z.arg / (2 * π))) : ℂ) = z := by
    rw [h3, Circle.coe_exp]
    simpa [h1] using Complex.norm_mul_exp_arg_mul_I z
  refine ⟨z.arg / (2 * π), planeTurn_eq_of_inner hdet hB h0 ?_ ?_, h4⟩
  · have h5 := congrArg Complex.re h4
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h5
    rw [h5]
    simp [hz]
  · have h5 := congrArg Complex.im h4
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h5
    rw [h5]
    simp [hz]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {L : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {V O : Set M}

/-- **A fan up to homotopy is seen near the handlebody**: it is enough to give the path of frames
over a neighbourhood `V`, and it may begin at a frame which differs from the framing by positive
factors and by the last two vectors, where the first vector points out of the handlebody. -/
theorem hasLooseFan_of_near (hσ : σ = 1 ∨ σ = -1) (hγ : ∀ j, Continuous (γ j)) (hχ : Continuous χ)
    (hh : Continuous h) (hF : IsFraming o F) (hV : IsOpen V)
    (hQV : {p | 0 ≤ σ * h p} ∪ χ '' startBall σ ⊆ V)
    (hL : Continuous fun q : (unitInterval × V) × VecThree =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hLo : ∀ t, ∀ p ∈ V, _root_.Orientation.map (Fin (finrank ℝ VecThree)) (L t p)
      ((Orientation.euclidean 3).toFun 0) = o.toFun p)
    (hδ : 0 < δ) (hp : ∀ t, IsSidePinned h σ γ χ δ (L t))
    (hΘ : IsFan (L 1) {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hO : IsOpen O) (hZO : sideZeros γ χ σ ⊆ O)
    (hFO : ∀ p ∈ O, p ∈ {p | 0 ≤ σ * h p} ∪ χ '' startBall σ → F p = L 0 p)
    (hout : ∀ p ∉ O, h p = 0 → σ * frameGradient F h p 0 < 0)
    (hvec : ∀ p, 0 ≤ σ * h p → ∃ c : ℝ, 0 < c ∧
      F p (EuclideanSpace.single 0 1) = c • L 0 p (EuclideanSpace.single 0 1)) :
    HasLooseFan o h σ γ χ F := by
  set Q := {p | 0 ≤ σ * h p} ∪ χ '' startBall σ
  have hQ : IsCompact Q := (isClosed_le continuous_const (continuous_const.mul hh)).isCompact.union
    ((isCompact_closedBall _ _).image hχ)
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hγQ (j z) : γ j z ∈ Q := .inl (by simp [eq_zero_of_isFan hσ0 hΘ j z])
  have hQ0 {p} (h0 : h p = 0) : p ∈ Q := .inl (by simp [h0])
  -- the framing in the frames at the start, and the frames for the scalar products between them
  let d : unitInterval × V → EndThree := fun z => frameRatio F (L z.1) z.2
  have hd : Continuous d := continuous_clm_apply.2 fun v =>
    hF.continuous_symm.comp (hL.comp (continuous_id.prodMk continuous_const))
  have hddet (z) : 0 < (d z).det := det_frameRatio_pos (hF.2 _) (hLo _ _ z.2.2)
  let A : V → EndThree := fun p => Ring.inverse (d (0, p))
  have hA : Continuous A :=
    continuous_ringInverse (hd.comp (Continuous.prodMk_right 0)) fun p => hddet _
  have hdA (p) : d (0, p) * A p = 1 := Ring.mul_inverse_cancel _ (isUnit_of_det_pos (hddet _))
  have hAd (p) : A p * d (0, p) = 1 := Ring.inverse_mul_cancel _ (isUnit_of_det_pos (hddet _))
  have hAF (p : V) (v) : L 0 p (A p v) = F p v := by
    have h1 : d (0, p) (A p v) = v := congrArg (fun B : EndThree => B v) (hdA p)
    have h2 : (F p).symm (L 0 p (A p v)) = v := h1
    rw [← h2, LinearEquiv.apply_symm_apply, h2]
  have hmul (B C : EndThree) : (B * C).det = B.det * C.det := LinearMap.det_comp _ _
  have hone : (1 : EndThree).det = 1 := LinearMap.det_id
  have hAdet (p) : 0 < (A p).det :=
    (mul_pos_iff_of_pos_left (hddet (0, p))).1 (by rw [← hmul, hdA, hone]; exact one_pos)
  obtain ⟨T, hT, hTdet, hTi, hT0, -, hT1⟩ :=
    exists_gramSchmidt_path (EuclideanSpace.basisFun (Fin 3) ℝ) hA hAdet
  have hA1 (p : V) (hpO : p.1 ∈ O) (hpQ : p.1 ∈ Q) : A p = 1 := by
    ext1 v
    refine (L 0 p).injective ?_
    rw [hAF, hFO p hpO hpQ]
    rfl
  have hTO (t) (p : V) (hpO : p.1 ∈ O) (hpQ : p.1 ∈ Q) : T (t, p) = 1 :=
    hT1 _ (.inr fun u v => by simp [hA1 p hpO hpQ])
  -- the last two vectors are turned
  obtain ⟨A₁, hA₁, hA₁0, hA₁Q, hA₁T⟩ :=
    exists_homotopy_extension hV hQ hQV hT fun p => hT1 (0, p) (.inl rfl)
  have hA₁det (z) : 0 < (A₁ z).det := by
    rcases hA₁T z with h | ⟨w, h⟩
    · rw [h, hone]
      exact one_pos
    · rw [h]
      exact hTdet w
  have hA₁e (z) : ∃ c : ℝ, 0 < c ∧
      A₁ z (EuclideanSpace.single 0 1) = c • EuclideanSpace.single 0 1 := by
    rcases hA₁T z with h | ⟨w, h⟩
    · exact ⟨1, one_pos, by simp [h]⟩
    · rw [h]
      simpa using hT0 w
  let K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul F fun p => A₁ (t, p)
  have hK (t p v) : K t p v = F p (A₁ (t, p) v) :=
    frameMul_apply F _ (bijective_of_det_pos (hA₁det (t, p))) v
  have hKO (t) {p} (hpO : p ∈ O) (hpQ : p ∈ Q) : K t p = L 0 p := by
    rw [← hFO p hpO hpQ]
    exact frameMul_eq_self ((hA₁Q t ⟨p, hQV hpQ⟩ hpQ).trans (hTO t _ hpO hpQ))
  obtain ⟨δ', hδ', hnear⟩ := exists_pos_forall_mem_of_sideZeros hO hZO hγ
  have hpath : IsSideHomotopic o h σ γ χ F (K 1) := by
    refine ⟨min δ δ', lt_min hδ hδ', K, continuous_frameMul_family (k := fun t p => A₁ (t, p))
      hF hA₁ fun t p => hA₁det _, funext fun p => frameMul_eq_self (hA₁0 p), rfl, fun t =>
      ⟨isFraming_frameMul hF (hA₁.comp (Continuous.prodMk_right t)) fun p => hA₁det _,
        (hp 0).congr hδ' (fun j τ hτ => ⟨rfl, hKO t (hnear j τ hτ) (hγQ j _)⟩)
          (fun v hv => hKO t (hZO (.inr ⟨v, hv, rfl⟩)) (.inr ⟨v, hv, rfl⟩))
          fun p hp0 hz hpos => ?_⟩⟩
    by_cases hpO : p ∈ O
    · simp only [IsCombingZero, frameGradient, hKO t hpO (hQ0 hp0)] at hz hpos
      exact (hp 0).mem p hp0 hz hpos
    · obtain ⟨c, hc, h1⟩ := hA₁e (t, p)
      have h2 : frameGradient (K t) h p 0 = c * frameGradient F h p 0 := by
        rw [frameGradient, hK, h1, map_smul, map_smul]
        rfl
      rw [h2, mul_left_comm] at hpos
      exact absurd (hout p hpO hp0) ((mul_pos_iff_of_pos_left hc).1 hpos).not_gt
  -- now the frames at the start are turned about their first vectors
  let R : V → EndThree := fun p => A p * T (1, p)
  have hR : Continuous R := hA.mul (hT.comp (Continuous.prodMk_right 1))
  have hRi (p u v) : inner ℝ (R p u) (R p v) = inner ℝ u v := by simpa [R] using hTi (1, p) u v
  have hR0 (p : V) (hpQ : p.1 ∈ Q) :
      R p (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    obtain ⟨c, hc, h1⟩ : ∃ c : ℝ, 0 < c ∧
        A p (EuclideanSpace.single 0 1) = c • EuclideanSpace.single 0 1 := by
      rcases hpQ with hpB | hpχ
      · obtain ⟨c, hc, h1⟩ := hvec p hpB
        exact ⟨c, hc, (L 0 p).injective (by rw [hAF, h1, map_smul])⟩
      · exact ⟨1, one_pos, by simp [hA1 p (hZO (.inr hpχ)) (.inr hpχ)]⟩
    obtain ⟨c', hc', h2⟩ := hT0 (1, p)
    rw [EuclideanSpace.basisFun_apply] at h2
    have h3 : R p (EuclideanSpace.single 0 1) = (c' * c) • EuclideanSpace.single 0 1 := by
      change A p (T (1, p) (EuclideanSpace.single 0 1)) = _
      rw [h2, map_smul, h1, smul_smul]
    have h4 := hRi p (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [h3, real_inner_smul_left, real_inner_smul_right] at h4
    have h5 : c' * c = 1 := by
      have : (c' * c) * (c' * c) = 1 := by simpa using h4
      nlinarith [mul_pos hc' hc]
    rw [h3, h5, one_smul]
  have hturn (p : M) : ∃ a : ℝ, ∀ hpQ : p ∈ Q, (∀ v, planeTurn a v = R ⟨p, hQV hpQ⟩ v) ∧
      (Circle.exp (2 * π * a) : ℂ) = R ⟨p, hQV hpQ⟩ (EuclideanSpace.single 1 1) 1 +
        R ⟨p, hQV hpQ⟩ (EuclideanSpace.single 1 1) 2 * Complex.I := by
    by_cases hpQ : p ∈ Q
    · obtain ⟨a, ha⟩ := exists_planeTurn_of_inner
        ((hmul _ _).trans_gt (mul_pos (hAdet ⟨p, hQV hpQ⟩) (hTdet (1, ⟨p, hQV hpQ⟩))))
        (hRi ⟨p, hQV hpQ⟩) (hR0 _ hpQ)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hpQ⟩
  choose r hr using hturn
  have hrc : ContinuousOn (fun p => Circle.exp (2 * π * r p)) {p | 0 ≤ σ * h p} := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h1 : Continuous fun p : V => (R p (EuclideanSpace.single 1 1) 1 : ℂ) +
        R p (EuclideanSpace.single 1 1) 2 * Complex.I := by fun_prop
    refine continuousOn_iff_continuous_domRestrict.2 ((h1.comp (continuous_inclusion
      (subset_union_left.trans hQV))).congr fun p => ?_)
    exact ((hr p (.inl p.2)).2).symm
  obtain ⟨A₂, hA₂, hA₂0, hA₂Q, hA₂E⟩ := exists_homotopy_extension hV hQ hQV
    (E := fun z => Ring.inverse (T (1, z.2)) * (d z * R z.2)) (y := 1)
    ((continuous_ringInverse (hT.comp (continuous_const.prodMk continuous_snd)) fun z =>
      hTdet _).mul (hd.mul (hR.comp continuous_snd))) fun p => by
        change Ring.inverse (T (1, p)) * (d (0, p) * (A p * T (1, p))) = 1
        rw [← mul_assoc (d (0, p)), hdA, one_mul,
          Ring.inverse_mul_cancel _ (isUnit_of_det_pos (hTdet _))]
  have hTinv (p v) : T (1, p) (Ring.inverse (T (1, p)) v) = v :=
    congrArg (fun B : EndThree => B v)
      (Ring.mul_inverse_cancel _ (isUnit_of_det_pos (hTdet (1, p))))
  have hA₂det (z) : 0 < (A₂ z).det := by
    rcases hA₂E z with h1 | ⟨w, h1⟩
    · rw [h1, hone]
      exact one_pos
    · have h2 : (T (1, w.2)).det * (A₂ z).det = (d w).det * (R w.2).det := by
        rw [h1, ← hmul, ← hmul, ← mul_assoc,
          Ring.mul_inverse_cancel _ (isUnit_of_det_pos (hTdet _)), one_mul]
      refine (mul_pos_iff_of_pos_left (hTdet (1, w.2))).1 (h2 ▸ mul_pos (hddet w) ?_)
      exact (hmul _ _).trans_gt (mul_pos (hAdet _) (hTdet _))
  let K₂ : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul (K 1) fun p => A₂ (t, p)
  have hK₂ (t) {p} (hpQ : p ∈ Q) : K₂ t p = twistFrame (L t) r p := LinearEquiv.ext fun v => by
    have h1 : K₂ t p v = K 1 p (A₂ (t, p) v) :=
      frameMul_apply (K 1) (fun p => A₂ (t, p)) (bijective_of_det_pos (hA₂det (t, p))) v
    have h2 : d (t, ⟨p, hQV hpQ⟩) (R ⟨p, hQV hpQ⟩ v) = (F p).symm (L t p (planeTurn (r p) v)) := by
      rw [(hr p hpQ).1]
      rfl
    rw [h1, hK, hA₁Q 1 ⟨p, hQV hpQ⟩ hpQ, hA₂Q t ⟨p, hQV hpQ⟩ hpQ]
    refine (congrArg (F p) ((hTinv _ _).trans h2)).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hK1 : IsFraming o (K 1) :=
    isFraming_frameMul hF (hA₁.comp (Continuous.prodMk_right 1)) fun p => hA₁det _
  refine ⟨K₂ 1, Θ, hpath.trans ⟨min δ 1, lt_min hδ one_pos, K₂, continuous_frameMul_family
    (k := fun t p => A₂ (t, p)) hK1 hA₂ fun t p => hA₂det _, funext fun p =>
      frameMul_eq_self (hA₂0 p), rfl, fun t => ⟨isFraming_frameMul hK1
        (hA₂.comp (Continuous.prodMk_right t)) fun p => hA₂det _, ((hp t).twist r).congr one_pos
          (fun j τ _ => ⟨rfl, hK₂ t (hγQ j _)⟩) (fun v hv => hK₂ t (.inr ⟨v, hv, rfl⟩))
          fun p hp0 hz hpos => ?_⟩⟩,
    isFan_congr (isFan_twistFrame hΘ hrc) fun p hpB => hK₂ 1 (.inl hpB)⟩
  simp only [IsCombingZero, frameGradient, hK₂ t (hQ0 hp0)] at hz hpos
  exact ((hp t).twist r).mem p hp0 hz hpos

end FurtherProofs.KuperbergFramed
