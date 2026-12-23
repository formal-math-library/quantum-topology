/-
The framed strip of a gauge on a rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.ChangedFrame
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Compare
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFredholm

/-!
# The framed strip of a gauge

In a gauge along a decaying section of a chart family of a rectangle the scaled structures of a
family with moved coordinates at a fixed height and the term of order zero of the linearisation are
a framed strip, with the angles of the crossings at the ends, the last shifted by that of the
gauge, and the gauge and its inverse change frames of sections.  For the gauge of an exact frame
this is the bridge of the index, since in each end that frame is the frame of the vertex rotated;
any other gauge differs from it by a change.

## Main results

* `FloerTheory.RectangleSigns.exists_end_speeds`: an exact frame carries the term in each end to
  the angles.
* `FloerTheory.RectangleSigns.exists_framedRectangleGauge`: a gauge with its framed strip.
* `FloerTheory.RectangleSigns.IsRectangleGauge.isFramedStrip`: every gauge has its framed strip.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A product of two changes of frame of sections is one. -/
theorem isScaledGauge_mul {d : ℕ} {C : Finset ℝ} {P Q : ℝ × ℝ → RealLinearMaps d}
    (hP : Punctured.IsScaledGauge C P) (hQ : Punctured.IsScaledGauge C Q) :
    Punctured.IsScaledGauge C fun x => P x * Q x := by
  obtain ⟨A, hA⟩ := hP.bounded
  obtain ⟨B, hB⟩ := hQ.bounded
  refine ⟨hP.contDiffOn.mul hQ.contDiffOn, ⟨max (A * B) (A * B + A * B), fun x hx => ?_⟩,
    fun x hx he w hw => hP.edge x hx he _ (hQ.edge x hx he w hw)⟩
  obtain ⟨ha, ha'⟩ := hA x hx
  obtain ⟨hb, hb'⟩ := hB x hx
  have hA0 : 0 ≤ A := (norm_nonneg _).trans ha
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hb
  have hx' : Punctured.puncturedStrip C ∈ 𝓝 x :=
    mem_of_superset (isOpen_interior.mem_nhds (Punctured.interior_strip_eq_openStrip ▸ hx))
      Punctured.interior_strip_subset
  have hs := (Punctured.scale_spec C x).1.le
  refine ⟨((norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hA0)).trans (le_max_left _ _),
    le_trans ?_ (le_max_right _ _)⟩
  rw [show (fun x => P x * Q x) = P * Q from rfl,
    ((((hP.contDiffOn.contDiffAt hx').differentiableAt (by simp)).hasFDerivAt.mul'
    ((hQ.contDiffOn.contDiffAt hx').differentiableAt (by simp)).hasFDerivAt)).fderiv]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _
    (by positivity : (0 : ℝ) ≤ ‖P x‖ * ‖fderiv ℝ Q x‖ + ‖fderiv ℝ P x‖ * ‖Q x‖) fun e => ?_)
    hs).trans ?_
  · simp only [add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_assoc]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left ((fderiv ℝ Q x).le_opNorm e) (norm_nonneg _))
    · rw [mul_right_comm]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ P x).le_opNorm e) (norm_nonneg _))
  · rw [mul_add, mul_left_comm _ ‖P x‖, ← mul_assoc (Punctured.scale C x) _ ‖Q x‖]
    exact add_le_add (mul_le_mul ha hb' (mul_nonneg hs (ContinuousLinearMap.opNorm_nonneg _)) hA0)
      (mul_le_mul ha' hb (norm_nonneg _) hA0)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R T M : ℝ} {k : ℤ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}

/-- **The speeds in an end.** An exact frame carries the derivative at the zero section of the term
of order zero, in the coordinate of an end, to the angles there. -/
theorem exists_end_speeds (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (hRT : R < T)
    (hM : ∀ j, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M j,
      rectangleEndLine h j w ∈ rectangleStrip h ∧
      (rectangleEndCoord h j (rectangleEndLine h j w)).1 = w.1 ∧
      (rectangleEndCoord h j (rectangleEndLine h j w)).2 < -T ∧
      ContDiffAt ℝ ∞ (rectangleEndLine h j) w)
    (hQend : ∀ j, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h j p).2 ≤ -T →
      fibreDeriv Φ (p, 0) * Q (p, 0) =
        F.endFrames x y z v j * TR.endRotation (F.angles x y z v k j)
          (rectangleEndCoord h j p).1)
    (j : Fin 4) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ rectangleEndTimes M j) {m : ℂ}
    (hτ : HasFDerivAt (rectangleEndLine h j) (planeMul m) (s, t))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (hJ : m.im = 0 ∨ ∀ w u, flatPath J (rectangleEndLine h j (s, t)).1 w
      (flatPath J (rectangleEndLine h j (s, t)).1 w u) = -u) :
    ∃ Q' B : RealLinearMaps d,
      HasDerivWithinAt (fun a => Q (rectangleEndLine h j (a, t), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => Punctured.cornerFactor
        (chartA Φ J (rectangleEndLine h j (s, t), w)) m
        (chartB Φ J (rectangleEndLine h j (s, t), w))) B 0 ∧
      ∀ u, Q' u + B (Q (rectangleEndLine h j (s, t), 0) u) =
        Q (rectangleEndLine h j (s, t), 0) fun i => (F.angles x y z v k j i * Complex.I) * u i := by
  refine exists_end_equation (K := F.endFrames x y z v j)
    (P := TR.endRotation (F.angles x y z v k j)) (z := ![x, y, z, v] j) H.isOpen_source
    H.contMDiffOn H.isInvertible (fun a => ⟨_, TR.hasDerivAt_endRotation _ a, fun u => by
      simp only [ContinuousLinearMap.comp_apply, CR.diagTerm_apply]⟩) hs hτ (fun a ha => ?_) ?_
    J hJ
  · obtain ⟨e1, e2, e3, -⟩ := hM j (a, t) ⟨ha, ht⟩
    refine ⟨H.zero_mem e1, H.zero_end e1 j (by linarith), ?_⟩
    rw [mul_assoc, show (TR.endRotation (F.angles x y z v k j) a) =
      TR.endRotation (F.angles x y z v k j) (rectangleEndCoord h j (rectangleEndLine h j (a, t))).1
        from by rw [e2], ← hQend j _ e1 e3.le, ← mul_assoc, Ring.inverse_mul_cancel _
      (isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem e1))), one_mul]
  · filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) H.radius_pos] with w hw
    filter_upwards [(rectangleEndTimes_mem M j).1.mem_nhds ht] with t' ht'
    obtain ⟨e1, e2, e3, -⟩ := hM j (s, t') ⟨hs, ht'⟩
    obtain ⟨d1, d2, d3, -⟩ := hM j (s, t) ⟨hs, ht⟩
    exact (H.endEquiv_static hRT e1 d1
      (rectangleEndEquiv_iff.2 ⟨j, e3.le, d3.le, e2.trans d2.symm⟩) hw).1

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d} {h : ℝ}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R r' K κ : ℝ}
  (H : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W₀ ρ R)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {f : ℝ × ℝ → Fin D.d → ℂ} (hr' : r' < ρ) (hle : ∀ p, ‖f p‖ ≤ r')
  (hfs : ContDiffOn ℝ ∞ f (rectangleStrip h))
  (hfr : ∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ m, (f p m).im = 0)
  (hκ : 0 < κ) (hf : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ f)

include Δ hJ in
/-- At the parameter one the scaled structures are the structures in the frame. -/
theorem stripStructure_one (hh : 0 < h) {G : ℝ × ℝ → RealLinearMaps D.d} {p : ℝ × ℝ}
    (hp : p ∈ rectangleStrip h) :
    stripStructure (rectangleStrip h) Φ (fun q => G q.1) (fun q => J (h, trianglePoint q)) f
        (1, p) =
      Ring.inverse (G p) * chartA Φ (fun _ => J (h, trianglePoint p)) (p, f p) * G p := by
  rw [stripStructure_of_mem hp,
    Δ.scaledFrame_one (hJ.nearlySymmetric _ (trianglePoint_mem_domain hh hp))]

include hP hJ H hF hr' hle hfs hfr hκ hf in
/-- **A gauge with its framed strip**: that of an exact frame. -/
theorem exists_framedRectangleGauge :
    ∃ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps D.d),
      IsRectangleGauge F h Φ x y z v k f G ∧
      Punctured.IsFramedStrip ({0, h} : Finset ℝ)
        (stripStructure (rectangleStrip h) Φ (fun q => G q.1) (fun q => J (h, trianglePoint q)) f)
        (stripTerm Φ (fun q => G q.1) (fun q => J (h, trianglePoint q)) f)
        (F.angles x y z v k 3) (F.angles x y z v k 0) (cornerEnds h (F.angles x y z v k)) ∧
      Punctured.IsScaledGauge ({0, h} : Finset ℝ) G ∧
      Punctured.IsScaledGauge ({0, h} : Finset ℝ) fun q => Ring.inverse (G q) := by
  classical
  have hh := H.height_pos
  have hr0 : 0 ≤ r' := (norm_nonneg _).trans (hle (0, 0))
  obtain ⟨r, hr'r, hrρ⟩ := exists_between hr'
  have hr : 0 < r := hr0.trans_lt hr'r
  obtain ⟨Q₁, T₁, k, hRT₁, hT₁h, hQs, hQu, hQT, hQe, hQend⟩ :=
    exists_rectangle_exact_frame hF H hr.le hrρ
  set Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d := fun q =>
    if q.2 ∈ closedBall (0 : Fin D.d → ℂ) r then Q₁ q else 1 with hQdef
  have hQin : ∀ {p w}, w ∈ closedBall (0 : Fin D.d → ℂ) r → Q (p, w) = Q₁ (p, w) :=
    fun hw => if_pos hw
  have h0 : (0 : Fin D.d → ℂ) ∈ closedBall (0 : Fin D.d → ℂ) r := mem_closedBall_self hr.le
  obtain ⟨M, hTM, hM⟩ := exists_rectangleEndLine hh T₁
  set T := max M T₁ + 1 with hT
  have hT₁T : T₁ ≤ T := by linarith [le_max_right M T₁]
  have hMT : M < T := by linarith [le_max_left M T₁]
  have hQT' : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
      ∀ w, Q (p, w) = Q (p', w) := fun p hp p' hp' he w => by
    by_cases hw : w ∈ closedBall (0 : Fin D.d → ℂ) r
    · rw [hQin hw, hQin hw, hQT p hp p' hp' (he.mono hT₁T) w hw]
    · simp only [hQdef, if_neg hw]
  have hQ : IsStripFrame (rectangleStrip h) Φ Q f ρ r r' :=
    { radius_pos := hr
      radius_lt := hrρ
      value_lt := hr'r
      norm_le := hle
      smooth := hfs
      real := hfr
      frame_smooth := hQs.congr fun q hq => hQin hq.2
      frame := fun q hq => by
        rw [show Q q = Q₁ q from hQin hq.2]
        exact hQu q hq
      frame_real := fun p hp he w hw hwr u => by
        have hwρ := closedBall_subset_ball hrρ hw
        obtain ⟨e, hi⟩ := exists_isRectangleEdge hp he
        obtain ⟨e1, -, -, e4⟩ := edgeField_of_isRectangleEdge (F := F) H hi hwρ hwr
        rw [hQin hw, (isUnit_of_isInvertible (H.isInvertible _ (H.subset_source
          (mk_mem_prod hp hwρ)))).mul_left_cancel ((hQe e p hi w hw hwr).trans e1.symm)]
        exact e4 u }
  have hQend' : ∀ j, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h j p).2 ≤ -T₁ →
      fibreDeriv Φ (p, 0) * Q (p, 0) =
        F.endFrames x y z v j * TR.endRotation (F.angles x y z v k j)
          (rectangleEndCoord h j p).1 := fun j p hp hj => by
    rw [hQin h0]
    exact hQend j p hp hj
  refine ⟨k, fun p => Q (p, f p), isRectangleGauge_of_frame H hQ (hRT₁.trans_le hT₁T)
    (fun p hp p' hp' he w _ => hQT' p hp p' hp' he w)
    (fun e p hp w hw hwr => by rw [hQin hw]; exact hQe e p hp w hw hwr)
    (fun j p hp hj => hQend' j p hp (hj.trans (neg_le_neg hT₁T))) hκ hf, ?_⟩
  refine Δ.isFramedStrip_rectangle_of_bridge hP hJ H hQ (hRT₁.trans_le hT₁T) hQT'
    (φ := F.angles x y z v k) (fun s hs t ψ ht Jp => ?_) (fun τ ψ hτ s hs t ht x₀ hx₀ Jp hJp => ?_)
    hκ hf
  · obtain ⟨j, hj, rfl, hline⟩ : ∃ j : Fin 4, t ∈ rectangleEndTimes M j ∧
        ψ = F.angles x y z v k j ∧ rectangleEndLine h j = id := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨3, show M < t by linarith, h2, rfl⟩, ⟨0, show t < -M by linarith, h2, rfl⟩]
    have hid : HasFDerivAt (id : ℝ × ℝ → ℝ × ℝ) (planeMul 1) (s, t) := by
      refine (hasFDerivAt_id (s, t)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
      simp [planeMul, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply]
    obtain ⟨Q', B, h1, h2, h3⟩ := exists_end_speeds H hRT₁ hM hQend' j hs hj (m := 1)
      (by rw [hline]; exact hid) Jp (Or.inl (by simp))
    rw [hline] at h1 h2 h3
    exact ⟨Q', B, h1, by simpa [Punctured.cornerFactor_apply] using h2, h3⟩
  · subst hx₀
    obtain ⟨j, hj, rfl, hline⟩ : ∃ j : Fin 4, t ∈ rectangleEndTimes M j ∧
        ψ = F.angles x y z v k j ∧ rectangleEndLine h j = holoMap (cornerInv τ) := by
      rcases hτ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      exacts [⟨1, show t < -M by linarith, h2, rfl⟩, ⟨2, show t < -M by linarith, h2, rfl⟩]
    obtain ⟨Q', B, h1, h2, h3⟩ := exists_end_speeds H hRT₁ hM hQend' j hs hj
      (m := (cornerDeriv τ (Complex.equivRealProdCLM.symm (holoMap (cornerInv τ) (s, t))))⁻¹)
      (by
        rw [hline]
        exact hasFDerivAt_cornerInv_height τ (w := (s, t))
          (show t < 0 by linarith [le_max_left M T₁, le_max_right M T₁]))
      Jp (Or.inr (by rw [hline]; exact hJp))
    rw [hline] at h1 h2 h3
    exact ⟨Q', B, h1, h2, h3⟩

include hP hJ H hF hr' hle hfs hfr hκ hf in
/-- **The framed strip of any gauge**, and the gauge and its inverse change frames of sections. -/
theorem IsRectangleGauge.isFramedStrip (hh : 1 / 5 ≤ h) {k : ℤ}
    {G : ℝ × ℝ → RealLinearMaps D.d} (hG : IsRectangleGauge F h Φ x y z v k f G) :
    Punctured.IsFramedStrip ({0, h} : Finset ℝ)
        (stripStructure (rectangleStrip h) Φ (fun q => G q.1) (fun q => J (h, trianglePoint q)) f)
        (stripTerm Φ (fun q => G q.1) (fun q => J (h, trianglePoint q)) f)
        (F.angles x y z v k 3) (F.angles x y z v k 0) (cornerEnds h (F.angles x y z v k)) ∧
      Punctured.IsScaledGauge ({0, h} : Finset ℝ) G ∧
      Punctured.IsScaledGauge ({0, h} : Finset ℝ) fun q => Ring.inverse (G q) := by
  obtain ⟨k₀, G₀, hG₀, hS, hS₁, hS₂⟩ :=
    exists_framedRectangleGauge Δ hP hJ H hF hr' hle hfs hfr hκ hf
  have hball : ∀ p ∈ rectangleStrip h, f p ∈ ball (0 : Fin D.d → ℂ) ρ := fun p _ =>
    mem_ball_zero_iff.2 ((hle p).trans_lt hr')
  obtain rfl := hG.shift_eq H hG₀ hball D.d_pos
  have hM := hG.isStripChange H hG₀ hball rfl
  set M := fun p => Ring.inverse (G₀ p) * G p with hMdef
  have hmem : ∀ {p}, p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ) → p ∈ rectangleStrip h :=
    fun hp => (rectangleStrip_eq h).symm ▸ hp
  have hGM : ∀ p ∈ rectangleStrip h, G p = G₀ p * M p := fun p hp =>
    ((hG.quotient_spec hG₀).2 p hp).2.2
  have hinvG : ∀ {p}, p ∈ rectangleStrip h →
      Ring.inverse (G p) = Ring.inverse (M p) * Ring.inverse (G₀ p) := fun {p} hp => by
    rw [hGM p hp]
    exact inverse_mul_change (hG₀.frame p hp).1 (hM.commute p (rectangleStrip_eq h ▸ hp)).1
  have hC := isSpaced_pair hh
  refine ⟨hM.isFramedStrip_frame (fun p hp => (hG₀.frame p hp).1) hGM hG₀.contDiffOn
    (fun p hp => stripStructure_one Δ hJ H.height_pos hp) hC hS, ?_, ?_⟩
  · refine ⟨hG.contDiffOn.mono fun q hq => hmem hq,
      (isScaledGauge_mul hS₁ (hM.isScaledGauge hC).1).bounded.imp fun B hB q hq => ?_,
      fun q hq he w hw => ?_⟩
    · have hq' := openStrip_subset_rectangleStrip h hq
      have he : G =ᶠ[𝓝 q] fun p => G₀ p * M p :=
        eventually_of_mem (isOpen_openStrip.mem_nhds hq) fun p hp =>
          hGM p (openStrip_subset_rectangleStrip h hp)
      rw [he.eq_of_nhds, he.fderiv_eq]
      exact hB q hq
    · rw [hG.edge_eq H hG₀ hball (hmem hq) he]
      exact hS₁.edge q hq he w hw
  · refine ⟨(contDiffOn_ringInverse hG.contDiffOn fun q hq => (hG.frame q hq).1).mono
        fun q hq => hmem hq,
      (isScaledGauge_mul (hM.isScaledGauge hC).2 hS₂).bounded.imp fun B hB q hq => ?_,
      fun q hq he w hw => ?_⟩
    · have he : (fun p => Ring.inverse (G p)) =ᶠ[𝓝 q]
          fun p => Ring.inverse (M p) * Ring.inverse (G₀ p) :=
        eventually_of_mem (isOpen_openStrip.mem_nhds hq) fun p hp =>
          hinvG (openStrip_subset_rectangleStrip h hp)
      rw [show Ring.inverse (G q) = _ from he.eq_of_nhds, he.fderiv_eq]
      exact hB q hq
    · rw [hG.edge_eq H hG₀ hball (hmem hq) he]
      exact hS₂.edge q hq he w hw

end Multi

end FloerTheory.RectangleSigns

end
