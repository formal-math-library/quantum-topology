/-
Lemmas only: the signed start of a link, from the thick surface that its first piece leaves out.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExterior
import Canon.Lemmas.FloerLinks.Detection.Proofs.SplitBall
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.Start
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.ChartSign
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.DiscTwist
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.LinkParallel
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Parts
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.ThickSurface
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.TubePush

/-!
# The start of a link

When the first piece of a link is cut from its exterior, a rotation of the sphere carries what it
leaves out into space.  There this thickened surface is compact, its edge is divided by the zeros of
a second function, which form a link in the class of the given one, and along this link the two
differentials turn the same way round every component.  In each component of the thickened surface
either signed part of the edge is path connected and carries the loops.  So it gives a signed start.

## Main results

* `FloerLinks.Detection.exists_isSignedStart_of_isLinkExterior`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured Knot
open scoped Manifold ContDiff

namespace FloerLinks.Detection

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {n : ℕ}

/-- After a diffeomorphism the differential is surjective where it was. -/
theorem surjective_mfderiv_comp_diffeomorph {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SphereThree → V} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g)
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) {y : SphereThree}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g (e y))) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => g (e y)) y) := by
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => g (e y)) y = _ :=
    mfderiv_comp (g := g) (f := e) y (hg.mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiableAt (by simp))
  intro v
  obtain ⟨u, rfl⟩ := h v
  obtain ⟨w, hw⟩ := (e.mfderivToContinuousLinearEquiv (by simp) y).surjective u
  exact ⟨w, (DFunLike.congr_fun h1 w).trans (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, V) g (e y)) hw)⟩

/-- The triple product of a first vector and two combinations of a frame that begins with it. -/
theorem det_vec_combination (D₀ D₁ D₂ : EuclideanSpace ℝ (Fin 3)) (a b₁ b₂ a' c₁ c₂ : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![D₀, a • D₀ + b₁ • D₁ + b₂ • D₂, a' • D₀ + c₁ • D₁ + c₂ • D₂] =
      (b₁ * c₂ - b₂ * c₁) *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![D₀, D₁, D₂] := by
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  ring

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The tubes of the exterior of a link, taken together, have the height and the angle of tubes. -/
theorem isTubeAngle_of_isLinkExterior {τ : Fin n → Circle × ℂ → SphereThree} {E : Piece SphereThree}
    {φ : SphereThree → ℂ} (hX : IsLinkExterior L τ E φ) :
    IsTubeAngle E φ fun p : (Fin n × Circle) × ℂ => τ p.1.1 (p.1.2, p.2) where
  isOpenEmbedding := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (continuous_prod_of_discrete_left
        (f := fun q : Fin n × (Circle × ℂ) => τ q.1 q.2)).2
          (fun i => (hX.isOpenEmbedding i).continuous) |>.comp
            (Homeomorph.prodAssoc (Fin n) Circle ℂ).continuous
    · rintro ⟨⟨i, z⟩, w⟩ ⟨⟨j, z'⟩, w'⟩ h
      obtain rfl : i = j := by_contra fun hij =>
        Set.disjoint_left.1 (hX.disjoint hij) (mem_range_self (z, w)) ⟨(z', w'), h.symm⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((hX.isOpenEmbedding i).injective h)
      rfl
    · intro U hU
      rw [show (fun p : (Fin n × Circle) × ℂ => τ p.1.1 (p.1.2, p.2)) '' U =
          ⋃ i, τ i '' ((fun q : Circle × ℂ => ((i, q.1), q.2)) ⁻¹' U) from Set.ext fun y => by
        simp only [Set.mem_image, mem_iUnion, mem_preimage]
        exact ⟨fun ⟨p, hp, hy⟩ => ⟨p.1.1, (p.1.2, p.2), hp, hy⟩,
          fun ⟨i, q, hq, hy⟩ => ⟨((i, q.1), q.2), hq, hy⟩⟩]
      exact isOpen_iUnion fun i =>
        (hX.isOpenEmbedding i).isOpenMap _ (hU.preimage (by fun_prop))
  height_tube p := hX.height_tube p.1 p.2
  angle_tube p := hX.angle_tube p.1 p.2
  one_le_height x hx := hX.one_le_height x fun i ⟨⟨z, w⟩, ⟨_, hw⟩, h⟩ =>
    hx ⟨((i, z), w), ⟨trivial, hw⟩, h⟩

/-- **A first piece of a link gives a signed start**, from the exterior of an oriented tube with a
sheet that is the angle on it. -/
theorem exists_isSignedStart_of_isLinkExterior (hn : 0 < n) (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {E : Piece SphereThree}
    {φ : SphereThree → ℂ} (hX : IsLinkExterior L T.circleTube E φ) {ε : ℝ}
    (hadm : E.IsAdmissibleWidth φ ε) (hε : ε < 4) {P : Piece SphereThree}
    (hheight : P.height = E.cutHeight φ ε)
    (hsign : ∀ x ∈ P.edge, (0 < P.sign x ↔ 0 < E.cutSign φ x) ∧
      (P.sign x = 0 ↔ E.cutSign φ x = 0))
    {w₀ : ℂ} (hw1 : 1 < ‖w₀‖) (hw2 : ‖w₀‖ < 2)
    (hsut : P.sutures = ⋃ i, range fun z => T.circleTube i (z, w₀))
    (ht : P.IsTaut) (hE : P.HasEdgeSutures) (hf : P.filled = ∅)
    (hpart : ∀ b, ∀ a ∈ {x | E.cutHeight φ ε x ≤ 0},
      ∃ A : Set SphereThree,
        A ⊆ {x | E.cutHeight φ ε x = 0 ∧ 0 ≤ (bif b then 1 else -1) * E.cutSign φ x} ∧
        IsPathConnected A ∧
        (∀ x, E.cutHeight φ ε x = 0 → 0 ≤ (bif b then 1 else -1) * E.cutSign φ x →
          JoinedIn {x | E.cutHeight φ ε x ≤ 0} a x → x ∈ A) ∧
        (∀ x ∈ A, JoinedIn {x | E.cutHeight φ ε x ≤ 0} a x) ∧
        ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | E.cutHeight φ ε x ≤ 0} →
          ∃ q : Path o o, range q ⊆ A ∧
            ∃ F : Path.Homotopy p q, range F ⊆ {x | E.cutHeight φ ε x ≤ 0}) :
    ∃ W : Piece SphereThree, W.IsTaut ∧ W.height = P.height ∧ W.sutures = P.sutures ∧
      W.filled = ∅ ∧ ∃ N Q σ c₀, Lattice.IsSignedStart L N Q σ c₀ W := by
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (E.cutSign φ) :=
    Piece.contMDiff_cutSign hX.isSheet.contMDiff
  have hch : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (E.cutHeight φ ε) :=
    Piece.contMDiff_cutHeight hX.isSheet.contMDiff ε
  -- in a disc
  have hgauge : ∀ i z (w : ℂ), 1 / 2 < ‖w‖ → ‖w‖ < 2 →
      Piece.cutGauge φ (T.circleTube i (z, w)) = 2 - 2 * (w.re / ‖w‖) := fun i z w h h' => by
    rw [Piece.cutGauge, hX.angle_tube i z w h h', normSq_div_norm_sub_one
      (norm_pos_iff.1 (by linarith))]
  have hdiscH : ∀ i z (w : ℂ), 1 / 2 < ‖w‖ → ‖w‖ < 2 → E.cutHeight φ ε (T.circleTube i (z, w)) =
      (2 - 2 * (w.re / ‖w‖)) * (‖w‖ ^ 2 - 1) - ε := fun i z w h h' => by
    rw [Piece.cutHeight, hgauge i z w h h', hX.height_tube i z w h']
  have hdiscS : ∀ i z (w : ℂ), 1 / 2 < ‖w‖ → ‖w‖ < 2 → E.cutSign φ (T.circleTube i (z, w)) =
      (2 - 2 * (w.re / ‖w‖)) * 2 - (‖w‖ ^ 2 - 1) * (w.im / ‖w‖) := fun i z w h h' => by
    rw [Piece.cutSign, hgauge i z w h h', hX.height_tube i z w h', hX.sign_eq,
      hX.angle_tube i z w h h', Complex.div_ofReal_im]
  have hzero : ∀ i z, E.cutHeight φ ε (T.circleTube i (z, w₀)) = 0 ∧
      E.cutSign φ (T.circleTube i (z, w₀)) = 0 := fun i z => by
    have h : T.circleTube i (z, w₀) ∈ P.sutures := hsut ▸ mem_iUnion.2 ⟨i, z, rfl⟩
    exact ⟨hheight ▸ h.1, (hsign _ h.1).2.1 h.2⟩
  -- a rotation carries what is left out into space
  set C : Set SphereThree := {y | E.cutHeight φ ε y ≤ 0}
  have hC : IsClosed C := isClosed_le hch.continuous continuous_const
  have hCne : C ≠ univ := fun h => by
    have hm : T.circleTube ⟨0, hn⟩ (1, ((-√2 : ℝ) : ℂ)) ∈ C := h ▸ mem_univ _
    have hn2 : ‖((-√2 : ℝ) : ℂ)‖ = √2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have h2 : √2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have h1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [mem_ofPred_eq, hdiscH _ _ _ (by linarith) (by linarith), hn2, Complex.ofReal_re,
      neg_div, div_self (by linarith), Real.sq_sqrt (by norm_num)] at hm
    linarith
  obtain ⟨k, A, hk, hiso, hpole⟩ := exists_rotate_eq_toSphere_notMem L hC hCne
  let Φ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree :=
    { toEquiv := Manifold.sphereEquiv A
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv A).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top }
  have hst : ∀ x, toSphereThree x = stereoInv x := congrFun toSphereThree_eq_stereoInv
  have hpoleC : ∀ y, Φ y = spherePole → 0 < E.cutHeight φ ε y := fun y hy =>
    not_le.1 fun h => hpole ⟨y, h, hy⟩
  -- the parallel link
  have hsegC : ∀ i z, ∀ u ∈ Icc (0 : ℝ) 1, T.circleTube i (z, u • w₀) ∈ C := fun i z u hu => by
    have hnorm : ‖u • w₀‖ = u * ‖w₀‖ := by rw [norm_smul, Real.norm_of_nonneg hu.1]
    have hle : ‖u • w₀‖ ≤ ‖w₀‖ := hnorm ▸ mul_le_of_le_one_left (norm_nonneg _) hu.2
    show E.cutHeight φ ε _ ≤ 0
    rcases le_or_gt ‖u • w₀‖ 1 with h | h
    · rw [Piece.cutHeight, hX.height_tube i z _ (hle.trans_lt hw2), sub_nonpos]
      exact (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
        (by nlinarith [norm_nonneg (u • w₀)])).trans hadm.1.le
    · have hu0 : 0 < u := pos_of_mul_pos_left (zero_lt_one.trans (hnorm ▸ h)) (norm_nonneg _)
      have h₀ := hdiscH i z w₀ (by linarith) hw2
      rw [(hzero i z).1] at h₀
      rw [hdiscH i z _ (by linarith) (hle.trans_lt hw2), Complex.smul_re, smul_eq_mul,
        show u * w₀.re / ‖u • w₀‖ = w₀.re / ‖w₀‖ by rw [hnorm, mul_div_mul_left _ _ hu0.ne']]
      have hG : 0 ≤ 2 - 2 * (w₀.re / ‖w₀‖) := by
        rw [← hgauge i z w₀ (by linarith) hw2]; exact Complex.normSq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left
        (sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg (u • w₀)) hle 2) 1) hG]
  obtain ⟨L', hL', hiso'⟩ := exists_parallel_link k (τ := fun i p => Φ (T.circleTube i p))
    (fun i => Φ.contMDiff.comp (hX.isLocalDiffeomorph i).contMDiff)
    (fun i p => by
      have h1 : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => Φ (T.circleTube i p)) p = _ :=
        mfderiv_comp (g := Φ) (f := T.circleTube i) p (Φ.contMDiff.mdifferentiableAt (by simp))
          ((hX.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp))
      rw [h1]
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
        ((hX.isLocalDiffeomorph i p).mfderivToContinuousLinearEquiv (by simp)).injective)
    (fun i j p q h => by
      have h' := Φ.injective h
      obtain rfl : i = j := by_contra fun hij =>
        Set.disjoint_left.1 (hX.disjoint hij) (mem_range_self p) ⟨q, h'.symm⟩
      exact ⟨rfl, (hX.isOpenEmbedding i).injective h'⟩)
    (fun i t => by
      show Φ (T.circleTube i (Circle.exp t, 0)) = stereoInv (k i t)
      rw [T.circleTube_exp, T.core]
      exact congrArg (fun M => M i t) hk)
    w₀ (fun i z u hu h => hpole ⟨_, hsegC i z u hu, h⟩)
  have hL : ∀ i t, Φ.symm (toSphereThree (L' i t)) = T.circleTube i (Circle.exp t, w₀) :=
    fun i t => by
      rw [hst, hL']
      exact Φ.symm_apply_apply _
  have hclass : L.IsotopicB L'.toSphere :=
    hiso.trans (hk ▸ Link.isotopic_toSphere_iff.2 hiso')
  obtain ⟨σ, hσ, hdet⟩ := exists_sign_chart T A hT
  have hed : ∀ x, P.height (Φ.symm (toSphereThree x)) = E.cutHeight φ ε
      (Φ.symm (toSphereThree x)) :=
    fun x => by rw [hheight]
  have hback : ∀ y, E.cutHeight φ ε y ≤ 0 →
      Φ.symm (toSphereThree (stereoProj (Φ y : EuclideanSpace ℝ (Fin 4)))) = y := fun y hy => by
    rw [hst, stereoInv_stereoProj_of_ne_spherePole fun h => (hpoleC y h).not_ge hy]
    exact Φ.symm_apply_apply y
  refine exists_isSignedStart (f := fun x => E.cutHeight φ ε (Φ.symm (toSphereThree x)))
    (s := fun x => E.cutSign φ (Φ.symm (toSphereThree x))) (e := Φ.symm)
    (comp_toSphereThree (hch.comp Φ.symm.contMDiff)).1
    (comp_toSphereThree (hcs.comp Φ.symm.contMDiff)).1 ?_ (fun x hx h => ?_) (fun x hx hs => ?_)
    hclass.symm hσ ?_ (fun i t v w hvw => ?_)
    ⟨fun x => by simp [hed], ?_, fun x hx => hsign _ ((hed x).trans hx)⟩ ht hf hE ?_
    fun d a ha => ?_
  · refine isOpenEmbedding_toSphereThree.isInducing.isCompact_preimage'
      (isClosed_le (hch.continuous.comp Φ.symm.continuous) continuous_const).isCompact ?_
    intro y hy
    rw [range_toSphereThree]
    rintro (rfl : y = SphereThree.northPole)
    exact (hpoleC _ ((Φ.apply_symm_apply _).trans spherePole_eq_northPole.symm)).not_ge hy
  · have hreg := (hadm.2 ε ⟨hadm.1, le_rfl⟩).1.regular _ hx
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hreg
    have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (E.cutHeight φ ε) (Φ.symm (toSphereThree x))) := by
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (E.cutHeight φ ε) (Φ.symm (toSphereThree x))
      have hv' : D v ≠ 0 := hv
      intro r
      exact ⟨((show ℝ from r) / D v) • v, (D.map_smul _ _).trans (div_mul_cancel₀ _ hv')⟩
    obtain ⟨u, hu⟩ := (comp_toSphereThree (hch.comp Φ.symm.contMDiff)).2 x
      (surjective_mfderiv_comp_diffeomorph hch Φ.symm hs) (1 : ℝ)
    rw [show (fun y => (E.cutHeight φ ε ∘ Φ.symm) (toSphereThree y)) =
      fun y => E.cutHeight φ ε (Φ.symm (toSphereThree y)) from rfl, h] at hu
    exact zero_ne_one hu
  · exact (comp_toSphereThree ((hch.prodMk_space hcs).comp Φ.symm.contMDiff)).2 x
      (surjective_mfderiv_comp_diffeomorph (hch.prodMk_space hcs) Φ.symm
        ((hadm.2 ε ⟨hadm.1, le_rfl⟩).2 _ hx hs))
  · ext x
    refine ⟨fun h => ?_, fun ⟨hx, hs⟩ => ?_⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      show E.cutHeight φ ε _ = 0 ∧ E.cutSign φ _ = 0
      rw [hL]
      exact hzero i _
    · have he : P.height (Φ.symm (toSphereThree x)) = 0 := (hed x).trans hx
      have hm : Φ.symm (toSphereThree x) ∈ P.sutures := ⟨he, ((hsign _ he).2).2 hs⟩
      rw [hsut] at hm
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
      refine mem_iUnion.2 ⟨i, Complex.arg z, toSphereThree_injective ?_⟩
      refine Φ.symm.injective ((hL i _).trans ?_)
      rw [Circle.exp_arg]
      exact hz
  · set q₀ : ℝ × ℂ := (t, w₀)
    have hTC : ∀ q : ℝ × ℂ, T i q = T.circleTube i (Circle.exp q.1, q.2) :=
      fun q => (T.circleTube_exp i q.1 q.2).symm
    have hoff : ∀ q : ℝ × ℂ, q.2 = w₀ → Manifold.sphereEquiv A (T i q) ≠ spherePole :=
      fun q hq h => hpole ⟨T i q, by rw [hTC, hq]; exact (hzero i _).1.le, h⟩
    set ψ := chartTube T A i
    have hψL : ∀ s : ℝ, L' i s = ψ (s, w₀) := fun s => stereoInv_injective <| by
      rw [hL' i s]
      exact (congrArg (Manifold.sphereEquiv A) (hTC (s, w₀)).symm).trans
        (stereoInv_stereoProj_of_ne_spherePole (hoff (s, w₀) rfl)).symm
    have hψd := (contDiffAt_chartTube T A (hoff q₀ rfl)).differentiableAt (by simp)
    have hvel : deriv (L' i) t = fderiv ℝ ψ q₀ (1, 0) := by
      rw [show (L' i : ℝ → EuclideanSpace ℝ (Fin 3)) = ψ ∘ fun s : ℝ => (s, w₀) from funext hψL]
      exact (hψd.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t w₀))).deriv
    -- in the tube both functions depend on the disc alone
    have hnear : ∀ᶠ q : ℝ × ℂ in 𝓝 q₀, 1 / 2 < ‖q.2‖ ∧ ‖q.2‖ < 2 ∧
        Φ.symm (toSphereThree (ψ q)) = T.circleTube i (Circle.exp q.1, q.2) := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually
        (Ioo_mem_nhds (show 1 / 2 < ‖q₀.2‖ from lt_trans (by norm_num) hw1) hw2),
        stereoInv_chartTube_eventually T A (hoff q₀ rfl)] with q hq hq'
      refine ⟨hq.1, hq.2, ?_⟩
      rw [hst, show stereoInv (ψ q) = Φ (T i q) from hq', ← hTC]
      exact Φ.symm_apply_apply _
    have hlin : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (F : ℂ → ℝ), ContDiff ℝ ∞ f →
        DifferentiableAt ℝ F w₀ → (∀ᶠ q : ℝ × ℂ in 𝓝 q₀, f (ψ q) = F q.2) →
        ∀ p, fderiv ℝ f (ψ q₀) (fderiv ℝ ψ q₀ p) = fderiv ℝ F w₀ p.2 := by
      intro f F hf hF h p
      have h1 := fderiv_comp q₀ (hf.differentiable (by simp) (ψ q₀)) hψd
      have he : (f ∘ ψ) =ᶠ[𝓝 q₀] (F ∘ Prod.snd) := h
      rw [he.fderiv_eq,
        fderiv_comp q₀ hF differentiableAt_snd, fderiv_snd] at h1
      exact (DFunLike.congr_fun h1 p).symm
    set FH : ℂ → ℝ := fun w => (2 - 2 * (w.re / ‖w‖)) * (‖w‖ ^ 2 - 1) - ε
    set FS : ℂ → ℝ := fun w => (2 - 2 * (w.re / ‖w‖)) * 2 - (‖w‖ ^ 2 - 1) * (w.im / ‖w‖)
    have hn0 : w₀ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hw1)
    have hdn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) w₀ := differentiableAt_id.norm ℝ hn0
    have hdre : DifferentiableAt ℝ (fun w : ℂ => w.re / ‖w‖) w₀ := by
      simp only [div_eq_mul_inv]
      exact Complex.reCLM.differentiableAt.fun_mul (hdn.fun_inv (norm_ne_zero_iff.2 hn0))
    have hdim : DifferentiableAt ℝ (fun w : ℂ => w.im / ‖w‖) w₀ := by
      simp only [div_eq_mul_inv]
      exact Complex.imCLM.differentiableAt.fun_mul (hdn.fun_inv (norm_ne_zero_iff.2 hn0))
    have hFH : DifferentiableAt ℝ FH w₀ :=
      (((hdre.const_mul 2).const_sub 2).mul ((hdn.fun_pow 2).sub_const 1)).sub_const ε
    have hFS : DifferentiableAt ℝ FS w₀ :=
      (((hdre.const_mul 2).const_sub 2).mul_const 2).sub (((hdn.fun_pow 2).sub_const 1).mul hdim)
    have hlH := hlin (fun x => E.cutHeight φ ε (Φ.symm (toSphereThree x))) FH
      (comp_toSphereThree (hch.comp Φ.symm.contMDiff)).1 hFH
      (hnear.mono fun q hq => by simp only [hq.2.2]; exact hdiscH i _ _ hq.1 hq.2.1)
    have hlS := hlin (fun x => E.cutSign φ (Φ.symm (toSphereThree x))) FS
      (comp_toSphereThree (hcs.comp Φ.symm.contMDiff)).1 hFS
      (hnear.mono fun q hq => by simp only [hq.2.2]; exact hdiscS i _ _ hq.1 hq.2.1)
    have hK := discTwist_pos hw1 hadm.1 (EventuallyEq.refl _ FH) (EventuallyEq.refl _ FS)
      ((hdiscH i (Circle.exp t) w₀ (by linarith) hw2).symm.trans (hzero i _).1)
      ((hdiscS i (Circle.exp t) w₀ (by linarith) hw2).symm.trans (hzero i _).2)
    -- the two vectors in the frame of the tube
    have hsurj : Surjective (fderiv ℝ ψ q₀) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ ψ q₀).toLinearMap)
        (by rw [Manifold3.finrank_real_prod_complex, finrank_euclideanSpace_fin])).1
          (injective_fderiv_chartTube T A (hoff q₀ rfl))
    obtain ⟨⟨a, b⟩, rfl⟩ := hsurj v
    obtain ⟨⟨a', b'⟩, rfl⟩ := hsurj w
    have hexp : ∀ (a : ℝ) (b : ℂ), fderiv ℝ ψ q₀ (a, b) = a • fderiv ℝ ψ q₀ (1, 0) +
        b.re • fderiv ℝ ψ q₀ (0, 1) + b.im • fderiv ℝ ψ q₀ (0, Complex.I) := fun a b => by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1
      exact Prod.ext (by simp) (Complex.ext (by simp) (by simp))
    have hframe : (fun j => fderiv ℝ ψ q₀ (Manifold3.realComplexBasis j)) =
        ![fderiv ℝ ψ q₀ (1, 0), fderiv ℝ ψ q₀ (0, 1), fderiv ℝ ψ q₀ (0, Complex.I)] := by
      funext j
      fin_cases j <;> simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two]
    have hpos := hdet i q₀ (hoff q₀ rfl)
    rw [hframe] at hpos
    rw [hvel, hexp a b, hexp a' b', det_vec_combination, mul_left_comm] at hvw
    have hX' : 0 < b.re * b'.im - b.im * b'.re := pos_of_mul_pos_left hvw hpos.le
    rw [hψL t, hlH, hlH, hlS, hlS]
    have hdecomp : ∀ (F : ℂ → ℝ) (c : ℂ),
        fderiv ℝ F w₀ c = c.re * fderiv ℝ F w₀ 1 + c.im * fderiv ℝ F w₀ Complex.I := fun F c => by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      exact Complex.ext (by simp) (by simp)
    rw [hdecomp FH b, hdecomp FS b', hdecomp FH b', hdecomp FS b]
    calc (0 : ℝ) < (b.re * b'.im - b.im * b'.re) *
          (fderiv ℝ FH w₀ 1 * fderiv ℝ FS w₀ Complex.I -
            fderiv ℝ FH w₀ Complex.I * fderiv ℝ FS w₀ 1) := mul_pos hX' hK
      _ = _ := by ring
  · rw [hheight, ← spherePole_eq_northPole]
    exact hpoleC _ (Φ.apply_symm_apply _)
  · rw [hsut]
    exact ⟨_, mem_iUnion.2 ⟨⟨0, hn⟩, 1, rfl⟩⟩
  · -- carried to space by the inverse of the chart
    refine exists_part_of_inverse (g := fun y => stereoProj (Φ y : EuclideanSpace ℝ (Fin 4)))
      (g' := fun x => Φ.symm (toSphereThree x))
      (contMDiffOn_stereoProj_coe.continuousOn.comp Φ.continuous.continuousOn
        fun y hy h => (hpoleC y h).not_ge hy)
      (Φ.symm.continuous.comp continuous_toSphereThree).continuousOn (fun y hy => ?_)
      (fun x hx => ⟨hx, ?_⟩) d (hpart d) a ha
    · simp [hback y hy, show _ ≤ _ from hy]
    · show stereoProj (Φ (Φ.symm (toSphereThree x)) : EuclideanSpace ℝ (Fin 4)) = x
      rw [Φ.apply_symm_apply, hst, stereoProj_stereoInv]

end FloerLinks.Detection

end
