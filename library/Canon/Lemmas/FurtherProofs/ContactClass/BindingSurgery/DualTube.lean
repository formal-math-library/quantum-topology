/-
Every two-handle cobordism has a dual tube.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeOfCobordism
import Canon.Lemmas.FloerAnalysis.CobordismMaps.SurgeryTriangle
import Canon.Lemmas.Manifold.OpenGluing

/-!
# The dual tube of a two-handle cobordism

The handle of a two-handle cobordism leaves in the outgoing end a solid torus about the belt
sphere.  Turned along the circle it is a tube of the dual knot, which the identification of the
exteriors continues over the whole of the given tube.

## Main definition

* `FurtherProofs.ContactClass.beltCoord`: the coordinates of the handle in those of the tube.

## Main result

* `FurtherProofs.ContactClass.exists_dualTube_of_isTwoHandle`: the dual tube.
-/

open Set Filter Function Metric FloerAnalysis Knot.Tube
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- The point of the circle at the angle `t`. -/
def circlePoint (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨planeIso.symm (Complex.exp (t * Complex.I)), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Complex.norm_exp_ofReal_mul_I]⟩

/-- The coordinates in the handle of a point of the dual tube: the disc coordinate is turned back
by the longitude. -/
def beltCoord (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (planeIso.symm (Complex.exp (-(p.1 : ℂ) * Complex.I) * p.2), circlePoint p.1)

/-- The coordinates of the handle are smooth with injective differential. -/
theorem contMDiff_beltCoord : ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) ∞ beltCoord ∧
    ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) beltCoord p) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have hI : ContDiff ℝ ∞ (planeIso.symm : ℂ → EuclideanSpace ℝ (Fin 2)) :=
    planeIso.symm.toContinuousLinearEquiv.contDiff
  have he : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (p.1 * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have he' : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (-(p.1 : ℂ) * Complex.I) * p.2 :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).neg.mul contDiff_const).cexp.mul contDiff_snd
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 1)) ∞ beltCoord :=
    (hI.comp he').contMDiff.prodMk
      (((hI.comp he).contMDiff).codRestrict_sphere fun p => (circlePoint p.1).2)
  refine ⟨hs, fun p => ?_⟩
  have hI' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞ planeIso :=
    planeIso.toContinuousLinearEquiv.contDiff.contMDiff
  have hv : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        planeIso (q.2 : EuclideanSpace ℝ (Fin 2)) :=
    hI'.comp ((contMDiff_coe_sphere (n := 1)).comp contMDiff_snd)
  let P : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ × ℂ :=
    fun q => (planeIso (q.2 : EuclideanSpace ℝ (Fin 2)),
      planeIso (q.2 : EuclideanSpace ℝ (Fin 2)) * planeIso q.1)
  have hP : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ P :=
    hv.prodMk_space ((contDiff_fst.mul contDiff_snd).contMDiff.comp
      (hv.prodMk_space (hI'.comp contMDiff_fst)))
  have hPe : ∀ q, P (beltCoord q) = (Complex.exp (q.1 * Complex.I), q.2) := fun q => by
    simp only [P, beltCoord, circlePoint, LinearIsometryEquiv.apply_symm_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  refine Manifold.injective_mfderiv_of_comp_eventuallyEq (hs.mdifferentiableAt (by simp))
    (hP.mdifferentiableAt (by simp)) (Eventually.of_forall hPe) ?_
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1 : ℂ))
      (Complex.ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    (Complex.ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt
  rw [mfderiv_eq_fderiv, ((h1.mul_const' Complex.I).cexp.prodMk hasFDerivAt_snd).fderiv]
  intro v w h
  have h2 := (Prod.mk.inj h).1
  have h3 := (Prod.mk.inj h).2
  have h4 : Complex.exp (p.1 * Complex.I) * ((v.1 : ℂ) * Complex.I) =
      Complex.exp (p.1 * Complex.I) * ((w.1 : ℂ) * Complex.I) := h2
  exact Prod.ext (Complex.ofReal_injective
    (mul_right_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ (Complex.exp_ne_zero _) h4))) h3

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {W : BasedCobordism X X'} {c : X.carrier × unitInterval → W.bordism.carrier}

/-- The handle of a two-handle cobordism in the coordinates of the dual tube: a map `G` of the
solid torus of radius one about the belt sphere `B`, off which the outgoing end is identified with
the complement of the knot. -/
theorem exists_belt (h : W.IsTwoHandle T c) :
    ∃ (i : X'.carrier → X.carrier) (B : Set X'.carrier) (G : ℝ × ℂ → X'.carrier), IsClosed B ∧
      (∀ p, ‖p.2‖ < 1 → ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G p ∧
        Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G p)) ∧
      (∀ t w, G (t + 2 * Real.pi, w) = G (t, w)) ∧
      (∀ s t, G (s, 0) = G (t, 0) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ t, G (t, 0) ∈ B) ∧
      (∀ p, p.2 ≠ 0 → ‖p.2‖ < 1 → G p ∉ B ∧ i (G p) = T.dualTurnMap p) ∧
      (∀ y ∉ B, ContMDiffAt (𝓡 3) (𝓡 3) ∞ i y ∧ X'.orientation.PreservesAt X.orientation i y) ∧
      InjOn i Bᶜ ∧ i '' Bᶜ = (range (K 0))ᶜ ∧
      ∀ y ∉ B, i y ∉ T.closedTube → W.bordism.outEnd y = c (i y, 1) := by
  obtain ⟨-, -, S, f, γ, hS, htr, -, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, i, B, ⟨g, hgi, hgs, hgd, hgB, hgS⟩, hsm, hinj, hor,
    himg, htop, -⟩ := htr
  have hBc : IsClosed B := by
    rw [hgB]
    exact ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
      (hgs.continuousOn.mono
        (prod_mono (singleton_subset_iff.2 (mem_ball_self one_pos)) Subset.rfl))).isClosed
  have hST : ∀ (t : ℝ) (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      S.toFun (circlePoint t, v) = T 0 (t, starRingEnd ℂ (planeIso v)) := fun t v => by
    rw [hS (circlePoint t) v t]
    · congr 2
      apply Complex.ext <;> simp
    · simp [circlePoint, Complex.exp_ofReal_mul_I_re]
    · simp [circlePoint, Complex.exp_ofReal_mul_I_im]
  have hu : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ t, circlePoint t = u := fun u => by
    obtain ⟨t, ht⟩ := exists_planeIso_eq_exp u
    exact ⟨t, Subtype.ext (planeIso.symm_apply_eq.2 ht.symm)⟩
  have hcore : S.core = range (K 0) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨t, rfl⟩ := hu u
      exact ⟨t, by simp only [hST, map_zero, T.core]⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨circlePoint t, by simp only [hST, map_zero, T.core]⟩
  refine ⟨i, B, g ∘ beltCoord, hBc, fun p hp => ?_, fun t w => ?_, fun s t hst => ?_, fun t => ?_,
    fun p hp0 hp => ?_, fun y hy => ?_, hinj, hcore ▸ himg, fun y hy hyT => htop y hy fun hm => ?_⟩
  · have hm : beltCoord p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
        (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
      ⟨by rwa [beltCoord, mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_mul,
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul], mem_univ _⟩
    have hg := hgs.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hm)
    refine ⟨hg.comp p contMDiff_beltCoord.1.contMDiffAt, ?_⟩
    rw [mfderiv_comp p (hg.mdifferentiableAt (by simp))
      (contMDiff_beltCoord.1.mdifferentiableAt (by simp))]
    exact (hgd _ hm).1.comp (contMDiff_beltCoord.2 p)
  · have h1 : ∀ a : ℂ, Complex.exp (a + 2 * Real.pi * Complex.I) = Complex.exp a := fun a => by
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    refine congrArg g (Prod.ext (congrArg (fun z => planeIso.symm (z * w)) ?_)
      (Subtype.ext (congrArg planeIso.symm ?_)))
    · rw [← h1]
      congr 1
      push_cast
      ring
    · rw [← h1 (t * Complex.I)]
      congr 1
      push_cast
      ring
  · have h1 := hgi ⟨by simp [beltCoord], mem_univ _⟩ ⟨by simp [beltCoord], mem_univ _⟩ hst
    have h2 := planeIso.symm.injective (congrArg Subtype.val (congrArg Prod.snd h1))
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨k, Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)⟩
    push_cast
    linear_combination hk
  · rw [hgB]
    exact ⟨_, ⟨by simp [beltCoord], mem_univ _⟩, rfl⟩
  · obtain ⟨⟨t, z⟩, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp0⟩
    have hr : Real.exp z.re < 1 := by rwa [norm_snd_dualPolarMap] at hp
    have hb : beltCoord (dualPolarMap (t, z)) =
        (Real.exp z.re • (circlePoint (z.im - t) : EuclideanSpace ℝ (Fin 2)), circlePoint t) := by
      refine Prod.ext ?_ rfl
      show planeIso.symm (Complex.exp (-(t : ℂ) * Complex.I) * Complex.exp z) =
        Real.exp z.re • planeIso.symm _
      rw [← map_smul, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      apply Complex.ext <;> simp [sub_eq_neg_add]
    constructor
    · rw [hgB]
      rintro ⟨⟨x, v⟩, ⟨rfl, -⟩, he⟩
      rw [comp_apply, hb] at he
      have h1 := congrArg (fun q => ‖q.1‖) (hgi ⟨mem_closedBall_self zero_le_one, mem_univ _⟩
        ⟨by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_eq_of_mem_sphere, mul_one]; exact hr.le, mem_univ _⟩ he)
      simp only [norm_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_eq_of_mem_sphere, mul_one] at h1
      exact (Real.exp_pos _).ne h1
    · have h1 := hgS (circlePoint (z.im - t)) (circlePoint t)
        ⟨Real.exp z.re • (circlePoint t : EuclideanSpace ℝ (Fin 2)), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
            norm_eq_of_mem_sphere, mul_one]
          exact hr.le⟩ _ ⟨Real.exp_pos z.re, hr.le⟩ rfl
      rw [comp_apply, hb, h1, hST, T.dualTurnMap_dualPolarMap, dualTurn_apply, dualPolarMap]
      congr 2
      rw [map_smul, circlePoint, LinearIsometryEquiv.apply_symm_apply, Complex.real_smul,
        Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_conj]
      congr 1
      apply Complex.ext <;> simp
  · exact ⟨hsm.contMDiffAt (hBc.isOpen_compl.mem_nhds hy), hor y hy⟩
  · obtain ⟨⟨u, v⟩, huv⟩ := hm
    obtain ⟨t, rfl⟩ := hu u
    refine hyT (T.mem_closedTube_iff_one.2 ⟨_, ?_, (hST t v).symm.trans huv⟩)
    rw [RCLike.norm_conj, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 v.2

/-- **The tube of the dual knot** of a two-handle cobordism. -/
theorem exists_isDualTube (h : W.IsTwoHandle T c) :
    ∃ (K' : Knot.Link (𝓡 3) X'.carrier 1) (T' : Knot.Tube K'), W.IsDualTube T c T' := by
  classical
  obtain ⟨i, B, G, hB, hG, hGp, hGi, hGB, hGT, hi, hinj, himg, htop⟩ := exists_belt h
  have hT := h.1
  let U : TopologicalSpace.Opens X'.carrier := ⟨Bᶜ, hB.isOpen_compl⟩
  have hl : ∀ y ∉ B, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i y := fun y hy =>
    (hi y hy).2.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (Filter.mem_of_superset (hB.isOpen_compl.mem_nhds hy) fun z hz => (hi z hz).1)
  have hmem : ∀ p, T.dualTurnMap p ∈ i '' Bᶜ := fun p => by
    rw [himg]
    exact fun h => Complex.exp_ne_zero _ (T.apply_mem_range_core_iff.1 h)
  let F : ℝ × ℂ → X'.carrier := fun p =>
    if ‖p.2‖ < 1 then G p else invFunOn i Bᶜ (T.dualTurnMap p)
  have hF : ∀ p, p.2 ≠ 0 → F p ∉ B ∧ i (F p) = T.dualTurnMap p := fun p hp => by
    by_cases h1 : ‖p.2‖ < 1
    · simp only [F, if_pos h1]
      exact hGT p hp h1
    · simp only [F, if_neg h1]
      exact ⟨invFunOn_mem (hmem p), invFunOn_eq (hmem p)⟩
  have hF' : ∀ p, p.2 ≠ 0 → F p = invFunOn i Bᶜ (T.dualTurnMap p) := fun p hp =>
    hinj (hF p hp).1 (invFunOn_mem (hmem p)) ((hF p hp).2.trans (invFunOn_eq (hmem p)).symm)
  have hFs : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F p) := fun p => by
    by_cases h1 : ‖p.2‖ < 1
    · have he : F =ᶠ[𝓝 p] G := by
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h1] with q hq
        exact if_pos hq
      rw [he.mfderiv_eq]
      exact ⟨(hG p h1).1.congr_of_eventuallyEq he, (hG p h1).2⟩
    · have hp : p.2 ≠ 0 := fun h0 => h1 (by simp [h0])
      have hn : ∀ᶠ q : ℝ × ℂ in 𝓝 p, q.2 ≠ 0 :=
        (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp
      obtain ⟨hd, A, hA, -⟩ := T.contMDiffAt_dualTurnMap_and_preservesAt hT hp
      have hinv : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn i Bᶜ) (T.dualTurnMap p) := by
        rw [← (hF p hp).2]
        refine (hl _ (hF p hp).1).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Manifold.OpenGluing.eventually_invFunOn_eq_localInverse (U := U) hinj
          (hF p hp).1 (hl _ (hF p hp).1)] with y hy
        exact hy.2
      have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F p :=
        (hinv.comp p hd).congr_of_eventuallyEq (hn.mono hF')
      refine ⟨hs, Manifold.injective_mfderiv_of_comp_eventuallyEq (hs.mdifferentiableAt (by simp))
        ((hi _ (hF p hp).1).1.mdifferentiableAt (by simp)) (hn.mono fun q hq => (hF q hq).2) ?_⟩
      rw [show (⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T.dualTurnMap p)) = A from
        funext fun v => (hA v).symm]
      exact A.injective
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact fun p => (hFs p).1
  have hd : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) F p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact fun p => (hFs p).2
  have hper : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w) := fun t w => by
    simp only [F, hGp, T.dualTurnMap_add_two_pi]
  have h0 : ∀ t, F (t, 0) = G (t, 0) := fun t => if_pos (by simp)
  have hFi : ∀ {s t : ℝ} {w w' : ℂ}, F (s, w) = F (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun {s t w w'} e => by
    by_cases hw : w = 0
    · by_cases hw' : w' = 0
      · subst hw hw'
        exact ⟨rfl, hGi s t (by rwa [h0, h0] at e)⟩
      · exact ((hF (t, w') hw').1 (by rw [← e, hw, h0]; exact hGB s)).elim
    · by_cases hw' : w' = 0
      · exact ((hF (s, w) hw).1 (by rw [e, hw', h0]; exact hGB t)).elim
      · refine (T.injective (T.apply_eq_apply_of_turnKeepCore_eq T (p := (s, w)) (q := (t, w'))
          ?_)).2
        rw [T.turnKeepCore_of_ne hw, T.turnKeepCore_of_ne hw', ← (hF (s, w) hw).2, e,
          (hF (t, w') hw').2]
  let K' : Knot.Link (𝓡 3) X'.carrier 1 :=
    { toFun := fun _ t => F (t, 0)
      contMDiff' := fun _ => contMDiff_comp_curve hsm contDiff_id contDiff_const
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t => mfderiv_comp_ne_zero hsm (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hd _)
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, (hFi h).2⟩ }
  refine ⟨K',
    { toFun := fun _ => F
      contMDiff' := fun _ => hsm
      periodic' := fun _ => hper
      mfderiv_injective' := fun _ => hd
      injective' := fun i j s t w w' h => ⟨Subsingleton.elim i j, hFi h⟩
      core' := fun _ _ => rfl }, fun t u θ => ?_⟩
  set z : ℂ := Complex.exp u + (θ : ℂ) * Complex.I with hz
  have hre : z.re = Real.exp u := by simp [hz, Complex.exp_ofReal_re]
  have him : z.im = θ := by simp [hz, Complex.exp_ofReal_im]
  have h1 := hF (dualPolarMap (t, z)) (Complex.exp_ne_zero _)
  have h2 : i (F (dualPolarMap (t, z))) = T 0 (θ - t, Complex.exp
      (Complex.exp u + ((-t : ℝ) : ℂ) * Complex.I)) := by
    rw [h1.2, T.dualTurnMap_dualPolarMap, dualTurn_apply, dualPolarMap, him, hre]
    congr 3
    apply Complex.ext <;> simp [Complex.exp_ofReal_re, Complex.exp_ofReal_im]
  have h3 : i (F (dualPolarMap (t, z))) ∉ T.closedTube := by
    rw [h2]
    refine notMem_closedTube_of_one_lt ?_
    rw [Complex.norm_exp]
    simp [Complex.exp_ofReal_re, Real.exp_pos]
  rw [← h2]
  exact htop _ h1.1 h3

/-- **Every two-handle cobordism has a dual tube**, whose identification of the outgoing end with
the incoming one off the cores is that of the cobordism off the closed solid torus. -/
theorem exists_dualTube_of_isTwoHandle (h : W.IsTwoHandle T c) :
    ∃ D : DualTube X X' T, ∀ y, D.toBase y ∉ T.closedTube →
      W.bordism.outEnd y = c (D.toBase y, 1) := by
  obtain ⟨K', T', hd⟩ := exists_isDualTube h
  exact ⟨DualTube.ofTwoHandle h hd, fun y hy => DualTube.outEnd_ofTwoHandle h hd hy⟩

end FurtherProofs.ContactClass
