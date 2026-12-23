/-
Satellites of knots of `ℝ³` drawn in a thin tube along a chosen frame.
-/
import Canon.Knot.SatelliteLink
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.SatelliteUnique
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeFlip

/-!
# Satellites in a thin tube along a frame

Let `M` be a knot of `ℝ³` with two periodic fields `u`, `v` that make a positive frame with its
velocity, and let the linking number of `M` with its push-off along `u` be `k`.  A satellite of
the image of `M` in the 3-sphere is the image of a pattern in a thin tube along the frame, the
pattern being turned `-k` times, so that the framing becomes zero.  For a knot over a plane
diagram the frame can be the horizontal normal and the vertical, and `k` is the writhe.

## Main results

* `Knot.IsSatelliteLink.isotopicB_of_tube`: satellites can be computed in any zero-framed
  orientation-preserving tube of an isotopic companion.
* `Knot.Tube.exists_zeroFramed_positive`, `Knot.IsSatelliteLink.exists_euclidean_link`: positive
  tubes of `ℝ³` with linking integral zero exist and compute satellites.
* `Knot.IsSatelliteLink.exists_frame_tube`: satellites in a thin tube along a frame.
* `Knot.IsSatelliteLink.exists_blackboard_tube`: satellites in a thin tube along the blackboard
  framing of a plane diagram.
-/

open scoped Manifold ContDiff
open Metric (sphere)
open Real (sqrt smoothTransition)

noncomputable section

namespace Knot

/-- A satellite is isotopic to the image of its pattern in every zero-framed
orientation-preserving tube of every knot isotopic to the companion. -/
theorem IsSatelliteLink.isotopicB_of_tube {m : ℕ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : Fin m → ℝ → ℝ × ℂ} {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsSatelliteLink o K 0 (fun _ => 0) P S) (hK : K.IsotopicB K') (B : Tube K')
    (hz : B.IsZeroFramed)
    (ho : B.PreservesOrientation o) {D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hD : ∀ i s, D i s = B 0 (P i s)) : S.IsotopicB D := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  obtain ⟨hP, -, A, hzA, hoA, S', hS', hS⟩ := isSatelliteLink_knot_iff.1 h
  obtain rfl : K.mapDiffeo (ψ 1) = K' := Link.ext hψ1
  have h1 : S.IsotopicB (S'.mapDiffeo (ψ 1)) := hS.trans
    (Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩)
  exact h1.trans (B.isotopicB_of_family (A.mapDiffeo (ψ 1)) 0 (hz 0)
    ((A.isZeroFramed_mapDiffeo_iff _).2 hzA 0) ho
    (hoA.mapDiffeo (o.preserves_of_diffeomorph_family ψ hψ hψ0 1)) hP
    (fun i s => by rw [Link.mapDiffeo_apply, hS', Tube.mapDiffeo_apply]) hD)

/-- A twist of a tube preserves the standard orientation of the 3-sphere if the tube does. -/
theorem Tube.preservesOrientation_twist_sphere {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L)
    (h : T.PreservesOrientation (Manifold.sphereOrientation 3)) (k : Fin n → ℤ) :
    (T.twist k).PreservesOrientation (Manifold.sphereOrientation 3) := by
  rw [preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair] at h ⊢
  intro i
  rw [show (T.twist k).meridianPair i = T.meridianPair i from Link.ext fun j t => by
    fin_cases j
    · exact (meridianPair_zero _ i t).trans (meridianPair_zero T i t).symm
    · exact ((meridianPair_one _ i t).trans (T.twist_apply_zero k i _)).trans
        (meridianPair_one T i t).symm]
  exact h i

/-- A tube of a knot of `ℝ³`, seen in the 3-sphere, preserves orientation exactly if its frame at
the point of parameter `0` of the knot is positive. -/
theorem Tube.preservesOrientation_toSphere_iff {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (T : Tube M) : T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ↔
      0 < GaussLinking.det3 (coords3 (fderiv ℝ (T 0) (0, 0) (1, 0)))
        (coords3 (fderiv ℝ (T 0) (0, 0) (0, 1)))
        (coords3 (fderiv ℝ (T 0) (0, 0) (0, Complex.I))) := by
  have hG : ContDiff ℝ ∞ fun p => (T.toSphere 0 p : EuclideanSpace ℝ (Fin 4)) :=
    T.toSphere.contDiff_coe 0
  have h3 : ∀ q, (T.toSphere 0 q : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := fun q =>
    apply_three_ne_one_of_ne_spherePole (stereoInv_ne_spherePole (T 0 q))
  have key := det3_fderiv_stereoProj_comp hG (fun q => norm_eq_of_mem_sphere _) h3 (0, 0)
  rw [show (fun q => stereoProj (T.toSphere 0 q : EuclideanSpace ℝ (Fin 4))) = T 0 from
    funext fun q => stereoProj_stereoInv (T 0 q)] at key
  have hlt : (T.toSphere 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) 3 < 1 := by
    refine lt_of_le_of_ne ?_ (h3 _)
    have h1 := norm_sq_eq_sum_four (T.toSphere 0 (0, 0) : EuclideanSpace ℝ (Fin 4))
    rw [norm_eq_of_mem_sphere, one_pow] at h1
    nlinarith [sq_nonneg ((T.toSphere 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) 0),
      sq_nonneg ((T.toSphere 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) 1),
      sq_nonneg ((T.toSphere 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) 2),
      sq_nonneg ((T.toSphere 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) 3 - 1)]
  rw [key, div_pos_iff_of_pos_right (pow_pos (sub_pos.2 hlt) 3)]
  refine ⟨fun h => (Tube.preservesOrientation_sphere_iff _).1 h 0 (0, 0), fun h => ?_⟩
  exact (Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun i =>
    ⟨(0, 0), by rw [Subsingleton.elim i 0]; exact h⟩

/-- A tube of a knot of `ℝ³`, seen in the 3-sphere, is zero-framed exactly if the Gauss linking
integral of its core and its parallel vanishes. -/
theorem Tube.isZeroFramed_toSphere_iff {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (T : Tube M) : T.toSphere.IsZeroFramed ↔
      linkingIntegral (fun t => T 0 (t, 0)) (fun t => T 0 (t, 1)) = 0 := by
  have h : (T.toSphere.corePair 0).sphereLinkingNumber 0 1 = 0 ↔
      linkingIntegral (fun t => T 0 (t, 0)) (fun t => T 0 (t, 1)) = 0 := by
    rw [show T.toSphere.corePair 0 = (T.corePair 0).toSphere from Link.ext fun j t => rfl,
      Link.sphereLinkingNumber_toSphere,
      Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    obtain ⟨k, hk⟩ := (T.corePair 0).exists_int_linkingIntegral (by decide : (0 : Fin 2) ≠ 1)
    rw [show (fun t => T 0 (t, 0)) = T.corePair 0 0 from
        funext fun t => (T.core 0 t).trans (Tube.corePair_zero T 0 t).symm,
      show (fun t => T 0 (t, 1)) = T.corePair 0 1 from
        funext fun t => (Tube.corePair_one T 0 t).symm,
      hk, mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi : ℝ) ≠ 0), round_intCast]
    simp
  rw [← h, ← T.toSphere.abelianization_parallel_eq_one_iff 0 (T.toSphere.parallelLoop 0)
    fun _ => rfl]
  exact ⟨fun hz => hz 0, fun hz i => by rw [Subsingleton.elim i 0]; exact hz⟩

/-- Every knot of `ℝ³` has a tube with positive frame whose core and parallel have linking
integral zero. -/
theorem Tube.exists_zeroFramed_positive (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ A : Tube M,
      0 < GaussLinking.det3 (coords3 (fderiv ℝ (A 0) (0, 0) (1, 0)))
          (coords3 (fderiv ℝ (A 0) (0, 0) (0, 1)))
          (coords3 (fderiv ℝ (A 0) (0, 0) (0, Complex.I))) ∧
        linkingIntegral (fun t => A 0 (t, 0)) (fun t => A 0 (t, 1)) = 0 := by
  obtain ⟨T⟩ := Tube.nonempty M
  obtain ⟨U, hU⟩ : ∃ U : Tube M, 0 < GaussLinking.det3 (coords3 (fderiv ℝ (U 0) (0, 0) (1, 0)))
      (coords3 (fderiv ℝ (U 0) (0, 0) (0, 1)))
      (coords3 (fderiv ℝ (U 0) (0, 0) (0, Complex.I))) := by
    have hsm := T.contMDiff_self 0
    rw [contMDiff_iff_contDiff] at hsm
    have hinj : Function.Injective (fderiv ℝ (T 0) (0, 0)) := by
      rw [← mfderiv_eq_fderiv]
      exact T.mfderiv_self_injective 0 (0, 0)
    rcases lt_or_gt_of_ne (det3_fderiv_ne_zero hinj) with h | h
    swap
    · exact ⟨T, h⟩
    refine ⟨T.conj, ?_⟩
    have hd : ∀ x, fderiv ℝ (T.conj 0) (0, 0) x = fderiv ℝ (T 0) (0, 0) (Tube.discConj x) := by
      intro x
      have h0 : Tube.discConj ((0, 0) : ℝ × ℂ) = (0, 0) := by simp
      have hT : HasFDerivAt (T 0) (fderiv ℝ (T 0) (0, 0)) (Tube.discConj ((0, 0) : ℝ × ℂ)) := by
        rw [h0]
        exact (hsm.differentiable (by simp) (0, 0)).hasFDerivAt
      rw [show fderiv ℝ (T.conj 0) (0, 0) = _ from
        (hT.comp ((0, 0) : ℝ × ℂ) Tube.discConj.hasFDerivAt).fderiv]
      rfl
    have eI : Tube.discConj ((0, Complex.I) : ℝ × ℂ) = -((0, Complex.I) : ℝ × ℂ) := by simp
    rw [hd, hd, hd, eI]
    simp only [Tube.discConj_apply, map_zero, map_one, map_neg, GaussLinking.det3, coords3_apply]
      at h ⊢
    simp only [Prod.neg_mk]
    linarith
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨k, hk⟩ := U.toSphere.exists_isZeroFramed_twist
  refine ⟨U.twist k, (U.twist k).preservesOrientation_toSphere_iff.1
    (show (U.toSphere.twist k).PreservesOrientation _ from
      U.toSphere.preservesOrientation_twist_sphere
        (U.preservesOrientation_toSphere_iff.2 hU) k),
    (U.twist k).isZeroFramed_toSphere_iff.1 (show (U.toSphere.twist k).IsZeroFramed from hk)⟩

/-- Curves that a tube carries to a link have nowhere vanishing velocity. -/
theorem Tube.deriv_ne_zero_of_link {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {M : Link (𝓡 3) N 1} (T : Tube M) {m : ℕ}
    {c : Fin m → ℝ → ℝ × ℂ} (hc : ∀ i, ContDiff ℝ ∞ (c i)) (D : Link (𝓡 3) N m)
    (hD : ∀ i s, D i s = T 0 (c i s)) (i : Fin m) (s : ℝ) : deriv (c i) s ≠ 0 := by
  intro hd
  refine D.mfderiv_ne_zero i s ?_
  rw [show (D i : ℝ → N) = T 0 ∘ c i from funext (hD i),
    mfderiv_comp s ((T.contMDiff_self 0).mdifferentiable (by simp) _)
      ((hc i).contMDiff.mdifferentiable (by simp) _), mfderiv_eq_fderiv]
  have h : fderiv ℝ (c i) s = 0 := by
    rw [(hd ▸ ((hc i).differentiable (by simp) s).hasDerivAt : HasDerivAt (c i) 0 s).hasFDerivAt.fderiv]
    ext <;> simp
  rw [h]
  exact ContinuousLinearMap.comp_zero _

/-- Curves that one tube carries to a link are carried to a link by every tube of every knot. -/
theorem Tube.exists_link_of_link {N N' : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] {M : Link (𝓡 3) N 1} {M' : Link (𝓡 3) N' 1}
    (A : Tube M') {m : ℕ} {P : Fin m → ℝ → ℝ × ℂ} (hP : ∀ i, ContDiff ℝ ∞ (P i))
    {S : Link (𝓡 3) N' m} (hS : ∀ i s, S i s = A 0 (P i s)) (B : Tube M) :
    ∃ D : Link (𝓡 3) N m, ∀ i s, D i s = B 0 (P i s) := by
  have hiff : ∀ i j s t, B 0 (P i s) = B 0 (P j t) ↔ S i s = S j t := by
    intro i j s t
    rw [hS, hS]
    exact (B.apply_eq_iff (s := (P i s).1) (w := (P i s).2) (t := (P j t).1)
      (w' := (P j t).2)).trans (A.apply_eq_iff (s := (P i s).1) (w := (P i s).2) (t := (P j t).1)
        (w' := (P j t).2)).symm
  exact ⟨{
    isManifold := M.isManifold
    t2Space := M.t2Space
    toFun := fun i s => B 0 (P i s)
    contMDiff' := fun i => Tube.contMDiff_comp_curve (B.contMDiff 0) (hP i).fst (hP i).snd
    periodic' := fun i s => (hiff i i _ _).2 (S.periodic i s)
    mfderiv_ne_zero' := fun i s => by
      have h1 := (hP i).fst.differentiable (by simp) s |>.hasDerivAt
      have h2 := (hP i).snd.differentiable (by simp) s |>.hasDerivAt
      refine Tube.mfderiv_comp_ne_zero (B.contMDiff 0) h1 h2 ?_ (B.mfderiv_injective 0 _)
      by_contra hcon
      push Not at hcon
      have := M'.isManifold
      refine A.deriv_ne_zero_of_link hP S hS i s ?_
      exact (h1.prodMk h2).deriv.trans (Prod.ext hcon.1 hcon.2)
    injective' := fun i j s t hij => S.injective ((hiff i j s t).1 hij) }, fun _ _ => rfl⟩

/-- A pattern is carried to a link by every tube of every knot. -/
theorem IsSatelliteLink.exists_link {m : ℕ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : Fin m → ℝ → ℝ × ℂ} {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsSatelliteLink o K 0 (fun _ => 0) P S) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {M : Link (𝓡 3) N 1} (B : Tube M) :
    ∃ D : Link (𝓡 3) N m, ∀ i s, D i s = B 0 (P i s) := by
  obtain ⟨hP, -, A, -, -, S', hS', -⟩ := isSatelliteLink_knot_iff.1 h
  exact A.exists_link_of_link hP hS' B

/-- A satellite is isotopic to the image of its pattern in every positive tube of `ℝ³` with
linking integral zero of every knot that gives the companion. -/
theorem IsSatelliteLink.exists_euclidean_link {m : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : Fin m → ℝ → ℝ × ℂ} {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsSatelliteLink (Manifold.sphereOrientation 3) K 0 (fun _ => 0) P S)
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : M.toSphere.IsotopicB K) (A : Tube M)
    (hA : 0 < GaussLinking.det3 (coords3 (fderiv ℝ (A 0) (0, 0) (1, 0)))
      (coords3 (fderiv ℝ (A 0) (0, 0) (0, 1)))
      (coords3 (fderiv ℝ (A 0) (0, 0) (0, Complex.I))))
    (hA' : linkingIntegral (fun t => A 0 (t, 0)) (fun t => A 0 (t, 1)) = 0) :
    ∃ C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      (∀ i s, C i s = A 0 (P i s)) ∧ C.toSphere.IsotopicB S := by
  obtain ⟨C, hC⟩ := h.exists_link A
  exact ⟨C, hC, (h.isotopicB_of_tube hK.symm A.toSphere (A.isZeroFramed_toSphere_iff.2 hA')
    (A.preservesOrientation_toSphere_iff.2 hA) (D := C.toSphere)
    fun i s => congrArg stereoInv (hC i s)).symm⟩

/-- The map that undoes `w ↦ (l / √(1 + m ‖w‖ ^ 2)) • w`. -/
theorem inv_sqrt_smul_shrink {l m : ℝ} {w : ℂ} (hl : 0 < l) (hh : 0 < 1 + m * ‖w‖ ^ 2) :
    (sqrt (l ^ 2 - m * ‖(l / sqrt (1 + m * ‖w‖ ^ 2)) • w‖ ^ 2))⁻¹ •
      ((l / sqrt (1 + m * ‖w‖ ^ 2)) • w) = w := by
  have hs : 0 < sqrt (1 + m * ‖w‖ ^ 2) := Real.sqrt_pos.2 hh
  have hq := Real.sq_sqrt hh.le
  have e : l ^ 2 - m * ‖(l / sqrt (1 + m * ‖w‖ ^ 2)) • w‖ ^ 2 =
      (l / sqrt (1 + m * ‖w‖ ^ 2)) ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, hq]
    field_simp
    ring
  rw [e, Real.sqrt_sq (div_pos hl hs).le, smul_smul, inv_mul_cancel₀ (div_pos hl hs).ne',
    one_smul]

/-- **Thin tubes along a frame.**  If `u` and `v` make a positive frame with the velocity of the
knot `M` of `ℝ³`, then a thin tube of `M` along them, seen in the 3-sphere, preserves orientation,
and its framing is the linking number of `M` with its push-off along `u`. -/
theorem Tube.exists_of_frame (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {u v : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hup : Function.Periodic u (2 * Real.pi)) (hvp : Function.Periodic v (2 * Real.pi))
    (hdet : ∀ t, 0 < GaussLinking.det3 (coords3 (deriv (M 0) t)) (coords3 (u t)) (coords3 (v t)))
    {k : ℤ} (hlk : ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (M 0) (fun t => M 0 t + ε • u t) = 4 * Real.pi * k) :
    ∃ (R : ℝ) (T : Tube M), 0 < R ∧
      (∀ θ w, T 0 (θ, w) = M 0 θ + (OpenPartialHomeomorph.univBall (0 : ℂ) R w).re • u θ +
        (OpenPartialHomeomorph.univBall (0 : ℂ) R w).im • v θ) ∧
      (T.toSphere.twist fun _ => -k).IsZeroFramed ∧
      (T.toSphere.twist fun _ => -k).PreservesOrientation (Manifold.sphereOrientation 3) := by
  obtain ⟨ε₁, hε₁, hlk⟩ := hlk
  have hγ : ContDiff ℝ ∞ (M 0) := M.contDiff 0
  set Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => M 0 p.1 + p.2.re • u p.1 + p.2.im • v p.1
    with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := ((hγ.comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul (hu.comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul (hv.comp contDiff_fst))
  have hper : ∀ t z, Φ (t + 2 * Real.pi, z) = Φ (t, z) := fun t z => by
    simp only [hΦdef, M.periodic 0 t, hup t, hvp t]
  have hcore : ∀ t, Φ (t, 0) = M 0 t := fun t => by simp [hΦdef]
  have hD : ∀ (t a : ℝ) (w : ℂ),
      fderiv ℝ Φ (t, 0) (a, w) = a • deriv (M 0) t + w.re • u t + w.im • v t := by
    intro t a w
    have hf : HasFDerivAt (Prod.fst : ℝ × ℂ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℂ) (t, 0) :=
      hasFDerivAt_fst
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => M 0 p.1)
        (((ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight (deriv (M 0) t)) (t, 0) := by
      have h := (((hγ.differentiable (by simp)) t).hasDerivAt.hasFDerivAt).comp
        ((t, 0) : ℝ × ℂ) hf
      refine h.congr_fderiv ?_
      ext x <;> simp
    have h2 := ((Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
      (((hu.differentiable (by simp)) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf))
    have h3 := ((Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
      (((hv.differentiable (by simp)) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf))
    have h := ((h1.add h2).add h3).fderiv
    rw [show fderiv ℝ Φ (t, 0) = _ from h]
    simp
  have hinv : ∀ t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Φ (t, 0) := by
    intro t
    have hinj : Function.Injective (fderiv ℝ Φ (t, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      rw [← Prod.mk.eta (p := p), hD] at hp
      have h' := fun i => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hp
      have h0 := h' 0
      have h1 := h' 1
      have h2 := h' 2
      have hd := (hdet t).ne'
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1 h2
      simp only [GaussLinking.det3, coords3_apply] at hd
      have ha : p.1 = 0 := by
        refine mul_right_cancel₀ hd ?_
        rw [zero_mul]
        linear_combination (u t 1 * v t 2 - u t 2 * v t 1) * h0 +
          (u t 2 * v t 0 - u t 0 * v t 2) * h1 + (u t 0 * v t 1 - u t 1 * v t 0) * h2
      have hb : p.2.re = 0 := by
        refine mul_right_cancel₀ hd ?_
        rw [zero_mul]
        linear_combination (v t 1 * deriv (M 0) t 2 - v t 2 * deriv (M 0) t 1) * h0 +
          (v t 2 * deriv (M 0) t 0 - v t 0 * deriv (M 0) t 2) * h1 +
          (v t 0 * deriv (M 0) t 1 - v t 1 * deriv (M 0) t 0) * h2
      have hc : p.2.im = 0 := by
        refine mul_right_cancel₀ hd ?_
        rw [zero_mul]
        linear_combination (deriv (M 0) t 1 * u t 2 - deriv (M 0) t 2 * u t 1) * h0 +
          (deriv (M 0) t 2 * u t 0 - deriv (M 0) t 0 * u t 2) * h1 +
          (deriv (M 0) t 0 * u t 1 - deriv (M 0) t 1 * u t 0) * h2
      exact Prod.ext ha (Complex.ext hb hc)
    refine ⟨(LinearMap.linearEquivOfInjective
      (fderiv ℝ Φ (t, 0) : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj ?_).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun p => rfl⟩
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨R, hR, hRε, T, hT⟩ := Tube.exists_eq_comp_univBall M (fun _ => Φ) (fun _ => hΦ)
    (fun _ => hper) (fun i t => by rw [Subsingleton.elim i 0]; exact hcore t) (fun _ => hinv) hε₁
  -- orientation: the frame at a point of the core is positive
  have hfun : T 0 = fun q : ℝ × ℂ => Φ (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2) :=
    funext fun q => hT 0 q
  have ho : T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := by
    rw [T.preservesOrientation_toSphere_iff, hfun]
    have hd : ∀ (a : ℝ) (w : ℂ),
        fderiv ℝ (fun q : ℝ × ℂ => Φ (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2)) (0, 0)
          (a, w) = a • deriv (M 0) 0 + (R * w.re) • u 0 + (R * w.im) • v 0 := by
      intro a w
      have hin : HasFDerivAt
          (fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            ((R • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (0, 0) :=
        hasFDerivAt_fst.prodMk ((hasFDerivAt_univBall_zero hR).comp (0, 0) hasFDerivAt_snd)
      have hout : HasFDerivAt Φ (fderiv ℝ Φ (0, 0))
          ((0 : ℝ), OpenPartialHomeomorph.univBall (0 : ℂ) R (0 : ℂ)) := by
        rw [OpenPartialHomeomorph.univBall_apply_zero]
        exact ((hΦ.differentiable (by simp)) _).hasFDerivAt
      have h' : fderiv ℝ
          (fun q : ℝ × ℂ => Φ (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2)) (0, 0) = _ :=
        (HasFDerivAt.comp (g := Φ)
          (f := fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2)) (0, 0)
          hout hin).fderiv
      rw [h']
      simp [hD, mul_smul]
    rw [hd, hd, hd]
    have h := mul_pos (mul_pos hR hR) (hdet 0)
    simp only [GaussLinking.det3, coords3_apply] at h
    simp only [GaussLinking.det3, coords3_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
    linarith
  have hpos := (Tube.preservesOrientation_sphere_iff T.toSphere).1 ho 0 (0, 0)
  -- the framing: the linking number with the push-off along `u`
  have hlink : (T.toSphere.corePair 0).sphereLinkingNumber 0 1 = k := by
    have hr : OpenPartialHomeomorph.univBall (0 : ℂ) R 1 = ((R * (sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [Kirby.univBall_zero_apply hR]
      norm_num
    have h2 : (1 : ℝ) ≤ sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have hr1 : R * (sqrt 2)⁻¹ ≤ ε₁ :=
      ((mul_le_iff_le_one_right hR).2 (inv_le_one_of_one_le₀ h2)).trans hRε
    rw [show T.toSphere.corePair 0 = (T.corePair 0).toSphere from Link.ext fun j t => rfl,
      Link.sphereLinkingNumber_toSphere,
      Link.linkingNumber_of_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    have e0 : T.corePair 0 0 = M 0 := funext fun t => Tube.corePair_zero T 0 t
    have e1 : T.corePair 0 1 = fun t => M 0 t + (R * (sqrt 2)⁻¹) • u t := by
      funext t
      rw [Tube.corePair_one]
      show T 0 (t, 1) = _
      rw [hT]
      simp only [hΦdef, hr, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rw [e0, e1, hlk _ (by positivity) hr1,
      mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi : ℝ) ≠ 0), round_intCast]
  have hfr : T.toSphere.HasFraming 0 k :=
    (T.toSphere.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0 hpos
      (T.toSphere.parallelLoop 0) (T.toSphere.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) k).2
      hlink
  refine ⟨R, T, hR, fun θ w => hT 0 (θ, w), fun i => ?_, T.toSphere.preservesOrientation_twist_sphere
    ho _⟩
  rw [Subsingleton.elim i 0]
  have h := (T.toSphere.hasFraming_twist_iff (fun _ => -k) 0 k).2 hfr
  unfold Tube.HasFraming at h
  rwa [add_neg_cancel, zpow_zero] at h

/-- Curves of the open solid torus that a tube carries to a link can be shrunk radially, until
the disc coordinate is `(e / √(1 - e ^ 2 ‖w‖ ^ 2)) • w`, through an isotopy of links. -/
theorem Tube.exists_shrink {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube M) {m : ℕ}
    {c : Fin m → ℝ → ℝ × ℂ} (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hw : ∀ i s, ‖(c i s).2‖ < 1)
    (D : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hD : ∀ i s, D i s = T 0 (c i s))
    {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) :
    ∃ C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      (∀ i s, C i s = T 0 ((c i s).1,
        (e / sqrt (1 + -e ^ 2 * ‖(c i s).2‖ ^ 2)) • (c i s).2)) ∧ D.IsotopicB C := by
  set l : ℝ → ℝ := fun a => (1 - smoothTransition a) * e + smoothTransition a with hl
  set μ : ℝ → ℝ := fun a => -((1 - smoothTransition a) * e ^ 2) with hμ
  have hls : ContDiff ℝ ∞ l :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      Real.smoothTransition.contDiff
  have hμs : ContDiff ℝ ∞ μ :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).neg
  have hlpos : ∀ a, 0 < l a := by
    intro a
    have h0 := smoothTransition.nonneg a
    have h1 := smoothTransition.le_one a
    simp only [hl]
    nlinarith
  have hμle : ∀ a, μ a ≤ 0 := fun a => neg_nonpos.2
    (mul_nonneg (by linarith [smoothTransition.le_one a]) (sq_nonneg e))
  have hμpos : ∀ a i s, 0 < 1 + μ a * ‖(c i s).2‖ ^ 2 := by
    intro a i s
    have hq : ‖(c i s).2‖ ^ 2 < 1 := by nlinarith [hw i s, norm_nonneg (c i s).2]
    have hb : (1 - smoothTransition a) * e ^ 2 ≤ 1 :=
      mul_le_one₀ (by linarith [smoothTransition.nonneg a]) (sq_nonneg e) (pow_le_one₀ he0.le he1)
    simp only [hμ]
    nlinarith [sq_nonneg ‖(c i s).2‖]
  set z : ℝ → Fin m → ℝ → ℂ :=
    fun a i s => (l a / sqrt (1 + μ a * ‖(c i s).2‖ ^ 2)) • (c i s).2 with hzdef
  have hzs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => z p.1 i p.2 := by
    intro i
    have hc2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c i p.2).2 := ((hc i).comp contDiff_snd).snd
    have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 + μ p.1 * ‖(c i p.2).2‖ ^ 2 :=
      contDiff_const.add ((hμs.comp contDiff_fst).mul (hc2.norm_sq ℝ))
    exact ((hls.comp contDiff_fst).div (hh.sqrt fun p => (hμpos p.1 i p.2).ne')
      fun p => (Real.sqrt_pos.2 (hμpos p.1 i p.2)).ne').smul hc2
  have hzs' : ∀ a i, ContDiff ℝ ∞ (z a i) := fun a i =>
    ContDiff.comp (g := fun p : ℝ × ℝ => z p.1 i p.2) (f := fun s => (a, s)) (hzs i)
      (contDiff_const.prodMk contDiff_id)
  have hχ : ∀ a i s, (c i s).2 = (sqrt (l a ^ 2 - μ a * ‖z a i s‖ ^ 2))⁻¹ • z a i s :=
    fun a i s => (inv_sqrt_smul_shrink (hlpos a) (hμpos a i s)).symm
  have hzd : ∀ a i s, deriv (fun s => (c i s).1) s ≠ 0 ∨ deriv (z a i) s ≠ 0 := by
    intro a i s
    by_contra hcon
    push Not at hcon
    refine T.deriv_ne_zero_of_link hc D hD i s ?_
    have hz0 : HasDerivAt (z a i) 0 s :=
      hcon.2 ▸ ((hzs' a i).differentiable (by simp) s).hasDerivAt
    have hg : ContDiff ℝ ∞ fun x : ℂ => (sqrt (l a ^ 2 - μ a * ‖x‖ ^ 2))⁻¹ • x := by
      have hp : ∀ x : ℂ, 0 < l a ^ 2 - μ a * ‖x‖ ^ 2 := fun x => by
        nlinarith [hlpos a, hμle a, sq_nonneg ‖x‖]
      exact (((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt
        fun x => (hp x).ne').inv fun x => (Real.sqrt_pos.2 (hp x)).ne').smul contDiff_id
    have h2 : HasDerivAt (fun s => (c i s).2) 0 s := by
      rw [show (fun s => (c i s).2) = _ from funext (hχ a i)]
      simpa [Function.comp_def] using
        (hg.differentiable (by simp) (z a i s)).hasFDerivAt.comp_hasDerivAt s hz0
    have h1 : HasDerivAt (fun s => (c i s).1) 0 s :=
      hcon.1 ▸ (((hc i).fst).differentiable (by simp) s).hasDerivAt
    exact (h1.prodMk h2).deriv
  have heq : ∀ a i j s t, T 0 ((c i s).1, z a i s) = T 0 ((c j t).1, z a j t) ↔
      T 0 (c i s) = T 0 (c j t) := by
    intro a i j s t
    have h2 := T.apply_eq_iff (i := 0) (j := 0) (s := (c i s).1) (w := (c i s).2)
      (t := (c j t).1) (w' := (c j t).2)
    rw [Prod.mk.eta, Prod.mk.eta] at h2
    rw [h2, T.apply_eq_iff]
    refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun hzz => ?_, fun hcc => ?_⟩
    · rw [hχ a i s, hχ a j t, hzz]
    · simp only [hzdef, hcc]
  let F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m := fun a =>
    { isManifold := M.isManifold
      t2Space := M.t2Space
      toFun := fun i s => T 0 ((c i s).1, z a i s)
      contMDiff' := fun i => contMDiff_comp_curve (T.contMDiff 0) (hc i).fst (hzs' a i)
      periodic' := fun i s => (heq a i i _ _).2 (by rw [← hD, ← hD, D.periodic i s])
      mfderiv_ne_zero' := fun i s => mfderiv_comp_ne_zero (T.contMDiff 0)
        (((hc i).fst).differentiable (by simp) s).hasDerivAt
        ((hzs' a i).differentiable (by simp) s).hasDerivAt
        (hzd a i s) (T.mfderiv_injective 0 _)
      injective' := fun i j s t hij => D.injective (by rw [hD, hD, (heq a i j s t).1 hij]) }
  have hF : Link.IsSmoothFamily F := fun i =>
    (T.contMDiff 0).comp ((Link.contMDiff_prod_iff_contDiff.2 ((hc i).fst.comp contDiff_snd)).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 (hzs i)))
  have h1 : F 1 = D := Link.ext fun i s => by
    show T 0 ((c i s).1, z 1 i s) = D i s
    simp [hD, hzdef, hl, hμ, Real.smoothTransition.one]
  refine ⟨F 0, fun i s => ?_, h1 ▸ Link.isotopic_of_isSmoothFamily hF 1 0⟩
  · show T 0 ((c i s).1, z 0 i s) = _
    simp [hzdef, hl, hμ, Real.smoothTransition.zero]

/-- **Satellites in a thin tube along a frame.**  Let `u`, `v` make a positive frame with the
velocity of the knot `M` of `ℝ³` and let `k` be the linking number of `M` with its push-off along
`u`.  For every small `ε`, the satellite of a knot isotopic to `M` in the 3-sphere by a pattern is
isotopic to the image of the pattern, turned `-k` times, under
`(θ, w) ↦ M θ + ε re w • u θ + ε im w • v θ`. -/
theorem IsSatelliteLink.exists_frame_tube (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {u v : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hup : Function.Periodic u (2 * Real.pi)) (hvp : Function.Periodic v (2 * Real.pi))
    (hdet : ∀ t, 0 < GaussLinking.det3 (coords3 (deriv (M 0) t)) (coords3 (u t)) (coords3 (v t)))
    {k : ℤ} (hlk : ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (M 0) (fun t => M 0 t + ε • u t) = 4 * Real.pi * k) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {m : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
        {P : Fin m → ℝ → ℝ × ℂ} {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m},
        IsSatelliteLink (Manifold.sphereOrientation 3) K 0 (fun _ => 0) P S → K.IsotopicB M.toSphere →
        ∃ C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
          (∀ i s, C i s = M 0 (P i s).1 + (ε * (Tube.twistMap (-k) (P i s)).2.re) • u (P i s).1 +
            (ε * (Tube.twistMap (-k) (P i s)).2.im) • v (P i s).1) ∧
          S.IsotopicB C.toSphere := by
  obtain ⟨R, T, hR, hT, hz, ho⟩ := Tube.exists_of_frame M hu hv hup hvp hdet hlk
  refine ⟨R, hR, fun ε hε hεR m K P S h hK => ?_⟩
  have hsat := h
  obtain ⟨D₀, hD₀⟩ := h.exists_link (T.twist fun _ => -k)
  obtain ⟨hP, hn, -⟩ := h
  set c : Fin m → ℝ → ℝ × ℂ := fun i s => Tube.twistMap (-k) (P i s) with hcdef
  have hcs : ∀ i, ContDiff ℝ ∞ (c i) := fun i => (Tube.contDiff_twistMap (-k)).comp (hP i)
  have hw : ∀ i s, ‖(c i s).2‖ < 1 := fun i s => by
    show ‖Complex.exp _ * (P i s).2‖ < 1
    rw [norm_mul, Complex.norm_exp]
    simpa using hn i s
  have he0 : 0 < ε / R := div_pos hε hR
  have he1 : ε / R ≤ 1 := (div_le_one hR).2 hεR
  obtain ⟨C, hC, hiso⟩ := T.exists_shrink hcs hw D₀ hD₀ he0 he1
  refine ⟨C, fun i s => ?_, (hsat.isotopicB_of_tube hK _ hz ho (D := D₀.toSphere) fun i s => ?_).trans
    hiso.toSphere⟩
  swap
  · exact congrArg stereoInv (hD₀ i s)
  have hh : 0 < 1 + -(ε / R) ^ 2 * ‖(c i s).2‖ ^ 2 := by
    have hq : ‖(c i s).2‖ ^ 2 < 1 := by nlinarith [hw i s, norm_nonneg (c i s).2]
    have he2 : (ε / R) ^ 2 ≤ 1 := pow_le_one₀ he0.le he1
    nlinarith [sq_nonneg ‖(c i s).2‖]
  have hs := Real.sqrt_pos.2 hh
  have hz' : OpenPartialHomeomorph.univBall (0 : ℂ) R
      ((ε / R / sqrt (1 + -(ε / R) ^ 2 * ‖(c i s).2‖ ^ 2)) • (c i s).2) = ε • (c i s).2 := by
    rw [Kirby.univBall_zero_apply hR, ← Complex.real_smul, smul_smul]
    have e2 : 1 + ‖(ε / R / sqrt (1 + -(ε / R) ^ 2 * ‖(c i s).2‖ ^ 2)) • (c i s).2‖ ^ 2 =
        (sqrt (1 + -(ε / R) ^ 2 * ‖(c i s).2‖ ^ 2))⁻¹ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow _ (sqrt _), inv_pow,
        Real.sq_sqrt hh.le]
      generalize ‖(c i s).2‖ ^ 2 = q at hh ⊢
      generalize ε / R = e at hh ⊢
      rw [inv_eq_one_div, eq_div_iff hh.ne', add_mul, mul_comm (e ^ 2 / (1 + -e ^ 2 * q)) q,
        mul_assoc, div_mul_cancel₀ _ hh.ne']
      ring
    rw [e2, Real.sqrt_sq (inv_nonneg.2 hs.le), inv_inv]
    congr 1
    generalize sqrt (1 + -(ε / R) ^ 2 * ‖(c i s).2‖ ^ 2) = σ at hs ⊢
    field_simp
  rw [hC, hT, hz', Complex.smul_re, Complex.smul_im]
  rfl

/-- **Satellites in a thin tube along the blackboard framing.**  Let the knot diagram `D` be the
vertical projection of the knot `M`.  For every small `ε`, the satellite of a knot isotopic to
`M` in the 3-sphere by a pattern is isotopic to the image of the pattern, turned minus the writhe
of `D` times, under `(θ, w) ↦ M θ + ε re w • ν θ + ε im w • e₃`, with `ν` the horizontal left
normal. -/
theorem IsSatelliteLink.exists_blackboard_tube {D : Diagram.PlaneDiagram 1}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hD : D.IsProjectionOf M) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {m : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
        {P : Fin m → ℝ → ℝ × ℂ} {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m},
        IsSatelliteLink (Manifold.sphereOrientation 3) K 0 (fun _ => 0) P S → K.IsotopicB M.toSphere →
        ∃ C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
          (∀ i s, C i s = M 0 (P i s).1 + (ε * (Tube.twistMap (-D.writhe) (P i s)).2.re) •
              Diagram.leftNormal (deriv (M 0) (P i s).1) +
            (ε * (Tube.twistMap (-D.writhe) (P i s)).2.im) • EuclideanSpace.single 2 1) ∧
          S.IsotopicB C.toSphere := by
  have hdet : ∀ t, 0 < GaussLinking.det3 (coords3 (deriv (M 0) t))
      (coords3 (Diagram.leftNormal (deriv (M 0) t)))
      (coords3 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
    intro t
    simp only [GaussLinking.det3, coords3_apply, Diagram.leftNormal]
    simp
    rcases hD.deriv_horizontal 0 t with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (deriv (M 0) t 1)]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (deriv (M 0) t 0)]
  obtain ⟨ε₁, hε₁, hlk⟩ := Diagram.PlaneDiagram.IsProjectionOf.exists_pos_linkingIntegral_pushoff
    (K := Diagram.horizontalFramed M hD.deriv_horizontal) hD
    fun i t => ⟨rfl, Diagram.inner_leftNormal_self _⟩
  exact IsSatelliteLink.exists_frame_tube M
    (u := fun t => Diagram.leftNormal (deriv (M 0) t)) (v := fun _ => EuclideanSpace.single 2 1)
    (Diagram.contDiff_leftNormal (contDiff_infty_iff_deriv.1 (M.contDiff 0)).2) contDiff_const
    (fun t => congrArg Diagram.leftNormal (Diagram.periodic_deriv_link M 0 t)) (fun _ => rfl) hdet
    ⟨ε₁, hε₁, hlk⟩

end Knot
