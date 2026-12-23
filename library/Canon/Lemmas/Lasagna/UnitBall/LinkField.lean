/-
The retraction onto a link of the sphere and the extension of its framing.
-/
import Canon.Lemmas.Lasagna.UnitBall.Straight
import Canon.Lemmas.Manifold.DiscreteSheets
import Canon.Lemmas.Manifold.DoublePointCurve
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The field of a link near the link

The points of a link of the sphere form an embedded closed curve of `ℝ⁴`, so a neighbourhood of
them retracts smoothly onto them, and the field of the link becomes a smooth field there.

* `Lasagna.SphereLink.exists_linkField`: the retraction and the field.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Metric Manifold

noncomputable section

namespace Lasagna

/-- The points of a link of the sphere have a neighbourhood with a smooth retraction `R` onto
them and the smooth field `V` whose value is the framing vector at the retracted point. -/
theorem SphereLink.exists_linkField (L : SphereLink) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 4)))
      (R V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      IsOpen U ∧ Subtype.val '' L.carrier ⊆ U ∧ ContDiffOn ℝ ∞ R U ∧ ContDiffOn ℝ ∞ V U ∧
      (∀ x ∈ U, ∃ v ∈ L.framing,
        R x = (v.proj : EuclideanSpace ℝ (Fin 4)) ∧ V x = sphereVec v) ∧
      ∀ v ∈ L.framing, R (v.proj : EuclideanSpace ℝ (Fin 4)) = v.proj := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨n, K, ν, hν, hνper, hνproj, -, htan, hfr⟩ := L.exists_parametrization'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, id, id, isOpen_empty, ?_, contDiffOn_empty, contDiffOn_empty,
      fun x hx => hx.elim, fun v _ => rfl⟩
    rintro _ ⟨p, ⟨v, hv, rfl⟩, rfl⟩
    rw [htan] at hv
    obtain ⟨i, -⟩ := hv
    exact i.elim0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let c : Fin n → ℝ → EuclideanSpace ℝ (Fin 4) := fun i t => (K i t).1
  let w : Fin n → ℝ → EuclideanSpace ℝ (Fin 4) := fun i t => sphereVec (ν i t)
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := fun i =>
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (m := ∞)).comp (K.contMDiff i))
  have hw : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    contMDiff_iff_contDiff.1 ((contMDiff_snd_tangentBundle_modelSpace
      (EuclideanSpace ℝ (Fin 4)) (𝓡 4)).comp
      ((((contMDiff_coe_sphere (m := ∞))).contMDiff_tangentMap (m := ∞) le_rfl).comp (hν i)))
  have hcper : ∀ i, Periodic (c i) (2 * Real.pi) := fun i t =>
    congrArg Subtype.val (K.periodic i t)
  have hwper : ∀ i, Periodic (w i) (2 * Real.pi) := fun i t => congrArg sphereVec (hνper i t)
  let M := Sheets (Fin n) Circle
  let ι : M → EuclideanSpace ℝ (Fin 4) := fun q =>
    circleDescent (c (Sheets.index q)) (Sheets.proj q)
  let W : M → EuclideanSpace ℝ (Fin 4) := fun q =>
    circleDescent (w (Sheets.index q)) (Sheets.proj q)
  have hloc : ∀ (f : Fin n → Circle → EuclideanSpace ℝ (Fin 4)),
      (∀ i, ContMDiff (𝓡 1) (𝓡 4) ∞ (f i)) → ∀ q : M,
      ContMDiffAt (𝓡 1) (𝓡 4) ∞ (fun q : M => f (Sheets.index q) (Sheets.proj q)) q ∧
        mfderiv (𝓡 1) (𝓡 4) (fun q : M => f (Sheets.index q) (Sheets.proj q)) q =
          (mfderiv (𝓡 1) (𝓡 4) (f (Sheets.index q)) (Sheets.proj q)).comp
            (mfderiv (𝓡 1) (𝓡 1) (Sheets.proj : M → Circle) q) := fun f hf q => by
    have hP : ContMDiff (𝓡 1) (𝓡 1) ∞ (Sheets.proj : M → Circle) :=
      Sheets.isLocalDiffeomorph_proj.contMDiff
    have hev : (fun q' : M => f (Sheets.index q') (Sheets.proj q')) =ᶠ[𝓝 q]
        f (Sheets.index q) ∘ Sheets.proj := by
      filter_upwards [(Sheets.isOpen_index (Sheets.index q)).mem_nhds rfl] with q' hq'
      rw [hq', comp_apply]
    refine ⟨(((hf _).comp hP) q).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq]
    exact mfderiv_comp q (((hf _).mdifferentiable (by simp)) _)
      ((hP.mdifferentiable (by simp)) _)
  have hιs : ContMDiff (𝓡 1) (𝓡 4) ∞ ι := fun q => (hloc (fun i => circleDescent (c i))
    (fun i => contMDiff_circleDescent_of_contDiff (hc i) (hcper i)) q).1
  have hWs : ContMDiff (𝓡 1) (𝓡 4) ∞ W := fun q => (hloc (fun i => circleDescent (w i))
    (fun i => contMDiff_circleDescent_of_contDiff (hw i) (hwper i)) q).1
  have hinj : Injective ι := fun q q' h => by
    obtain ⟨hi, k, hk⟩ := K.injective (Subtype.ext h)
    refine (Sheets.mk_index_proj q).symm.trans ?_
    rw [hi, ← Circle.exp_arg (Sheets.proj q), (circleExp_eq_iff_sub _ _).2 ⟨k, hk⟩,
      Circle.exp_arg, Sheets.mk_index_proj]
  have hne : ∀ i t, deriv (c i) t ≠ 0 := fun i t h0 => by
    refine K.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring
      (injective_mvfderiv_subtypeVal_sphere (n := 3) (K i t) (Eq.trans ?_ (map_zero _).symm)))
    have h := mfderiv_comp t (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) (K i t))
      (((K.contMDiff i).mdifferentiable (by simp)) t)
    refine Eq.trans ?_ h0
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun h (1 : ℝ)).symm
  have hd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 4) ι q) := fun q => by
    rw [(hloc (fun i => circleDescent (c i))
      (fun i => contMDiff_circleDescent_of_contDiff (hc i) (hcper i)) q).2]
    have h1 := (forall_mfderiv_circleDescent_ne_zero_iff (hc (Sheets.index q)) (hcper _)).2
      (hne _) (Sheets.proj q)
    have hp := ((Sheets.isLocalDiffeomorph_proj (I := 𝓡 1) (n := ∞)
      q).mfderivToContinuousLinearEquiv (by simp)).injective
    refine fun a b hab => hp (?_ : _ = _)
    let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡 1) (𝓡 4) (circleDescent (c (Sheets.index q))) (Sheets.proj q)
    have hD : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun x hx => ?_
      by_contra hx0
      refine h1 (show D = 0 from ContinuousLinearMap.ext fun y => ?_)
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hx0 y
      rw [map_smul, hx, smul_zero, zero_apply]
    exact hD hab
  obtain ⟨U, r, hU, hr, hmem, hinv⟩ := exists_smooth_retraction_of_embedding hιs hinj hd
  have hfix : ∀ i t, r (c i t) = Sheets.mk i (Circle.exp t) := fun i t => by
    conv_lhs => rw [show c i t = ι (Sheets.mk i (Circle.exp t)) from
      (circleDescent_exp (hcper i) t).symm]
    exact hinv _
  refine ⟨U, ι ∘ r, W ∘ r, hU, ?_, contMDiffOn_iff_contDiffOn.1 (hιs.comp_contMDiffOn hr),
    contMDiffOn_iff_contDiffOn.1 (hWs.comp_contMDiffOn hr), fun x _ => ?_, ?_⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [htan] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    have h := hmem (Sheets.mk i (Circle.exp t))
    rwa [show ι (Sheets.mk i (Circle.exp t)) = c i t from circleDescent_exp (hcper i) t] at h
  · refine ⟨ν (Sheets.index (r x)) (Complex.arg ((Sheets.proj (r x) : Circle) : ℂ)),
      ?_, ?_, rfl⟩
    · rw [hfr]
      exact ⟨_, _, rfl⟩
    rw [hνproj]
    rfl
  · rw [hfr]
    rintro _ ⟨i, t, rfl⟩
    rw [hνproj, comp_apply, hfix]
    exact circleDescent_exp (hcper i) t

end Lasagna

end
