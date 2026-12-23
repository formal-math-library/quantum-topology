/-
Lemmas only: tubes of a twisted closure with the axis from common lifted tubes.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.AxisTube
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.TwistedClosure

/-!
# Tubes of twisted closures

Lifted tubes about the closed strands, read through the `a` times twisted cover, and the tube of
the axis, turned half round if the axis runs backwards, are oriented tubes of the twisted closure
with the axis.

## Main results

* `FloerLinks.GrigsbyNi.exists_twistedTube`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- The core of the tube of the axis. -/
theorem coe_axisTube_core (A s : ℝ) (hA : 0 < A) (hs : 0 ≤ s) (θ : ℝ) :
    (axisTube A s hA hs 0 (θ, 0) : EuclideanSpace ℝ (Fin 4)) =
      !₂[0, 0, Real.cos θ, Real.sin θ] := by
  rw [coe_axisTube, radialShrink_zero, mul_zero, SphereTube.tubeFun_zero]
  obtain ⟨hz, hw⟩ := coords_pairSwap !₂[Real.cos θ, Real.sin θ, 0, 0]
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simpa [SphereTube.zCoord, SphereTube.wCoord] using congrArg Complex.re hz
  · simpa [SphereTube.zCoord, SphereTube.wCoord] using congrArg Complex.im hz
  · simpa [SphereTube.zCoord, SphereTube.wCoord] using congrArg Complex.re hw
  · simpa [SphereTube.zCoord, SphereTube.wCoord] using congrArg Complex.im hw

variable {n : ℕ} {E : StrandFamily n} {ρ : ℝ} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}

/-- **The tubes of a twisted closure with the axis.** -/
theorem exists_twistedTube (hτ : IsLiftedTube E ρ τ) (A s : ℝ) (hA : 0 < A) (hs : 0 ≤ s)
    (hρ : A * ρ ≤ √s) (a : ℤ) (rev : Bool) :
    ∃ (L : Link (𝓡 3) SphereThree (numCycles E.next + 1)) (T : Tube L),
      IsTwistedClosure E a rev L ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ θ w, T 0 (θ, w) =
        axisTube A s hA hs 0 (bif rev then Tube.halfTurn (θ, w) else (θ, w))) ∧
      ∀ j p, T j.succ p = torusProj a (τ j p) := by
  classical
  obtain ⟨U, hU, hUo⟩ : ∃ U : Σ K : Link (𝓡 3) SphereThree 1, Tube K,
      (∀ p, U.2 0 p = axisTube A s hA hs 0 (bif rev then Tube.halfTurn p else p)) ∧
      U.2.PreservesOrientation (Manifold.sphereOrientation 3) := by
    cases rev
    · exact ⟨⟨_, axisTube A s hA hs⟩, fun _ => rfl, preservesOrientation_axisTube A s hA hs⟩
    · exact ⟨⟨_, (axisTube A s hA hs).rev⟩, fun _ => rfl,
        (preservesOrientation_axisTube A s hA hs).rev⟩
  obtain ⟨K, U⟩ := U
  set F : Fin (numCycles E.next + 1) → ℝ × ℂ → SphereThree :=
    Fin.cons (U 0) fun j p => torusProj a (τ j p) with hF
  have hFc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (F i) := Fin.cases
    (by rw [hF, Fin.cons_zero]; exact U.contMDiff_self 0)
    fun j => by
      rw [hF, Fin.cons_succ]
      exact (contMDiff_torusProj a).comp (hτ.contDiff j).contMDiff
  have hFp : ∀ i θ w, F i (θ + 2 * π, w) = F i (θ, w) := Fin.cases
    (fun θ w => by rw [hF, Fin.cons_zero]; exact U.periodic 0 θ w)
    fun j θ w => by
      rw [hF, Fin.cons_succ, hτ.add_two_pi]
      exact torusProj_add_int a _ (Function.minimalPeriod E.next (cycleMin E.next j))
  have hFi : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (F i) p) := Fin.cases
    (fun p => by rw [hF, Fin.cons_zero]; exact U.mfderiv_self_injective 0 p)
    fun j p => by
      rw [hF, Fin.cons_succ]
      have hd := (hτ.contDiff j).differentiable (by simp) p
      have hinj : Injective (fderiv ℝ (τ j) p) := fun v v' e => by
        have hA' : fderiv ℝ (fun q => angleCoords (τ j q)) p =
            (angleCoords : (ℂ × ℝ) →L[ℝ] ℝ × ℂ).comp (fderiv ℝ (τ j) p) :=
          angleCoords.comp_fderiv
        have hdet := hτ.det_pos j p
        set D := fderiv ℝ (fun q => angleCoords (τ j q)) p
        have hDinj : Injective D := (LinearMap.equivOfDetNeZero _ hdet.ne').injective
        refine hDinj ?_
        rw [hA']
        exact congrArg angleCoords e
      show Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (torusProj a ∘ τ j) p)
      rw [mfderiv_comp p ((contMDiff_torusProj a).mdifferentiableAt (by simp))
        hd.mdifferentiableAt, mfderiv_eq_fderiv]
      exact (bijective_mfderiv_torusProj a _).1.comp hinj
  have hsep : ∀ j p q, U 0 p ≠ torusProj a (τ j q) := fun j p q => by
    rw [hU]
    exact axisTube_ne_torusProj A s hA hs a _
      ((mul_le_mul_of_nonneg_left (hτ.norm_lt j q).le hA.le).trans hρ)
  have hFinj : ∀ i k θ θ' w w', F i (θ, w) = F k (θ', w') →
      i = k ∧ w = w' ∧ ∃ l : ℤ, θ - θ' = l * (2 * π) := by
    intro i k θ θ' w w' h
    induction i using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => exact ⟨rfl, (U.injective (i := 0) (j := 0) (by simpa [hF] using h)).2⟩
      | succ k => exact absurd (by simpa [hF] using h) (hsep k _ _)
    | succ i =>
      induction k using Fin.cases with
      | zero => exact absurd (by simpa [hF] using h.symm) (hsep i _ _)
      | succ k =>
        obtain ⟨l, hl⟩ := (torusProj_eq_iff a).1
          (show torusProj a (τ i (θ, w)) = torusProj a (τ k (θ', w')) by simpa [hF] using h)
        obtain ⟨rfl, hw, hk⟩ := hτ.injective i k (θ, w) (θ', w') l hl
        exact ⟨rfl, hw, hk⟩
  have hslice : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun θ => F i (θ, (0 : ℂ)) := fun i =>
    (hFc i).comp ((contDiff_id.prodMk contDiff_const).contMDiff)
  let L : Link (𝓡 3) SphereThree (numCycles E.next + 1) :=
    { toFun := fun i θ => F i (θ, 0)
      contMDiff' := hslice
      periodic' := fun i θ => hFp i θ 0
      mfderiv_ne_zero' := fun i θ h0 => by
        have hd : HasFDerivAt (fun θ : ℝ => ((θ, 0) : ℝ × ℂ))
            (ContinuousLinearMap.inl ℝ ℝ ℂ) θ :=
          (hasFDerivAt_id θ).prodMk (hasFDerivAt_const 0 θ)
        have hc := mfderiv_comp θ ((hFc i).mdifferentiableAt (by simp))
          hd.differentiableAt.mdifferentiableAt
        rw [show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun θ : ℝ => ((θ, 0) : ℝ × ℂ)) θ =
          ContinuousLinearMap.inl ℝ ℝ ℂ from mfderiv_eq_fderiv.trans hd.fderiv] at hc
        have h1 : ((1 : ℝ), (0 : ℂ)) = 0 := hFi i (θ, 0)
          (((DFunLike.congr_fun hc (1 : ℝ)).symm.trans (DFunLike.congr_fun h0 _)).trans
            (ContinuousLinearMap.map_zero _).symm)
        exact one_ne_zero (congrArg Prod.fst h1)
      injective' := fun i k θ θ' h => ⟨(hFinj i k θ θ' 0 0 h).1, (hFinj i k θ θ' 0 0 h).2.2⟩ }
  let T : Tube L :=
    { toFun := F
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hFc i
      periodic' := hFp
      mfderiv_injective' := fun i p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hFi i p
      injective' := fun i k θ θ' w w' h => hFinj i k θ θ' w w' h
      core' := fun _ _ => rfl }
  refine ⟨L, T, ⟨fun θ => ?_, fun j θ => ?_⟩,
    (Tube.preservesOrientation_sphere_iff T).2 ?_, fun θ w => hU _, fun j p => rfl⟩
  · show (F 0 (θ, 0) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hF, Fin.cons_zero, hU]
    cases rev
    · exact coe_axisTube_core A s hA hs θ
    · simpa using coe_axisTube_core A s hA hs (-θ)
  · show F j.succ (θ, 0) = _
    rw [hF, Fin.cons_succ, hτ.core]
    rfl
  · refine Fin.cases (fun x => ?_) fun j x => ?_
    · exact (Tube.preservesOrientation_sphere_iff U).1 hUo 0 x
    · show 0 < Tube.frameDet (fun p => (F j.succ p : EuclideanSpace ℝ (Fin 4))) x
      have he : (fun p => (F j.succ p : EuclideanSpace ℝ (Fin 4))) =
          SphereTube.tubeFun a ∘ fun p => angleCoords (τ j p) := funext fun p => by
        rw [hF, Fin.cons_succ]
        exact SphereTube.coe_tubeMap a _
      rw [he, frameDet_comp (g := fun p => angleCoords (τ j p))
        ((SphereTube.contDiff_tubeFun a).differentiable (by simp) _)
        ((angleCoords.contDiff.comp (hτ.contDiff j)).differentiable (by simp) x)]
      exact mul_pos (hτ.det_pos j x) (SphereTube.frameDet_tube_pos a 0 _)

end FloerLinks.GrigsbyNi

end
