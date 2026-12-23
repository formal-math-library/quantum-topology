/-
Sphere tubes which agree on a slice.
-/
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.FamilyEmbedding
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Sphere tubes which agree on a slice

Two positive sphere tubes equal where the second normal coordinate vanishes differ by a map whose
differential along the core is the identity on that hyperplane and positive across it.  Straight
lines in the coordinates of one of them join them through tubes, so an ambient isotopy carries a
thinner one onto the other.

## Main results

* `HandleCalculus.Wall.IsSphereTube.exists_translate`: a tube moved along its fibres.
* `HandleCalculus.Wall.IsSphereTube.exists_diffeomorph_of_slice`: the isotopy of the tubes.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev S2 := sphere (0 : R3) 1

private abbrev IM := (𝓡 2).prod (𝓡 2)

variable {M : ClosedFour} {A B : SphereModel → M.carrier}

/-- A left inverse of a sphere tube is smooth on its range. -/
theorem IsSphereTube.contMDiffOn_leftInverse (hB : IsSphereTube M B)
    {g : M.carrier → SphereModel} (hg : LeftInverse g B) :
    ContMDiffOn (𝓡∂ 4) IM ∞ g (range B) := by
  rintro _ ⟨p, rfl⟩
  have hd := hB.isLocalDiffeomorph p
  refine (hd.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
  exact (congrArg g hy.symm).trans (hg _)

/-- **A tube moved along its fibres** by an ambient isotopy. -/
theorem IsSphereTube.exists_translate (hA : IsSphereTube M A) (a : R2) (R : ℝ) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier, M.orientation.Preserves M.orientation φ ∧
      ∀ q : SphereModel, ‖q.2‖ ≤ R → φ (A q) = A (q.1, q.2 + a) := by
  let m : ℝ × SphereModel → SphereModel := fun x => (x.2.1, x.2.2 + x.1 • a)
  have hm : ContMDiff (𝓘(ℝ).prod IM) IM ∞ m :=
    (contMDiff_fst.comp contMDiff_snd).prodMk ((contMDiff_snd.comp contMDiff_snd).add
      (contMDiff_fst.smul contMDiff_const))
  have hd : ∀ s q, IsLocalDiffeomorphAt IM IM ∞ (fun q => m (s, q)) q := fun s q => by
    let D : SphereModel ≃ₘ^∞⟮IM, IM⟯ SphereModel :=
      { toFun := fun q => (q.1, q.2 + s • a)
        invFun := fun q => (q.1, q.2 - s • a)
        left_inv := fun q => by simp
        right_inv := fun q => by simp
        contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
        contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const) }
    exact D.isLocalDiffeomorph q
  obtain ⟨Φ, σ, hΦ, -, -, hσ, -, htrack⟩ := exists_ambientIsotopy_of_family
    (X := SphereModel) (F := fun x => A (m x)) isOpen_univ
    ((hA.isLocalDiffeomorph.contMDiff.comp hm).contMDiffOn)
    (isCompact_univ.prod (isCompact_closedBall (0 : R2) R)) (subset_univ _)
    (fun s _ q _ q' _ h => by
      have h' : ((q.1, q.2 + s • a) : SphereModel) = (q'.1, q'.2 + s • a) := hA.injective h
      exact Prod.ext (Prod.ext_iff.1 h').1 (add_right_cancel (Prod.ext_iff.1 h').2))
    (fun s _ q _ => by
      have h := IsLocalDiffeomorphAt.comp (𝓡∂ 4) M.carrier (hd s q) (hA.isLocalDiffeomorph _)
      exact (h.mfderivToContinuousLinearEquiv (by simp)).injective)
    isOpen_univ fun _ _ _ _ => mem_univ _
  refine ⟨Φ 1, hΦ.preserves 1, fun q hq => ?_⟩
  have h := htrack 1 q ⟨mem_univ _, mem_closedBall_zero_iff.2 hq⟩
  simpa [hσ, m] using h

/-- The straight line between a linear map of the plane and a transition. -/
private def lineMap (L : R2 →L[ℝ] R2) (q : SphereModel → SphereModel) (x : ℝ × SphereModel) :
    SphereModel :=
  (Schoenflies.sphereRetraction 2 ((1 - x.1) • (x.2.1 : R3) + x.1 • ((q x.2).1 : R3)),
    (1 - x.1) • L x.2.2 + x.1 • (q x.2).2)

/-- The line fixes the points fixed by the transition on the core. -/
private theorem lineMap_core {L : R2 →L[ℝ] R2} {q : SphereModel → SphereModel} {p : S2}
    (hq : q (p, 0) = (p, 0)) (s : ℝ) : lineMap L q (s, (p, 0)) = (p, 0) := by
  simp only [lineMap, hq, map_zero, smul_zero, add_zero]
  rw [← add_smul, sub_add_cancel, one_smul, Schoenflies.sphereRetraction_coe]

/-- The line is smooth where the transition is and its sphere coordinate does not pass the
centre. -/
private theorem contMDiffAt_lineMap {L : R2 →L[ℝ] R2} {q : SphereModel → SphereModel}
    {x : ℝ × SphereModel} (hq : ContMDiffAt IM IM ∞ q x.2)
    (hx : (1 - x.1) • (x.2.1 : R3) + x.1 • ((q x.2).1 : R3) ≠ 0) :
    ContMDiffAt (𝓘(ℝ).prod IM) IM ∞ (lineMap L q) x := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 2) 𝓘(ℝ, R3) ∞ (Subtype.val : S2 → R3) := contMDiff_coe_sphere
  have hs : ContMDiffAt (𝓘(ℝ).prod IM) 𝓘(ℝ) ∞ (fun x : ℝ × SphereModel => x.1) x :=
    contMDiffAt_fst
  have hs' : ContMDiffAt (𝓘(ℝ).prod IM) 𝓘(ℝ) ∞ (fun x : ℝ × SphereModel => 1 - x.1) x :=
    contMDiffAt_const.sub hs
  have h0 : ContMDiffAt (𝓘(ℝ).prod IM) IM ∞ (fun x : ℝ × SphereModel => x.2) x := contMDiffAt_snd
  have hq' : ContMDiffAt (𝓘(ℝ).prod IM) IM ∞ (fun x : ℝ × SphereModel => q x.2) x :=
    hq.comp x h0
  have hp : ContMDiffAt (𝓘(ℝ).prod IM) 𝓘(ℝ, R3) ∞ (fun x : ℝ × SphereModel => (x.2.1 : R3)) x :=
    hι.contMDiffAt.comp x h0.fst
  have hp' : ContMDiffAt (𝓘(ℝ).prod IM) 𝓘(ℝ, R3) ∞
      (fun x : ℝ × SphereModel => ((q x.2).1 : R3)) x :=
    hι.contMDiffAt.comp x hq'.fst
  exact ((Manifold.contMDiffAt_sphereRetraction hx).comp x
      ((hs'.smul hp).add (hs.smul hp'))).prodMk
    ((hs'.smul (L.contMDiff.contMDiffAt.comp x h0.snd)).add (hs.smul hq'.snd))

/-- The differential of the line at a fixed point of the core. -/
private theorem hasMFDerivAt_lineMap {L : R2 →L[ℝ] R2} {q : SphereModel → SphereModel} {p : S2}
    {D : R2 × R2 →L[ℝ] R2 × R2} (hd : HasMFDerivAt IM IM q (p, 0) D) (hq : q (p, 0) = (p, 0))
    (s : ℝ) :
    HasMFDerivAt IM IM (fun x => lineMap L q (s, x)) (p, 0)
      ((1 - s) • (ContinuousLinearMap.id ℝ R2).prodMap L + s • D) := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set x₀ : SphereModel := (p, 0)
  set ι : S2 → R3 := Subtype.val
  have hι : MDifferentiableAt (𝓡 2) 𝓘(ℝ, R3) ι p :=
    (contMDiff_coe_sphere (n := 2) (m := ∞) p).mdifferentiableAt (by simp)
  set Dι : R2 →L[ℝ] R3 := mfderiv (𝓡 2) 𝓘(ℝ, R3) ι p
  have hι' : HasMFDerivAt (𝓡 2) 𝓘(ℝ, R3) ι p Dι := hι.hasMFDerivAt
  have h0 : HasMFDerivAt IM 𝓘(ℝ, R3) (fun x : SphereModel => ι x.1) x₀
      (Dι.comp (ContinuousLinearMap.fst ℝ R2 R2)) :=
    hι'.comp x₀ (hasMFDerivAt_fst x₀)
  have h1 : HasMFDerivAt IM 𝓘(ℝ, R3) (fun x : SphereModel => ι (q x).1) x₀
      (Dι.comp ((ContinuousLinearMap.fst ℝ R2 R2).comp D)) :=
    HasMFDerivAt.comp (g := ι) (f := fun x : SphereModel => (q x).1) x₀
      (show HasMFDerivAt (𝓡 2) 𝓘(ℝ, R3) ι (q x₀).1 Dι by rw [hq]; exact hι')
      ((hasMFDerivAt_fst (q x₀)).comp x₀ hd)
  have hline : HasMFDerivAt IM 𝓘(ℝ, R3)
      (fun x : SphereModel => (1 - s) • ι x.1 + s • ι (q x).1) x₀
      ((1 - s) • Dι.comp (ContinuousLinearMap.fst ℝ R2 R2) +
        s • Dι.comp ((ContinuousLinearMap.fst ℝ R2 R2).comp D)) :=
    (h0.const_smul (1 - s)).add (h1.const_smul s)
  have hne : (1 - s) • ι x₀.1 + s • ι (q x₀).1 = (p : R3) := by
    rw [hq, ← add_smul, sub_add_cancel, one_smul]
  have hp : (p : R3) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hret : MDifferentiableAt 𝓘(ℝ, R3) (𝓡 2) (Schoenflies.sphereRetraction 2) (p : R3) :=
    (Manifold.contMDiffAt_sphereRetraction hp).mdifferentiableAt (by simp)
  set Dr : R3 →L[ℝ] R2 := mfderiv 𝓘(ℝ, R3) (𝓡 2) (Schoenflies.sphereRetraction 2) (p : R3)
  have hrι : ∀ v : R2, Dr (Dι v) = v := fun v => by
    have h := mfderiv_comp p hret hι
    rw [show Schoenflies.sphereRetraction 2 ∘ ι = id from
      funext fun y => Schoenflies.sphereRetraction_coe y, mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hfst : HasMFDerivAt IM (𝓡 2) (fun x : SphereModel => Schoenflies.sphereRetraction 2
      ((1 - s) • ι x.1 + s • ι (q x).1)) x₀
      (Dr.comp ((1 - s) • Dι.comp (ContinuousLinearMap.fst ℝ R2 R2) +
        s • Dι.comp ((ContinuousLinearMap.fst ℝ R2 R2).comp D))) :=
    HasMFDerivAt.comp (g := Schoenflies.sphereRetraction 2)
      (f := fun x : SphereModel => (1 - s) • ι x.1 + s • ι (q x).1) x₀
      (show HasMFDerivAt 𝓘(ℝ, R3) (𝓡 2) _ ((1 - s) • ι x₀.1 + s • ι (q x₀).1) Dr by
        rw [hne]; exact hret.hasMFDerivAt) hline
  have hsnd : HasMFDerivAt IM 𝓘(ℝ, R2) (fun x : SphereModel => (1 - s) • L x.2 + s • (q x).2) x₀
      ((1 - s) • L.comp (ContinuousLinearMap.snd ℝ R2 R2) +
        s • (ContinuousLinearMap.snd ℝ R2 R2).comp D) :=
    ((L.hasFDerivAt.hasMFDerivAt.comp x₀ (hasMFDerivAt_snd x₀)).const_smul (1 - s)).add
      (((hasMFDerivAt_snd (q x₀)).comp x₀ hd).const_smul s)
  have key : (Dr.comp ((1 - s) • Dι.comp (ContinuousLinearMap.fst ℝ R2 R2) +
        s • Dι.comp ((ContinuousLinearMap.fst ℝ R2 R2).comp D))).prod
      ((1 - s) • L.comp (ContinuousLinearMap.snd ℝ R2 R2) +
        s • (ContinuousLinearMap.snd ℝ R2 R2).comp D) =
      (1 - s) • (ContinuousLinearMap.id ℝ R2).prodMap L + s • D :=
    ContinuousLinearMap.ext fun u => Prod.ext
      (show Dr ((1 - s) • Dι u.1 + s • Dι (D u).1) = (1 - s) • u.1 + s • (D u).1 by
        rw [map_add, map_smul, map_smul, hrι, hrι]) rfl
  exact key ▸ hfst.prodMk hsnd

/-- The straight line from the coordinates of a tube to those of one equal on a slice is
nondegenerate along the core. -/
private theorem bijective_line {D : R2 × R2 →L[ℝ] R2 × R2}
    (hfix : ∀ (v : R2) (a : ℝ), D (v, EuclideanSpace.single 0 a) = (v, EuclideanSpace.single 0 a))
    {L : R2 →L[ℝ] R2} (hL : ∀ a : ℝ, L (EuclideanSpace.single 0 a) = EuclideanSpace.single 0 a)
    {l : ℝ} (hl : (L (EuclideanSpace.single 1 1)) 1 = l) {s : ℝ}
    (hne : (1 - s) * l + s * (D (0, EuclideanSpace.single 1 1)).2 1 ≠ 0) :
    Bijective ((1 - s) • (ContinuousLinearMap.id ℝ R2).prodMap L + s • D) := by
  set f := (1 - s) • (ContinuousLinearMap.id ℝ R2).prodMap L + s • D
  have hf : ∀ u : R2 × R2, f u = (1 - s) • ((u.1, L u.2) : R2 × R2) + s • D u := fun u => rfl
  have hinj : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    set z : R2 × R2 := ((0 : R2), EuclideanSpace.single 1 1)
    have hsplit : u = (u.1, EuclideanSpace.single 0 (u.2 0)) + (u.2 1) • z := by
      refine Prod.ext (by simp [z]) ?_
      ext i
      fin_cases i <;> simp [z]
    have hslice : f (u.1, EuclideanSpace.single 0 (u.2 0)) =
        (u.1, EuclideanSpace.single 0 (u.2 0)) := by
      rw [hf, hfix, hL, ← add_smul, sub_add_cancel, one_smul]
    rw [hsplit, map_add, map_smul, hslice] at hu
    have h1 : u.2 1 * ((1 - s) * l + s * (D z).2 1) = 0 := by
      have h2 := congrArg (fun w : R2 × R2 => w.2 1) hu
      simp [hf, z, hl] at h2
      linarith
    have hz : u.2 1 = 0 := (mul_eq_zero.1 h1).resolve_right hne
    rw [hz, zero_smul, add_zero] at hu
    rw [hsplit, hz, zero_smul, add_zero, hu]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (f : R2 × R2 →ₗ[ℝ] R2 × R2))).1 hinj⟩

/-- An injective linear map fixing the hyperplane where the second normal coordinate vanishes
moves the vector across it off the hyperplane. -/
private theorem normal_ne_zero {D : R2 × R2 →L[ℝ] R2 × R2}
    (hfix : ∀ (v : R2) (a : ℝ), D (v, EuclideanSpace.single 0 a) = (v, EuclideanSpace.single 0 a))
    (hinj : Injective D) : (D (0, EuclideanSpace.single 1 1)).2 1 ≠ 0 := fun h0 => by
  set z := D (0, EuclideanSpace.single 1 1)
  have hz : D (z.1, EuclideanSpace.single 0 (z.2 0)) = z := by
    refine (hfix _ _).trans (Prod.ext rfl ?_)
    ext i
    fin_cases i
    · simp
    · simpa using h0.symm
  have h2 := congrArg (fun w : R2 × R2 => w.2 1) (hinj hz)
  simp at h2

/-- The differential along the core of a map fixing a slice fixes the hyperplane of the slice. -/
private theorem deriv_slice {q : SphereModel → SphereModel} {p : S2}
    {D : R2 × R2 →L[ℝ] R2 × R2} (hd : HasMFDerivAt IM IM q (p, 0) D) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ (p' : S2) (t : ℝ), |t| < δ →
      q (p', EuclideanSpace.single 0 t) = (p', EuclideanSpace.single 0 t)) (v : R2) (a : ℝ) :
    D (v, EuclideanSpace.single 0 a) = (v, EuclideanSpace.single 0 a) := by
  let L₁ : ℝ →L[ℝ] R2 := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)
  have hL₁ : ∀ t : ℝ, L₁ t = EuclideanSpace.single 0 t := fun t => by
    ext i
    fin_cases i <;> simp [L₁]
  let m : S2 × ℝ → SphereModel := fun x => (x.1, L₁ x.2)
  have hsnd : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, R2) (fun x : S2 × ℝ => L₁ x.2) (p, 0)
      (L₁.comp (ContinuousLinearMap.snd ℝ R2 ℝ)) :=
    HasMFDerivAt.comp (g := L₁) (f := fun x : S2 × ℝ => x.2) (p, (0 : ℝ))
      L₁.hasFDerivAt.hasMFDerivAt (hasMFDerivAt_snd _)
  have hm : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) IM m (p, 0)
      ((ContinuousLinearMap.fst ℝ R2 ℝ).prod (L₁.comp (ContinuousLinearMap.snd ℝ R2 ℝ))) :=
    (hasMFDerivAt_fst _).prodMk hsnd
  have hev : q ∘ m =ᶠ[𝓝 (p, 0)] m := by
    filter_upwards [(continuous_snd.tendsto' ((p, 0) : S2 × ℝ) 0 rfl).eventually
      (eventually_abs_sub_lt 0 hδ)] with x hx
    show q (x.1, L₁ x.2) = (x.1, L₁ x.2)
    rw [hL₁]
    exact h x.1 x.2 (by simpa using hx)
  have hm0 : m (p, 0) = (p, 0) := Prod.ext rfl (map_zero L₁)
  have hd' : HasMFDerivAt IM IM q (m (p, 0)) D := by rw [hm0]; exact hd
  have hu := hasMFDerivAt_unique (hd'.comp (p, (0 : ℝ)) hm) (hm.congr_of_eventuallyEq hev)
  rw [← hL₁]
  exact DFunLike.congr_fun hu ((v, a) : R2 × ℝ)

/-- The reflection of the plane reverses the orientation of the model tube. -/
private theorem reverses_planeConj (x : SphereModel) :
    ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (-(Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
      (Prod.map (id : S2 → S2) Manifold.CircleSurgery.planeConj) x := by
  set C := Manifold.CircleSurgery.planeConj
  have hd : LinearMap.det (C.toLinearEquiv : R2 →ₗ[ℝ] R2) < 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (C.toLinearEquiv : R2 →ₗ[ℝ] R2) =
          !![1, 0; 0, -1] by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [LinearMap.toMatrix_apply, C, Manifold.CircleSurgery.planeConj_apply],
      Matrix.det_fin_two_of]
    norm_num
  rw [← Manifold.Orientation.prod_neg]
  exact Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ x.1)
    ((Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff
      C.toContinuousLinearEquiv).2 hd x.2) mdifferentiableAt_id
    ((C.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))

/-- Were the differential of the transition negative across the slice, a positive tube would be
joined through tubes to a negative one. -/
private theorem normal_pos (hA : IsSphereTube M A) (hB : IsSphereTube M B)
    {q : SphereModel → SphereModel} {p : S2} {O : Set (ℝ × SphereModel)} (hO : IsOpen O)
    (hqO : ∀ x ∈ O, ContMDiffAt IM IM ∞ q x.2 ∧
      (1 - x.1) • (x.2.1 : R3) + x.1 • ((q x.2).1 : R3) ≠ 0)
    (hcO : ∀ s : ℝ, ((s, (p, 0)) : ℝ × SphereModel) ∈ O)
    (hq0 : q (p, 0) = (p, 0)) (hBq : B ∘ q =ᶠ[𝓝 (p, 0)] A) {D : R2 × R2 →L[ℝ] R2 × R2}
    (hd : HasMFDerivAt IM IM q (p, 0) D)
    (hfix : ∀ (v : R2) (a : ℝ), D (v, EuclideanSpace.single 0 a) = (v, EuclideanSpace.single 0 a)) :
    0 < (D (0, EuclideanSpace.single 1 1)).2 1 := by
  have hDi : Injective D := fun u u' huu => by
    have hBd := (hB.isLocalDiffeomorph (q (p, 0))).mdifferentiableAt (by simp)
    have hc := (hBd.hasMFDerivAt.comp (p, (0 : R2)) hd).congr_of_eventuallyEq hBq.symm
    have hu : ∀ w, mfderiv IM (𝓡∂ 4) A (p, 0) w = mfderiv IM (𝓡∂ 4) B (q (p, 0)) (D w) :=
      fun w => DFunLike.congr_fun hc.mfderiv w
    exact ((hA.isLocalDiffeomorph (p, 0)).mfderivToContinuousLinearEquiv (by simp)).injective
      ((hu u).trans ((congrArg _ huu).trans (hu u').symm))
  refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) (normal_ne_zero hfix hDi).symm
  set C : R2 →L[ℝ] R2 :=
    Manifold.CircleSurgery.planeConj.toContinuousLinearEquiv.toContinuousLinearMap
  have hC : ∀ w : R2, C w = !₂[w 0, -w 1] := Manifold.CircleSurgery.planeConj_apply
  set F : ℝ × SphereModel → M.carrier := B ∘ lineMap C q with hF_def
  have hF : ContMDiffOn (𝓘(ℝ).prod IM) (𝓡∂ 4) ∞ F O := fun x hx =>
    (hB.isLocalDiffeomorph.contMDiff.contMDiffAt.comp x
      (contMDiffAt_lineMap (hqO x hx).1 (hqO x hx).2)).contMDiffWithinAt
  have hK : IsCompact ({(p, 0)} : Set SphereModel) := isCompact_singleton
  obtain ⟨N, hNo, hKN, hNO, hN⟩ := exists_open_injOn_family hO hF hK
    (fun ⟨s, x⟩ ⟨_, (hx : x = (p, 0))⟩ => by
      subst hx
      exact hcO s)
    (fun s _ x hx y hy _ => (mem_singleton_iff.1 hx).trans (mem_singleton_iff.1 hy).symm)
    (fun s hs => by
      intro x hx
      obtain rfl : x = (p, 0) := mem_singleton_iff.1 hx
      have hl := hasMFDerivAt_lineMap (L := C) hd hq0 s
      rw [show (fun x => F (s, x)) = B ∘ fun x => lineMap C q (s, x) from rfl,
        mfderiv_comp _ ((hB.isLocalDiffeomorph _).mdifferentiableAt (by simp))
          hl.mdifferentiableAt, hl.mfderiv]
      refine ((hB.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        (bijective_line hfix (l := -1) (fun a => by ext i; fin_cases i <;> simp [hC])
          (by simp [hC]) ?_)
      intro hz
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0] at hz
        norm_num at hz
      · nlinarith [mul_neg_of_pos_of_neg h0 hneg, hs.2])
  obtain ⟨K, hKc, hpK, hKN'⟩ := exists_compact_subset hNo (hKN (mem_singleton _))
  obtain ⟨Φ, σ, hΦ, -, -, hσ, -, htrack⟩ := exists_ambientIsotopy_of_family
    (X := SphereModel) (F := F) hNo (hF.mono hNO) hKc hKN'
    (fun s hs => (hN s hs).1.mono hKN') (fun s hs x hx => (hN s hs).2 x (hKN' hx))
    isOpen_univ fun _ _ _ _ => mem_univ _
  have hΦ1 : M.orientation.Preserves M.orientation (Φ 1) := hΦ.preserves 1
  have hev : ⇑(Φ 1) ∘ B ∘ Prod.map (id : S2 → S2) Manifold.CircleSurgery.planeConj
      =ᶠ[𝓝 ((p, 0) : SphereModel)] A := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hpK, hBq] with x hx hxq
    have h1 := htrack 1 x hx
    simp only [F, lineMap, comp_apply, hσ, sub_zero, sub_self, zero_smul, one_smul, add_zero,
      zero_add, Schoenflies.sphereRetraction_coe] at h1
    exact h1.trans hxq
  have hP : MDifferentiableAt IM IM
      (Prod.map (id : S2 → S2) Manifold.CircleSurgery.planeConj) (p, (0 : R2)) :=
    mdifferentiableAt_id.prodMap
      ((Manifold.CircleSurgery.planeConj.toContinuousLinearEquiv.contDiff
        (n := ∞)).contMDiff.mdifferentiableAt (by simp))
  have hBd := (hB.isLocalDiffeomorph (Prod.map (id : S2 → S2)
    Manifold.CircleSurgery.planeConj (p, (0 : R2)))).mdifferentiableAt (by simp)
  have h0 := (hA.preserves (p, 0)).congr_of_eventuallyEq hev.symm
  refine h0.not_neg ?_
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preserves_neg_neg_iff.2 hΦ1 _)
    (Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_neg_neg_iff.2 hB.preserves _) (reverses_planeConj _)
      hBd hP)
    ((Φ 1).contMDiff.mdifferentiableAt (by simp))
    (hBd.hasMFDerivAt.comp (p, (0 : R2)) hP.hasMFDerivAt).mdifferentiableAt

/-- **Tubes which agree on a slice.**  An ambient isotopy carries a thinner one of two positive
tubes which agree there onto the other. -/
theorem IsSphereTube.exists_diffeomorph_of_slice (hA : IsSphereTube M A) (hB : IsSphereTube M B)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ (p : S2) (t : ℝ), |t| < δ →
      A (p, EuclideanSpace.single 0 t) = B (p, EuclideanSpace.single 0 t)) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier, M.orientation.Preserves M.orientation φ ∧
      ∃ r > 0, ∀ x : SphereModel, ‖x.2‖ < r → φ (B x) = A x := by
  have : Nonempty SphereModel :=
    ((NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype : Nonempty S2).map (·, 0)
  -- the transition
  set q : SphereModel → SphereModel := invFun B ∘ A with hq_def
  set N₀ : Set SphereModel := A ⁻¹' range B
  have hN₀ : IsOpen N₀ :=
    hB.isLocalDiffeomorph.isOpen_range.preimage hA.isLocalDiffeomorph.contMDiff.continuous
  have hqs : ContMDiffOn IM IM ∞ q N₀ :=
    (hB.contMDiffOn_leftInverse (leftInverse_invFun hB.injective)).comp
      hA.isLocalDiffeomorph.contMDiff.contMDiffOn fun _ hx => hx
  have hBq : ∀ x ∈ N₀, B (q x) = A x := fun x hx => invFun_eq hx
  have hslice : ∀ (p : S2) (t : ℝ), |t| < δ →
      q (p, EuclideanSpace.single 0 t) = (p, EuclideanSpace.single 0 t) := fun p t ht => by
    show invFun B (A _) = _
    rw [h p t ht, leftInverse_invFun hB.injective]
  have hzero : EuclideanSpace.single (0 : Fin 2) (0 : ℝ) = 0 := by simp
  have hcore : ∀ p : S2, ((p, 0) : SphereModel) ∈ N₀ ∧ q (p, 0) = (p, 0) := fun p => by
    have h0 := hslice p 0 (by simpa using hδ)
    have h1 := h p 0 (by simpa using hδ)
    rw [hzero] at h0 h1
    exact ⟨⟨_, h1.symm⟩, h0⟩
  have hqat : ∀ p : S2, ContMDiffAt IM IM ∞ q (p, 0) := fun p =>
    hqs.contMDiffAt (hN₀.mem_nhds (hcore p).1)
  set D : S2 → (R2 × R2 →L[ℝ] R2 × R2) := fun p => mfderiv IM IM q (p, 0)
  have hD : ∀ p, HasMFDerivAt IM IM q (p, 0) (D p) := fun p =>
    ((hqat p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hfix : ∀ p, ∀ (v : R2) (a : ℝ),
      D p (v, EuclideanSpace.single 0 a) = (v, EuclideanSpace.single 0 a) := fun p =>
    deriv_slice (hD p) hδ hslice
  -- the straight line
  set L := ContinuousLinearMap.id ℝ R2
  set O : Set (ℝ × SphereModel) :=
    {x | x.2 ∈ N₀ ∧ (1 - x.1) • (x.2.1 : R3) + x.1 • ((q x.2).1 : R3) ≠ 0}
  have hO : IsOpen O := by
    have hc : ContinuousOn (fun x : ℝ × SphereModel =>
        (1 - x.1) • (x.2.1 : R3) + x.1 • ((q x.2).1 : R3)) (Prod.snd ⁻¹' N₀) :=
      (((continuous_const.sub continuous_fst).smul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))).continuousOn).add
      (continuous_fst.continuousOn.smul (continuous_subtype_val.comp_continuousOn
        (continuous_fst.comp_continuousOn (hqs.continuousOn.comp continuous_snd.continuousOn
          fun _ hx => hx))))
    exact hc.isOpen_inter_preimage (hN₀.preimage continuous_snd) isOpen_compl_singleton
  set F : ℝ × SphereModel → M.carrier := B ∘ lineMap L q with hF_def
  have hF : ContMDiffOn (𝓘(ℝ).prod IM) (𝓡∂ 4) ∞ F O := fun x hx =>
    (hB.isLocalDiffeomorph.contMDiff.contMDiffAt.comp x
      (contMDiffAt_lineMap (hqs.contMDiffAt (hN₀.mem_nhds hx.1)) hx.2)).contMDiffWithinAt
  have hK : IsCompact (univ ×ˢ {0} : Set SphereModel) := isCompact_univ.prod isCompact_singleton
  have hcO : ∀ (s : ℝ) (p : S2), ((s, (p, 0)) : ℝ × SphereModel) ∈ O := fun s p =>
    ⟨(hcore p).1, by
      rw [(hcore p).2, ← add_smul, sub_add_cancel, one_smul]
      exact ne_zero_of_mem_unit_sphere p⟩
  have hpos : ∀ p, 0 < (D p (0, EuclideanSpace.single 1 1)).2 1 := fun p =>
    normal_pos hA hB hO (fun x hx => ⟨hqs.contMDiffAt (hN₀.mem_nhds hx.1), hx.2⟩)
      (fun s => hcO s p) (hcore p).2
      (eventuallyEq_of_mem (hN₀.mem_nhds (hcore p).1) hBq) (hD p) (hfix p)
  obtain ⟨N, hNo, hKN, hNO, hN⟩ := exists_open_injOn_family hO hF hK
    (fun ⟨s, p, w⟩ ⟨_, _, (hw : w = 0)⟩ => hw ▸ hcO s p)
    (fun s _ => by
      rintro ⟨p, w⟩ ⟨-, rfl : w = 0⟩ ⟨p', w'⟩ ⟨-, rfl : w' = 0⟩ he
      have he' := hB.injective he
      rwa [lineMap_core (hcore p).2, lineMap_core (hcore p').2] at he')
    (fun s hs => by
      rintro ⟨p, w⟩ ⟨-, rfl : w = 0⟩
      have hl := hasMFDerivAt_lineMap (L := L) (hD p) (hcore p).2 s
      rw [show (fun x => F (s, x)) = B ∘ fun x => lineMap L q (s, x) from rfl,
        mfderiv_comp _ ((hB.isLocalDiffeomorph _).mdifferentiableAt (by simp))
          hl.mdifferentiableAt, hl.mfderiv]
      refine ((hB.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        (bijective_line (hfix p) (l := 1) (fun a => rfl) (by simp [L]) ?_)
      rw [mul_one]
      rcases hs.1.eq_or_lt with h0 | h0
      · simp [← h0]
      · have h1 := mul_pos h0 (hpos p)
        linarith [hs.2])
  obtain ⟨V₁, V₂, -, hV₂, hV₁, hV0, hVN⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hNo hKN
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (hV₂.mem_nhds (hV0 (mem_singleton _)))
  have hrN : univ ×ˢ closedBall (0 : R2) r ⊆ N := fun x hx =>
    hVN ⟨hV₁ (mem_univ _), hrV hx.2⟩
  obtain ⟨Φ, σ, hΦ, -, -, hσ, -, htrack⟩ := exists_ambientIsotopy_of_family
    (X := SphereModel) (F := F) hNo (hF.mono hNO)
    (isCompact_univ.prod (isCompact_closedBall (0 : R2) r)) hrN
    (fun s hs => (hN s hs).1.mono hrN) (fun s hs x hx => (hN s hs).2 x (hrN hx))
    isOpen_univ fun _ _ _ _ => mem_univ _
  refine ⟨Φ 1, hΦ.preserves 1, r, hr, fun x hx => ?_⟩
  have h1 := htrack 1 x ⟨mem_univ _, mem_closedBall_zero_iff.2 hx.le⟩
  have hxN : ((1, x) : ℝ × SphereModel) ∈ Icc (0 : ℝ) 1 ×ˢ N :=
    ⟨⟨zero_le_one, le_rfl⟩, hrN ⟨mem_univ _, mem_closedBall_zero_iff.2 hx.le⟩⟩
  have hx1 : x ∈ N₀ := (hNO hxN).1
  simp only [F, lineMap, L, comp_apply, hσ, sub_zero, sub_self, zero_smul, one_smul, add_zero,
    zero_add, Schoenflies.sphereRetraction_coe, ContinuousLinearMap.id_apply] at h1
  exact h1.trans (hBq x hx1)

end HandleCalculus.Wall

end
