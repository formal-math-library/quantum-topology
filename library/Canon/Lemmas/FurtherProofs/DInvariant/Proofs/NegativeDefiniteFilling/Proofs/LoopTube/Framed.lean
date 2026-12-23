import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.Stable
import Canon.Lemmas.Manifold.Orientation.RankOneCompletion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.LoopTube.Frame
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Framed loops

An embedded loop in a part of the interior, itself retracted upon by an open set of a Euclidean
space, is moved by two constant vectors and a field of third vectors and retracted.  The first two
stay independent of the velocity; the positive choices of the third form a convex set at every
point and are open, so a partition of unity gives one; shrinking the normal space to a small ball
then gives a tube.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.exists_loopTube_of_core`: tubes from germs
  along the core.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.exists_loopTube_of_retraction`: tubes about
  embedded loops. -/

open Set Function Filter Topology Module

open HandleCalculus.Wall (IsEmbeddedLoop)
open FurtherProofs.DInvariant.HandleCalculus.Wall (squash)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

/-- The three-space of the normal vectors. -/
@[reducible] private def E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vector space of the model of a tube. -/
@[reducible] private def ET : Type := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- The coordinate of the model along the last normal vector. -/
private def thirdCoord : ET →L[ℝ] ℝ :=
  (EuclideanSpace.proj (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The orientation of the model. -/
@[reducible] private def modelOr : Manifold.Orientation ((𝓡 3).prod (𝓡 1)) LoopModel :=
  (Manifold.Orientation.euclidean 3).prod Surface.circleOrientation

/-- The map of the normal space with two fixed vectors and a third one. -/
private def frameMap {N : ℕ} (c₁ c₂ u : EuclideanSpace ℝ (Fin N)) :
    E3 →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight c₁ + (EuclideanSpace.proj (1 : Fin 3)).smulRight c₂ +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight u

/-- The differential on the core of a candidate of a tube. -/
private def coreDiff {N : ℕ} (D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (c₁ c₂ u : EuclideanSpace ℝ (Fin N)) : ET →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  D.comp ((frameMap c₁ c₂ u).comp (ContinuousLinearMap.fst ℝ _ _) +
    A.comp (ContinuousLinearMap.snd ℝ _ _))

section Candidate

variable {N : ℕ} {D : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin N)}
  {c₁ c₂ : EuclideanSpace ℝ (Fin N)} {w : _root_.Orientation ℝ ET (Fin (finrank ℝ ET))}
  {w' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}

/-- A candidate depends on its third vector through a map of rank one. -/
private theorem coreDiff_eq (u : EuclideanSpace ℝ (Fin N)) :
    coreDiff D A c₁ c₂ u = coreDiff D A c₁ c₂ 0 + thirdCoord.smulRight (D u) := by
  refine ContinuousLinearMap.ext fun x => ?_
  show D (frameMap c₁ c₂ u x.1 + A x.2) =
    D (frameMap c₁ c₂ 0 x.1 + A x.2) + thirdCoord x • D u
  rw [← map_smul, ← map_add]
  congr 1
  show x.1 0 • c₁ + x.1 1 • c₂ + x.1 2 • u + A x.2 =
    x.1 0 • c₁ + x.1 1 • c₂ + x.1 2 • (0 : EuclideanSpace ℝ (Fin N)) + A x.2 + x.1 2 • u
  module

/-- The third vectors of positive candidates form a convex set. -/
private theorem convex_setOf_carries_coreDiff :
    Convex ℝ {u | Manifold.CarriesOrientation w w' (coreDiff D A c₁ c₂ u)} := by
  have h : {u | Manifold.CarriesOrientation w w' (coreDiff D A c₁ c₂ u)} = D.toLinearMap ⁻¹'
      {z | Manifold.CarriesOrientation w w' (coreDiff D A c₁ c₂ 0 + thirdCoord.smulRight z)} :=
    Set.ext fun u => iff_of_eq (congrArg (Manifold.CarriesOrientation w w') (coreDiff_eq u))
  rw [h]
  exact (Manifold.convex_setOf_carriesOrientation_smulRight (w := w) (w' := w')
    (L := coreDiff D A c₁ c₂ 0)
    (φ := thirdCoord)).linear_preimage D.toLinearMap

/-- Independent vectors have a positive completion. -/
private theorem exists_carries_coreDiff (hD : Surjective D)
    (hker : ∀ (a b : ℝ) (y : EuclideanSpace ℝ (Fin 1)), D (a • c₁ + b • c₂ + A y) = 0 →
      a = 0 ∧ b = 0 ∧ y = 0) :
    ∃ u, Manifold.CarriesOrientation w w' (coreDiff D A c₁ c₂ u) := by
  have hval : ∀ x : ET, coreDiff D A c₁ c₂ 0 x = D (x.1 0 • c₁ + x.1 1 • c₂ + A x.2) := fun x => by
    show D (x.1 0 • c₁ + x.1 1 • c₂ + x.1 2 • (0 : EuclideanSpace ℝ (Fin N)) + A x.2) = _
    rw [smul_zero, add_zero]
  let a₂ : E3 := EuclideanSpace.single 2 1
  have he : thirdCoord ((a₂, 0) : ET) ≠ 0 := by
    show a₂ 2 ≠ 0
    simp [a₂]
  have hLe : coreDiff D A c₁ c₂ 0 ((a₂, 0) : ET) = 0 := by
    rw [hval]
    show D (a₂ 0 • c₁ + a₂ 1 • c₂ + A 0) = 0
    rw [show a₂ 0 = 0 by simp [a₂], show a₂ 1 = 0 by simp [a₂]]
    simp only [map_zero, zero_smul, add_zero]
  have hdim : finrank ℝ ET = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  obtain ⟨z, hz⟩ := Manifold.exists_carriesOrientation_smulRight_of_ker (w := w) (w' := w')
      hdim he hLe fun x h hx => by
    obtain ⟨h0, h1, hy⟩ := hker _ _ _ ((hval x).symm.trans hx)
    refine Prod.ext (PiLp.ext fun i => ?_) hy
    fin_cases i
    exacts [h0, h1, h]
  obtain ⟨u, rfl⟩ := hD z
  exact ⟨u, by rwa [coreDiff_eq]⟩

end Candidate

/-- The differential of a retraction, between vector spaces. -/
private def retrDiff {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {N : ℕ} (r : EuclideanSpace ℝ (Fin N) → M) (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓡 N) (𝓡 4) r y

/-- The differential of a curve in a vector space, between vector spaces. -/
private def loopDiff {N : ℕ} (f : Circle → EuclideanSpace ℝ (Fin N)) (θ : Circle) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  mfderiv (𝓡 1) (𝓡 N) f θ

/-- The differential of a map into the manifold, between vector spaces. -/
private def partDiff {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] (J : M → X) (x : M) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv (𝓡 4) (𝓡∂ 4) J x

section Retraction

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : ℕ} {ι : M → EuclideanSpace ℝ (Fin N)}
  {U : Set (EuclideanSpace ℝ (Fin N))} {r : EuclideanSpace ℝ (Fin N) → M}
  {J : M → X} {c : Circle → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- The differential of a retraction undoes that of the embedding. -/
private theorem mfderiv_retraction_apply (hι : ContMDiff (𝓡 4) (𝓡 N) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 4) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x)
    (x : M) (v : EuclideanSpace ℝ (Fin 4)) :
    retrDiff r (ι x) (mfderiv (𝓡 4) (𝓡 N) ι x v) = v := by
  have h1 : mfderiv (𝓡 4) (𝓡 4) (r ∘ ι) x =
      (mfderiv (𝓡 N) (𝓡 4) r (ι x)).comp (mfderiv (𝓡 4) (𝓡 N) ι x) :=
    mfderiv_comp x ((hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp))
  rw [show r ∘ ι = id from funext hinv, mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 v).symm

omit [IsManifold (𝓡 4) ∞ M] in
/-- Two constant vectors project to vectors which are independent of the velocity all along an
embedded loop. -/
private theorem exists_normalPair (hι : ContMDiff (𝓡 4) (𝓡 N) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 4) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x)
    (hc : ContMDiff (𝓡 1) (𝓡 4) ∞ c) (hce : IsEmbeddedLoop (𝓡 4) c) :
    ∃ c₁ c₂ : EuclideanSpace ℝ (Fin N), ∀ θ (a b : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      retrDiff r (ι (c θ)) (a • c₁ + b • c₂ + loopDiff (fun θ => ι (c θ)) θ y) = 0 →
        a = 0 ∧ b = 0 ∧ y = 0 := by
  let Dr : M → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun x =>
    mfderiv (𝓡 N) (𝓡 4) r (ι x)
  let Di : M → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun x =>
    mfderiv (𝓡 4) (𝓡 N) ι x
  have hrd : ∀ x, MDifferentiableAt (𝓡 N) (𝓡 4) r (ι x) := fun x =>
    (hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp)
  have hid : ∀ x v, Dr x (Di x v) = v := mfderiv_retraction_apply hι hU hr hmem hinv
  let c₀ : ℝ → EuclideanSpace ℝ (Fin N) := fun s => ι (c (Circle.exp s))
  have hγ := HandleCalculus.Wall.contMDiff_comp_circleExp hc
  have hc₀ : ContDiff ℝ ∞ c₀ := contMDiff_iff_contDiff.1 (hι.comp hγ)
  let A : Circle → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun θ =>
    mfderiv (𝓡 1) (𝓡 N) (fun θ => ι (c θ)) θ
  let de : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := fun s => mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp s
  let v : ℝ → EuclideanSpace ℝ (Fin 4) := fun s =>
    mfderiv 𝓘(ℝ) (𝓡 4) (fun u => c (Circle.exp u)) s (1 : ℝ)
  set w : ℝ → EuclideanSpace ℝ (Fin N) := deriv c₀ with hwdef
  have hw : ContDiff ℝ ∞ w := (contDiff_infty_iff_deriv.1 hc₀).2
  have hwv : ∀ s, w s = Di (c (Circle.exp s)) (v s) := fun s => by
    have h1 : mfderiv 𝓘(ℝ) (𝓡 N) c₀ s = (mfderiv (𝓡 4) (𝓡 N) ι (c (Circle.exp s))).comp
        (mfderiv 𝓘(ℝ) (𝓡 4) (fun u => c (Circle.exp u)) s) :=
      mfderiv_comp s (hι.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    rw [hwdef, ← fderiv_apply_one_eq_deriv, h1]
    rfl
  have hw0 : ∀ s, w s ≠ 0 := fun s h => by
    have hv : v s = 0 := by rw [← hid (c (Circle.exp s)) (v s), ← hwv, h, map_zero]
    exact one_ne_zero (α := ℝ) (hce.2 s (hv.trans (map_zero _).symm))
  have hAw : ∀ s, A (Circle.exp s) (de s 1) = w s := fun s => by
    have h1 : mfderiv 𝓘(ℝ) (𝓡 N) c₀ s =
        (mfderiv (𝓡 1) (𝓡 N) (fun θ => ι (c θ)) (Circle.exp s)).comp
          (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp s) :=
      mfderiv_comp s ((hι.comp hc).mdifferentiableAt (by simp))
        ((Manifold.isLocalDiffeomorph_circleExp (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    rw [hwdef, ← fderiv_apply_one_eq_deriv, h1]
    rfl
  have hde : ∀ s y, ∃ η : ℝ, η • de s 1 = y := fun s y => by
    obtain ⟨η, hη⟩ := ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) s
      ).mfderivToContinuousLinearEquiv (by simp)).surjective y
    let η' : ℝ := η
    refine ⟨η', ?_⟩
    rw [← map_smul, smul_eq_mul, mul_one]
    exact hη
  let P : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun s =>
    fderiv ℝ (fun x => ι (r x)) (c₀ s)
  have hρ : ContDiffOn ℝ ∞ (fun x => ι (r x)) U :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hr)
  have hP : ContDiff ℝ ∞ P :=
    contDiffOn_univ.1 ((hρ.fderiv_of_isOpen hU (by simp)).comp hc₀.contDiffOn fun s _ => hmem _)
  have hPeq : ∀ s u, P s u = Di (c (Circle.exp s)) (Dr (c (Circle.exp s)) u) := fun s u => by
    have h1 : mfderiv (𝓡 N) (𝓡 N) (ι ∘ r) (ι (c (Circle.exp s))) =
        (mfderiv (𝓡 4) (𝓡 N) ι (r (ι (c (Circle.exp s))))).comp
          (mfderiv (𝓡 N) (𝓡 4) r (ι (c (Circle.exp s)))) :=
      mfderiv_comp _ (hι.mdifferentiableAt (by simp)) (hrd _)
    rw [mfderiv_eq_fderiv, hinv] at h1
    exact DFunLike.congr_fun h1 u
  have hrank : ∀ s, 4 ≤ finrank ℝ
      (LinearMap.range (P s : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))) :=
    fun s => by
      have hinj : Injective (Di (c (Circle.exp s))) := fun a b hab => by
        rw [← hid (c (Circle.exp s)) a, hab, hid]
      have h := LinearMap.finrank_range_of_inj (f := (Di (c (Circle.exp s))).toLinearMap) hinj
      rw [finrank_euclideanSpace_fin] at h
      refine h.symm.le.trans (Submodule.finrank_mono ?_)
      rintro _ ⟨a, rfl⟩
      exact ⟨Di (c (Circle.exp s)) a, by
        show P s _ = Di _ a
        rw [hPeq, hid]⟩
  obtain ⟨c₁, c₂, hind⟩ := exists_pair_independent hP hw hw0 hrank
  refine ⟨c₁, c₂, fun θ a b y h => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = θ := ⟨_, Circle.exp_arg θ⟩
  obtain ⟨η, rfl⟩ := hde s y
  change Dr (c (Circle.exp s)) (a • c₁ + b • c₂ + A (Circle.exp s) (η • de s 1)) = 0 at h
  rw [map_smul, hAw] at h
  have h4 := congrArg (Di (c (Circle.exp s))) h
  simp only [map_zero, map_add, map_smul] at h4
  rw [← hPeq, ← hPeq, hwv s, hid, ← hwv s] at h4
  obtain ⟨hη, h0, h1⟩ := hind s η a b (by rw [← h4]; abel)
  exact ⟨h0, h1, by rw [hη, zero_smul]⟩

/-- A candidate of a tube: the loop moved by two constant vectors and a field of third vectors,
and retracted. -/
private def candidate (ι : M → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N) → M)
    (J : M → X) (c : Circle → M) (c₁ c₂ : EuclideanSpace ℝ (Fin N))
    (V : Circle → EuclideanSpace ℝ (Fin N)) (p : LoopModel) : X :=
  J (r (ι (c p.2) + frameMap c₁ c₂ (V p.2) p.1))

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  [T2Space X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- A candidate has the loop for its core. -/
private theorem candidate_zero (hinv : ∀ x, r (ι x) = x) (c₁ c₂ : EuclideanSpace ℝ (Fin N))
    (V : Circle → EuclideanSpace ℝ (Fin N)) (θ : Circle) :
    candidate ι r J c c₁ c₂ V (0, θ) = J (c θ) := by
  simp [candidate, hinv]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The moved loop of a candidate is smooth. -/
private theorem contMDiff_moved (hι : ContMDiff (𝓡 4) (𝓡 N) ∞ ι)
    (hc : ContMDiff (𝓡 1) (𝓡 4) ∞ c) (c₁ c₂ : EuclideanSpace ℝ (Fin N))
    {V : Circle → EuclideanSpace ℝ (Fin N)} (hV : ContMDiff (𝓡 1) (𝓡 N) ∞ V) :
    ContMDiff ((𝓡 3).prod (𝓡 1)) (𝓡 N) ∞
      fun p : LoopModel => ι (c p.2) + frameMap c₁ c₂ (V p.2) p.1 := by
  have hcoord : ∀ i : Fin 3, ContMDiff ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ) ∞
      fun p : LoopModel => p.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp contMDiff_fst
  exact ((hι.comp hc).comp contMDiff_snd).add
    ((((hcoord 0).smul contMDiff_const).add ((hcoord 1).smul contMDiff_const)).add
      ((hcoord 2).smul (hV.comp contMDiff_snd)))

omit [T2Space X] [IsManifold (𝓡 4) ∞ M] in
/-- A candidate preserves the orientation at a point of the core exactly when its third vector is
positive there. -/
private theorem preservesAt_candidate_iff (hι : ContMDiff (𝓡 4) (𝓡 N) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 4) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x)
    (hJ : ContMDiff (𝓡 4) (𝓡∂ 4) ∞ J) (hc : ContMDiff (𝓡 1) (𝓡 4) ∞ c)
    (c₁ c₂ : EuclideanSpace ℝ (Fin N)) {V : Circle → EuclideanSpace ℝ (Fin N)}
    (hV : ContMDiff (𝓡 1) (𝓡 N) ∞ V) (θ : Circle) :
    modelOr.PreservesAt oX (candidate ι r J c c₁ c₂ V) ((0, θ) : LoopModel) ↔
      Manifold.CarriesOrientation (E := ET) (E' := EuclideanSpace ℝ (Fin 4))
        (modelOr.toFun (0, θ)) (oX.toFun (J (c θ)))
        (coreDiff ((partDiff J (c θ)).comp (retrDiff r (ι (c θ))))
          (loopDiff (fun θ => ι (c θ)) θ) c₁ c₂ (V θ)) := by
  let g : LoopModel → EuclideanSpace ℝ (Fin N) :=
    fun p => ι (c p.2) + frameMap c₁ c₂ (V p.2) p.1
  have hg0 : ∀ θ, g (0, θ) = ι (c θ) := fun θ => by simp [g]
  have hgd : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) (𝓡 N) g ((0, θ) : LoopModel) :=
    (contMDiff_moved hι hc c₁ c₂ hV).mdifferentiableAt (by simp)
  have hd : ∀ x : ET,
      (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 N) g ((0, θ) : LoopModel) :
        ET →L[ℝ] EuclideanSpace ℝ (Fin N)) x =
      frameMap c₁ c₂ (V θ) x.1 + loopDiff (fun θ => ι (c θ)) θ x.2 := fun x => by
    refine (mfderiv_prod_eq_add_apply hgd).trans ?_
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 N) (fun a : E3 => g (a, θ)) 0 (frameMap c₁ c₂ (V θ)) :=
      ((frameMap c₁ c₂ (V θ)).hasFDerivAt.const_add (ι (c θ))).hasMFDerivAt
    have h2 : (fun θ' : Circle => g (0, θ')) = fun θ' => ι (c θ') := funext hg0
    show mfderiv (𝓡 3) (𝓡 N) (fun a : E3 => g (a, θ)) 0 x.1 +
      mfderiv (𝓡 1) (𝓡 N) (fun θ' : Circle => g (0, θ')) θ x.2 = _
    rw [h1.mfderiv, h2]
    rfl
  have hrU : MDifferentiableAt (𝓡 N) (𝓡 4) r (g (0, θ)) := by
    rw [hg0]
    exact (hr.contMDiffAt (hU.mem_nhds (hmem _))).mdifferentiableAt (by simp)
  have h4 := mfderiv_comp (g (0, θ)) (hJ.mdifferentiableAt (by simp)) hrU
  have hval : ∀ x : ET, (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (candidate ι r J c c₁ c₂ V)
      ((0, θ) : LoopModel) : ET →L[ℝ] EuclideanSpace ℝ (Fin 4)) x =
      coreDiff ((partDiff J (c θ)).comp (retrDiff r (ι (c θ))))
        (loopDiff (fun θ => ι (c θ)) θ) c₁ c₂ (V θ) x := fun x => by
    refine (DFunLike.congr_fun (mfderiv_comp ((0, θ) : LoopModel)
      ((hJ.mdifferentiableAt (by simp)).comp _ hrU) hgd) x).trans ?_
    show (mfderiv (𝓡 N) (𝓡∂ 4) (J ∘ r) (g (0, θ)))
      ((mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 N) g ((0, θ) : LoopModel) :
        ET →L[ℝ] EuclideanSpace ℝ (Fin N)) x) = _
    rw [h4, hd]
    show mfderiv (𝓡 4) (𝓡∂ 4) J (r (g (0, θ))) (mfderiv (𝓡 N) (𝓡 4) r (g (0, θ)) _) = _
    rw [hg0, hinv]
    rfl
  have hw' : ∀ (x y : X), x = y → ∀ (L L' : ET →L[ℝ] EuclideanSpace ℝ (Fin 4)), L = L' →
      (Manifold.CarriesOrientation (E := ET) (E' := EuclideanSpace ℝ (Fin 4))
          (modelOr.toFun (0, θ)) (oX.toFun x) L ↔
        Manifold.CarriesOrientation (E := ET) (E' := EuclideanSpace ℝ (Fin 4))
          (modelOr.toFun (0, θ)) (oX.toFun y) L') := by
    rintro x _ rfl L _ rfl
    rfl
  exact hw' _ _ (candidate_zero hinv c₁ c₂ V θ) _ _ (ContinuousLinearMap.ext hval)

/-- **Tubes from germs**: a map near the core of the model which is injective on the core and
preserves the orientation there gives a tube with that core. -/
theorem exists_loopTube_of_core {Ψ : LoopModel → X} {O : Set LoopModel} (hO : IsOpen O)
    (hΨ : ContMDiffOn ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ Ψ O)
    (hcO : ∀ θ : Circle, ((0, θ) : LoopModel) ∈ O)
    (hinj : Injective fun θ : Circle => Ψ (0, θ))
    (hpres : ∀ θ, modelOr.PreservesAt oX Ψ ((0, θ) : LoopModel)) :
    ∃ T, IsLoopTube oX T ∧ ∀ θ, T (0, θ) = Ψ (0, θ) := by
  have hOloc : ∀ p ∈ O, modelOr.PreservesAt oX Ψ p →
      IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ Ψ p := fun p hp hpr => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hO.mem_nhds hp] with q hq using hΨ.contMDiffAt (hO.mem_nhds hq)
    · obtain ⟨L, hL, -⟩ := hpr
      rw [show ⇑(mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) Ψ p) = ⇑L from funext fun x => (hL x).symm]
      exact L.bijective
  set C : Set LoopModel := {0} ×ˢ univ
  have hC : IsCompact C := isCompact_singleton.prod isCompact_univ
  have hgood : ∀ p ∈ C, ∀ᶠ q in 𝓝 p, q ∈ O ∧ modelOr.PreservesAt oX Ψ q := by
    rintro ⟨a, θ⟩ ⟨ha, -⟩
    rw [mem_singleton_iff] at ha
    subst ha
    exact (hO.eventually_mem (hcO θ)).and
      ((hpres θ).eventually ((hΨ.contMDiffAt (hO.mem_nhds (hcO θ))).of_le (by simp)))
  obtain ⟨W, hW, hCW, hWinj⟩ := Set.InjOn.exists_isOpen_superset (f := Ψ) (s := C)
    (by
      rintro ⟨a, θ⟩ ⟨ha, -⟩ ⟨a', θ'⟩ ⟨ha', -⟩ h
      rw [mem_singleton_iff] at ha ha'
      subst ha ha'
      rw [hinj h])
    hC (fun p hp => hΨ.continuousOn.continuousAt (hO.mem_nhds (hgood p hp).self_of_nhds.1))
    fun p hp => by
      obtain ⟨hpO, hpp⟩ := (hgood p hp).self_of_nhds
      obtain ⟨Φ, hΦp, hΦ⟩ := hOloc p hpO hpp
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦp, fun x hx y hy h =>
        Φ.injOn hx hy ((hΦ hx).symm.trans (h.trans (hΦ hy)))⟩
  obtain ⟨Y, hY, hYo, hCY⟩ : ∃ Y, (∀ q ∈ Y, q ∈ O ∧ modelOr.PreservesAt oX Ψ q) ∧ IsOpen Y ∧
      C ⊆ Y :=
    ⟨interior {q | q ∈ O ∧ modelOr.PreservesAt oX Ψ q}, fun q hq => interior_subset (s :=
      {q | q ∈ O ∧ modelOr.PreservesAt oX Ψ q}) hq, isOpen_interior,
      fun p hp => mem_interior_iff_mem_nhds.2 (hgood p hp)⟩
  obtain ⟨u, u', hu, -, hu0, hu', huu'⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : E3))) (isCompact_univ (X := Circle)) (hW.inter hYo)
    (subset_inter hCW hCY)
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 (hu.mem_nhds (hu0 (mem_singleton _)))
  have hin : ∀ p : LoopModel, ((squash ε p.1, p.2) : LoopModel) ∈ W ∩ Y := fun p =>
    huu' (mk_mem_prod (hεu (mem_ball_zero_iff.2 (HandleCalculus.Wall.norm_squash_lt hε p.1)))
      (hu' (mem_univ _)))
  let σ : LoopModel → LoopModel := Prod.map (squash ε) id
  have hσ : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ σ :=
    (HandleCalculus.Wall.isLocalDiffeomorph_squash (E := E3) hε).prodMap
      (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
  have hloc : ∀ p, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (Ψ ∘ σ) p := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (hσ p) (hOloc _ (hY _ (hin p).2).1 (hY _ (hin p).2).2)
  refine ⟨Ψ ∘ σ, ⟨hloc, fun p q h => ?_, fun p => ?_⟩, fun θ => ?_⟩
  · have h' := hWinj (hin p).1 (hin q).1 h
    exact Prod.ext (HandleCalculus.Wall.injective_squash hε (congrArg Prod.fst h'))
      (congrArg Prod.snd h' :)
  · exact Manifold.Orientation.PreservesAt.comp (hY _ (hin p).2).2
      ((HandleCalculus.Wall.preserves_squash hε p.1).prodMap
        (Manifold.Orientation.preservesAt_id Surface.circleOrientation p.2)
        ((HandleCalculus.Wall.isLocalDiffeomorph_squash hε p.1).mdifferentiableAt (by simp))
        mdifferentiableAt_id)
      ((hOloc _ (hY _ (hin p).2).1 (hY _ (hin p).2).2).mdifferentiableAt (by simp))
      ((hσ p).mdifferentiableAt (by simp))
  · show Ψ (squash ε 0, θ) = _
    rw [HandleCalculus.Wall.squash_zero]

omit [IsManifold (𝓡 4) ∞ M] in
/-- **Framed tubes**: an embedded loop in a part of the interior with a retraction of an open
set of a Euclidean space is the core of a positive tube. -/
theorem exists_loopTube_of_retraction (hι : ContMDiff (𝓡 4) (𝓡 N) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn (𝓡 N) (𝓡 4) ∞ r U) (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x)
    (hJ : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ J) (hJi : Injective J)
    (oX : Manifold.Orientation (𝓡∂ 4) X) (hc : ContMDiff (𝓡 1) (𝓡 4) ∞ c)
    (hce : IsEmbeddedLoop (𝓡 4) c) :
    ∃ T, IsLoopTube oX T ∧ ∀ θ, T (0, θ) = J (c θ) := by
  obtain ⟨c₁, c₂, hpair⟩ := exists_normalPair hι hU hr hmem hinv hc hce
  have hJd : ∀ x, Bijective (partDiff J x) := fun x =>
    ((hJ x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hcrit := fun {V : Circle → EuclideanSpace ℝ (Fin N)} (hV : ContMDiff (𝓡 1) (𝓡 N) ∞ V) =>
    preservesAt_candidate_iff (oX := oX) hι hU hr hmem hinv hJ.contMDiff hc c₁ c₂ hV
  have hs : ∀ {V : Circle → EuclideanSpace ℝ (Fin N)}, ContMDiff (𝓡 1) (𝓡 N) ∞ V →
      ∃ O : Set LoopModel, IsOpen O ∧ (∀ θ : Circle, ((0, θ) : LoopModel) ∈ O) ∧
        ContMDiffOn ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (candidate ι r J c c₁ c₂ V) O := fun {V} hV =>
    ⟨_, hU.preimage (contMDiff_moved hι hc c₁ c₂ hV).continuous,
      fun θ => by simp [hmem],
      hJ.contMDiff.comp_contMDiffOn (hr.comp (contMDiff_moved hι hc c₁ c₂ hV).contMDiffOn
        Subset.rfl)⟩
  obtain ⟨V, hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡 1) (n := (⊤ : ℕ∞))
    (fun θ => convex_setOf_carries_coreDiff (c₁ := c₁) (c₂ := c₂) (w := modelOr.toFun (0, θ))
      (w' := oX.toFun (J (c θ)))
      (D := (partDiff J (c θ)).comp (retrDiff r (ι (c θ))))
      (A := loopDiff (fun θ => ι (c θ)) θ))
    fun θ₀ => by
      obtain ⟨u, hu⟩ := exists_carries_coreDiff (c₁ := c₁) (c₂ := c₂)
        (w := modelOr.toFun (0, θ₀)) (w' := oX.toFun (J (c θ₀)))
        (D := (partDiff J (c θ₀)).comp (retrDiff r (ι (c θ₀))))
        ((hJd (c θ₀)).2.comp fun y => ⟨_, mfderiv_retraction_apply hι hU hr hmem hinv _ y⟩)
        (A := loopDiff (fun θ => ι (c θ)) θ₀)
        (fun a b y h => hpair θ₀ a b y ((hJd (c θ₀)).1 (by rw [map_zero]; exact h)))
      obtain ⟨O, hO, hcO, hsO⟩ := hs (contMDiff_const (c := u))
      have hev := ((hcrit contMDiff_const θ₀).2 hu).eventually
        ((hsO.contMDiffAt (hO.mem_nhds (hcO θ₀))).of_le (by simp))
      refine ⟨u, ?_⟩
      filter_upwards [(Continuous.prodMk_right (0 : E3)).continuousAt.eventually hev] with θ hθ
      exact (hcrit contMDiff_const θ).1 hθ
  obtain ⟨O, hO, hcO, hsO⟩ := hs V.contMDiff
  obtain ⟨T, hT, hT0⟩ := exists_loopTube_of_core (oX := oX) hO hsO hcO
    (fun θ θ' h => hce.1 (hJi (by simpa only [candidate_zero hinv] using h)))
    fun θ => (hcrit V.contMDiff θ).2 (hV θ)
  exact ⟨T, hT, fun θ => (hT0 θ).trans (candidate_zero hinv c₁ c₂ _ θ)⟩

end Retraction

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
