/-
Conditions of insertions on diffeomorphic framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge

/-!
# Insertions and diffeomorphisms

A diffeomorphism of framed four-manifolds carries paths and the conditions of insertions over.  The
values of the conditions are the same for the images of connections, and so are their derivatives,
up to the change of the coordinates of tangent vectors.

## Main definitions

* `FurtherProofs.PropertyP.PathSystem.push`: the images of paths.
* `FurtherProofs.PropertyP.Insertions.push`: the images of insertions.

## Main results

* `FurtherProofs.PropertyP.Insertions.value_push`,
  `FurtherProofs.PropertyP.Insertions.derivForm_push`,
  `FurtherProofs.PropertyP.Insertions.derivPoints_push`: values and derivatives.
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {φ : M ≃ₘ^∞⟮I, I⟯ N} (h : IsFrameDiffeo G e' f φ) (he : IsLocalFrameOn I E ∞ e univ)
  (he' : IsLocalFrameOn I E ∞ e' univ)

include h he' in
/-- The image of a path. -/
private theorem hasVelocityAt_push {p : ℝ → M} {v : Fin 4 → ℝ} {s : ℝ}
    (hp : HasVelocityAt e p v s) : HasVelocityAt f (fun r => φ (p r))
      (fun k => ∑ l, frameMatrix he' e (p s) l k * v l) s := by
  have h1 := (φ.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt I I φ (p s)).hasMFDerivAt
  refine (HasMFDerivAt.comp s h1 hp).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine (congrArg (mfderiv I I φ (p s)) (one_smul ℝ _)).trans (Eq.trans ?_ (one_smul ℝ _).symm)
  have h2 : ∀ l, mfderiv I I φ (p s) (e l (p s)) =
      ∑ k, frameMatrix he' e (p s) l k • f k (φ (p s)) := fun l => by
    rw [← sum_frameMatrix_smul he' e l (p s), map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (h.mfderiv_eq _ k))
  rw [map_sum]
  refine (Finset.sum_congr rfl fun l _ =>
    (map_smul _ _ _).trans (congrArg (v l • ·) (h2 l))).trans ?_
  simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

/-- Changes of the coordinates of vectors and of forms. -/
private theorem sum_smul_sum_smul {P R : Matrix (Fin 4) (Fin 4) ℝ} (h : P * R = 1)
    (v : Fin 4 → ℝ) (a : Fin 4 → ℍ[ℝ]) :
    ∑ k, (∑ l, P l k * v l) • ∑ j, R k j • a j = ∑ l, v l • a l := by
  have h1 : ∀ w : Fin 4 → ℝ, ∑ k, w k • ∑ j, R k j • a j = ∑ j, Matrix.vecMul w R j • a j :=
    fun w => by
      simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
  have h2 : (fun k => ∑ l, P l k * v l) = Matrix.vecMul v P :=
    funext fun k => Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine (h1 fun k => ∑ l, P l k * v l).trans ?_
  rw [h2, Matrix.vecMul_vecMul, h, Matrix.vecMul_one]

namespace PathSystem

variable {x₀ : M}

/-- The images of the paths under a diffeomorphism. -/
def push (γ : PathSystem e G x₀) : PathSystem f G (φ x₀) :=
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ fun z : ℝ × N => (z.1, φ.symm z.2) :=
    contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd)
  have h2 : MapsTo (fun z : ℝ × N => (z.1, φ.symm z.2)) (univ ×ˢ (φ.symm ⁻¹' γ.source))
      (univ ×ˢ γ.source) := fun _ hz => ⟨mem_univ _, hz.2⟩
  { source := φ.symm ⁻¹' γ.source
    element := γ.element
    point := fun z => φ (γ.point (z.1, φ.symm z.2))
    velocity := fun k z => ∑ l, frameMatrix he' e (γ.point (z.1, φ.symm z.2)) l k *
      γ.velocity l (z.1, φ.symm z.2)
    isOpen_source := γ.isOpen_source.preimage φ.symm.continuous
    contMDiffOn_point := φ.contMDiff.comp_contMDiffOn
      (γ.contMDiffOn_point.comp h1.contMDiffOn h2)
    contMDiffOn_velocity := fun k => contMDiffOn_finsetSum fun l _ =>
      ((contMDiff_frameMatrix he' he l k).comp_contMDiffOn
        (γ.contMDiffOn_point.comp h1.contMDiffOn h2)).mul
          ((γ.contMDiffOn_velocity l).comp h1.contMDiffOn h2)
    hasVelocityAt := fun hx s => hasVelocityAt_push h he' (γ.hasVelocityAt hx s)
    point_zero := fun hx => congrArg φ (γ.point_zero hx)
    point_one := fun hy => by rw [γ.point_one hy, h.map_smul, φ.apply_symm_apply] }

variable (γ : PathSystem e G x₀) (A a : Fin 4 → M → ℍ[ℝ]) (x : M)

/-- The images of forms along the images of paths. -/
theorem along_push : (γ.push h he he').along (pushForm he e' φ A) (φ x) = γ.along A x := by
  funext s
  have h1 : (γ.push h he he').along (pushForm he e' φ A) (φ x) s =
      ∑ k, (∑ l, frameMatrix he' e (γ.point (s, x)) l k * γ.velocity l (s, x)) •
        ∑ j, frameMatrix he e' (γ.point (s, x)) k j • A j (γ.point (s, x)) := by
    simp only [along, push, pushForm, formIn, φ.symm_apply_apply]
  exact h1.trans (sum_smul_sum_smul (frameMatrix_mul_symm he' he _) _ _)

theorem holonomy_push :
    (γ.push h he he').holonomy q (pushForm he e' φ A) (φ x) = γ.holonomy q A x :=
  congrArg (fun b => (q γ.element)⁻¹ * transport b 1) (γ.along_push h he he' A x)

theorem holonomyDeriv_push : (γ.push h he he').holonomyDeriv q (pushForm he e' φ A)
    (pushForm he e' φ a) (φ x) = γ.holonomyDeriv q A a x :=
  congrArg₂ (fun b c => (q γ.element)⁻¹ * transportDeriv b c) (γ.along_push h he he' A x)
    (γ.along_push h he he' a x)

end PathSystem

/-- The change of the coordinates of tangent vectors by the transpose of a matrix. -/
private def vectorTurn (R : Matrix (Fin 4) (Fin 4) ℝ) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (Quaternion.linearIsometryEquivTuple.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]) ∘L
    Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ ∘L
      (Quaternion.linearIsometryEquivTuple : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 4))

/-- The coordinates of the tangent vectors at finitely many points, changed by matrices. -/
def pointTurn {ι : Type*} (R : ι → Matrix (Fin 4) (Fin 4) ℝ) : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] :=
  .pi fun i => vectorTurn (R i) ∘L .proj i

theorem det_pointTurn {ι : Type*} [Fintype ι] (R : ι → Matrix (Fin 4) (Fin 4) ℝ) :
    LinearMap.det (pointTurn R).toLinearMap = ∏ i, (R i).det := by
  refine (LinearMap.det_pi _).trans (Finset.prod_congr rfl fun i _ => ?_)
  refine (LinearMap.det_conj (Matrix.toEuclideanLin (R i)ᵀ)
    Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv).trans ?_
  exact (congrArg LinearMap.det (DFunLike.congr_fun (Matrix.toLpLin_eq_toLin 2 2) _)).trans
    ((LinearMap.det_toLin _ _).trans (Matrix.det_transpose _))

theorem det_pointTurn_pos {ι : Type*} [Fintype ι] {R : ι → Matrix (Fin 4) (Fin 4) ℝ}
    (hR : ∀ i, 0 < (R i).det) : 0 < LinearMap.det (pointTurn R).toLinearMap := by
  rw [det_pointTurn]
  exact Finset.prod_pos fun i _ => hR i

include h in
/-- The differential of a function on the second manifold. -/
private theorem frameDifferential_comp_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : M → V} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, V) g x) (ξ : ℍ[ℝ]) :
    frameDifferential f (fun y => g (φ.symm y)) (φ x) ξ =
      frameDifferential e g x (vectorTurn (frameMatrix he e' x) ξ) := by
  have h1 : ∀ j, frameDeriv f j (fun y => g (φ.symm y)) (φ x) = frameDeriv e' j g x := fun j => by
    have h2 : MDifferentiableAt I 𝓘(ℝ, V) (fun y => g (φ.symm y)) (φ x) :=
      MDifferentiableAt.comp (φ x) ((φ.symm_apply_apply x).symm ▸ hg)
        (φ.symm.contMDiff.mdifferentiableAt (by simp))
    refine (h.isFrameIdentification.frameDeriv_comp (x := x) (mem_univ x) j h2).symm.trans ?_
    congr 1
    exact funext fun z => congrArg g (φ.symm_apply_apply z)
  have h2 : ∀ k, Quaternion.linearIsometryEquivTuple (vectorTurn (frameMatrix he e' x) ξ) k =
      ∑ j, frameMatrix he e' x j k * Quaternion.linearIsometryEquivTuple ξ j := fun k =>
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v k)
      (Quaternion.linearIsometryEquivTuple.apply_symm_apply _)
  simp only [frameDifferential_apply, h1, h2, frameDeriv_eq_sum_frameMatrix_smul he e',
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

namespace Insertions

variable {ι κ Φ : Type*}

/-- The images of the conditions under a diffeomorphism. -/
def push (C : Insertions e G ι κ Φ) : Insertions f G ι κ Φ where
  base i := φ (C.base i)
  path i k := (C.path i k).push h he he'
  region i := φ.symm ⁻¹' C.region i
  domain i := φ.symm ⁻¹' C.domain i
  weight i k y := C.weight i k (φ.symm y)
  place i y := C.place i (φ.symm y)

variable [Fintype κ] (C : Insertions e G ι κ Φ) (A a : Fin 4 → M → ℍ[ℝ])

/-- The sums of the transports. -/
theorem transportSum_push (i : ι) (x : M) : transportSum q ((C.push h he he').path i)
    ((C.push h he he').weight i) (pushForm he e' φ A) (φ x) =
      transportSum q (C.path i) (C.weight i) A x :=
  Finset.sum_congr rfl fun k _ => congrArg₂ (fun (r : ℝ) (b : ℍ[ℝ]) => r • b)
    (congrArg (C.weight i k) (φ.symm_apply_apply x)) ((C.path i k).holonomy_push h he he' A x)

/-- **The values of the conditions.** -/
theorem value_push (x : ι → M) :
    (C.push h he he').value q (pushForm he e' φ A) (fun i => φ (x i)) = C.value q A x :=
  funext fun i => Prod.ext (C.transportSum_push h he he' A i (x i))
    (congrArg (C.place i) (φ.symm_apply_apply (x i)))

variable [NormedAddCommGroup Φ]

/-- **The derivatives of the conditions in the connection.** -/
theorem derivForm_push (x : ι → M) : (C.push h he he').derivForm q (pushForm he e' φ A)
    (pushForm he e' φ a) (fun i => φ (x i)) = C.derivForm q A a x :=
  funext fun i => Prod.ext (Finset.sum_congr rfl fun k _ =>
    congrArg₂ (fun (r : ℝ) (b : ℍ[ℝ]) => r • b) (congrArg (C.weight i k) (φ.symm_apply_apply (x i)))
      ((C.path i k).holonomyDeriv_push h he he' A a (x i))) rfl

variable [NormedSpace ℝ Φ]

/-- **The derivatives of the conditions in the points.** -/
theorem derivPoints_push {x : ι → M}
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (transportSum q (C.path i) (C.weight i) A) (x i))
    (hp : ∀ i, MDifferentiableAt I 𝓘(ℝ, Φ) (C.place i) (x i)) :
    (C.push h he he').derivPoints q (pushForm he e' φ A) (fun i => φ (x i)) =
      C.derivPoints q A x ∘L pointTurn fun i => frameMatrix he e' (x i) := by
  refine ContinuousLinearMap.ext fun ξ => funext fun i => Prod.ext ?_
    (frameDifferential_comp_symm h he (hp i) (ξ i))
  have h1 : transportSum q ((C.push h he he').path i) ((C.push h he he').weight i)
      (pushForm he e' φ A) = fun y => transportSum q (C.path i) (C.weight i) A (φ.symm y) := by
    funext y
    rw [← C.transportSum_push h he he', φ.apply_symm_apply]
  refine (congrArg (fun g => frameDifferential f g (φ (x i)) (ξ i)) h1).trans ?_
  exact frameDifferential_comp_symm h he (hA i) (ξ i)

variable [IsManifold I ∞ N] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q} {C}

omit [Fintype κ] in
/-- **The images of admissible insertions.** -/
theorem IsAdmissible.push (hC : C.IsAdmissible P) (hP : P'.support = φ '' P.support) :
    (C.push h he he').IsAdmissible P' where
  isOpen_region i := (hC.isOpen_region i).preimage φ.symm.continuous
  isOpen_domain i := (hC.isOpen_domain i).preimage φ.symm.continuous
  domain_subset i := preimage_mono (hC.domain_subset i)
  disjoint_support i := by
    rw [hP, disjoint_left]
    rintro _ hx ⟨x, hx', rfl⟩
    exact disjoint_left.1 (hC.disjoint_support i) (φ.symm_apply_apply x ▸ hx) hx'
  isTransportWeight i :=
    ⟨fun k => ((hC.isTransportWeight i).contMDiff k).comp φ.symm.contMDiff, fun k => by
      refine (tsupport_comp_subset_preimage _ φ.symm.continuous).trans ?_
      exact preimage_mono ((hC.isTransportWeight i).tsupport_subset k)⟩
  point_mem i k {y} hy hk s hs := by
    have h1 := hC.point_mem i k (x := φ.symm y) hy
      (tsupport_comp_subset_preimage _ φ.symm.continuous hk) s hs
    show φ.symm (φ ((C.path i k).point (s, φ.symm y))) ∈ C.region i
    rwa [φ.symm_apply_apply]
  contMDiff_place i := (hC.contMDiff_place i).comp φ.symm.contMDiff

end Insertions

end FurtherProofs.PropertyP
