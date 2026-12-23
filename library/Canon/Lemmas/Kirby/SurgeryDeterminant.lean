/-
The vanishing of the determinant of the linking matrix is an invariant of the result of surgery.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.TraceUnique
import Canon.Lemmas.Kirby.TubeTrace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Surgery on framed links with singular linking matrix

The manifold obtained by surgery on a framed link of the 3-sphere has a homomorphism of its
fundamental group onto an infinite cyclic group exactly when the linking matrix of the link has
determinant zero: the values of such a homomorphism on the meridians are the integral vectors in
the kernel of the matrix.  In particular a manifold is never obtained both from a link with
singular linking matrix and from one with invertible linking matrix.

## Main results

* `Manifold3.IsSurgeryMap.det_linkingMatrix_eq_zero_iff`: for a surgery given by a map.
* `Kirby.IsSurgery.det_linkingMatrix_eq_zero_iff_exists_monoidHom`: for surgery on a framed link.
* `Kirby.IsSurgery.det_linkingMatrix_eq_zero_iff`: two framed links with homeomorphic results of
  surgery have linking matrices that are both singular or both not.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric AlgebraicTopology FundamentalGroup

universe u

namespace Manifold3

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The fundamental group of the result of a surgery has a non-trivial homomorphism to the
integers exactly when the linking matrix is singular. -/
theorem IsSurgeryMap.det_linkingMatrix_eq_zero_iff
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) (x : M) :
    (L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).det = 0 ↔
      ∃ ψ : FundamentalGroup M x →* Multiplicative ℤ, ψ ≠ 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T) :
    PathConnectedSpace L.complement)
  have := hφ.1
  have hM : PathConnectedSpace M := hφ.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨-, -, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := id hφ
  let f : C(L.complement, M) := ⟨fun y => φ y, he.continuous⟩
  choose ℓ hℓ hℓ' using fun i => T.exists_meridianCurve i
  let y₀ : L.complement := Classical.arbitrary _
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  let g : Fin n → FundamentalGroup M (f y₀) := fun i => FundamentalGroup.map f y₀
    (fundamentalGroupMulEquivOfPath (P i)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0))))
  have heval : ∀ (c : singularCohomologyB ℤ M ℤ 1) (i : Fin n),
      singularCohomologyB.evalLoop ℤ ℤ (circleLoop (f.comp (ℓ i))) c =
        singularCohomologyOneEquivHom ℤ M ℤ (f y₀) c (Additive.ofMul (g i)) := fun c i =>
    evalLoop_circleLoop_eq_of_representsLoop c
      (((representsLoop_mulEquivOfPath_iff (P i)).2
        (representsLoop_fromPath _ (ℓ i) (hℓ' i))).map f)
  constructor
  · intro h0
    obtain ⟨β, hβ0, hβ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨c, hc⟩ := hφ.exists_class_of_sum_linkingMatrix_eq_zero β fun j => by
      simpa [Matrix.mulVec, dotProduct] using congrFun hβ j
    let E := singularCohomologyOneEquivHom ℤ M ℤ x c
    refine ⟨AddMonoidHom.toMultiplicativeRight E, fun h1 => hβ0 (funext fun i => ?_)⟩
    let p : Path (f y₀) x := PathConnectedSpace.somePath _ _
    have hi := hc i (f.comp (ℓ i)) fun z => congrArg φ (hℓ i z)
    rw [evalLoop_circleLoop_eq_of_representsLoop (x₀ := x) c
      ((representsLoop_mulEquivOfPath_iff p).2 (((representsLoop_mulEquivOfPath_iff (P i)).2
        (representsLoop_fromPath _ (ℓ i) (hℓ' i))).map f))] at hi
    rw [← hi, Pi.zero_apply]
    exact DFunLike.congr_fun h1 (fundamentalGroupMulEquivOfPath p (g i))
  · rintro ⟨ψ, hψ⟩
    by_contra hne
    let p : Path (f y₀) x := PathConnectedSpace.somePath _ _
    let ψ₀ : FundamentalGroup M (f y₀) →* Multiplicative ℤ :=
      ψ.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom
    let c : singularCohomologyB ℤ M ℤ 1 :=
      (singularCohomologyOneEquivHom ℤ M ℤ (f y₀)).symm (MonoidHom.toAdditiveLeft ψ₀)
    have hval : ∀ i, singularCohomologyB.evalLoop ℤ ℤ (circleLoop (f.comp (ℓ i))) c =
        Multiplicative.toAdd (ψ₀ (g i)) := by
      intro i
      rw [heval]
      erw [LinearEquiv.apply_symm_apply]
      rfl
    have hzero : (fun i => Multiplicative.toAdd (ψ₀ (g i))) = (0 : Fin n → ℤ) := by
      refine Matrix.eq_zero_of_mulVec_eq_zero hne (funext fun j => ?_)
      refine (Finset.sum_congr rfl fun i _ => (smul_eq_mul _ _).symm).trans
        (hφ.sum_linkingMatrix_zsmul_eq_zero c _ (fun i μ hμ => ?_) j)
      rw [show μ = f.comp (ℓ i) from ContinuousMap.ext fun z =>
        (hμ z).trans (congrArg φ (hℓ i z)).symm]
      exact hval i
    refine hψ (MonoidHom.ext fun a => ?_)
    obtain ⟨b, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective a
    obtain ⟨y, rfl⟩ := SurgeryData.map_surjective_of_pathConnectedSpace he.isEmbedding hhs
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue y₀ b
    exact T.eq_one_of_forall_torusLoop (ψ₀.comp (FundamentalGroup.map f y₀)) P
      (fun i => toAdd_eq_zero.1 (congrFun hzero i)) y

end Manifold3

namespace Kirby

variable {n n' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o' : Manifold.Orientation I' M'}

/-- The fundamental group of a result of surgery on a framed link has a non-trivial homomorphism
to the integers exactly when the linking matrix is singular. -/
theorem IsSurgery.det_linkingMatrix_eq_zero_iff_exists_monoidHom (h : IsSurgery L M o) (x : M) :
    (L.toLink.linkingMatrix L.framing).det = 0 ↔
      ∃ ψ : FundamentalGroup M x →* Multiplicative ℤ, ψ ≠ 1 := by
  obtain ⟨-, T', hT', e, -⟩ := h
  obtain ⟨T, hT, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨r, s, hdet⟩ := Manifold3.exists_det_eq_one_of_isCoprime
    (p := fun _ : Fin n => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨oN, hs⟩ :=
    Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT hdet
  obtain ⟨eN, -⟩ := Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ T 0 1 oN).1 hs
  obtain ⟨e'⟩ := Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T' T
    fun i => (hT' i).trans (hf i).symm
  let Φ : M ≃ₜ (Manifold3.surgeryRegluing T _ _ r s hdet).Space := (e.trans e').trans eN.symm
  let ι : FundamentalGroup M x ≃* FundamentalGroup _ (Φ x) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective Φ x)
  rw [show L.framing = fun i => (T.corePair i).sphereLinkingNumber 0 1 from
    funext fun i => (hf i).symm, hφ.det_linkingMatrix_eq_zero_iff (Φ x)]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp ι.toMonoidHom, fun h1 => hψ (MonoidHom.ext fun a => ?_)⟩
    obtain ⟨b, rfl⟩ := ι.surjective a
    exact DFunLike.congr_fun h1 b
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp ι.symm.toMonoidHom, fun h1 => hψ (MonoidHom.ext fun a => ?_)⟩
    simpa using DFunLike.congr_fun h1 (ι a)

/-- Two framed links with homeomorphic results of surgery have linking matrices that are both
singular or both invertible over the rationals. -/
theorem IsSurgery.det_linkingMatrix_eq_zero_iff (h : IsSurgery L M o) (h' : IsSurgery L' M' o')
    (e : M ≃ₜ M') :
    (L.toLink.linkingMatrix L.framing).det = 0 ↔
      (L'.toLink.linkingMatrix L'.framing).det = 0 := by
  obtain ⟨x⟩ := h.nonempty
  let ι : FundamentalGroup M x ≃* FundamentalGroup M' (e x) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)
  rw [h.det_linkingMatrix_eq_zero_iff_exists_monoidHom x,
    h'.det_linkingMatrix_eq_zero_iff_exists_monoidHom (e x)]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp ι.symm.toMonoidHom, fun h1 => hψ (MonoidHom.ext fun a => ?_)⟩
    simpa using DFunLike.congr_fun h1 (ι a)
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp ι.toMonoidHom, fun h1 => hψ (MonoidHom.ext fun a => ?_)⟩
    obtain ⟨b, rfl⟩ := ι.surjective a
    exact DFunLike.congr_fun h1 b

end Kirby

end
