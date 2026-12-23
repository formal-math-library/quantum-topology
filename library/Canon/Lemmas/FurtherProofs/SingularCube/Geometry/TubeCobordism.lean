/-
Surfaces in space-time that moving curves sweep out, with the orientation of complex curves.
-/
import Canon.InstantonFloer.ResolutionCube
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.ComplexCurve
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeSpace
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SaddleChart

/-!
# Cobordisms that are complex curves

Curves of a system of tubes that move from one link to another one sweep out a cobordism in
space-time, which is a complex curve for the complex structure of the system.

## Main results

* `TubeSystem.isOrientedAsComplexCurve`: the orientation as a complex curve in `ℝ × S³`.
* `TubeSystem.exists_linkCobordism`: the cobordism of moving curves.
-/

open Set Filter Topology SingularInstanton Matrix Metric
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube.TubeSystem

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {T : TubeSystem ι κ} {τ : ℝ → ι → ℝ}

/-- A surface that is a complex curve in space-time is one in `ℝ × S³`. -/
theorem isOrientedAsComplexCurve {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {cof : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    (hC : ∀ p ∈ C, ‖p.1‖ < T.radius + 1) (h : ∀ V ψ, Knot.IsPositiveChart C cof V ψ → ∀ q ∈ V,
      ∃ r s : ℝ, 0 < s ∧
        T.spaceComplex (τ (ψ q).2) (ψ q).1 (fderiv ℝ ψ q (1, 0)) = fderiv ℝ ψ q (r, s)) :
    IsOrientedAsComplexCurve C cof fun t => T.complex (τ t) := by
  intro V ψ hψ q hq
  obtain ⟨r, s, hs, h1⟩ := h V ψ hψ q hq
  obtain ⟨U, -, hU⟩ := hψ.2.2.2.1 V subset_rfl hψ.1
  have hp := hC (ψ q) (hU.subset (mem_image_of_mem ψ hq)).1
  set S := sphereFrame (T.radius + 1) (toQuaternion (Knot.stereoInv (ψ q).1)) with hS
  have hS0 : IsUnit S.det := isUnit_iff_ne_zero.2 (det_sphereFrame_pos _ _).ne'
  have hd : HasFDerivAt ψ (fderiv ℝ ψ q) q :=
    ((hψ.2.1.contDiffAt (hψ.1.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  -- the velocities in the sphere
  have key (e : ℝ × ℝ) : fderiv ℝ (fun b => ((ψ b).2, toQuaternion (Knot.stereoInv (ψ b).1),
      (0 : ℂ))) q e = liftVector (toQuaternion (Knot.stereoInv (ψ q).1))
        ((productGram S⁻¹).mulVec (timeFirst (fderiv ℝ ψ q e))) 0 := by
    have h2 : HasFDerivAt (fun y => toQuaternion (Knot.stereoInv y))
        (fderiv ℝ (fun y => toQuaternion (Knot.stereoInv y)) (ψ q).1) (ψ q).1 :=
      ((Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.differentiable _).comp _
        (Knot.contDiff_coe_stereoInv.differentiable (by simp) _)).hasFDerivAt
    refine (DFunLike.congr_fun (hd.snd.prodMk ((h2.comp q hd.fst).prodMk
      (hasFDerivAt_const (0 : ℂ) q))).fderiv e).trans ?_
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · rw [liftVector, productGram_mulVec]
      rfl
    · refine (fderiv_stereoInv hp _).trans ?_
      simp only [liftVector, productGram_mulVec, cons_val_succ]
      rfl
  refine ⟨(productGram S⁻¹).mulVec (timeFirst (fderiv ℝ ψ q (1, 0))), r, s, hs, key _, ?_⟩
  have h2 : productGram S⁻¹ * T.spaceMatrix (τ (ψ q).2) (ψ q).1 =
      T.complex (τ (ψ q).2) (toQuaternion (Knot.stereoInv (ψ q).1)) * productGram S⁻¹ := by
    rw [spaceMatrix, ← hS, Matrix.mul_assoc (productGram S), ← Matrix.mul_assoc, ← productGram_mul,
      nonsing_inv_mul _ hS0, productGram_one, Matrix.one_mul]
  refine (key _).trans ?_
  rw [← h1, timeFirst_spaceComplex, mulVec_mulVec, mulVec_mulVec, h2]

omit [Fintype κ] in
/-- The derivative of the complex equation of a curve in space-time. -/
private theorem fderiv_zeta_swap (hτ : T.IsMotion τ) (j : κ)
    (q v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (T.curve j).zeta (τ q.2) q.1) q v =
      (T.curve j).zetaDeriv (τ q.2) q.1 v.2 v.1 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (T.curve j).zeta (τ q.1) q.2 :=
    (T.contDiff_zeta j).comp ((hτ.1.comp contDiff_fst).prodMk contDiff_snd)
  have h0 := hasFDerivAt_snd (𝕜 := ℝ) (p := q) |>.prodMk hasFDerivAt_fst
  have h2 := HasFDerivAt.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
    (T.curve j).zeta (τ q.1) q.2) q (h1.differentiable (by simp) (q.2, q.1)).hasFDerivAt h0
  exact (DFunLike.congr_fun h2.fderiv v).trans (fderiv_zeta hτ j q.2 q.1 v.1 v.2)

/-- Near a curve the derivative of its complex equation in space-time is onto. -/
private theorem surjective_zetaDeriv {j : κ} {σ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : (T.curve j).zeta σ p = 0) (z : ℂ) :
    ∃ v : EuclideanSpace ℝ (Fin 3) × ℝ, (T.curve j).zetaDeriv σ p v.2 v.1 = z := by
  have hp : T.chart (toQuaternion (Knot.stereoInv p)) = p :=
    chart_stereoInv (j := j) (τ := σ) (by simpa [h] using T.size_pos)
  obtain ⟨c, hc⟩ := surjective_zetaForm (T := T) (j := j) (τ := σ)
    (x := toQuaternion (Knot.stereoInv p)) (by simpa [hp, h] using T.size_pos.le) z
  rw [zetaForm, hp] at hc
  exact ⟨(_, _), hc⟩

/-- The tangent plane of a regular level is that of its parametrisation. -/
private theorem exists_fderiv_eq {F : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ}
    {ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {a : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ a)
    (hF : DifferentiableAt ℝ F (ψ a)) (h0 : ∀ᶠ q in 𝓝 a, F (ψ q) = 0)
    (hi : Function.Injective (fderiv ℝ ψ a)) (hs : Function.Surjective (fderiv ℝ F (ψ a)))
    {v : EuclideanSpace ℝ (Fin 3) × ℝ} (hv : fderiv ℝ F (ψ a) v = 0) :
    ∃ b, v = fderiv ℝ ψ a b := by
  have h1 := (hF.hasFDerivAt.comp a hψ.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) a).congr_of_eventuallyEq h0)
  have h2 : LinearMap.range (fderiv ℝ ψ a).toLinearMap ≤
      LinearMap.ker (fderiv ℝ F (ψ a)).toLinearMap := by
    rintro _ ⟨b, rfl⟩
    exact DFunLike.congr_fun h1 b
  have h3 := LinearMap.finrank_range_of_inj (f := (fderiv ℝ ψ a).toLinearMap) hi
  have h4 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F (ψ a)).toLinearMap
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Complex.finrank_real_complex] at h4
  have h5 := Submodule.eq_of_le_of_finrank_eq h2 (by
    rw [h3]
    simp at h4 ⊢
    omega)
  obtain ⟨b, hb⟩ := h5.ge hv
  exact ⟨b, hb.symm⟩

/-- **The cobordism that moving curves sweep out**, as a complex curve. -/
theorem exists_linkCobordism (hτ : T.IsMotion τ) (j : κ) {m m' : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
    {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hC : ∀ p t, (p, t) ∈ C ↔ (T.curve j).zeta (τ t) p = 0)
    (hcpt : IsCompact (C ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hL : ∀ t < ε, ∀ x, (x, t) ∈ C ↔ x ∈ L.carrier)
    (hM : ∀ t > 1 - ε, ∀ x, (x, t) ∈ C ↔ x ∈ M.carrier)
    (hdL : ∀ t < ε, ∀ k s, ∃ a > (0 : ℝ),
      T.spaceComplex (τ t) (L k s) (0, 1) = (a • deriv (L k) s, 0))
    (hdM : ∀ t > 1 - ε, ∀ k s, ∃ a > (0 : ℝ),
      T.spaceComplex (τ t) (M k s) (0, 1) = (a • deriv (M k) s, 0)) :
    ∃ S : Knot.LinkCobordism L.reverse M.reverse, S.carrier = C ∧
      IsOrientedAsComplexCurve C S.coframe fun t => T.complex (τ t) := by
  let F (q : EuclideanSpace ℝ (Fin 3) × ℝ) : ℂ := (T.curve j).zeta (τ q.2) q.1
  have hF : ContDiff ℝ ∞ F :=
    (T.contDiff_zeta j).comp ((hτ.1.comp contDiff_snd).prodMk contDiff_fst)
  have hCF : {q | F q = 0} = C := by
    ext q
    exact (hC q.1 q.2).symm
  have hs (q : EuclideanSpace ℝ (Fin 3) × ℝ) (hq : F q = 0) :
      Function.Surjective (fderiv ℝ F q) := fun z => by
    obtain ⟨v, hv⟩ := surjective_zetaDeriv hq z
    exact ⟨v, (fderiv_zeta_swap hτ j q v).trans hv⟩
  obtain ⟨S, hS, h⟩ := exists_linkCobordism_of_complex
    (J := fun q => T.spaceComplex (τ q.2) q.1) (continuous_spaceComplex hτ.1.continuous)
    (fun q v => spaceComplex_spaceComplex _ _ v) (fun q hq => by
      obtain ⟨V, ψ, hV, hqV, hψ, hi, hU, hd⟩ := exists_param_of_surjective hF hs
        (show F q = 0 from (hC q.1 q.2).1 hq)
      rw [hCF] at hU
      refine ⟨V, ψ, hV, hqV, hψ, hi, hU, fun a ha => ⟨hd a ha, fun b => ?_⟩⟩
      obtain ⟨U, -, hU'⟩ := hU V subset_rfl hV
      have h0 (c : ℝ × ℝ) (hc : c ∈ V) : F (ψ c) = 0 :=
        hCF.ge (hU'.subset (mem_image_of_mem ψ hc)).1
      have h1 : DifferentiableAt ℝ ψ a :=
        (hψ.contDiffAt (hV.mem_nhds ha)).differentiableAt (by simp)
      have h2 := hF.differentiable (by simp) (ψ a)
      have h3 : ∀ᶠ c in 𝓝 a, F (ψ c) = 0 := (hV.eventually_mem ha).mono h0
      refine exists_fderiv_eq h1 h2 h3 (hd a ha) (hs _ (h0 a ha)) ?_
      have h4 := (h2.hasFDerivAt.comp a h1.hasFDerivAt).unique
        ((hasFDerivAt_const (0 : ℂ) a).congr_of_eventuallyEq h3)
      have h5 : (T.curve j).zetaDeriv (τ (ψ a).2) (ψ a).1 (fderiv ℝ ψ a b).2 (fderiv ℝ ψ a b).1 =
          0 := (fderiv_zeta_swap hτ j _ _).symm.trans (DFunLike.congr_fun h4 b)
      have h6 : (T.curve j).zeta (τ (ψ a).2) (ψ a).1 = 0 := h0 a ha
      rw [fderiv_zeta_swap hτ, zetaDeriv_spaceComplex (by simpa [h6] using T.size_pos.le), h5,
        mul_zero]) hcpt hε hε2 hL hM hdL hdM
  refine ⟨S, hS, isOrientedAsComplexCurve (fun p hp => ?_) h⟩
  by_contra h1
  have h2 := (T.far p.1 (by linarith)).2 j (τ p.2)
  rw [(hC p.1 p.2).1 hp, norm_zero, zero_pow two_ne_zero] at h2
  exact h2.not_gt T.size_pos

end FurtherProofs.SingularCube.TubeSystem
