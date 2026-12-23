/-
A conjugate linear isomorphism of a curve bundle with its dual.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Operations
import Canon.Lemmas.GromovWitten.CurveBundle.Orbibundle
import Canon.Lemmas.GromovWitten.CurveBundle.Section
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The conjugate of a curve bundle

The sesquilinear forms on the fibres of a curve bundle form a curve bundle, which has a section with
positive values.  It gives a conjugate linear map to the dual bundle, which vanishes only at the
zero vectors.

## Main definitions

* `GromovWitten.CurveBundle.forms`: the bundle of sesquilinear forms.

## Main results

* `GromovWitten.CurveBundle.exists_conj_dual`: the map to the dual bundle.
-/

open Set Filter Topology StableMappingClass.Moduli ComplexOrder

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} (V : CurveBundle g n w)

/-- The basis of a fibre given by the frame of a model family. -/
def frameBasis {C : StableNodalCurve g n} (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)
    (a : Fin F.paramDim → ℂ) : Module.Basis ι ℂ (V.fibre (F.curveFamily hN a)) :=
  .ofEquivFun (V.frame F hN a)

/-- The entries of the matrix of a transported form. -/
theorem toMatrix₂_arrowCongr {M M' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
    [Module ℂ M'] (b : M ≃ₗ[ℂ] (ι → ℂ)) (b' : M' ≃ₗ[ℂ] (ι → ℂ)) (f : M ≃ₗ[ℂ] M') (y : Matrix ι ι ℂ)
    (i j : ι) : LinearMap.toMatrix₂ (.ofEquivFun b') (.ofEquivFun b')
      (LinearEquiv.arrowCongr f (LinearEquiv.arrowCongr f (LinearEquiv.refl ℂ ℂ))
        ((LinearMap.toMatrix₂ (.ofEquivFun b) (.ofEquivFun b)).symm y : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ)) i j =
      ∑ k, ∑ l, starRingEnd ℂ ((b.symm.trans (f.trans b')).symm (Pi.single i 1) k) •
        (b.symm.trans (f.trans b')).symm (Pi.single j 1) l • y k l := by
  rw [LinearMap.toMatrix₂_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_apply, Module.Basis.coe_ofEquivFun]
  exact Matrix.toLinearMapₛₗ₂_apply (σ₁ := starRingEnd ℂ) (.ofEquivFun b) (.ofEquivFun b) y
    (f.symm (b'.symm (Pi.single i 1))) (f.symm (b'.symm (Pi.single j 1)))

/-- The bundle of sesquilinear forms. -/
def forms : CurveBundle g n (fun _ : ι × ι => 0) where
  fibre C := V.fibre C →ₗ⋆[ℂ] V.fibre C →ₗ[ℂ] ℂ
  dilate _ _ := LinearMap.id
  map e he := LinearEquiv.arrowCongr (V.map e he) (LinearEquiv.arrowCongr (V.map e he)
    (LinearEquiv.refl ℂ ℂ))
  map_trans e e' he he' B := by
    have h : ∀ v, (V.map (biholTrans e e') (he.trans he')).symm v =
        (V.map e he).symm ((V.map e' he').symm v) := fun v => by
      rw [LinearEquiv.symm_apply_eq, V.map_trans e e' he he', LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    ext v v'
    simp only [LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, h]
  map_dilate _ _ _ _ := rfl
  domain := V.domain
  isOpen_domain := V.isOpen_domain
  zero_mem_domain := V.zero_mem_domain
  frame F hN a := (LinearMap.toMatrix₂ (V.frameBasis F hN a) (V.frameBasis F hN a)).trans
    (LinearEquiv.curry ℂ ℂ ι ι).symm
  frame_dilate F hN a t B i := by rw [pow_zero, one_mul]; rfl
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hlim y := by
    have hinv := tendsto_symm_apply
      (A := fun k => (V.frame F hN (p k)).symm.trans ((V.map (e k) (he k)).trans
        (V.frame F' hN' (p' k))))
      (B := (V.frame F hN a).symm.trans ((V.map γ hγ).trans (V.frame F' hN' a')))
      (V.tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hlim)
    refine tendsto_pi_nhds.2 fun i => ?_
    have h1 := fun b b' (f : V.fibre (F.curveFamily hN b) ≃ₗ[ℂ] V.fibre (F'.curveFamily hN' b')) =>
      toMatrix₂_arrowCongr (V.frame F hN b) (V.frame F' hN' b') f (fun i j => y (i, j)) i.1 i.2
    refine Tendsto.congr (fun k => (h1 _ _ (V.map (e k) (he k))).symm) ?_
    refine Eq.subst (motive := fun z => Tendsto _ atTop (𝓝 z)) (h1 _ _ (V.map γ hγ)).symm ?_
    have h2 := fun i : ι => tendsto_pi_nhds.1 (hinv (Pi.single i 1))
    exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
      ((Complex.continuous_conj.tendsto _).comp (h2 i.1 k)).smul ((h2 i.2 l).smul_const _)

/-- The positive definite Hermitian forms for which the action of a scalar has the action of its
conjugate as adjoint. -/
def positiveForms (C : StableNodalCurve g n) : Set (V.forms.fibre C) :=
  {B : V.fibre C →ₗ⋆[ℂ] V.fibre C →ₗ[ℂ] ℂ | (∀ v ≠ 0, 0 < B v v) ∧
    ∀ t v v', B (V.dilate C t v) v' = B v (V.dilate C (starRingEnd ℂ t) v')}

/-- These forms are convex. -/
theorem convex_positiveForms (C : StableNodalCurve g n) : Convex ℝ (V.positiveForms C) := by
  rintro B ⟨h₁, h₂⟩ B' ⟨h₁', h₂'⟩ a b ha hb hab
  exact ⟨fun v hv => convex_Ioi (0 : ℂ) (h₁ v hv) (h₁' v hv) ha hb hab,
    fun t v v' => congrArg₂ (fun x y => a • x + b • y) (h₂ t v v') (h₂' t v v')⟩

/-- The standard form in the coordinates of a frame. -/
def standardForm {C : StableNodalCurve g n} (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)
    (a : Fin F.paramDim → ℂ) :
    V.fibre (F.curveFamily hN a) →ₗ⋆[ℂ] V.fibre (F.curveFamily hN a) →ₗ[ℂ] ℂ :=
  Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) (V.frameBasis F hN a) (V.frameBasis F hN a) 1

theorem standardForm_apply {C : StableNodalCurve g n} (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) (a : Fin F.paramDim → ℂ)
    (v v' : V.fibre (F.curveFamily hN a)) : V.standardForm F hN a v v' =
      ∑ i, starRingEnd ℂ (V.frame F hN a v i) * V.frame F hN a v' i := by
  refine (Matrix.toLinearMapₛₗ₂_apply (σ₁ := starRingEnd ℂ) (V.frameBasis F hN a)
    (V.frameBasis F hN a) 1 v v').trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne' hj, smul_zero, smul_zero])
    fun h => absurd (Finset.mem_univ i) h, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one]
  rfl

/-- There is a section of positive forms. -/
theorem exists_positive_section :
    ∃ s : ∀ C, V.forms.fibre C, V.forms.IsSectionOn univ s ∧ ∀ C, s C ∈ V.positiveForms C := by
  refine exists_section V.convex_positiveForms (fun {C C'} e he B hB => ⟨fun v hv => ?_,
    fun t v v' => ?_⟩) fun {C} F hN => ?_
  · exact hB.1 _ ((V.map e he).symm.map_ne_zero_iff.2 hv)
  · have h : ∀ (t : ℂ) v, (V.map e he).symm (V.dilate C' t v) =
        V.dilate C t ((V.map e he).symm v) := fun t v => by
      rw [LinearEquiv.symm_apply_eq, V.map_dilate, LinearEquiv.apply_symm_apply]
    have h1 := hB.2 t ((V.map e he).symm v) ((V.map e he).symm v')
    rw [← h, ← h] at h1
    exact h1
  · refine ⟨univ, Filter.univ_mem, V.standardForm F hN, ?_, fun a _ => ⟨fun v hv => ?_,
      fun t v v' => ?_⟩⟩
    · refine (continuousOn_const (c := fun p => (1 : Matrix ι ι ℂ) p.1 p.2)).congr fun a _ => ?_
      exact congrArg (LinearEquiv.curry ℂ ℂ ι ι).symm (LinearEquiv.apply_symm_apply _ _)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 ((V.frame F hN a).map_ne_zero_iff.2 hv)
      rw [standardForm_apply]
      exact Finset.sum_pos' (fun _ _ => star_mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, star_mul_self_pos (.of_ne_zero hi)⟩
    · rw [standardForm_apply, standardForm_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [V.frame_dilate, V.frame_dilate, map_mul, map_pow]
      ring

/-- **The conjugate of a curve bundle is its dual**: there is a conjugate linear map to the dual
bundle which vanishes only at the zero vectors. -/
theorem exists_conj_dual : ∃ c : C(V.Total, V.dual.Total), (∀ x, (c x).proj = x.proj) ∧
    (∀ (t : ℂ) x, c (t • x) = starRingEnd ℂ t • c x) ∧
      ∀ x, c x = V.dual.zeroSection x.proj → x = V.zeroSection x.proj := by
  obtain ⟨s, hs, hsA⟩ := V.exists_positive_section
  let B : ∀ C, V.fibre C →ₗ⋆[ℂ] V.fibre C →ₗ[ℂ] ℂ := s
  let f : ∀ C, V.fibre C → V.dual.fibre C := fun C v => B C v
  have hf : ∀ (C C') (e) (he : IsNodalIso C C' e) (v),
      f C' (V.map e he v) = V.dual.map e he (f C v) := fun C C' e he v => by
    refine LinearMap.ext fun v' => ?_
    have h : B C' (V.map e he v) v' = B C ((V.map e he).symm (V.map e he v))
        ((V.map e he).symm v') := congrArg (fun B : V.fibre C' →ₗ⋆[ℂ] V.fibre C' →ₗ[ℂ] ℂ =>
      B (V.map e he v) v') (hs.map_eq e he (mem_univ _)).symm
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  refine ⟨⟨Total.map f hf, Total.continuous_map (fun _ _ => Subset.rfl) fun {C} F hN => ?_⟩,
    Total.proj_map (hf := hf), fun t x => ?_, fun x hx => ?_⟩
  · have h : ∀ a y i, V.dual.frame F hN a (f _ ((V.frame F hN a).symm y)) i =
        ∑ k, starRingEnd ℂ (y k) * V.forms.frame F hN a (s _) (k, i) := fun a y i => by
      have h1 : ∑ k, y k • V.frameBasis F hN a k = (V.frame F hN a).symm y := by
        have h2 := (V.frameBasis F hN a).sum_equivFun ((V.frame F hN a).symm y)
        simpa [frameBasis] using h2
      change B _ ((V.frame F hN a).symm y) (V.frameBasis F hN a i) = _
      rw [← h1, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearMap.map_smulₛₗ]
      exact congrArg (starRingEnd ℂ (y k) * ·) (LinearMap.toMatrix₂_apply _ _ (B _) k i).symm
    refine continuousOn_pi.2 fun i => ContinuousOn.congr ?_ fun q _ => h q.1 q.2 i
    refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ ?_
    · fun_prop
    · exact fun q hq => (((continuous_apply (k, i)).continuousAt.comp
        (hs.continuousAt F hN q.1 hq.1 (mem_univ _))).comp continuousAt_fst).continuousWithinAt
  · obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    exact congrArg Total.mk (LinearMap.ext fun v' => (hsA C).2 t v v')
  · obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    obtain ⟨e, he, h⟩ := Total.mk_eq_mk_iff.1 hx
    by_contra hv
    have h0 : f C v = 0 := (V.dual.map e he).map_eq_zero_iff.1 h
    refine ((hsA C).1 v fun h => hv (congrArg Total.mk h)).ne' ?_
    exact congrArg (fun φ : Module.Dual ℂ (V.fibre C) => φ v) h0

end GromovWitten.CurveBundle
