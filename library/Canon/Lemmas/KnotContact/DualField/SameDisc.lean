/-
Discs of one class have the same intersection number with the rays of a field.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.Manifold.IntersectionStability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Intersection numbers of discs with rays

Two discs that are the same up to an automorphism of the domain and a translation in the
symplectisation differ, in coordinates of the open half plane, by positive affine changes of
coordinates.  These keep transversality to the rays of a field and the intersection number with
them.

## Main results

* `KnotContact.intersectionNumber_affine`: intersection numbers after affine changes of coordinates.
* `KnotContact.ConeDisc.contDiff_interior`: discs are smooth on the open half plane.
* `KnotContact.ConeDisc.IsSame.transverse_rays`,
  `KnotContact.ConeDisc.IsSame.intersectionNumber_rays`: the discs of a class.
-/

open Function Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace KnotContact

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {f f' : EA → EN} {g g' : EB → EN} {A : EA ≃L[ℝ] EA} {B : EB ≃L[ℝ] EB} {C : EN ≃L[ℝ] EN}
  {a₀ : EA} {b₀ : EB}

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EN] in
/-- The sum of the differentials in other coordinates. -/
theorem sumDeriv_affine (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : ∀ a, f' a = C (f (A a + a₀))) (hg' : ∀ b, g' b = C (g (B b + b₀))) (a : EA) (b : EB)
    (w : EA × EB) :
    sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f' g' a b w =
      C (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f g (A a + a₀) (B b + b₀) (A w.1, B w.2)) := by
  have h1 := C.hasFDerivAt.comp a ((hf (A a + a₀)).hasFDerivAt.comp a (A.hasFDerivAt.add_const a₀))
  have h2 := C.hasFDerivAt.comp b ((hg (B b + b₀)).hasFDerivAt.comp b (B.hasFDerivAt.add_const b₀))
  rw [sumDeriv_model (hf _).hasFDerivAt (hg _).hasFDerivAt, funext hf', funext hg']
  exact (LinearMap.congr_fun (sumDeriv_model h1 h2) w).trans (map_add C _ _).symm

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EN] in
/-- **Affine changes of coordinates keep transversality.** -/
theorem transverse_affine (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : ∀ a, f' a = C (f (A a + a₀))) (hg' : ∀ b, g' b = C (g (B b + b₀)))
    (h : Transverse 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f g) :
    Transverse 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f' g' := by
  intro a b hab
  have h1 := h (A a + a₀) (B b + b₀) (C.injective (by rw [← hf', ← hg', hab]))
  have h2 : ⇑(sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f' g' a b) = C ∘
      sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f g (A a + a₀) (B b + b₀) ∘ Prod.map A B :=
    funext fun w => sumDeriv_affine hf hg hf' hg' a b w
  rw [h2]
  exact C.surjective.comp (h1.comp (A.surjective.prodMap B.surjective))

omit [FiniteDimensional ℝ EA] in
/-- A linear map of positive determinant keeps the orientations. -/
theorem orientation_map_eq [FiniteDimensional ℝ EA] (hA : 0 < LinearMap.det (A : EA →ₗ[ℝ] EA))
    (o : _root_.Orientation ℝ EA (Fin (finrank ℝ EA))) :
    _root_.Orientation.map (Fin (finrank ℝ EA)) A.toLinearEquiv o = o :=
  (_root_.Orientation.map_eq_iff_det_pos o A.toLinearEquiv (by simp)).2 hA

/-- **Positive affine changes of coordinates keep intersection numbers.** -/
theorem intersectionNumber_affine (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : ∀ a, f' a = C (f (A a + a₀))) (hg' : ∀ b, g' b = C (g (B b + b₀)))
    (hA : 0 < LinearMap.det (A : EA →ₗ[ℝ] EA)) (hB : 0 < LinearMap.det (B : EB →ₗ[ℝ] EB))
    (hC : 0 < LinearMap.det (C : EN →ₗ[ℝ] EN)) (oA : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
    (oB : _root_.Orientation ℝ EB (Fin (finrank ℝ EB)))
    (oN : _root_.Orientation ℝ EN (Fin (finrank ℝ EN))) :
    intersectionNumber (Orientation.ofModel 𝓘(ℝ, EA) oA) (Orientation.ofModel 𝓘(ℝ, EB) oB)
        (Orientation.ofModel 𝓘(ℝ, EN) oN) f' g' =
      intersectionNumber (Orientation.ofModel 𝓘(ℝ, EA) oA) (Orientation.ofModel 𝓘(ℝ, EB) oB)
        (Orientation.ofModel 𝓘(ℝ, EN) oN) f g := by
  classical
  let e : EA × EB ≃ EA × EB := (A.toEquiv.trans (Equiv.addRight a₀)).prodCongr
    (B.toEquiv.trans (Equiv.addRight b₀))
  refine (finsum_congr fun p => ?_).trans (finsum_comp_equiv e)
  obtain ⟨a, b⟩ := p
  change intersectionSign _ _ _ f' g' a b = intersectionSign _ _ _ f g (A a + a₀) (B b + b₀)
  have hiff : f' a = g' b ↔ f (A a + a₀) = g (B b + b₀) := by rw [hf', hg', C.injective.eq_iff]
  by_cases hab : f' a = g' b
  swap
  · rw [intersectionSign_of_ne hab, intersectionSign_of_ne (hiff.not.1 hab)]
  have hs := sumDeriv_affine hf hg hf' hg' a b
  by_cases hb : Bijective (sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f g (A a + a₀) (B b + b₀))
  swap
  · rw [intersectionSign_of_not_bijective hb, intersectionSign_of_not_bijective]
    refine fun h => hb ?_
    have h2 : ⇑(sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f g (A a + a₀) (B b + b₀)) = C.symm ∘
        sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) f' g' a b ∘ Prod.map A.symm B.symm :=
      funext fun w => by simp [hs]
    rw [h2]
    exact C.symm.bijective.comp (h.comp (A.symm.bijective.prodMap B.symm.bijective))
  have key := (intersectionSign_eq_of_frames (oA := Orientation.ofModel 𝓘(ℝ, EA) oA)
    (oB := Orientation.ofModel 𝓘(ℝ, EB) oB) (oN := Orientation.ofModel 𝓘(ℝ, EN) oN) hab hb
    A.toLinearEquiv B.toLinearEquiv C.symm.toLinearEquiv fun w => by simp [hs]).2
  have h1 : _root_.Orientation.map (Fin (finrank ℝ EN)) C.symm.toLinearEquiv oN = oN := by
    conv_lhs => rw [← orientation_map_eq hC oN]
    exact (_root_.Orientation.map _ C.toLinearEquiv).symm_apply_apply oN
  rw [key, intersectionSign, dif_pos ⟨hiff.1 hab, hb⟩]
  refine if_congr ?_ rfl rfl
  change _root_.Orientation.congr _ (_root_.Orientation.prod
      (_root_.Orientation.map (Fin (finrank ℝ EA)) A.toLinearEquiv oA)
      (_root_.Orientation.map (Fin (finrank ℝ EB)) B.toLinearEquiv oB)) =
    _root_.Orientation.map (Fin (finrank ℝ EN)) C.symm.toLinearEquiv oN ↔ _
  rw [orientation_map_eq hA, orientation_map_eq hB, h1]
  rfl

/-- The first of two coordinates multiplied by `a` and the second by `c`. -/
def scaling (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : (V × W) ≃L[ℝ] V × W :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha.ne')).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne'))

theorem det_scaling_pos (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < LinearMap.det (scaling V W ha hc : (V × W) →ₗ[ℝ] V × W) := by
  have h : (scaling V W ha hc : (V × W) →ₗ[ℝ] V × W) =
      (a • LinearMap.id (M := V)).prodMap (c • LinearMap.id (M := W)) := rfl
  rw [h, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_id]
  positivity

/-- The rays of a smooth field. -/
theorem contDiff_rays {w : Space → Space} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ fun b : ℝ × Space => ((b.2, Real.exp b.1 • w b.2) : Phase) :=
  contDiff_snd.prodMk (((Real.contDiff_exp (n := ∞)).comp contDiff_fst).smul
    (hw.comp contDiff_snd))

namespace ConeDisc

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {D D' : ConeDisc K J}

/-- A disc is smooth on the open half plane. -/
theorem contDiff_interior (D : ConeDisc K J) :
    ContDiff ℝ ∞ fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩ := by
  have h1 : ContDiff ℝ ∞ fun a : ℝ × ℝ => (⟨a.1, Real.exp a.2⟩ : ℂ) := by
    have : ContDiff ℝ ∞ fun a : ℝ × ℝ => (a.1, Real.exp a.2) :=
      contDiff_fst.prodMk ((Real.contDiff_exp (n := ∞)).comp contDiff_snd)
    exact Complex.equivRealProdCLM.symm.contDiff.comp this
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsub : {z : ℂ | 0 < z.im} ⊆ puncturedHalf D.puncture := fun z hz =>
    ⟨le_of_lt hz, fun i h => by simp [h] at hz⟩
  rw [← contDiffOn_univ]
  exact (D.contDiffOn.mono hsub).comp h1.contDiffOn fun a _ => Real.exp_pos a.2

/-- Two discs of one class in coordinates of the open half plane. -/
theorem IsSame.exists_coordinates (h : D.IsSame D') :
    ∃ (a b c : ℝ) (ha : 0 < a) (hc : 0 < c), ∀ x : ℝ × ℝ,
      D'.toFun ⟨x.1, Real.exp x.2⟩ = scaling Space Space one_pos hc
        (D.toFun ⟨(scaling ℝ ℝ ha one_pos x + (b, Real.log a)).1,
          Real.exp (scaling ℝ ℝ ha one_pos x + (b, Real.log a)).2⟩) := by
  obtain ⟨a, ha, b, c, hc, -, -, -, h⟩ := h
  refine ⟨a, b, c, ha, hc, fun x => ?_⟩
  have h1 := h ⟨x.1, Real.exp x.2⟩ ⟨(Real.exp_pos _).le, fun i hi => by
    have := congrArg Complex.im hi
    simp [(Real.exp_pos _).ne'] at this⟩
  have h2 : (a * (⟨x.1, Real.exp x.2⟩ : ℂ) + b : ℂ) =
      ⟨a * x.1 + b, Real.exp (1 * x.2 + Real.log a)⟩ := by
    refine Complex.ext (by simp) ?_
    simp [Real.exp_add, Real.exp_log ha, mul_comm]
  rw [h1, h2]
  refine Prod.ext ?_ rfl
  exact (one_smul ℝ _).symm

variable {w : Space → Space}

/-- The rays do not change when the covectors are multiplied by a positive number. -/
theorem rays_eq_scaling {c : ℝ} (hc : 0 < c) (b : ℝ × Space) :
    ((b.2, Real.exp b.1 • w b.2) : Phase) = scaling Space Space one_pos hc
      ((ContinuousLinearEquiv.refl ℝ (ℝ × Space) b + (-Real.log c, 0)).2,
        Real.exp (ContinuousLinearEquiv.refl ℝ (ℝ × Space) b + (-Real.log c, 0)).1 •
          w (ContinuousLinearEquiv.refl ℝ (ℝ × Space) b + (-Real.log c, 0)).2) := by
  refine Prod.ext ?_ ?_
  · show b.2 = (1 : ℝ) • (b.2 + 0)
    rw [add_zero, one_smul]
  · show Real.exp b.1 • w b.2 = c • Real.exp (b.1 + -Real.log c) • w (b.2 + 0)
    rw [add_zero, smul_smul, Real.exp_add, Real.exp_neg, Real.exp_log hc, mul_left_comm,
      mul_inv_cancel₀ hc.ne', mul_one]

/-- **The discs of a class are transverse to the same rays.** -/
theorem IsSame.transverse_rays (h : D.IsSame D') (hw : ContDiff ℝ ∞ w)
    (hD : Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase)
      (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
      fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) :
    Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase)
      (fun a : ℝ × ℝ => D'.toFun ⟨a.1, Real.exp a.2⟩)
      fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2) := by
  obtain ⟨a, b, c, ha, hc, h1⟩ := h.exists_coordinates
  exact transverse_affine (D.contDiff_interior.differentiable (by simp))
    ((contDiff_rays hw).differentiable (by simp)) h1 (rays_eq_scaling hc) hD

/-- **The discs of a class have the same intersection number with rays.** -/
theorem IsSame.intersectionNumber_rays (h : D.IsSame D') (hw : ContDiff ℝ ∞ w)
    (oA : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))))
    (oB : _root_.Orientation ℝ (ℝ × Space) (Fin (finrank ℝ (ℝ × Space))))
    (oN : _root_.Orientation ℝ Phase (Fin (finrank ℝ Phase))) :
    intersectionNumber (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) oA)
        (Orientation.ofModel 𝓘(ℝ, ℝ × Space) oB) (Orientation.ofModel 𝓘(ℝ, Phase) oN)
        (fun a : ℝ × ℝ => D'.toFun ⟨a.1, Real.exp a.2⟩)
        (fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) =
      intersectionNumber (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) oA)
        (Orientation.ofModel 𝓘(ℝ, ℝ × Space) oB) (Orientation.ofModel 𝓘(ℝ, Phase) oN)
        (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
        fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2) := by
  obtain ⟨a, b, c, ha, hc, h1⟩ := h.exists_coordinates
  exact intersectionNumber_affine (D.contDiff_interior.differentiable (by simp))
    ((contDiff_rays hw).differentiable (by simp)) h1 (rays_eq_scaling hc)
    (det_scaling_pos _ _ ha one_pos) (one_pos.trans_eq LinearMap.det_id.symm)
    (det_scaling_pos _ _ one_pos hc) oA oB oN

end ConeDisc

end KnotContact
