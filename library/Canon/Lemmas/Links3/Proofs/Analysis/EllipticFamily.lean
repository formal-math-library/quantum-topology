/-
Elliptic families of operators in the charts of a manifold.
-/
import Canon.Lemmas.Links3.Proofs.Analysis.SecondOrderOperator
import Canon.Lemmas.Parabolic.Manifold.Coefficients
import Canon.Published3.Analysis.ParabolicEquation
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Elliptic families of operators in the charts of a manifold

The proof of short-time existence for parabolic equations asks for smooth coefficients and a
positive definite principal part in the preferred chart at every point. On a Hausdorff manifold this
gives the same in every chart of the atlas, as the official definition asks: the coefficients in a
second chart are found with the chain rule, and they are smooth since they are the values of the
operators on the coordinates and their products.

## Main results

* `Published3.Links.EllipticFamily.isEllipticFamily_iff`: the two definitions agree.
-/

namespace Published3.Links.EllipticFamily

open Set Filter Parabolic
open scoped Manifold ContDiff Topology

variable {n : ℕ}

/-- The first derivative of a function of a vector read as a tuple of numbers. -/
theorem fderiv_comp_toLp (v : Model n → ℝ) (w : Fin n → ℝ) (k : Fin n) :
    fderiv ℝ (v ∘ WithLp.toLp 2) w (Pi.single k 1) =
      fderiv ℝ v (WithLp.toLp 2 w) (EuclideanSpace.single k 1) :=
  DFunLike.congr_fun ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.comp_right_fderiv
    (f := v) (x := w)) (Pi.single k 1)

/-- The second derivative of a function of a vector read as a tuple of numbers. -/
theorem fderiv_fderiv_comp_toLp {v : Model n → ℝ} {w : Fin n → ℝ}
    (hv : ContDiffAt ℝ 2 v (WithLp.toLp 2 w)) (k l : Fin n) :
    fderiv ℝ (fderiv ℝ (v ∘ WithLp.toLp 2)) w (Pi.single k 1) (Pi.single l 1) =
      fderiv ℝ (fderiv ℝ v) (WithLp.toLp 2 w) (EuclideanSpace.single k 1)
        (EuclideanSpace.single l 1) := by
  set e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm
  have h : fderiv ℝ (v ∘ WithLp.toLp 2) = fun z => (fderiv ℝ v (e z)).comp (e : _ →L[ℝ] Model n) :=
    funext fun z => e.comp_right_fderiv (f := v) (x := z)
  have hv2 := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun z => fderiv ℝ v (e z))
      ((fderiv ℝ (fderiv ℝ v) (e w)).comp (e : _ →L[ℝ] Model n)) w :=
    HasFDerivAt.comp (g := fderiv ℝ v) w hv2.hasFDerivAt e.hasFDerivAt
  rw [h, (hc.clm_comp (hasFDerivAt_const _ w)).fderiv]
  simp
  rfl

/-- A symmetric positive definite matrix, from its quadratic form. -/
theorem posDef_iff {a : Matrix (Fin n) (Fin n) ℝ} :
    a.PosDef ↔ (∀ i j, a i j = a j i) ∧
      ∀ ξ : Fin n → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j * ξ i * ξ j := by
  have h : ∀ ξ : Fin n → ℝ, star ξ ⬝ᵥ (a.mulVec ξ) = ∑ i, ∑ j, a i j * ξ i * ξ j := fun ξ => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr ⟨fun hs i j => by simpa using hs.apply j i,
    fun hs => Matrix.IsHermitian.ext fun i j => by simpa using hs j i⟩ ?_
  simp only [h]

/-- **An elliptic operator in new coordinates** is elliptic. -/
theorem exists_coordOp_comp {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) (b : Fin n → ℝ) (c : ℝ)
    {ψ : Model n → Model n} {z : Model n} (hψ : ContDiffAt ℝ 2 ψ z)
    (hsurj : Function.Surjective (fderiv ℝ ψ z)) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, ∃ B : Fin n → ℝ, A.PosDef ∧
      ∀ v : Model n → ℝ, ContDiffAt ℝ 2 v (ψ z) →
        coordOp a b c (v ∘ ψ) z = coordOp A B c v (ψ z) := by
  have hj : ContDiffAt ℝ 2 (fun y => WithLp.ofLp (ψ y)) z :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).contDiff.contDiffAt.comp z hψ
  let P : Matrix (Fin n) (Fin n) ℝ :=
    .of fun k i => fderiv ℝ (fun y => ψ y k) z (EuclideanSpace.single i 1)
  have hP : ∀ v : Model n, P.mulVec v = fderiv ℝ ψ z v := fun v => funext fun k => by
    have h : ∀ w, fderiv ℝ (fun y => ψ y k) z w = fderiv ℝ ψ z w k := DFunLike.congr_fun
      (HasFDerivAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
        (hψ.differentiableAt two_ne_zero).hasFDerivAt).fderiv
    rw [← h]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp [P, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨P * a * P.conjTranspose, fun k => coordOp a b c (fun y => ψ y k) z - c * ψ z k,
    ha.mul_mul_conjTranspose_same fun ξ η h => ?_, fun v hv => ?_⟩
  · refine dotProduct_eq _ _ fun w => ?_
    obtain ⟨u, hu⟩ := hsurj (WithLp.toLp 2 w)
    have h1 := congrArg (· ⬝ᵥ (WithLp.ofLp u)) h
    simp only [← Matrix.dotProduct_mulVec, hP, hu] at h1
    exact h1
  · have h := coordOp_comp a b c (φ := v ∘ WithLp.toLp 2) (j := fun y => WithLp.ofLp (ψ y)) (y := z)
      (hv.comp (WithLp.ofLp (ψ z))
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.contDiff.contDiffAt) hj
    refine h.trans ?_
    simp only [fderiv_comp_toLp, fderiv_fderiv_comp_toLp hv]
    simp only [coordOp, P, Matrix.mul_apply]
    congr 2
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => congrArg (· * _) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial]
    ring

/-- The value of an operator at a point depends on the function near the point only. -/
theorem coordOp_congr (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (c : ℝ) {v w : Model n → ℝ}
    {y : Model n} (h : v =ᶠ[𝓝 y] w) : coordOp a b c v y = coordOp a b c w y := by
  simp only [coordOp, h.fderiv.fderiv_eq, h.fderiv_eq, h.eq_of_nhds]

/-- The value of an operator on a coordinate. -/
theorem coordOp_proj (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (c : ℝ) (k : Fin n)
    (y : Model n) : coordOp a b c (fun z => z k) y = b k + c * y k := by
  have h : fderiv ℝ (fun z : Model n => z k) = fun _ => EuclideanSpace.proj k :=
    funext fun z => (EuclideanSpace.proj (𝕜 := ℝ) k : Model n →L[ℝ] ℝ).fderiv
  simp [coordOp, h, fderiv_fun_const, PiLp.single_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {J : Set ℝ} {τ : ℝ}
  {L : ℝ → (M → ℝ) → M → ℝ}

/-- The coefficients of an operator in a chart, from its values on smooth functions that extend
the coordinates. -/
theorem coeff_eq {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {B : Fin n → ℝ} {c : ℝ} (hy : y ∈ φ.target)
    (h : ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
      L t u (φ.symm y) = coordOp A B c (u ∘ φ.symm) y)
    {F : M → EuclideanSpace ℝ (Fin n)} (hF : ContMDiff (𝓡 n) (𝓡 n) ∞ F)
    (hFφ : F =ᶠ[𝓝 (φ.symm y)] φ) :
    L t (fun _ => 1) (φ.symm y) = c ∧
      (∀ k, driftCoeff L (fun x => F x k) t (φ.symm y) = B k) ∧
      ∀ k l, symbolCoeff L (fun x => F x k) (fun x => F x l) t (φ.symm y) = A k l := by
  have hFk : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => F x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k : Model n →L[ℝ] ℝ).contMDiff.comp hF
  have h1 : L t (fun _ => 1) (φ.symm y) = c := by
    rw [h _ contMDiff_const]
    simpa [Function.comp_def] using coordOp_const A B c 1 y
  have hev : F ∘ φ.symm =ᶠ[𝓝 y] id := by
    filter_upwards [(φ.continuousAt_symm hy).eventually hFφ, φ.open_target.mem_nhds hy]
      with w hw hw'
    simp [hw, φ.right_inv hw']
  have h2 : ∀ k, L t (fun x => F x k) (φ.symm y) = B k + c * y k := fun k => by
    rw [h _ (hFk k), ← coordOp_proj A B c k y]
    exact coordOp_congr _ _ _ (hev.fun_comp fun z : Model n => z k)
  have h3 : ∀ k, F (φ.symm y) k = y k := fun k => congrArg (fun z : Model n => z k) hev.eq_of_nhds
  have hp : ∀ k, ContDiffAt ℝ 2 (fun z : Model n => z k) y := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k : Model n →L[ℝ] ℝ).contDiff.contDiffAt
  have h4 : ∀ k, fderiv ℝ (fun z : Model n => z k) y = EuclideanSpace.proj k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k : Model n →L[ℝ] ℝ).fderiv
  refine ⟨h1, fun k => by rw [driftCoeff, h1, h2, h3]; ring, fun k l => ?_⟩
  have h5 : L t (fun x => F x k * F x l) (φ.symm y) = coordOp A B c (fun z => z k * z l) y :=
    (h (fun x => F x k * F x l) ((hFk k).mul (hFk l))).trans
      (coordOp_congr _ _ _ (hev.fun_comp fun z : Model n => z k * z l))
  have h6 := coordOp_mul (posDef_iff.1 hA).1 B c (hp k) (hp l)
  simp only [coordOp_proj, h4, PiLp.proj_apply] at h6
  simp only [symbolCoeff, h1, h2, h3, h5]
  simp [PiLp.single_apply] at h6
  linear_combination h6 / 2

variable [IsManifold (𝓡 n) ∞ M]

/-- A chart agrees near each of its points with a smooth map on the whole manifold. -/
theorem exists_contMDiff_eventuallyEq [T2Space M] (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {x : M} (hx : x ∈ φ.source) :
    ∃ F : M → EuclideanSpace ℝ (Fin n), ContMDiff (𝓡 n) (𝓡 n) ∞ F ∧ F =ᶠ[𝓝 x] φ := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.1
    (φ.open_source.mem_nhds hx)
  refine ⟨fun y => f y • φ y, contMDiff_of_tsupport fun y hy => ?_, ?_⟩
  · exact f.contMDiff.contMDiffAt.smul ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hφ)).contMDiffAt (φ.open_source.mem_nhds
        (hf (tsupport_smul_subset_left _ _ hy))))
  · filter_upwards [f.eventuallyEq_one] with y hy
    simp [hy]

/-- The change from one chart to another is smooth. -/
theorem contDiffOn_transition {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContDiffOn ℝ ∞ (e ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' e.source) :=
  ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞)
      (IsManifold.subset_maximalAtlas hφ)).mono inter_subset_left) fun _ h => h.2).contDiffOn

/-- A function that is smooth in the preferred charts and the time is smooth in all charts. -/
theorem contDiffOn_symm {G : ℝ → M → ℝ}
    (hG : ∀ x : M, ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      G p.1 ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm p.2))
      (J ×ˢ (chartAt (EuclideanSpace ℝ (Fin n)) x).target))
    (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => G p.1 (φ.symm p.2))
      (J ×ˢ φ.target) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) (φ.symm y)
  have hU : IsOpen (φ.target ∩ φ.symm ⁻¹' e.source) := φ.isOpen_inter_preimage_symm e.open_source
  have hyU : y ∈ φ.target ∩ φ.symm ⁻¹' e.source := ⟨hy, mem_chart_source _ _⟩
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (p.1, e (φ.symm p.2)))
      (J ×ˢ (φ.target ∩ φ.symm ⁻¹' e.source)) :=
    contDiffOn_fst.prodMk ((contDiffOn_transition hφ (chart_mem_atlas _ _)).comp contDiffOn_snd
      fun p hp => hp.2)
  have h2 := (hG (φ.symm y)).comp h1 fun p hp => ⟨hp.1, e.map_source hp.2.2⟩
  refine ((h2.congr fun p hp => ?_) (t, y) ⟨ht, hyU⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨univ ×ˢ (φ.target ∩ φ.symm ⁻¹' e.source), isOpen_univ.prod hU,
      ⟨trivial, hyU⟩, fun p hp => ⟨hp.2.1, hp.1.2⟩⟩)
  simp [e, e.left_inv hp.2.2]

/-- The operators of an elliptic family at a point in any chart. -/
theorem exists_coordOp (hL : Parabolic.IsEllipticFamily n τ L)
    (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {t : ℝ} (ht : t ∈ Icc 0 τ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ φ.target) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) (c : ℝ), A.PosDef ∧
      ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
        L t u (φ.symm y) = coordOp A B c (u ∘ φ.symm) y := by
  obtain ⟨a, b, c, -, -, -, h⟩ := hL.exists_coeff (φ.symm y)
  set e := chartAt (EuclideanSpace ℝ (Fin n)) (φ.symm y)
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
  have hx : φ.symm y ∈ e.source := mem_chart_source _ _
  have hs : φ.symm y ∈ φ.source := φ.map_target hy
  obtain ⟨hsym, hpos, hop⟩ := h t ht (e (φ.symm y)) (e.map_source hx)
  have h1 : ContDiffAt ℝ ∞ (φ ∘ e.symm) (e (φ.symm y)) :=
    (contDiffOn_transition he hφ).contDiffAt ((e.isOpen_inter_preimage_symm φ.open_source).mem_nhds
      ⟨e.map_source hx, by simpa [e.left_inv hx] using hs⟩)
  have h2 : ContDiffAt ℝ ∞ (e ∘ φ.symm) y :=
    (contDiffOn_transition hφ he).contDiffAt ((φ.isOpen_inter_preimage_symm e.open_source).mem_nhds
      ⟨hy, hx⟩)
  have hz : (φ ∘ e.symm) (e (φ.symm y)) = y := by simp [e.left_inv hx, φ.right_inv hy]
  have hsurj : Function.Surjective (fderiv ℝ (φ ∘ e.symm) (e (φ.symm y))) := by
    have h3 : (φ ∘ e.symm) ∘ (e ∘ φ.symm) =ᶠ[𝓝 y] id := by
      filter_upwards [(φ.isOpen_inter_preimage_symm e.open_source).mem_nhds ⟨hy, hx⟩] with w hw
      simp [e.left_inv hw.2, φ.right_inv hw.1]
    have h4 := (HasFDerivAt.comp y (h1.differentiableAt (by simp)).hasFDerivAt
      (h2.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h3.fderiv_eq, fderiv_id] at h4
    exact fun w => ⟨fderiv ℝ (e ∘ φ.symm) y w, (DFunLike.congr_fun h4 w).symm⟩
  obtain ⟨A, B, hA, hAB⟩ := exists_coordOp_comp (posDef_iff.2 ⟨hsym, hpos⟩)
    (fun i => b i (t, e (φ.symm y))) (c (t, e (φ.symm y))) (h1.of_le (WithTop.coe_le_coe.2 le_top))
    hsurj
  refine ⟨A, B, c (t, e (φ.symm y)), hA, fun u hu => ?_⟩
  have h5 := hop u hu
  rw [e.left_inv hx] at h5
  rw [hz] at hAB
  refine (h5.trans ?_).trans (hAB (u ∘ φ.symm) (((contDiffOn_comp_chart_symm hu hφ).contDiffAt
    (φ.open_target.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)))
  refine coordOp_congr _ _ _ ?_
  filter_upwards [(e.isOpen_inter_preimage_symm φ.open_source).mem_nhds
      ⟨e.map_source hx, by simpa [e.left_inv hx] using hs⟩] with w hw
  simp [φ.left_inv hw.2]

/-- A function of the time and the coordinates in a chart is smooth if it agrees near each point
with one that is smooth in the preferred charts. -/
theorem contDiffOn_of_forall_exists {q : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (h : ∀ x ∈ φ.source, ∃ G : ℝ → M → ℝ, (∀ x : M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        G p.1 ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm p.2))
      (J ×ˢ (chartAt (EuclideanSpace ℝ (Fin n)) x).target)) ∧
      ∀ᶠ x' in 𝓝 x, ∀ t ∈ J, q t (φ x') = G t x') :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => q p.1 p.2) (J ×ˢ φ.target) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  obtain ⟨G, hG, hq⟩ := h _ (φ.map_target hy)
  refine (contDiffOn_symm hG hφ (t, y) ⟨ht, hy⟩).congr_of_eventuallyEq_of_mem ?_ ⟨ht, hy⟩
  have h1 : ∀ᶠ w in 𝓝 y, ∀ t ∈ J, q t w = G t (φ.symm w) := by
    filter_upwards [(φ.continuousAt_symm hy).eventually hq, φ.open_target.mem_nhds hy] with w hw hw'
    simpa [φ.right_inv hw'] using hw
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuousAt_snd.eventually h1)]
    with p hp hp'
  exact hp' p.1 hp.1

/-- The operator in coordinates on a smooth function in a chart is the official one. -/
theorem coordOp_comp_symm (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ φ.target)
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ) {u : M → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :
    coordOp (a y) (b y) (c y) (u ∘ φ.symm) y =
      secondOrderOperator (fun i _ => EuclideanSpace.single i 1) a b c (u ∘ φ.symm) y :=
  SecondOrderOperator.coordOp_eq <| (((contDiffOn_comp_chart_symm hu hφ).contDiffAt
    (φ.open_target.mem_nhds hy)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero

/-- **Elliptic families.** On a Hausdorff manifold, smooth coefficients and a positive definite
principal part in the preferred chart at each point give the same in every chart of the atlas. -/
theorem isEllipticFamily_iff [T2Space M] :
    Parabolic.IsEllipticFamily n τ L ↔ IsEllipticFamily (n := n) (Icc 0 τ) L := by
  refine ⟨fun hL φ hφ => ?_, fun hL => ⟨fun x => ?_⟩⟩
  · choose! A B c hA hop using fun (t : ℝ) (ht : t ∈ Icc 0 τ) (y : EuclideanSpace ℝ (Fin n))
      (hy : y ∈ φ.target) => exists_coordOp hL hφ ht hy
    have key : ∀ x ∈ φ.source, ∃ F : M → EuclideanSpace ℝ (Fin n), ContMDiff (𝓡 n) (𝓡 n) ∞ F ∧
        ∀ᶠ x' in 𝓝 x, ∀ t ∈ Icc 0 τ, L t (fun _ => 1) x' = c t (φ x') ∧
          (∀ k, driftCoeff L (fun x => F x k) t x' = B t (φ x') k) ∧
          ∀ k l, symbolCoeff L (fun x => F x k) (fun x => F x l) t x' = A t (φ x') k l := by
      intro x hx
      obtain ⟨F, hF, hFφ⟩ := exists_contMDiff_eventuallyEq hφ hx
      refine ⟨F, hF, ?_⟩
      filter_upwards [hFφ.eventuallyEq_nhds, φ.open_source.mem_nhds hx] with x' h hx' t ht
      have hy := φ.map_source hx'
      have h1 := coeff_eq (hA t ht _ hy) hy (hop t ht _ hy) hF (by rwa [φ.left_inv hx'])
      rwa [φ.left_inv hx'] at h1
    have hk : ∀ {F : M → EuclideanSpace ℝ (Fin n)}, ContMDiff (𝓡 n) (𝓡 n) ∞ F → ∀ k,
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => F x k := fun hF k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k : Model n →L[ℝ] ℝ).contMDiff.comp hF
    refine ⟨A, B, c, fun i j => contDiffOn_of_forall_exists (q := fun t y => A t y i j) hφ
      fun x hx => ?_, fun i => contDiffOn_of_forall_exists (q := fun t y => B t y i) hφ
      fun x hx => ?_, contDiffOn_of_forall_exists hφ fun x hx => ?_, fun t ht y hy =>
        ⟨hA t ht y hy, fun u hu => (hop t ht y hy u hu).trans
          (coordOp_comp_symm hφ hy (A t) (B t) (c t) hu)⟩⟩
    all_goals obtain ⟨F, hF, h⟩ := key x hx
    · exact ⟨_, fun x => hL.contDiffOn_symbolCoeff (hk hF i) (hk hF j) x,
        h.mono fun x' hx' t ht => ((hx' t ht).2.2 i j).symm⟩
    · exact ⟨_, fun x => hL.contDiffOn_driftCoeff (hk hF i) x,
        h.mono fun x' hx' t ht => ((hx' t ht).2.1 i).symm⟩
    · exact ⟨_, fun x => hL.contDiffOn_apply contMDiff_const x,
        h.mono fun x' hx' t ht => (hx' t ht).1.symm⟩
  · have hφ := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
    obtain ⟨a, b, c, ha, hb, hc, h⟩ := hL _ hφ
    refine ⟨fun i j p => a p.1 p.2 i j, fun i p => b p.1 p.2 i, fun p => c p.1 p.2, ha, hb, hc,
      fun t ht y hy => ?_⟩
    obtain ⟨hpos, hop⟩ := h t ht y hy
    exact ⟨(posDef_iff.1 hpos).1, (posDef_iff.1 hpos).2, fun u hu =>
      (hop u hu).trans (coordOp_comp_symm hφ hy (a t) (b t) (c t) hu).symm⟩

end Published3.Links.EllipticFamily
