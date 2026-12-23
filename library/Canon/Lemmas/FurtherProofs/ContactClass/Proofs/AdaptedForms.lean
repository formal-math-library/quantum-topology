/-
Contact forms adapted to one open book are isotopic.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.FloerTheory.ContactIsotopy.Supporting
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.BookFunction
import Canon.Lemmas.FurtherProofs.ContactClass.TurningForm
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.GreatCircleFix
import Mathlib.RingTheory.Complex

/-!
# Contact forms adapted to one open book

An open book supports at most one contact structure up to isotopy.  The turning form `η` of its
book function has no contact volume, and its cross term with every adapted form is positive, if the
tubes are thin.  So the segment between two adapted forms, with a large multiple of `η` added in
its interior, consists of contact forms.

## Main results

* `ContactClass.exists_turningForm_crossTerm`: the cross terms are positive.
* `ContactClass.exists_contactPath`: the path of contact forms.
* `ContactClass.isContactIsotopic_of_isAdapted`: adapted forms are isotopic.
* `ContactClass.isContactIsotopic_of_isSupportingOpenBook`: structures supported by one open book
  are isotopic.
-/

open Set Filter Module GaugeAnalysis.ContactExistence FarFloer.Contact Manifold3
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ContactClass

/-- A covector that is not zero has positive frames with two vectors in its kernel and a third on
which it is positive. -/
theorem exists_orientation_frame (τ : Orientation ℝ Space3 (Fin (finrank ℝ Space3)))
    {θ : Space3 →ₗ[ℝ] ℝ} (hθ : θ ≠ 0) :
    ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ Space3, b.orientation = τ ∧
      θ (b (finCongr finrank_euclideanSpace_fin.symm 0)) = 0 ∧
      θ (b (finCongr finrank_euclideanSpace_fin.symm 1)) = 0 ∧
      0 < θ (b (finCongr finrank_euclideanSpace_fin.symm 2)) := by
  obtain ⟨v, hv⟩ : ∃ v, θ v = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, θ u ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ (LinearMap.ext h)
    exact ⟨(θ u)⁻¹ • u, by simp [hu]⟩
  have hker : finrank ℝ (LinearMap.ker θ) = 2 := by
    have h1 := θ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun r => ⟨r • v, by simp [hv]⟩, finrank_top, finrank_self,
      finrank_euclideanSpace_fin] at h1
    omega
  let c : Basis (Fin 2) ℝ (LinearMap.ker θ) := finBasisOfFinrankEq ℝ _ hker
  let b₁ : Basis (Fin 3) ℝ Space3 := Basis.mkFinCons v c
    (fun r x hx h => by
      have h2 := congrArg θ h
      rw [map_add, map_smul, hv, LinearMap.mem_ker.1 hx, map_zero] at h2
      simpa using h2)
    fun z => ⟨-θ z, by simp [hv]⟩
  let b₂ : Basis (Fin (finrank ℝ Space3)) ℝ Space3 :=
    b₁.reindex ((finRotate 3).symm.trans (finCongr finrank_euclideanSpace_fin.symm))
  have h0 : b₂ (finCongr finrank_euclideanSpace_fin.symm 0) = c 0 := by
    simp only [b₂, Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      Equiv.symm_symm]
    exact congrFun (Basis.coe_mkFinCons v c _ _) 1
  have h1 : b₂ (finCongr finrank_euclideanSpace_fin.symm 1) = c 1 := by
    simp only [b₂, Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      Equiv.symm_symm]
    exact congrFun (Basis.coe_mkFinCons v c _ _) 2
  have h2 : b₂ (finCongr finrank_euclideanSpace_fin.symm 2) = v := by
    simp only [b₂, Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      Equiv.symm_symm]
    exact congrFun (Basis.coe_mkFinCons v c _ _) 0
  have hc : ∀ i, θ (c i) = 0 := fun i => LinearMap.mem_ker.1 (c i).2
  by_cases h : b₂.orientation = τ
  · exact ⟨b₂, h, by rw [h0, hc], by rw [h1, hc], by rw [h2, hv]; exact one_pos⟩
  · refine ⟨b₂.unitsSMul (Function.update 1 (finCongr finrank_euclideanSpace_fin.symm 0) (-1)),
      ?_, ?_, ?_, ?_⟩
    · rw [Basis.orientation_neg_single]
      exact ((b₂.orientation_ne_iff_eq_neg τ).1 (Ne.symm h)).symm
    · rw [Basis.unitsSMul_apply, Function.update_self, h0]
      simp [Units.smul_def, hc]
    · rw [Basis.unitsSMul_apply, Function.update_of_ne (by simp [Fin.ext_iff]), h1]
      simp [hc]
    · rw [Basis.unitsSMul_apply, Function.update_of_ne (by simp [Fin.ext_iff]), h2]
      simp [hv]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
  {α β η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The differential of the angle is tangent to the circle. -/
theorem dC_eq_im_mul [T2Space M] (hB : IsSupportingOpenBook.IsOpenBook o L π) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (v : TangentSpace (𝓡 3) x) :
    dC π x v = ((conj (π x) * dC π x v).im : ℂ) * (Complex.I * π x) := by
  obtain ⟨hs, hone, -⟩ := hB.1 x hx
  have he1 : (fun z => ‖π z‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx] with z hz
    rw [(hB.1 z hz).2.1, one_pow]
  have h1 := mfderiv_comp_apply (g := fun z : ℂ => ‖z‖ ^ 2) (f := π) x
    (differentiableAt_id.norm_sq ℝ).mdifferentiableAt (hs.mdifferentiableAt (by simp)) v
  rw [show (fun z : ℂ => ‖z‖ ^ 2) ∘ π = fun z => ‖π z‖ ^ 2 from rfl, he1.mfderiv_eq,
    mfderiv_const, mfderiv_eq_fderiv, fderiv_norm_sq_apply] at h1
  have h2 : (0 : ℝ) = (2 • innerSL ℝ (π x)) (dC π x v) := h1
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Complex.inner] at h2
  have h3 : (conj (π x) * dC π x v).re = 0 := by
    rw [mul_comm]
    simpa using h2.symm
  have h4 : conj (π x) * dC π x v = ((conj (π x) * dC π x v).im : ℂ) * Complex.I :=
    Complex.ext (by simp [h3]) (by simp)
  have h5 : π x * conj (π x) = 1 := by
    rw [Complex.mul_conj', hone]
    norm_num
  calc dC π x v = π x * (conj (π x) * dC π x v) := by rw [← mul_assoc, h5, one_mul]
    _ = _ := by rw [h4]; simp; ring

/-- The differential of the angle vanishes on the vectors on which its part along the circle does:
these are tangent to the page. -/
theorem dC_eq_zero_of_im_eq_zero [T2Space M] (hB : IsSupportingOpenBook.IsOpenBook o L π) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) {v : TangentSpace (𝓡 3) x} (h : (conj (π x) * dC π x v).im = 0) :
    dC π x v = 0 := by
  rw [dC_eq_im_mul hB hx v, h, Complex.ofReal_zero, zero_mul]

/-- Off the binding there is a positive frame of two vectors tangent to the page, on which an
adapted form has a positive differential, and one that turns forward. -/
theorem exists_page_frame [T2Space M] (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsSupportingOpenBook.IsAdapted o L π α) {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x), b.orientation = o.toFun x ∧
      dC π x (frame b 0) = 0 ∧ dC π x (frame b 1) = 0 ∧
      (∃ r : ℝ, 0 < r ∧ dC π x (frame b 2) = r * (Complex.I * π x)) ∧
      0 < Manifold.extDeriv (𝓡 3) α x ![frame b 0, frame b 1] := by
  let θ : Space3 →ₗ[ℝ] ℝ := (Complex.imLm.comp
    ((LinearMap.mulLeft ℝ (conj (π x))).comp (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x).toLinearMap))
  have hθ : ∀ v, θ v = (conj (π x) * dC π x v).im := fun v => rfl
  have hθ0 : θ ≠ 0 := fun h => (hB.1 x hx).2.2 (ContinuousLinearMap.ext fun v =>
    dC_eq_zero_of_im_eq_zero hB hx ((hθ v).symm.trans (by rw [h]; rfl)))
  obtain ⟨b, hb, h0, h1, h2⟩ := exists_orientation_frame (o.toFun x) hθ0
  refine ⟨b, hb, dC_eq_zero_of_im_eq_zero hB hx h0, dC_eq_zero_of_im_eq_zero hB hx h1,
    ⟨_, h2, dC_eq_im_mul hB hx _⟩, hα.2 x hx b hb (fun k hk => ?_) h2⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  exacts [h0, h1]

/-- Off the binding, where the function is the angle, the turning form has positive cross term with
every adapted form. -/
theorem isPositiveAt_crossTerm_of_eventuallyEq [T2Space M]
    (hB : IsSupportingOpenBook.IsOpenBook o L π) (hα : IsSupportingOpenBook.IsAdapted o L π α)
    {F : M → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) {x : M} (hx : x ∉ ⋃ i, range (L i))
    (he : F =ᶠ[𝓝 x] π) : IsPositiveAt o (crossTerm α (turningForm F)) x := by
  have hd : ∀ v, dC F x v = dC π x v := fun v =>
    congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => A v) he.mfderiv_eq
  obtain ⟨b, hb, h0, h1, ⟨r, hr, h2⟩, hpos⟩ := exists_page_frame hB hα hx
  have hone : conj (π x) * π x = 1 := by
    rw [Complex.conj_mul', (hB.1 x hx).2.1]
    norm_num
  refine (isPositiveAt_iff _ hb).2 ?_
  rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
    crossTerm_turningForm_apply hF, hd, hd, hd, he.self_of_nhds, h0, h1, h2]
  have h3 : (conj (π x) * (r * (Complex.I * π x))).im = r := by
    rw [mul_left_comm, mul_left_comm (conj (π x)), hone]
    simp
  rw [h3]
  simp only [map_zero, zero_mul, mul_zero, Complex.zero_im, sub_zero, add_zero, zero_add]
  exact mul_pos hr hpos

/-- A positive tube carries the direction of the core, a direction of the disc and this one turned
by a quarter to a positive frame. -/
theorem exists_tube_frame {T : Knot.Tube L} (hT : T.PreservesOrientation o) (i : Fin n) (p : ℝ × ℂ)
    {u : ℂ} (hu : u ≠ 0) :
    ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (T i p)),
      b.orientation = o.toFun (T i p) ∧
      frame b = ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), u),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * u)] := by
  obtain ⟨A₀, hA, -⟩ := hT i p
  let A : (ℝ × ℂ) ≃ₗ[ℝ] Space3 := A₀
  let m : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℂ ℂ u hu).restrictScalars ℝ
  let E : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ) := (LinearEquiv.refl ℝ ℝ).prodCongr m
  obtain ⟨b₀, hb₀, hbe⟩ := ContactOpenBook.exists_basis_of_preservesAt (hT i p)
  have hdet : 0 < LinearMap.det ((A.symm.trans E).trans A : Space3 →ₗ[ℝ] Space3) := by
    have h1 : ((A.symm.trans E).trans A : Space3 →ₗ[ℝ] Space3) =
        (A : (ℝ × ℂ) →ₗ[ℝ] Space3) ∘ₗ (E : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) ∘ₗ
          (A.symm : Space3 →ₗ[ℝ] (ℝ × ℂ)) := rfl
    have h2 : (E : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = LinearMap.prodMap LinearMap.id (Algebra.lmul ℝ ℂ u) :=
      rfl
    rw [h1, LinearMap.det_conj, h2, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      ← Algebra.norm_apply, Algebra.norm_complex_eq]
    exact Complex.normSq_pos.2 hu
  let b₁ : Basis (Fin (finrank ℝ Space3)) ℝ Space3 := b₀
  refine ⟨b₁.map ((A.symm.trans E).trans A), ?_, ?_⟩
  · refine Eq.trans ?_ hb₀
    rw [Basis.orientation_map]
    exact (_root_.Orientation.map_eq_iff_det_pos b₁.orientation _ (by simp)).2 hdet
  · have hk : ∀ k : Fin 3, frame (b₁.map ((A.symm.trans E).trans A)) k =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (E (realComplexBasis k)) := fun k => by
      have h3 : A.symm (b₀ (finCongr finrank_euclideanSpace_fin.symm k)) = realComplexBasis k :=
        A.symm_apply_eq.2 ((hbe k).trans (hA _).symm)
      refine Eq.trans ?_ (hA _)
      show A (E (A.symm (b₀ _))) = _
      rw [h3]
      rfl
    funext k
    rw [hk]
    fin_cases k
    · simp [E, m, realComplexBasis_zero]
    · simp [E, m, realComplexBasis_one]
    · simp [E, m, realComplexBasis_two, mul_comm]

/-- The tube frame at a point off the binding: its first two vectors are tangent to the page and an
adapted form has a positive differential on them; the book function does not see the first vector,
grows along the second and turns along the third. -/
theorem exists_tube_frame_page [T2Space M]
    (hB : IsSupportingOpenBook.IsOpenBook o L π) (hα : IsSupportingOpenBook.IsAdapted o L π α)
    {T : Knot.Tube L} (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n) {p : ℝ × ℂ}
    (hw : p.2 ≠ 0) : ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (T i p)),
      b.orientation = o.toFun (T i p) ∧
      frame b = ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), p.2),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] ∧
      0 < Manifold.extDeriv (𝓡 3) α (T i p) ![frame b 0, frame b 1] ∧
      dC (bookFunction π T) (T i p) (frame b 0) = 0 ∧
      (∃ a : ℝ, 0 ≤ a ∧ (‖p.2‖ < 1 → 0 < a) ∧
        dC (bookFunction π T) (T i p) (frame b 1) = a • p.2) ∧
      dC (bookFunction π T) (T i p) (frame b 2) = Complex.I * radialMap p.2 := by
  have hsm := fun x hx => (hB.1 x hx).1
  have hd : ∀ v, dC (bookFunction π T) (T i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v) =
      fderiv ℝ radialMap p.2 v.2 := mfderiv_bookFunction_apply hsm hπ i p
  obtain ⟨b, hb, hbe⟩ := exists_tube_frame hT i p hw
  have hx : T i p ∉ ⋃ j, range (L j) := notMem_iUnion_range_of_ne_zero T i p.1 hw
  have hdπ : ∀ v : ℝ × ℂ, (conj (π (T i p)) *
      dC π (T i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v)).im =
        (conj p.2 * v.2).im / ‖p.2‖ ^ 2 := fun v => by
    have h := mfderiv_comp_apply p ((hsm _ hx).mdifferentiableAt (by simp))
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) v
    have he : π ∘ T i =ᶠ[𝓝 p] fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ) := by
      filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds
        (show p ∈ Prod.snd ⁻¹' {z : ℂ | z ≠ 0} from hw)] with q hq
      exact hπ i q.1 q.2 hq
    have hu : HasFDerivAt (fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ))
        ((fderiv ℝ (fun z : ℂ => z / (‖z‖ : ℂ)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      HasFDerivAt.comp p ((ContactOpenBook.contDiffAt_unit hw).differentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt hasFDerivAt_snd
    rw [he.mfderiv_eq, mfderiv_eq_fderiv, hu.fderiv] at h
    rw [show π (T i p) = p.2 / (‖p.2‖ : ℂ) from hπ i p.1 p.2 hw,
      ← ContactOpenBook.im_conj_unit_fderiv hw]
    exact congrArg (fun z => (conj (p.2 / (‖p.2‖ : ℂ)) * z).im) h.symm
  have hn : (0 : ℝ) < ‖p.2‖ ^ 2 := by positivity
  have hcw : conj p.2 * p.2 = (‖p.2‖ ^ 2 : ℝ) := by rw [Complex.conj_mul']; norm_cast
  have hcI : (conj p.2 * (Complex.I * p.2)).im = ‖p.2‖ ^ 2 := by
    rw [mul_left_comm, hcw, Complex.im_mul_ofReal, Complex.I_im, one_mul]
  have t0 : (conj (π (T i p)) * dC π (T i p) (frame b 0)).im = 0 := by
    rw [congrFun hbe 0]
    refine (hdπ _).trans ?_
    simp
  have t1 : (conj (π (T i p)) * dC π (T i p) (frame b 1)).im = 0 := by
    rw [congrFun hbe 1]
    refine (hdπ _).trans ?_
    rw [hcw, Complex.ofReal_im, zero_div]
  have t2 : 0 < (conj (π (T i p)) * dC π (T i p) (frame b 2)).im := by
    rw [congrFun hbe 2]
    refine lt_of_lt_of_eq ?_ (hdπ _).symm
    rw [hcI, div_self hn.ne']
    exact one_pos
  have h1 := hα.2 _ hx b hb (fun k hk => by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    exacts [t0, t1]) t2
  obtain ⟨a, ha, ha', hae⟩ := exists_fderiv_radialMap_self hw
  refine ⟨b, hb, hbe, h1, ?_, ⟨a, ha, ha', ?_⟩, ?_⟩
  · rw [congrFun hbe 0]
    exact (hd _).trans (map_zero _)
  · rw [congrFun hbe 1]
    exact (hd _).trans hae
  · rw [congrFun hbe 2]
    exact (hd _).trans (fderiv_radialMap_rotate _)

/-- At a point of a tube where the form is positive along the tube, the turning form of the book
function has positive cross term with an adapted form. -/
theorem isPositiveAt_crossTerm_tube [T2Space M]
    (hB : IsSupportingOpenBook.IsOpenBook o L π) (hα : IsSupportingOpenBook.IsAdapted o L π α)
    {T : Knot.Tube L} (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n) (p : ℝ × ℂ)
    (hpos : 0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))]) :
    IsPositiveAt o (crossTerm α (turningForm (bookFunction π T))) (T i p) := by
  have hsm := fun x hx => (hB.1 x hx).1
  have hF := contMDiff_bookFunction hsm hπ
  have hd : ∀ v, dC (bookFunction π T) (T i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v) =
      fderiv ℝ radialMap p.2 v.2 := mfderiv_bookFunction_apply hsm hπ i p
  rcases eq_or_ne p.2 0 with hw | hw
  · obtain ⟨b, hb, hbe⟩ := exists_tube_frame hT i p one_ne_zero
    have e0 := congrFun hbe 0
    have d0 : dC (bookFunction π T) (T i p) (frame b 0) = 0 := by
      rw [e0]
      exact (hd _).trans (map_zero _)
    have d1 : dC (bookFunction π T) (T i p) (frame b 1) = 1 := by
      rw [congrFun hbe 1]
      refine (hd _).trans ?_
      rw [hw, fderiv_radialMap_zero]
      rfl
    have d2 : dC (bookFunction π T) (T i p) (frame b 2) = Complex.I := by
      rw [congrFun hbe 2]
      refine (hd _).trans ?_
      rw [hw, fderiv_radialMap_zero]
      exact mul_one _
    refine (isPositiveAt_iff _ hb).2 ?_
    rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
      crossTerm_turningForm_apply hF, d0, d1, d2, bookFunction_apply, hw,
      radialMap_of_le (by norm_num)]
    simpa using e0 ▸ hpos
  · obtain ⟨b, hb, hbe, h1, d0, ⟨a, ha, -, d1⟩, d2⟩ := exists_tube_frame_page hB hα hT hπ i hw
    have hn : (0 : ℝ) < ‖p.2‖ ^ 2 := by positivity
    have hcw : conj p.2 * p.2 = (‖p.2‖ ^ 2 : ℝ) := by rw [Complex.conj_mul']; norm_cast
    have hcI : (conj p.2 * (Complex.I * p.2)).im = ‖p.2‖ ^ 2 := by
      rw [mul_left_comm, hcw, Complex.im_mul_ofReal, Complex.I_im, one_mul]
    set c := radialWeight ‖p.2‖ / ‖p.2‖ with hc
    have hcpos : 0 < c := div_pos (radialWeight_pos (norm_pos_iff.2 hw)) (norm_pos_iff.2 hw)
    have hr : radialMap p.2 = c • p.2 := rfl
    refine (isPositiveAt_iff _ hb).2 ?_
    rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
      crossTerm_turningForm_apply hF, d0, d1, d2, bookFunction_apply, hr]
    have k1 : (conj (a • p.2) * (Complex.I * c • p.2)).im = a * c * ‖p.2‖ ^ 2 := by
      rw [← hcI]
      simp [Complex.mul_im, Complex.mul_re]
      ring
    have k2 : (conj (c • p.2) * a • p.2).im = 0 := by
      simp [Complex.mul_im]
      ring
    have k3 : (conj (c • p.2) * (Complex.I * c • p.2)).im = c ^ 2 * ‖p.2‖ ^ 2 := by
      rw [← hcI]
      simp [Complex.mul_im, Complex.mul_re]
      ring
    have hpos' : 0 < α (T i p) ![frame b 0] := by
      rw [congrFun hbe 0]
      exact hpos
    rw [k1, k2, k3]
    simp only [map_zero, zero_mul, mul_zero, Complex.zero_im, sub_zero, add_zero, zero_add]
    have h2 : 0 ≤ α (T i p) ![frame b 0] * (a * c * ‖p.2‖ ^ 2) := by positivity
    have h3 := mul_pos (mul_pos (pow_pos hcpos 2) hn) h1
    exact add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two h2) h3

/-- A form that is positive along a link is positive along the parallels close to it in a tube. -/
theorem eventually_pos_tube (hα : Manifold.IsSmoothForm (𝓡 3) α) (T : Knot.Tube L)
    (hpos : ∀ i t, 0 < α (L i t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ))) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i, ∀ t ∈ Icc 0 (2 * Real.pi),
      0 < α (T i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ))] := by
  refine eventually_all.2 fun i => ?_
  have hc : Continuous fun p : ℝ × ℂ =>
      α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))] := by
    have h1 := (Manifold.isSmoothForm_self_iff (E := ℝ × ℂ) _).1 (hα.pullback (T.contMDiff_self i))
    have h2 := (ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) ℝ ![((1 : ℝ), (0 : ℂ))]).continuous.comp
      h1.continuous
    refine h2.congr fun p => ?_
    refine congrArg (α (T i p)) (funext fun k => ?_)
    rw [Subsingleton.elim k 0]
    rfl
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
  refine (hc.comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually (lt_mem_nhds ?_)
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((1 : ℝ), (0 : ℂ)) := by
    have hd : HasFDerivAt (fun r : ℝ => (r, (0 : ℂ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)
    rw [show L i = T i ∘ fun r : ℝ => (r, (0 : ℂ)) from funext fun r => (T.core' i r).symm,
      mfderiv_comp t ((T.contMDiff_self i).mdifferentiableAt (by simp))
        hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    rfl
  have h := hpos i t
  rw [hd, ← T.core i t] at h
  refine lt_of_lt_of_eq h (congrArg (α (T i (t, 0))) (funext fun k => ?_))
  rw [Subsingleton.elim k 0]
  rfl

/-- On a compact manifold a large multiple of a positive three-form outweighs every other. -/
theorem exists_isPositiveAt_add_smul [CompactSpace M]
    {Ω Ω' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hΩ : Manifold.IsSmoothForm (𝓡 3) Ω) (hΩ' : Manifold.IsSmoothForm (𝓡 3) Ω')
    (h : ∀ x, IsPositiveAt o Ω' x) :
    ∃ N₀ : ℝ, ∀ N, N₀ ≤ N → ∀ x, IsPositiveAt o (Ω + N • Ω') x := by
  have hmono : ∀ {N N' : ℝ}, N ≤ N' → ∀ x, IsPositiveAt o (Ω + N • Ω') x →
      IsPositiveAt o (Ω + N' • Ω') x := fun {N N'} hN x hx b hb => by
    have h1 := hx b hb
    have h2 := mul_le_mul_of_nonneg_right hN (h x b hb).le
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 ⊢
    linarith
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover
    (fun k : ℕ => {x | IsPositiveAt o (Ω + (k : ℝ) • Ω') x})
    (fun k => isOpen_setOf_isPositiveAt (hΩ.add (hΩ'.const_smul k)))
    (fun x _ => by
      obtain ⟨b, hb⟩ := exists_positive_basis o x
      obtain ⟨k, hk⟩ := exists_nat_gt (-Ω x (frame b) / Ω' x (frame b))
      refine mem_iUnion.2 ⟨k, (isPositiveAt_iff _ hb).2 ?_⟩
      have h1 := (div_lt_iff₀ (h x b hb)).1 hk
      simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      linarith)
    (directed_of_isDirected_le fun i j hij x hx => hmono (by exact_mod_cast hij) x hx)
  exact ⟨k, fun N hN x => hmono hN x (hk (mem_univ x))⟩

/-- The contact volume of a combination of three forms, the third without contact volume. -/
theorem contactVolume_combination (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (hη : Manifold.IsSmoothForm (𝓡 3) η) (a b c : ℝ) (x : M)
    (v : Fin 3 → TangentSpace (𝓡 3) x) :
    contactVolume (a • α + b • β + c • η) x v = a ^ 2 * contactVolume α x v +
      b ^ 2 * contactVolume β x v + c ^ 2 * contactVolume η x v + a * b * crossTerm α β x v +
        a * c * crossTerm α η x v + b * c * crossTerm β η x v := by
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [hv]
  simp only [contactVolume, crossTerm]
  rw [Manifold.extDeriv_add ((hα.const_smul a).add (hβ.const_smul b)) (hη.const_smul c),
    Manifold.extDeriv_add (hα.const_smul a) (hβ.const_smul b), Manifold.extDeriv_smul,
    Manifold.extDeriv_smul, Manifold.extDeriv_smul]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_two,
    ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

variable [T2Space M]

/-- The turning form of the book function has positive cross term with an adapted form that is
positive along the tubes. -/
theorem isPositiveAt_crossTerm_bookFunction (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsSupportingOpenBook.IsAdapted o L π α) {T : Knot.Tube L} (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hpos : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ∀ i, ∀ t ∈ Icc 0 (2 * Real.pi),
      0 < α (T i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ))]) (x : M) :
    IsPositiveAt o (crossTerm α (turningForm (bookFunction π T))) x := by
  by_cases hx : x ∈ T.closedTube
  · obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s 0
    rw [zero_add, zsmul_eq_mul] at hm
    rw [← T.apply_add_int_mul i s m w]
    exact isPositiveAt_crossTerm_tube hB hα hT hπ i _ (hpos w hw i _ ⟨hm.1, hm.2.le⟩)
  · refine isPositiveAt_crossTerm_of_eventuallyEq hB hα
      (contMDiff_bookFunction (fun x hx => (hB.1 x hx).1) hπ) (fun hb => hx ?_) ?_
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hb
      exact mem_iUnion.2 ⟨j, (s, 0), ⟨mem_univ _, by simp⟩, T.core j s⟩
    · filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact bookFunction_of_notMem hπ hy

/-- For thin tubes the turning form of the book function has positive cross terms with two given
forms adapted to the open book. -/
theorem exists_turningForm_crossTerm (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (hβ' : IsSupportingOpenBook.IsAdapted o L π β) :
    ∃ T : Knot.Tube L, (∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) ∧
      ∀ x, IsPositiveAt o (crossTerm α (turningForm (bookFunction π T))) x ∧
        IsPositiveAt o (crossTerm β (turningForm (bookFunction π T))) x := by
  obtain ⟨T, hT, hπ⟩ := hB.2.2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_pos_tube hα T hα'.1).and (eventually_pos_tube hβ T hβ'.1))
  have hr2 : 0 < r / 2 := half_pos hr
  let T' := T.scale (r / 2) hr2.ne'
  have hT' : T'.PreservesOrientation o := Knot.Tube.scale_preservesOrientation' hT hr2
  have hπ' : ∀ i t (w : ℂ), w ≠ 0 → π (T' i (t, w)) = w / (‖w‖ : ℂ) := fun i t w hw => by
    have hc : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr2.ne'
    rw [Knot.Tube.scale_apply, hπ i t _ (mul_ne_zero hc hw), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr2.le, Complex.ofReal_mul, mul_div_mul_left _ _ hc]
  have key : ∀ {γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}, (∀ w ∈ Metric.ball (0 : ℂ) r,
      ∀ i, ∀ t ∈ Icc 0 (2 * Real.pi),
        0 < γ (T i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ))]) →
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ∀ i, ∀ t ∈ Icc 0 (2 * Real.pi),
        0 < γ (T' i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (t, w) ((1 : ℝ), (0 : ℂ))] := by
    intro γ hpos w hw i t ht
    have h := hpos ((r / 2 : ℝ) * w) (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr2.le]
      nlinarith [mem_closedBall_zero_iff.1 hw]) i t ht
    have hs := T.mfderiv_scale (r / 2) hr2.ne' i (t, w) ((1 : ℝ), (0 : ℂ))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mul_zero] at hs
    exact lt_of_lt_of_eq h (congrArg (fun v => γ (T' i (t, w)) ![v]) hs.symm)
  exact ⟨T', hπ', fun x =>
    ⟨isPositiveAt_crossTerm_bookFunction hB hα' hT' hπ' (key fun w hw => (hball w hw).1) x,
      isPositiveAt_crossTerm_bookFunction hB hβ' hT' hπ' (key fun w hw => (hball w hw).2) x⟩⟩

variable [CompactSpace M]

/-- **The path of contact forms** between two forms adapted to one open book: it vanishes where
these forms and the turning form of the book function do. -/
theorem exists_contactPath (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hβ : IsContactForm o β) (hβ' : IsSupportingOpenBook.IsAdapted o L π β) :
    ∃ (T : Knot.Tube L) (A : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) ∧
      (∀ x₀ : M, ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
        Manifold.formInChartB (𝓡 3) x₀ (A p.1) p.2) (univ ×ˢ (extChartAt (𝓡 3) x₀).target)) ∧
      (∀ t, IsContactForm o (A t)) ∧ A 0 = α ∧ A 1 = β ∧
      ∀ x (v : TangentSpace (𝓡 3) x), α x ![v] = 0 → β x ![v] = 0 →
        turningForm (bookFunction π T) x ![v] = 0 → ∀ t, A t x ![v] = 0 := by
  obtain ⟨T, hπ, hpos⟩ := exists_turningForm_crossTerm hB hα.1 hα' hβ.1 hβ'
  have hF := contMDiff_bookFunction (fun x hx => (hB.1 x hx).1) hπ
  have hη := isSmoothForm_turningForm hF
  set η := turningForm (bookFunction π T)
  have hαβ := isSmoothForm_crossTerm hα.1 hβ.1
  obtain ⟨N₁, hN₁⟩ := exists_isPositiveAt_add_smul (o := o) hαβ (isSmoothForm_crossTerm hα.1 hη)
    fun x => (hpos x).1
  obtain ⟨N₂, hN₂⟩ := exists_isPositiveAt_add_smul (o := o) hαβ (isSmoothForm_crossTerm hβ.1 hη)
    fun x => (hpos x).2
  set N := max N₁ N₂
  let s : ℝ → ℝ := Real.smoothTransition
  refine ⟨T, fun t => (1 - s t) • α + s t • β + (N * (s t * (1 - s t))) • η, hπ, fun x₀ => ?_,
    fun t => ?_, by simp [s], by simp [s], fun x v h1 h2 h3 t => ?_⟩
  · have hs : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => s p.1)
        (univ ×ˢ (extChartAt (𝓡 3) x₀).target) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    have hf : ∀ {γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
        Manifold.IsSmoothForm (𝓡 3) γ → ContDiffOn ℝ ∞
          (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Manifold.formInChartB (𝓡 3) x₀ γ p.2)
          (univ ×ˢ (extChartAt (𝓡 3) x₀).target) := fun hγ =>
      (hγ x₀).comp contDiffOn_snd fun p hp => hp.2
    have h1 := contDiffOn_const (c := (1 : ℝ)) (𝕜 := ℝ) (n := ∞)
      (s := (univ : Set ℝ) ×ˢ (extChartAt (𝓡 3) x₀).target)
    refine ((((h1.sub hs).smul (hf hα.1)).add (hs.smul (hf hβ.1))).add
      (((contDiffOn_const (c := N)).mul (hs.mul (h1.sub hs))).smul (hf hη))).congr fun p _ => ?_
    simp only [Manifold.formInChart_add, Manifold.formInChart_smul]
    rfl
  · have h0 : 0 ≤ s t := Real.smoothTransition.nonneg t
    have h1 : 0 ≤ 1 - s t := sub_nonneg.2 (Real.smoothTransition.le_one t)
    refine isContactForm_iff.2 ⟨((hα.1.const_smul _).add (hβ.1.const_smul _)).add
      (hη.const_smul _), fun x b hb => ?_⟩
    rw [contactVolume_combination hα.1 hβ.1 hη, contactVolume_turningForm hF]
    have e1 := hN₁ N (le_max_left _ _) x b hb
    have e2 := hN₂ N (le_max_right _ _) x b hb
    have e3 : 0 < contactVolume α x (frame b) := (isContactForm_iff.1 hα).2 x b hb
    have e4 : 0 < contactVolume β x (frame b) := (isContactForm_iff.1 hβ).2 x b hb
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at e1 e2
    have e5 : 0 < (1 - s t) ^ 2 * contactVolume α x (frame b) +
        s t ^ 2 * contactVolume β x (frame b) := by
      rcases h0.eq_or_lt with h | h
      · rw [← h]
        simpa using e3
      · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    have e6 := mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h1) e1.le
    have e7 := mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h0) e2.le
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, h1, h2, show η x ![v] = 0 from h3, smul_zero, add_zero]

/-- **Contact forms adapted to one open book are isotopic.** -/
theorem isContactIsotopic_of_isAdapted (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hβ : IsContactForm o β) (hβ' : IsSupportingOpenBook.IsAdapted o L π β) :
    IsContactIsotopic o α β := by
  obtain ⟨-, A, -, hs, hA, h0, h1, -⟩ := exists_contactPath hB hα hα' hβ hβ'
  exact ⟨inferInstance, inferInstance, A, hs, hA, h0, h1⟩

/-- Contact structures supported by one open book are isotopic. -/
theorem isContactIsotopic_of_isSupportingOpenBook (hα : IsSupportingOpenBook o α L π)
    (hβ : IsSupportingOpenBook o β L π) : IsContactIsotopic o α β := by
  obtain ⟨-, hB, α', hαα', hα'⟩ := hα
  obtain ⟨-, -, β', hββ', hβ'⟩ := hβ
  have hc : ∀ {γ γ' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
      IsContactIsotopic o γ γ' → IsContactForm o γ' := fun h => by
    obtain ⟨-, -, A, -, hA, -, h1⟩ := h
    exact h1 ▸ hA 1
  exact FloerTheory.ContactIsotopy.isContactIsotopic_trans hαα'
    (FloerTheory.ContactIsotopy.isContactIsotopic_trans
      (isContactIsotopic_of_isAdapted hB (hc hαα') hα' (hc hββ') hβ')
      (FloerTheory.ContactIsotopy.isContactIsotopic_symm hββ'))

end ContactClass
