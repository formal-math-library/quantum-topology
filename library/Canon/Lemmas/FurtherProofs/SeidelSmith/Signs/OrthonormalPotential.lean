/-
The linearised equation in the normal directions of a crossed section with an orthonormal frame.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Intertwining
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.LinearisedSubmanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedSign
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrthonormalFrame

/-!
# The linearised equation along an orthonormal frame

At a disc of a crossed section the linearised equation in the manifold is written in the frame made
of a frame of the section and the normal frame.  Its term of order zero extends that in the section.
When the normal frame is orthonormal, its normal part is, up to terms that are orthogonal for the
sum of squares, that of the rotation of the frame.

## Main results

* `SeidelSmith.IsCrossedSection.potential_inl`: the term on the vectors of the section.
* `SeidelSmith.IsCrossedSection.fderiv_normal_add`: the equation on the normal vectors.
* `SeidelSmith.IsCrossedSection.sum_mul_potential_inr`: the term on the normal vectors.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open FloerAnalysis.Scaling (mulI)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

section Quadratic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : V →L[ℂ] V →L[ℂ] ℂ}

/-- The symmetric form of a quadratic form that is a sum of squares. -/
theorem add_eq_of_sum_sq {n : ℕ} {k : (Fin n → ℂ) →L[ℝ] V}
    (h : ∀ w, B (k w) (k w) = ∑ i, w i ^ 2) (v w : Fin n → ℂ) :
    B (k v) (k w) + B (k w) (k v) = 2 * ∑ i, w i * v i := by
  have h1 := h (v + w)
  simp only [map_add, add_apply, h, Pi.add_apply, add_sq, Finset.sum_add_distrib] at h1
  rw [Finset.mul_sum]
  linear_combination h1 + Finset.sum_congr rfl fun i _ => show 2 * v i * w i = 2 * (w i * v i) by
    ring

/-- The Cauchy-Riemann derivative of a quadratic form that rotates. -/
theorem add_eq_of_rotation {g : ℝ × ℝ → V} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) {a : ℝ} {S : ℂ}
    (h : ∀ᶠ q in 𝓝 p, B (g q) (g q) = Complex.exp (2 * (a * Complex.I * q.1)) * S) :
    B (fderiv ℝ g p (1, 0) + Complex.I • fderiv ℝ g p (0, 1)) (g p) +
        B (g p) (fderiv ℝ g p (1, 0) + Complex.I • fderiv ℝ g p (0, 1)) =
      2 * (a * Complex.I) * (Complex.exp (2 * (a * Complex.I * p.1)) * S) := by
  have h1 := (B.bilinearRestrictScalars ℝ).hasFDerivAt_of_bilinear hg.hasFDerivAt hg.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp (2 * (a * Complex.I * q.1)) * S) _ p :=
    ((((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.const_mul
      (a * Complex.I)).const_mul 2).cexp).mul_const S
  have h3 := h1.unique (h2.congr_of_eventuallyEq h)
  have h4 : B (g p) (fderiv ℝ g p (1, 0)) + B (fderiv ℝ g p (1, 0)) (g p) =
      S * (Complex.exp (2 * (a * Complex.I * p.1)) * (2 * (a * Complex.I))) := by
    simpa using DFunLike.congr_fun h3 (1, 0)
  have h5 : B (g p) (fderiv ℝ g p (0, 1)) + B (fderiv ℝ g p (0, 1)) (g p) = 0 := by
    simpa using DFunLike.congr_fun h3 (0, 1)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  linear_combination h4 + Complex.I * h5

end Quadratic

namespace IsCrossedSection

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X} {x y : Z}
  {φ : WhitneyClass Aα Aβ x y} {u : C(closedBall (0 : ℂ) 1, Z)} {r : StripRep d Z}
  {r' : StripRep m X}

/-- A constant value near a point and the operator there. -/
theorem operator_eq_potential {k : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin k → ℂ) Y]
    (s : StripRep k Y) (K : EndomorphismPath 𝓘(ℝ, Fin k → ℂ) Y) {ξ : ℝ × ℝ → Fin k → ℂ}
    {w : Fin k → ℂ} {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (h : ∀ᶠ q in 𝓝 p, ξ q = w) : s.operator K ξ p = s.potential p w := by
  have hn : strip ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have h1 : fderivWithin ℝ ξ strip p = 0 := by
    rw [fderivWithin_of_mem_nhds hn, EventuallyEq.fderiv_eq (f₁ := ξ) (f := fun _ => w) h,
      fderiv_const_apply]
  rw [operator_eq_fieldOperator, fieldOperator_apply _ _ _ (mem_of_mem_nhds hn), h1,
    h.self_of_nhds]
  simp

variable (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
  (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J)
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x y φ) (hr : r.IsOver φ)
  (hr' : r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ))
  (hm : r'.map = (crossedRep e c j N r).map) (hf : r'.frame = (crossedRep e c j N r).frame)
  (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) (hl' : r'.IsLinearization J)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] in
/-- The frame on the vectors of the section. -/
theorem frame_inl (hf : r'.frame = (crossedRep e c j N r).frame) (p : ℝ × ℝ) (v : Fin d → ℂ) :
    r'.frame p (e.inl v) =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j (r.map p) (r.frame p v) : Fin m → ℂ) := by
  rw [hf]
  change crossedFrame e j N (r.map p) (blockMap e (r.frame p) (TR.endRotation c p.1) (e.inl v)) = _
  rw [blockMap_inl, crossedFrame_inl]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] in
/-- The frame on the normal vectors. -/
theorem frame_inr (hf : r'.frame = (crossedRep e c j N r).frame) (p : ℝ × ℝ) (w : Fin n → ℂ) :
    r'.frame p (e.inr w) = N (r.map p) (TR.endRotation c p.1 w) := by
  rw [hf]
  change crossedFrame e j N (r.map p) (blockMap e (r.frame p) (TR.endRotation c p.1) (e.inr w)) = _
  rw [blockMap_inr, crossedFrame_inr]

include hJ hu hr hr' hm hf hmap hl'

/-- **The term of order zero extends that in the section.** -/
theorem potential_inl (hl : r.IsLinearization J') {p : ℝ × ℝ} (hp : p ∈ strip) (v : Fin d → ℂ) :
    r'.potential p (e.inl v) = e.inl (r.potential p v) := by
  suffices h0 : EqOn (fun p => r'.potential p (e.inl v)) (fun p => e.inl (r.potential p v))
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) from
    h0.of_subset_closure (hr'.2.2.2.1.continuousOn.clm_apply continuousOn_const)
      (e.inl.continuous.comp_continuousOn (hr.2.2.2.1.continuousOn.clm_apply continuousOn_const))
      (prod_mono Ioo_subset_Icc_self Subset.rfl) strip_subset_closure_interior hp
  intro p hp
  have hps : p ∈ strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  obtain ⟨ξ, hξ, hev, -⟩ := exists_bumpSection hp univ_mem v
  have hinj := (hr'.2.1 p hps).2
  have h1 := mfderiv_frame_operator h.contMDiff h.intertwinesPaths hJ hu.1
    (h.comp_mem_moduliSpace hJ hu).2.2.2 hu.2.2.2 hr' hr (fun q hq => by
      rw [hm]
      exact (congrArg j (hmap q hq)).trans (MaslovTransport.diskExtension_comp j u _).symm)
    hmap hl' hl (fun q _ => by rw [hm]; rfl) (ξ := fun q => e.inl (ξ q))
    (comp_mem_stripSections e.inl (fun _ hz => e.inl_mem_realVectors hz) hξ) hξ
    (fun q _ => (frame_inl hf q (ξ q)).symm) hp
  rw [operator_eq_potential r J' hp hev, operator_eq_potential r' J hp
    (hev.mono fun q hq => congrArg e.inl hq), ← frame_inl hf] at h1
  have h2 := congrArg (r'.coframe p) h1
  have h3 := fun w => DFunLike.congr_fun hinj w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3
  rw [h3, h3] at h2
  exact h2.symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : V →L[ℂ] V →L[ℂ] ℂ} {a : ℝ}

omit hr in
/-- **The equation on the normal vectors.**  A map that is holomorphic and zero on the section
carries the turned normal vectors to solutions up to the normal part of the term of order zero. -/
theorem fderiv_normal_add {F : X → V} {O : Set X} (hO : IsOpen O)
    (hF : ContMDiffOn 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, V) ∞ F O) (hFJ : IsHolomorphicForOn J F O)
    (hF0 : ∀ z, j z ∈ O → F (j z) = 0) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hpO : j (r.map p) ∈ O) (w : Fin n → ℂ) {g : ℝ × ℝ → V}
    (hg : ∀ᶠ q in 𝓝 p, g q = derivAt F (j (r.map q)) (N (r.map q) (TR.endRotation c q.1 w))) :
    DifferentiableAt ℝ g p ∧ fderiv ℝ g p (1, 0) + Complex.I • fderiv ℝ g p (0, 1) =
      derivAt F (j (r.map p)) (N (r.map p)
        (TR.endRotation c p.1 (e.snd (r'.potential p (e.inr w))))) := by
  have hps : p ∈ strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  obtain ⟨σ, hσ, hev, -⟩ := exists_bumpSection hp univ_mem w
  set ξ : ℝ × ℝ → Fin m → ℂ := fun q => e.inr (σ q)
  have hξ : ξ ∈ stripSections m :=
    comp_mem_stripSections e.inr (fun _ hz => e.inr_mem_realVectors hz) hσ
  -- the derivative of the map to `V`
  obtain ⟨h1, h2⟩ := variation_equation (A := fun _ => mulI V) hJ
    (h.comp_mem_moduliSpace hJ hu).2.2.2 hr' (fun q hq => by
      rw [hm]
      exact (congrArg j (hmap q hq)).trans (MaslovTransport.diskExtension_comp j u _).symm)
    hl' hO hF hp (by rw [hm]; exact hpO) (differentiableAt_const _)
    (fun x hx v => by
      obtain ⟨D, hD, hI⟩ := hFJ x hx
      rw [hD.mfderiv]
      exact hI _ hps.1 v) hξ
  rw [fderiv_const_apply, zero_apply, zero_apply, add_zero] at h2
  have hvar : variation F r' ξ =ᶠ[𝓝 p] g := by
    filter_upwards [hg, hev] with q hq hσq
    rw [hq]
    change derivAt F (r'.map q) (r'.frame q (e.inr (σ q))) = _
    rw [frame_inr hf, hm, hσq]
    rfl
  refine ⟨h1.congr_of_eventuallyEq hvar.symm, ?_⟩
  rw [← hvar.fderiv_eq]
  refine h2.trans ?_
  -- the map to `V` is zero on the section
  have hj : ∀ v : Fin d → ℂ, derivAt F (j (r.map p))
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j (r.map p) v) = 0 := fun v => by
    have h4 : F ∘ j =ᶠ[𝓝 (r.map p)] fun _ => 0 := by
      filter_upwards [j.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hpO)]
        with z hz using hF0 z hz
    have h5 := mfderiv_comp (r.map p) ((hF.contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt
      (by simp)) ((h.contMDiff (r.map p)).mdifferentiableAt (by simp))
    rw [h4.mfderiv_eq, mfderiv_const] at h5
    exact (DFunLike.congr_fun h5 v).symm
  set P := r'.potential p (e.inr w)
  have h5 : r'.frame p P = r'.frame p (e.inl (e.fst P)) + r'.frame p (e.inr (e.snd P)) := by
    rw [← map_add, e.inl_add_inr]
  change derivAt F (r'.map p) (r'.frame p (r'.operator J ξ p)) = _
  rw [operator_eq_potential r' J hp (hev.mono fun q hq => congrArg e.inr hq), h5, frame_inl hf,
    frame_inr hf, hm]
  exact (map_add (derivAt F (j (r.map p))) _ _).trans ((congrArg (· + _) (hj _)).trans
    (zero_add _))

/-- **The normal part of the term of order zero** is that of the rotation of the frame, up to terms
that are orthogonal for the sum of squares. -/
theorem sum_mul_potential_inr (hc : c = fun _ => a)
    (hN : ∀ z, ∃ (f : X → V) (O : Set X), j z ∈ O ∧ IsOrthonormalFor J j N B f O) {p : ℝ × ℝ}
    (hp : p ∈ strip) (w : Fin n → ℂ) :
    ∑ i, w i * e.snd (r'.potential p (e.inr w)) i = a * Complex.I * ∑ i, w i ^ 2 := by
  suffices h0 : EqOn (fun p => ∑ i, w i * e.snd (r'.potential p (e.inr w)) i)
      (fun _ => a * Complex.I * ∑ i, w i ^ 2) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) from
    h0.of_subset_closure (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      ((continuous_apply i).comp_continuousOn (e.snd.continuous.comp_continuousOn
        (hr'.2.2.2.1.continuousOn.clm_apply continuousOn_const)))) continuousOn_const
      (prod_mono Ioo_subset_Icc_self Subset.rfl) strip_subset_closure_interior hp
  intro p hp
  have hn : strip ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  obtain ⟨F, O, hzO, hO⟩ := hN (r.map p)
  -- the normal frame
  let k : Z → (Fin n → ℂ) →L[ℝ] V := fun z =>
    (show (Fin m → ℂ) →L[ℝ] V from derivAt F (j z)).comp (N z)
  have hk : ∀ z, j z ∈ O → ∀ w, B (k z w) (k z w) = ∑ i, w i ^ 2 := hO.apply_normal
  obtain ⟨h1, h2⟩ := h.fderiv_normal_add hJ hu hr' hm hf hmap hl' hO.isOpen hO.contMDiffOn
    hO.isHolomorphicForOn hO.apply_section hp hzO w (g := fun q => k (r.map q)
      (TR.endRotation c q.1 w)) (Eventually.of_forall fun _ => rfl)
  have hO' : ∀ᶠ q in 𝓝 p, j (r.map q) ∈ O := by
    have h3 := (j.continuous.comp_continuousOn (continuousOn_map hr)).continuousAt hn
    exact h3.preimage_mem_nhds (hO.isOpen.mem_nhds hzO)
  have hrot : ∀ (s : ℝ) (v w : Fin n → ℂ), ∑ i, TR.endRotation c s v i * TR.endRotation c s w i =
      Complex.exp (2 * (a * Complex.I * s)) * ∑ i, v i * w i := fun s v w => by
    rw [two_mul, Complex.exp_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TR.endRotation_apply, TR.endRotation_apply, hc]
    ring
  have h3 := add_eq_of_rotation (B := B) (a := a) (S := ∑ i, w i ^ 2) h1 (by
    filter_upwards [hO'] with q hq
    rw [hk _ hq]
    simpa only [sq] using hrot q.1 w w)
  have h4 : derivAt F (j (r.map p)) (N (r.map p)
      (TR.endRotation c p.1 (e.snd (r'.potential p (e.inr w))))) =
      k (r.map p) (TR.endRotation c p.1 (e.snd (r'.potential p (e.inr w)))) := rfl
  rw [h2, h4, add_eq_of_sum_sq (hk _ hzO), hrot] at h3
  have h7 := Complex.exp_ne_zero (2 * (a * Complex.I * p.1))
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h7) ?_
  change _ * ∑ i, w i * e.snd (r'.potential p (e.inr w)) i =
    _ * (a * Complex.I * ∑ i, w i ^ 2)
  linear_combination h3

end IsCrossedSection

end SeidelSmith
