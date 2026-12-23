/-
Tangent vectors of a shifted submanifold that move one plane only.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Bend
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.FrameFields
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Shift

/-!
# Tangent vectors over one plane

The tangent spaces of a submanifold over the axes of the planes split over the planes, smoothly.  So
do those of the shifted submanifold.  Where the submanifold is a product with an axis of a plane,
the vectors of this axis are tangent to it.

## Main definitions and results

* `SymplecticKhovanov.shiftedPart`: the part in `M` of the tangent vectors over one plane.
* `SymplecticKhovanov.join_shiftedPart_mem_tangentVectors`: the splitting after the shift.
* `SymplecticKhovanov.IsResolved.single_mem_tangentVectors`: the vectors of the axes.
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients FarFloer.Signs FloerAnalysis SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

/-- A field of endomorphisms that is smooth in charts is smooth on the tangent bundle. -/
theorem contMDiff_endomorphism {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ X]
    {P : X → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hP : ∀ x₀, ContDiffOn ℝ ∞ (coefficients (fun _ => P) x₀)
      (PathSpace.chartDomain (Fin n → ℂ) x₀)) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ).tangent 𝓘(ℝ, Fin n → ℂ).tangent ∞
      fun v : TangentBundle 𝓘(ℝ, Fin n → ℂ) X =>
        (⟨v.1, P v.1 v.2⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) X) := by
  have h := contMDiffOn_of_coefficients (P := ℝ) (U := univ) (J := fun _ _ => P) fun x₀ =>
    (hP x₀).comp contDiff_snd.contDiffOn fun a ha => ha.2
  exact contMDiffOn_univ.1 (h.comp ((contMDiff_const (c := (0 : ℝ))).prodMk
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)).contMDiffOn
      fun a _ => ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, mem_univ _⟩)

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The derivative of the shift. -/
def shiftDeriv (r : ℝ) (p : M × (Fin N → ℂ)) : (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ) :=
  mfderiv 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, Fin (d + N) → ℂ) (shiftPlanes r) p

/-- The velocity of a curve in a vector space. -/
theorem hasDerivAt_velocity {b : ℝ → Fin N → ℂ} (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) ∞ b)
    (j : Fin N) : HasDerivAt (fun τ => b τ j) (SeidelSmith.velocity b j) 0 := by
  have h : SeidelSmith.velocity (d := N) b = deriv b 0 :=
    congrArg (fun L : ℝ →L[ℝ] Fin N → ℂ => L 1) mfderiv_eq_fderiv
  rw [h]
  exact hasDerivAt_pi.1 (hb.contDiff.differentiable (by simp) 0).hasDerivAt j

/-- Shifted curves are smooth. -/
theorem contMDiff_shift_curve (r : ℝ) {b : ℝ → Fin N → ℂ}
    (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) ∞ b) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) ∞ fun τ j => diagonalShift r (b τ j) :=
  (contDiff_pi.2 fun j => contDiff_diagonalShift.comp (contDiff_const.prodMk
    ((contDiff_apply ℝ ℂ j).comp hb.contDiff))).contMDiff

/-- The derivative of the shift on the velocity of a curve. -/
theorem shiftDeriv_velocity (r : ℝ) {c : ℝ → M} {b : ℝ → Fin N → ℂ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ c) (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) ∞ b) :
    shiftDeriv r (c 0, b 0) (joinEquiv d N (SeidelSmith.velocity c, SeidelSmith.velocity b)) =
      joinEquiv d N (SeidelSmith.velocity c,
        SeidelSmith.velocity fun τ j => diagonalShift r (b τ j)) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) ∞ fun τ => (c τ, b τ) :=
    contMDiff_curve_iff.2 ⟨hc, hb⟩
  have h1 := ((contMDiff_shiftPlanes (d := d) (N := N) (M := M)).comp
    ((contMDiff_const (c := r)).prodMk contMDiff_id)).mdifferentiableAt (x := (c 0, b 0)) (by simp)
  have h2 := (h1.hasMFDerivAt.comp (0 : ℝ)
    (hγ.mdifferentiableAt (x := (0 : ℝ)) (by simp)).hasMFDerivAt).mfderiv
  rw [← velocity_prodMk (hc.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)),
    ← velocity_prodMk (hc.mdifferentiableAt (by simp))
      ((contMDiff_shift_curve r hb).mdifferentiableAt (by simp))]
  exact (congrArg (fun L : ℝ →L[ℝ] Fin (d + N) → ℂ => L 1) h2).symm

/-- The part in `M` of the tangent vectors over one plane of a submanifold shifted by `r`, from
endomorphisms `P` that split those of the submanifold. -/
def shiftedPart (r : ℝ)
    (P : M × (Fin N → ℂ) → (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ)) (p : M × (Fin N → ℂ)) :
    (Fin (d + N) → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (joinSplitting d N).fst.comp ((P (shiftPlanes (-r) p)).comp (shiftDeriv (-r) p))

/-- **The tangent spaces of a shifted submanifold split over the planes.** -/
theorem join_shiftedPart_mem_tangentVectors {V : Set (M × (Fin N → ℂ))} {k : Fin N}
    {P : M × (Fin N → ℂ) → (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ)}
    (hP : ∀ p ∈ V, ∀ v ∈ tangentVectors (d := d + N) V p, P p v ∈ tangentVectors (d := d + N) V p ∧
      ((joinEquiv d N).symm (P p v)).2 = Pi.single k (((joinEquiv d N).symm v).2 k))
    {r : ℝ} {p : M × (Fin N → ℂ)} {w : Fin (d + N) → ℂ}
    (hw : w ∈ tangentVectors (d := d + N) (shiftPlanes r '' V) p) :
    joinEquiv d N (shiftedPart r P p w, Pi.single k (((joinEquiv d N).symm w).2 k)) ∈
      tangentVectors (d := d + N) (shiftPlanes r '' V) p := by
  have hj : ∀ a b, (joinEquiv d N).symm (joinEquiv d N (a, b)) = (a, b) := fun a b =>
    (joinEquiv d N).symm_apply_apply _
  obtain ⟨c, b, hc, hb, hS, rfl, rfl⟩ := mem_tangentVectors_iff.1 hw
  -- the curve before the shift
  set b' : ℝ → Fin N → ℂ := fun τ j => diagonalShift (-r) (b τ j) with hb'
  have hbb : ∀ τ j, diagonalShift r (b' τ j) = b τ j := fun τ j => by
    simpa using diagonalShift_neg_diagonalShift (-r) (b τ j)
  have hV : ∀ τ, (c τ, b' τ) ∈ V := fun τ => by
    obtain ⟨p, hp, h⟩ := hS τ
    have h1 := congrArg (shiftPlanes (-r)) h
    rw [shiftPlanes_neg_shiftPlanes] at h1
    rwa [h1] at hp
  obtain ⟨h1, h2⟩ := hP _ (hV 0) _
    (mem_tangentVectors_iff.2 ⟨c, b', hc, contMDiff_shift_curve (-r) hb, hV, rfl, rfl⟩)
  obtain ⟨e, f, he, hf, hS', h0, h3⟩ := mem_tangentVectors_iff.1 h1
  rw [h3, hj, hj] at h2
  replace h2 : SeidelSmith.velocity f = Pi.single k (SeidelSmith.velocity b' k) := h2
  obtain ⟨h0, h0'⟩ : e 0 = c 0 ∧ f 0 = b' 0 := Prod.ext_iff.1 h0
  refine mem_tangentVectors_iff.2 ⟨e, fun τ j => diagonalShift r (f τ j), he,
    contMDiff_shift_curve r hf, fun τ => ⟨_, hS' τ, rfl⟩, Prod.ext h0 (funext fun j => ?_), ?_⟩
  · exact (congrArg (diagonalShift r) (congrFun h0' j)).trans (hbb 0 j)
  refine congrArg (joinEquiv d N) (Prod.ext ?_ (funext fun j => ?_))
  · refine (congrArg (fun v => (joinSplitting d N).fst (P (c 0, b' 0) v))
      (shiftDeriv_velocity (-r) hc hb)).trans ((congrArg (joinSplitting d N).fst h3).trans ?_)
    show _ = SeidelSmith.velocity e
    exact congrArg Prod.fst (hj (SeidelSmith.velocity e) (SeidelSmith.velocity f))
  · have h5 : HasFDerivAt (diagonalShift r) (fderiv ℝ (diagonalShift r) (b' 0 j)) (b' 0 j) :=
      ((contDiff_diagonalShift.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) _).hasFDerivAt
    have h6 := (h5.comp_hasDerivAt (0 : ℝ) (hasDerivAt_velocity (contMDiff_shift_curve (-r) hb)
      j)).congr_of_eventuallyEq (.of_forall fun τ => (hbb τ j).symm)
    rw [← h0'] at h5
    have h7 := h5.comp_hasDerivAt (0 : ℝ) (hasDerivAt_velocity hf j)
    rw [hj]
    show (Pi.single k (SeidelSmith.velocity b k) : Fin N → ℂ) j =
      SeidelSmith.velocity (fun τ j => diagonalShift r (f τ j)) j
    rw [← h7.unique (hasDerivAt_velocity (contMDiff_shift_curve r hf) j), h2, h0']
    obtain rfl | hjk := eq_or_ne j k
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      exact (hasDerivAt_velocity hb j).unique h6
    · rw [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk, map_zero]

/-- The splitting along a strip is smooth. -/
theorem contDiffOn_shiftedPart [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {Tα Tβ : Set (M × (Fin N → ℂ))}
    {x y : M × (Fin N → ℂ)} {φ : WhitneyClass Tα Tβ x y} {r : StripRep (d + N) (M × (Fin N → ℂ))}
    (hr : r.IsOver φ) {P : M × (Fin N → ℂ) → (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ)}
    (hP : ∀ x₀, ContDiffOn ℝ ∞ (coefficients (fun _ => P) x₀)
      (PathSpace.chartDomain (Fin (d + N) → ℂ) x₀)) (s : ℝ) {ξ : ℝ × ℝ → Fin (d + N) → ℂ}
    (hξ : ContDiffOn ℝ ∞ ξ strip) : ContDiffOn ℝ ∞ (fun q =>
      r.coframe q (joinEquiv d N (shiftedPart s P (r.map q) (r.frame q (ξ q)), 0))) strip := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, Fin (d + N) → ℂ) 1 (M × (Fin N → ℂ)) := IsManifold.of_le (n := ∞) (by simp)
  refine contDiffOn_coframe hr ?_
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + N) → ℂ).tangent ∞ (fun q =>
      (⟨r.map q, r.frame q (ξ q)⟩ : TangentBundle 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ)))) strip :=
    hr.2.2.1.comp (contDiffOn_id.prodMk hξ).contMDiffOn fun q hq => ⟨hq, mem_univ _⟩
  have h2 := (((contMDiff_shiftPlanes (d := d) (N := N) (M := M)).comp
    ((contMDiff_const (c := -s)).prodMk contMDiff_id)).contMDiff_tangentMap (m := ∞)
      (by simp)).comp_contMDiffOn h1
  have h3 := (contMDiff_endomorphism hP).comp_contMDiffOn h2
  have h4 := ((contMDiff_fst.comp (contMDiff_ofJoined (d := d) (n := N) (M := M)
    (B := Fin N → ℂ))).contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn h3
  have hz : ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ).tangent ∞
      fun ζ : Fin N → ℂ => (⟨ζ, 0⟩ : TangentBundle 𝓘(ℝ, Fin N → ℂ) (Fin N → ℂ)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin N → ℂ) : (Fin N → ℂ) → Type _)
  have h5 := hz.comp_contMDiffOn ((contMDiff_snd.comp (contMDiff_ofJoined (d := d) (n := N) (M := M)
    (B := Fin N → ℂ))).comp_contMDiffOn
      ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin (d + N) → ℂ))).comp_contMDiffOn h1))
  refine (contMDiff_joinTangent.comp_contMDiffOn (h4.prodMk h5)).congr fun q hq => ?_
  exact congrArg (fun A : (Fin (d + N) → ℂ) →L[ℝ] Fin d → ℂ => (⟨r.map q, joinEquiv d N
    (A (P (shiftPlanes (-s) (r.map q)) (shiftDeriv (-s) (r.map q) (r.frame q (ξ q)))), 0)⟩ :
      TangentBundle 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))))
    (hasMFDerivAt_joinFst (n := N) (shiftPlanes (-s) (r.map q))).mfderiv.symm

/-- The shift is a translation near the common points of the axes and the lines. -/
theorem diagonalShift_of_sq_le (r : ℝ) {ζ : ℂ} (h : (ζ.re - ζ.im) ^ 2 ≤ 8) :
    diagonalShift r ζ = ζ - r * (1 + Complex.I) := by
  rw [diagonalShift, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The velocity of a constant curve. -/
theorem velocity_const (m : M) : SeidelSmith.velocity (d := d) (fun _ : ℝ => m) = 0 :=
  congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) (hasMFDerivAt_const m (0 : ℝ)).mfderiv

/-- Curves in one plane have tangent vectors in that plane. -/
theorem single_mem_tangentVectors {S : Set (M × (Fin N → ℂ))} {p : M × (Fin N → ℂ)} {k : Fin N}
    {b : ℝ → ℂ} (hb : ContDiff ℝ ∞ b) (h0 : b 0 = p.2 k) {z : ℂ} (hz : HasDerivAt b z 0)
    (hS : ∀ τ, (p.1, Function.update p.2 k (b τ)) ∈ S) :
    joinEquiv d N (0, Pi.single k z) ∈ tangentVectors (d := d + N) S p := by
  have hb' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin N → ℂ) ∞ fun τ => Function.update p.2 k (b τ) :=
    (contDiff_pi.2 fun j => by
      obtain rfl | hj := eq_or_ne j k
      · simpa using hb
      · simpa [Function.update_of_ne hj] using contDiff_const).contMDiff
  refine mem_tangentVectors_iff.2 ⟨fun _ => p.1, _, contMDiff_const, hb', hS,
    Prod.ext rfl (by simp [h0]), congrArg (joinEquiv d N)
      (Prod.ext (velocity_const p.1).symm (funext fun j => ?_))⟩
  refine HasDerivAt.unique ?_ (hasDerivAt_velocity hb' j)
  obtain rfl | hj := eq_or_ne j k
  · simpa using hz
  · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (0 : ℝ) (p.2 j)

/-- **The vectors of the axes** are tangent to the shifted submanifold, where it is a product with
an axis. -/
theorem IsResolved.single_mem_tangentVectors {L : (Fin N → Bool) → Set M}
    {V : Set (M × (Fin N → ℂ))} (hV : IsResolved (d := d) L V) {p : M × (Fin N → ℂ)}
    (hp : p ∈ shiftPlanes 1 '' V) {k : Fin N}
    (hk : p.2 k = 1 - Complex.I ∨ p.2 k = -1 + Complex.I) (a : ℝ) :
    joinEquiv d N (0, Pi.single k (a * (p.2 k + (1 + Complex.I)))) ∈
      tangentVectors (d := d + N) (shiftPlanes 1 '' V) p := by
  obtain ⟨p, hp, rfl⟩ := hp
  have h1 : p.2 k = 2 ∨ p.2 k = 2 * Complex.I := by
    have h := diagonalShift_neg_diagonalShift 1 (p.2 k)
    obtain hk | hk := hk
    · left
      rw [← h, (show diagonalShift 1 (p.2 k) = _ from hk), diagonalShift_of_sq_le _ (by norm_num)]
      push_cast
      ring
    · right
      rw [← h, (show diagonalShift 1 (p.2 k) = _ from hk), diagonalShift_of_sq_le _ (by norm_num)]
      push_cast
      ring
  have h2 : ∀ c : ℝ, |c - 1| ≤ 1 / 4 → diagonalShift 1 (c * p.2 k) = c * p.2 k - (1 + Complex.I) ∧
      1 / 2 ≤ ‖c * p.2 k‖ := fun c hc => by
    have h3 := abs_le.1 hc
    constructor
    · rw [diagonalShift_of_sq_le, Complex.ofReal_one, one_mul]
      obtain h | h := h1 <;> · rw [h]; simp; nlinarith
    · have h4 : ‖p.2 k‖ = 2 := by obtain h | h := h1 <;> simp [h]
      rw [norm_mul, Complex.norm_real, h4, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  set c : ℝ → ℝ := fun τ => 1 + Real.sin (4 * a * τ) / 4 with hc
  have h3 : ∀ τ, |c τ - 1| ≤ 1 / 4 := fun τ => by
    rw [hc, add_sub_cancel_left, abs_div, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) zero_le_four
  have h4 : HasDerivAt c a 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).const_mul
      (4 * a)).sin.div_const 4).const_add 1).congr_deriv ?_
    simp
  have h5 : (shiftPlanes 1 p).2 k = p.2 k - (1 + Complex.I) := by
    simpa [shiftPlanes] using (h2 1 (by simp)).1
  refine SymplecticKhovanov.single_mem_tangentVectors (b := fun τ => c τ * p.2 k - (1 + Complex.I))
    ?_ ?_ ?_ fun τ => ⟨(p.1, Function.update p.2 k (c τ * p.2 k)),
      hV.update_mem p hp k ?_ _ (h2 _ (h3 τ)).2, Prod.ext rfl (funext fun j => ?_)⟩
  · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 4))).mul
        contDiff_const).sub contDiff_const
  · rw [h5]
    simp [hc]
  · rw [h5, sub_add_cancel]
    exact (h4.ofReal_comp.mul_const (p.2 k)).sub_const _
  · simpa using (h2 1 (by simp)).2
  · obtain rfl | hj := eq_or_ne j k
    · simpa [shiftPlanes] using (h2 _ (h3 τ)).1
    · simp [shiftPlanes, Function.update_of_ne hj]

/-- The vectors of a line are tangent to the product of the lines. -/
theorem single_mem_tangentVectors_antidiagonal {L₀ : Set M} {p : M × (Fin N → ℂ)}
    (hp : p ∈ L₀ ×ˢ antidiagonal N) (k : Fin N) {z : ℂ} (hz : z.re + z.im = 0) :
    joinEquiv d N (0, Pi.single k z) ∈
      tangentVectors (d := d + N) (L₀ ×ˢ antidiagonal N) p := by
  refine single_mem_tangentVectors (b := fun τ : ℝ => p.2 k + τ * z)
    (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)) (by simp)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).const_add (p.2 k))
    fun τ => ⟨hp.1, fun j => ?_⟩
  obtain rfl | hj := eq_or_ne j k
  · have h := hp.2 j
    simp
    linear_combination h + τ * hz
  · simpa [Function.update_of_ne hj] using hp.2 j

/-- The tangent vectors of the product of the lines. -/
theorem re_add_im_of_mem_tangentVectors {L₀ : Set M} {p : M × (Fin N → ℂ)} {w : Fin (d + N) → ℂ}
    (hw : w ∈ tangentVectors (d := d + N) (L₀ ×ˢ antidiagonal N) p) (k : Fin N) :
    (((joinEquiv d N).symm w).2 k).re + (((joinEquiv d N).symm w).2 k).im = 0 := by
  obtain ⟨c, b, hc, hb, hS, rfl, rfl⟩ := mem_tangentVectors_iff.1 hw
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have h := hasDerivAt_velocity hb k
  have h1 := (Complex.reCLM + Complex.imCLM).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun τ => (hS τ).2 k))

end SymplecticKhovanov
