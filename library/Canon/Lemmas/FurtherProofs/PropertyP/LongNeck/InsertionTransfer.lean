/-
Insertions on manifolds which share a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfTransfer
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number

/-!
# Insertions on a common half

Let two manifolds with long necks share a half, on which regions of insertions lie, and let
connections on them be gauge equivalent on this half.  The gauge transformation carries the elements
of the kernel of the linearised equation on the regions along, and turns the derivatives of the
conditions.

## Main results

* `FurtherProofs.PropertyP.IsKernelValue.transfer`: elements of the kernel are carried along.
* `FurtherProofs.PropertyP.Insertions.IsImage.deriv_eq_turn`: the derivatives of the conditions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

/-- Values of elements of the kernel on the union of two open sets. -/
theorem IsKernelValue.union {O O' : Set M} (hO : IsOpen O) (hO' : IsOpen O')
    {K : TwistedJets (twistForm q) imaginaryForms he} {w w' u : M → FormSpace}
    (h : IsKernelValue he A O K w) (h' : IsKernelValue he A O' K w') (hw : EqOn u w O)
    (hw' : EqOn u w' O') : IsKernelValue he A (O ∪ O') K u := by
  have hd : ∀ {O : Set M} {w : M → FormSpace}, IsOpen O → EqOn u w O → ∀ x ∈ O, ∀ i,
      frameDeriv e i u x = frameDeriv e i w x := fun hO hw x hx i => by
    unfold frameDeriv
    rw [(hw.eventuallyEq_of_mem (hO.mem_nhds hx)).mfderiv_eq]
    rfl
  refine ⟨(h.contMDiffOn.congr hw).union_of_isOpen (h'.contMDiffOn.congr hw') hO hO', ?_, ?_⟩
  · filter_upwards [h.ae_eq, h'.ae_eq] with x h1 h2 hx
    rcases hx with hx | hx
    · simp only [h1 hx, hw hx, hd hO hw x hx]
    · simp only [h2 hx, hw' hx, hd hO' hw' x hx]
  · rintro x (hx | hx)
    · simpa only [hw hx, hd hO hw x hx] using h.eq x hx
    · simpa only [hw' hx, hd hO' hw' x hx] using h'.eq x hx

variable {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MulAction G L]
  {e' : Fin 4 → (x : L) → TangentSpace I x} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I ∞ M'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I M']
  [MulAction G M'] {f : Fin 4 → (x : M') → TangentSpace I x} {hf : IsLocalFrameOn I E ∞ f univ}
  {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph L M'} {A' : Fin 4 → M' → ℍ[ℝ]}
  {B : Fin 4 → L → ℍ[ℝ]} {u v : L → ℍ[ℝ]} {O : Set M} {V : Set L}

/-- **Elements of the kernel are carried along** by gauge transformations. -/
theorem IsKernelValue.transfer [SigmaCompactSpace M']
    {K : TwistedJets (twistForm q) imaginaryForms he} {φ : M → FormSpace}
    (h : IsKernelValue he A O K φ) (hO : IsOpen O) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hi : IsFrameIdentification e' e i) (hk : IsFrameIdentification e' f k) (hV : IsOpen V)
    (hVi : V ⊆ i.source) (hVk : V ⊆ k.source) (hVO : MapsTo i V O) (hu : u ∈ gaugeGroup I q)
    (hv : v ∈ gaugeGroup I q) (hAB : ∀ x ∈ V, ∀ l, A l (i x) = gaugeTransform e' u B l x)
    (hAB' : ∀ x ∈ V, ∀ l, A' l (k x) = gaugeTransform e' v B l x)
    {K' : TwistedJets (twistForm q) imaginaryForms hf}
    (hK : ∀ᵐ y ∂frameVolume f, y ∈ k '' V → K'.1.1 y =
      prolong e' (twistForm fun x => (v x)⁻¹ * u x) (k.symm y) (K.1.1 (i (k.symm y)))) :
    IsKernelValue hf A' (k '' V) K' fun y =>
      twistForm (fun x => (v x)⁻¹ * u x) (k.symm y) (φ (i (k.symm y))) := by
  have hw := inv_mul_mem_gaugeGroup hu hv
  have hBB := gaugeTransform_quotient (e := e') hu hv B
  set w : L → ℍ[ℝ] := fun x => (v x)⁻¹ * u x
  set g : L → FormSpace := fun z => twistForm w z (φ (i z))
  have hφ : ContMDiffOn I 𝓘(ℝ, FormSpace) ∞ (φ ∘ i) V :=
    h.contMDiffOn.comp (hi.contMDiffOn.mono hVi) hVO
  have hg : ContMDiffOn I 𝓘(ℝ, FormSpace) ∞ g V :=
    (contMDiff_twistForm hw).contMDiffOn.clm_apply hφ
  have hgd : ∀ x ∈ V, ∀ j, frameDeriv e' j g x = twistForm w x (frameDeriv e j φ (i x)) +
      frameDeriv e' j (twistForm w) x (φ (i x)) := fun x hx j => by
    have h1 := frameDeriv_fun_bilin e' j (ContinuousLinearMap.id ℝ (FormSpace →L[ℝ] FormSpace))
      ((contMDiff_twistForm hw).mdifferentiableAt (x := x) (by simp))
      ((hφ.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [hi.frameDeriv_comp (hVi hx) j
      ((h.contMDiffOn.contMDiffAt (hO.mem_nhds (hVO hx))).mdifferentiableAt (by simp))] at h1
    exact h1.trans (add_comm _ _)
  have hk' : ∀ x ∈ V, k.symm (k x) = x := fun x hx => k.left_inv (hVk hx)
  have hFd : ∀ x ∈ V, ∀ j, frameDeriv f j (g ∘ k.symm) (k x) = frameDeriv e' j g x :=
    fun x hx j => by
      have h1 := hk.symm.frameDeriv_comp (f := g) (k.map_source (hVk hx)) j (by
        rw [hk' x hx]
        exact (hg.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp))
      rwa [hk' x hx] at h1
  refine ⟨hg.comp (hk.contMDiffOn_symm.mono (image_subset_iff.2 fun x hx => k.map_source (hVk hx)))
    (fun y ⟨x, hx, hxy⟩ => by
      rw [← hxy]
      show k.symm (k x) ∈ V
      rwa [hk' x hx]), ?_, ?_⟩
  · filter_upwards [hK, ae_comp_of_isFrameIdentification (hk.symm.trans hi) h.ae_eq] with y h1 h2 hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h3 : (k.symm.trans i) (k x) = i x := congrArg i (hk' x hx)
    have h4 := h2 ⟨k.map_source (hVk hx), by
      show k.symm (k x) ∈ i.source
      rw [hk' x hx]
      exact hVi hx⟩
    rw [h3] at h4
    have h5 := h1 (mem_image_of_mem k hx)
    rw [hk' x hx, h4 (hVO hx)] at h5
    refine h5.trans (Prod.ext ?_ (funext fun j => ?_))
    · show _ = g (k.symm (k x))
      rw [hk' x hx]
      rfl
    · exact ((hFd x hx j).trans (hgd x hx j)).symm
  · rintro y ⟨x, hx, rfl⟩
    have h1 : ∀ j, frameDeriv f j (fun y => twistForm w (k.symm y) (φ (i (k.symm y)))) (k x) = _ :=
      fun j => (hFd x hx j).trans (hgd x hx j)
    have h2 := deformation_twistForm hw he' (gaugeTransform e' u B) x (φ (i x))
      fun j => frameDeriv e j φ (i x)
    rw [hBB, deformationPotential_comp (he := hf) hk (hVk hx) (hAB' x hx),
      deformationPotential_comp (he := he) hi (hVi hx) (hAB x hx), h.eq _ (hVO hx), map_zero] at h2
    simp only [h1, hk' x hx]
    exact h2

section Conditions

variable [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I L] {ι ι₁ ι₂ κ Φ : Type*}
  [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C₁ : Insertions e' G ι κ Φ}
  {C : Insertions e G ι₁ κ Φ} {C' : Insertions f G ι₂ κ Φ} {g : ι → ι₁} {g' : ι → ι₂}
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q}
  {P₁ : Perturbation (I := I) e' q} {p : ι → L} {y : ι₁ → M} {y' : ι₂ → M'}

/-- **The derivatives of the conditions** on manifolds which share a half, at connections which are
gauge equivalent there. -/
theorem Insertions.IsImage.deriv_eq_turn (h : C₁.IsImage i g C) (h' : C₁.IsImage k g' C')
    (hC : C.IsAdmissible P) (hC' : C'.IsAdmissible P') (hC₁ : C₁.IsAdmissible P₁)
    (hrun : ∀ a k, ∀ y ∈ (C₁.path a k).source, ∀ s, (C₁.path a k).point (s, y) ∈ C₁.region a)
    (he' : IsLocalFrameOn I E ∞ e' univ) (ht₁ : IsTwist e' q) (hB : IsConnection I q B)
    (hi : IsFrameIdentification e' e i) (hk : IsFrameIdentification e' f k)
    (hsi : ∀ a, C₁.region a ⊆ i.source) (hsk : ∀ a, C₁.region a ⊆ k.source)
    (hA : IsConnection I q A) (hA' : IsConnection I q A') (hu : u ∈ gaugeGroup I q)
    (hv : v ∈ gaugeGroup I q)
    (hAB : ∀ a, ∀ x ∈ C₁.region a, ∀ l, A l (i x) = gaugeTransform e' u B l x)
    (hAB' : ∀ a, ∀ x ∈ C₁.region a, ∀ l, A' l (k x) = gaugeTransform e' v B l x)
    (hp : ∀ a, p a ∈ C₁.region a) (hy : ∀ a, y (g a) = i (p a)) (hy' : ∀ a, y' (g' a) = k (p a))
    (hval : C.value q A y = 0) {φ : M → FormSpace} {φ' : M' → FormSpace}
    (hφ : ∀ a, ∀ x ∈ C₁.region a, φ' (k x) = twistForm (fun x => (v x)⁻¹ * u x) x (φ (i x)))
    {ξ : ι₁ → ℍ[ℝ]} {ξ' : ι₂ → ℍ[ℝ]} (hξ : ∀ a, ξ' (g' a) = ξ (g a)) (a : ι) :
    (C'.derivForm q A' (components φ') y' + C'.derivPoints q A' y' ξ') (g' a) =
      conditionTurn Φ (fun a => (v (p a))⁻¹ * u (p a))
        (fun a => ((v (C₁.base a))⁻¹ * u (C₁.base a))⁻¹)
        (fun a => (C.derivForm q A (components φ) y + C.derivPoints q A y ξ) (g a)) a := by
  have hw := inv_mul_mem_gaugeGroup hu hv
  have hBB := gaugeTransform_quotient (e := e') hu hv B
  set w : L → ℍ[ℝ] := fun x => (v x)⁻¹ * u x
  have hB₁ := hB.gaugeTransform ht₁ he' hu
  have h0 : C₁.value q (gaugeTransform e' u B) p = 0 := funext fun a =>
    (h.value_eq hC₁.isTransportWeight hrun (hAB a) (hp a) (hy a)).symm.trans (congrFun hval (g a))
  have h1 := hC₁.derivForm_gaugeTransform ht₁ he' hB₁ (inv_mem_gaugeGroup hw) p
    fun l x => components φ l (i x)
  have h2 := hC₁.derivPoints_gaugeTransform ht₁ he' hB₁ (inv_mem_gaugeGroup hw) p h0
  rw [hBB] at h1 h2
  have h3 := h'.derivForm_eq (q := q) hC₁.isTransportWeight hrun (hAB' a) (u := components φ')
    (v := fun l x => ((w x)⁻¹)⁻¹ * components φ l (i x) * (w x)⁻¹) (fun z hz l => by
      rw [inv_inv]
      exact congrArg (fun b : FormSpace => b l) (hφ a z hz)) (hp a) (hy' a)
  have h4 := h.derivForm_eq (q := q) hC₁.isTransportWeight hrun (hAB a) (u := components φ)
    (fun _ _ _ => rfl) (hp a) (hy a)
  have h5 := h'.derivPoints_eq hk hC₁.isTransportWeight hC'.isTransportWeight hC'.contMDiff_place
    hrun hA' (hAB' a) (hC₁.isOpen_region a) (hsk a) (hp a) (hy' a) ξ'
  have h6 := h.derivPoints_eq hi hC₁.isTransportWeight hC.isTransportWeight hC.contMDiff_place
    hrun hA (hAB a) (hC₁.isOpen_region a) (hsi a) (hp a) (hy a) ξ
  simp only [hξ] at h5
  rw [Pi.add_apply, h3, h1, h5, h2, ContinuousLinearMap.comp_apply]
  simp only [conditionTurn_apply, Pi.add_apply, h4, h6, inv_inv]
  refine Prod.ext ?_ rfl
  simp only [Prod.fst_add, mul_add, add_mul]
  rfl

end Conditions

end FurtherProofs.PropertyP
