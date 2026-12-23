/-
The index of the deformation operator with a limit which is trivial up to sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.ProductEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ConnectionIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TrivialDegree

/-!
# The index and the charge

On a framed four-manifold with a product end let a connection have a limit on the slices with a
trivialisation.  The rotations carry the operator on the slices at the limit to that at the zero
connection.  If the latter has no kernel, the deformation operator is Fredholm, and its index is
that at the zero connection plus twice the charge.

## Main results

* `FurtherProofs.PropertyP.IsTrivialisation.exists_intertwines`: the rotations.
* `FurtherProofs.PropertyP.IsTrivialisation.boundedFlow_eq`: the spectral flow to the limit.
* `FurtherProofs.PropertyP.IsProductEnd.index_deformationOperator_eq`: the index and the charge.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow InstantonFloer.Closed

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {G : Type*} [CommGroup G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {β : Fin 3 → N → ℍ[ℝ]}
  {T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- A perturbation is the term of an intertwining map. -/
theorem intertwines_of_perturbed {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {K : 𝓗 →L[ℝ] 𝓗}
    {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} (h : Intertwines j (perturbed j T K) j T U 0) : Intertwines j T j T U K :=
  ⟨fun a => by simpa [perturbed] using h.map a, h.inv⟩

/-- Operators which an isometry carries to an injective one are injective. -/
theorem injective_perturbed_of_intertwines {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T T' : X →L[ℝ] 𝓗} {K : 𝓗 →L[ℝ] 𝓗}
    {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} (hi : Intertwines j T j T' U K) (hj : Function.Injective j)
    (hT' : Function.Injective T') : Function.Injective (perturbed j T K) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => hj ?_
  obtain ⟨a', h1, h2⟩ := hi.map a
  have h3 : T a + K (j a) = 0 := ha
  rw [h3, map_zero] at h2
  obtain rfl := (injective_iff_map_eq_zero _).1 hT' a' h2
  rw [map_zero] at h1 ⊢
  exact U.map_eq_zero_iff.1 h1.symm

/-- **A trivialisation carries the operators on the slices along.** -/
theorem IsTrivialisation.exists_intertwines (ht : IsTwist f.toFun q)
    (h : IsTrivialisation (𝓡 3) f.toFun q β univ T) (hβ : IsConnection (𝓡 3) q β) :
    ∃ U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) ≃ₗᵢ[ℝ]
        ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)),
      (∀ w, (U w : Lp FormSpace 2 (frameVolume f.toFun)) =ᵐ[frameVolume f.toFun] fun x =>
        mapForm (T x) (w.1 x)) ∧
      Intertwines (twistedValue (twistForm q) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame)
        (twistedValue (twistForm q) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame) U
          (connectionTerm ht f.isFrame hβ) := by
  have hm : ContDiff ℝ ∞ mapForm := isBoundedLinearMap_mapForm.contDiff
  obtain ⟨g, hg, hgq, hgT, -⟩ := h.exists_mem_gaugeGroup (fun l => (hβ l).2.1) ht.ne_zero
  let C : N → FormSpace →L[ℝ] FormSpace := fun y =>
    componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g y)) (g y))
  have hC := (isTwistedField_conjugation hg (q := q) fun c x => Or.inl (hgq c x)).2
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ fun y => mapForm (T y) :=
    hm.comp_contMDiff h.contMDiff
  have hFt : IsTwistedField (fun y => mapForm (T y)) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms := by
    refine ⟨fun y v hv i => ?_, fun c y v => ?_⟩
    · obtain ⟨p, hp, hT⟩ := h.exists_eq y (mem_univ y)
      have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
      rw [mapForm_apply, hT, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
      exact hv i
    · ext i : 1
      exact h.smul_eq c y (mem_univ y) (v i)
  have hG : IsGaugeField (I := 𝓡 3) sliceSymbol (fun y => mapForm (T y))
      (fun y => mapForm (T y) ∘L C y) := by
    refine ⟨hF, hF.clm_comp (isGaugeField_slice hg).smooth', fun y v => ?_, fun y v => ?_,
      fun y l v => (deformationSymbol_mapForm (T y) l.succ v).symm⟩
    · obtain ⟨p, hp, hT⟩ := h.exists_eq y (mem_univ y)
      have h1 : mapForm (T y) v = twistForm (fun _ : N => p) y v := by
        ext i : 1
        exact hT _
      rw [h1, norm_twistForm_apply hp]
    · ext i : 1
      show T y (T y (star (g y) * v i * g y)) = v i
      rw [hgT]
      simp only [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
      rw [mul_assoc, mul_star_of_mem_gaugeGroup hg, mul_one]
  have hd : ∀ l y v, frameDeriv f.toFun l (fun y => mapForm (T y)) y v =
      mapForm (T y) (mapForm (bracketWith (β l y)) v) := fun l y v => by
    ext i : 1
    have h2 := frameDeriv_clm_apply (e := f.toFun) (i := l) (PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin 4 => ℍ[ℝ]) i ∘L ContinuousLinearMap.apply ℝ FormSpace v)
        (hF.mdifferentiableAt (x := y) (by simp))
    exact h2.symm.trans (h.frameDeriv_eq l y (mem_univ y) (v i))
  have hFC : IsTwistedField (fun y => mapForm (T y) ∘L C y) (twistForm q) imaginaryForms
      (twistForm q) imaginaryForms :=
    ⟨fun y v hv => hFt.mem y _ (hC.mem y v hv), fun c y v => by
      show mapForm (T (c • y)) (C (c • y) (twistForm q c v)) = _
      rw [hC.smul, hFt.smul]
      rfl⟩
  obtain ⟨U, hU, hi⟩ := exists_intertwines_field ht hG hFt hFC
      (coeFn_connectionTerm ht f.isFrame hβ)
      (coeFn_connectionTerm ht f.isFrame (isConnection_zero _)) fun y v w => by
    have h0 : sliceBracket (0 : Fin 3 → N → ℍ[ℝ]) y (mapForm (T y) v) = 0 := by
      rw [sliceBracket_zero, _root_.zero_apply]
    have h6 : ∀ l (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v, sliceSymbol l (mapForm L v) =
        mapForm L (sliceSymbol l v) := fun l L v => deformationSymbol_mapForm L l.succ v
    have h7 := sliceField_mapForm f.isFrame (T y) y v
    set P := halfField f.isFrame sliceSymbol y + sliceField f.isFrame y
    simp only [hd, h0, h7, h6, map_add, Finset.sum_add_distrib, sliceBracket_eq_sum, map_sum]
    abel
  rw [perturbed_connectionTerm_zero] at hi
  exact ⟨U, hU, intertwines_of_perturbed hi⟩

/-- **The flow on the slices to a connection with a trivialisation.** -/
theorem IsTrivialisation.boundedFlow_eq (ht : IsTwist f.toFun q)
    (h : IsTrivialisation (𝓡 3) f.toFun q β univ T) (hβ : IsConnection (𝓡 3) q β) {a b : G}
    {p p' : N → ℍ[ℝ]} (hp : IsOddPair a b p p') :
    (boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame)
      (connectionTerm ht f.isFrame (isConnection_zero _)) (connectionTerm ht f.isFrame hβ) : ℝ) =
        2 * ((2 * Real.pi ^ 2)⁻¹ *
          ∫ y, ⟪β 0 y, β 1 y * β 2 y⟫ ∂frameVolume f.toFun) := by
  have hc : IsConnection (𝓡 3) q (0 : Fin 3 → N → ℍ[ℝ]) := isConnection_zero _
  obtain ⟨g, hg, hgq, hgT, hgβ⟩ := h.exists_mem_gaugeGroup (fun l => (hβ l).2.1) ht.ne_zero
  obtain ⟨U, hU, hi⟩ := h.exists_intertwines ht hβ
  have hR := compactResolvent_sliceOperator ht f.isFrame
  have h0 : IsConnection (𝓡 3) q (gaugeTransform f.toFun g 0) :=
    hc.gaugeTransform ht f.isFrame ⟨hg.1, hg.2, hgq⟩
  obtain ⟨V, hV, hi'⟩ := exists_intertwines_gaugeTransform ht hg (fun c x => Or.inl (hgq c x)) h0
    hc rfl
  rw [perturbed_connectionTerm_zero] at hi'
  have hUV : ∀ w, (U.trans U) w = V w := fun w => Subtype.ext (Lp.ext (by
    filter_upwards [hU (U w), hU w, hV w] with x h1 h2 h3
    refine h1.trans (Eq.trans ?_ h3.symm)
    rw [h2]
    ext i : 1
    exact hgT x _))
  have h1 := Intertwines.unique hR hR hUV (hi.trans hi) (intertwines_of_perturbed hi')
  have h2 := hi.flow_trans hR hi
  have h3 := boundedFlow_connectionTerm ht hp hg (fun c x => Or.inl (hgq c x)) h0 hc rfl
  rw [connectionTerm_zero] at h3 ⊢
  rw [← h1] at h3
  have h4 := h.gaugeDegree_eq (fun l => ⟨(hβ l).1, (hβ l).2.1⟩) hg hgβ
  have h5 : ∀ m : ℤ, ((m + m : ℤ) : ℝ) = 2 * gaugeDegree f g → (m : ℝ) = gaugeDegree f g :=
    fun m hm => by
      push_cast at hm
      linarith
  exact (h5 _ ((congrArg (Int.cast (R := ℝ)) h2).symm.trans h3)).trans h4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The index is the charge.**  The operator on the slices has no kernel, and the connection `A`
of finite energy has a limit with a trivialisation on the end. -/
theorem IsProductEnd.index_deformationOperator_eq (h : IsProductEnd G f.toFun e τ R j)
    {he : IsLocalFrameOn I E ∞ e univ} {ht : IsTwist e q} (ht' : IsTwist f.toFun q)
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C) {a b : G} {p p' : N → ℍ[ℝ]}
    (hp : IsOddPair a b p p') (hinj : Function.Injective (sliceOperator ht' f.isFrame))
    (hT : IsTrivialisation (𝓡 3) f.toFun q β univ T) (hβ : IsConnection (𝓡 3) q β)
    {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    {A : Fin 4 → M → ℍ[ℝ]} {hA : IsConnection I q A}
    {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)}
    (hE : Integrable (energyDensity he A) (frameVolume e)) (hlim : HasFormLimit τ R j A β)
    (h2 : ∀ i, MemLp (fun x => A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2) 2
      ((frameVolume e).restrict {x | 1 ≤ τ x}))
    (h4 : ∀ i, MemLp (fun x => A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2) 4
      ((frameVolume e).restrict {x | 1 ≤ τ x})) :
    IsFredholm (deformationOperator ht hA hm) ∧
      ((deformationOperator ht hA hm).toLinearMap.index : ℝ) =
        (deformationOperator ht h0 hm0).toLinearMap.index + 2 * charge he A := by
  have hc : IsConnection (𝓡 3) q (0 : Fin 3 → N → ℍ[ℝ]) := isConnection_zero _
  have hinj0 : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) (connectionTerm ht' f.isFrame hc)) := by
    rwa [perturbed_connectionTerm_zero]
  obtain ⟨U, -, hi⟩ := hT.exists_intertwines ht' hβ
  have hinj1 := injective_perturbed_of_intertwines hi
    (compactResolvent_sliceOperator ht' f.isFrame).injective hinj
  have hlim0 : HasFormLimit τ R j 0 0 := fun ε hε => ⟨0, fun x _ i => by simpa using hε.le⟩
  refine ⟨h.isFredholm_deformationOperator f.isFrame ht' hτ hτG hC hβ hlim hinj1, ?_⟩
  have h1 := h.index_deformationOperator_sub f.isFrame ht' hτ hτG hC (ht := ht) (hA := h0)
    (hm := hm0) (hA' := hA) (hm' := hm) hc hlim0 hinj0 hβ hlim hinj1
  have h3 := hT.boundedFlow_eq ht' hβ hp
  rw [← h1, ← h.charge_eq f.isFrame he hτ (fun i => (hA i).1) (fun i => (hA i).2.1) hE
    (fun i => (hβ i).1.continuous) (fun i => (hβ i).2.1) h2 h4] at h3
  push_cast at h3
  linarith

end FurtherProofs.PropertyP
