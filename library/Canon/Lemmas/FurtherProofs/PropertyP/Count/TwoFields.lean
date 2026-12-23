/-
The numbers of solutions for two complex structures on forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.ClassFarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Independence
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Comparison

/-!
# Numbers for two complex structures

The solutions which are counted have trivial ends.  So the complex structure on forms matters only
for a sign, which is the same for all lists of places.

## Main results

* `FurtherProofs.PropertyP.HasSameLimits.of_hasTrivialEnds`: connections with trivial ends have
  the same limits.
* `FurtherProofs.PropertyP.exists_number_refield_eq`: the numbers.
-/

open scoped Manifold ContDiff Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {τ : M → ℝ} {A B : Fin 4 → M → ℍ[ℝ]}

/-- **Connections with trivial ends have the same limits.** -/
theorem HasSameLimits.of_hasTrivialEnds (hA : HasTrivialEnds e q τ A) (hB : HasTrivialEnds e q τ B)
    (hτ : Continuous τ) : HasSameLimits e q A B τ := by
  obtain ⟨u, R, hu, hu2, C, hC⟩ := hA
  obtain ⟨v, R', hv, hv2, C', hC'⟩ := hB
  set w : M → ℍ[ℝ] := fun x => (v x)⁻¹
  have hO : IsOpen {x | max R R' < τ x} := isOpen_lt continuous_const hτ
  have hRu : ∀ {x}, max R R' < τ x → R < τ x := fun hx => (le_max_left _ _).trans_lt hx
  have hRv : ∀ {x}, max R R' < τ x → R' < τ x := fun hx => (le_max_right _ _).trans_lt hx
  have hu0 : ∀ {x}, max R R' < τ x → u x ≠ 0 := fun hx =>
    norm_ne_zero_iff.1 ((hu _ (hRu hx)).2.1.symm ▸ one_ne_zero)
  have hv0 : ∀ {x}, max R R' < τ x → v x ≠ 0 := fun hx =>
    norm_ne_zero_iff.1 ((hv _ (hRv hx)).2.1.symm ▸ one_ne_zero)
  have hw : ∀ {x}, max R R' < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x := fun hx =>
    contMDiffAt_inv (hv _ (hRv hx)).1 (hv0 hx)
  have hw1 : ∀ {x}, max R R' < τ x → ‖w x‖ = 1 := fun hx => by
    rw [norm_inv, (hv _ (hRv hx)).2.1, inv_one]
  have key : ∀ x ∈ {x | max R R' < τ x}, ∀ i, toForm (gaugeTransform e (u * w) A - B) x i =
      (w x)⁻¹ * (toForm (gaugeTransform e u A) x i - toForm (gaugeTransform e v B) x i) * w x :=
    fun x hx i => by
      have h1 : B i x = gaugeTransform e w (gaugeTransform e v B) i x := by
        rw [← gaugeTransform_mul_apply ((hv x (hRv hx)).1.mdifferentiableAt (by simp))
          ((hw hx).mdifferentiableAt (by simp)) (hv0 hx), gaugeTransform_congr (u := 1) (by
            filter_upwards [hO.mem_nhds hx] with y hy using mul_inv_cancel₀ (hv0 hy)),
          gaugeTransform_one]
      have h2 := congrArg (fun a : FormSpace => a i) (toForm_gaugeTransform_sub (e := e) (u := w)
        (A := gaugeTransform e u A) (B := gaugeTransform e v B) x)
      rw [toForm_apply, Pi.sub_apply, Pi.sub_apply, h1, gaugeTransform_mul_apply
        ((hu x (hRu hx)).1.mdifferentiableAt (by simp)) ((hw hx).mdifferentiableAt (by simp))
          (hu0 hx)]
      exact h2
  refine ⟨u * w, max R R', fun x hx => ⟨contDiff_mul.comp_contMDiffAt
    ((hu x (hRu hx)).1.prodMk_space (hw hx)), ?_, fun g => ?_⟩, memLp_piLp_iff.2 fun i => ?_,
      C + C', fun x hx => ?_⟩
  · rw [Pi.mul_apply, norm_mul, (hu x (hRu hx)).2.1, hw1 hx, one_mul]
  · have h1 : (v (g • x))⁻¹ * q g = q g * (v x)⁻¹ :=
      (SemiconjBy.inv_right₀ (show SemiconjBy (q g) (v x) (v (g • x)) from
        ((hv x (hRv hx)).2.2 g).symm)).eq.symm
    show u (g • x) * (v (g • x))⁻¹ * q g = q g * (u x * (v x)⁻¹)
    rw [mul_assoc, h1, ← mul_assoc, (hu x (hRu hx)).2.2, mul_assoc]
  · have hwc : ContinuousOn w {x | max R R' < τ x} := fun x hx =>
      (hw hx).continuousAt.continuousWithinAt
    have hwi : ContinuousOn (fun x => (w x)⁻¹) {x | max R R' < τ x} := hwc.inv₀ fun x hx =>
      norm_ne_zero_iff.1 ((hw1 hx).symm ▸ one_ne_zero)
    have h1 := ((memLp_piLp_iff.1 hu2 i).mono_measure
      (Measure.restrict_mono (fun x hx => hRu hx) le_rfl)).sub
        ((memLp_piLp_iff.1 hv2 i).mono_measure
          (Measure.restrict_mono (fun x hx => hRv hx) le_rfl))
    refine (memLp_congr_ae (ae_restrict_of_forall_mem hO.measurableSet fun x hx =>
      key x hx i)).2 (h1.of_le (((hwi.aestronglyMeasurable hO.measurableSet).mul h1.1).mul
        (hwc.aestronglyMeasurable hO.measurableSet)) ?_)
    exact ae_restrict_of_forall_mem hO.measurableSet fun x hx => by simp [hw1 hx]
  · have h1 : ‖toForm (gaugeTransform e (u * w) A - B) x‖ =
        ‖toForm (gaugeTransform e u A) x - toForm (gaugeTransform e v B) x‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      simp only [key x hx]
      simp [hw1 hx]
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add (hC x (hRu hx)) (hC' x (hRv hx)))

end Ends

variable {X : TwistedSpace}

/-- **The signs of all solutions with trivial ends** change in the same way with the complex
structure. -/
theorem TwistedSpace.IsConnected.exists_insertionSign_eq (hX : X.IsConnected) {s : X → ℍ[ℝ]}
    (hs : IsComplexField X.isLocalFrameOn (Fin 2 → ℤˣ) s) :
    ∃ ε : ℤˣ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
      {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} {A : Fin 4 → X → ℍ[ℝ]} {x : ι → X},
      P.HasCompactDomain → C.IsAdmissible P → IsConnection (𝓡 4) pairTwist A →
      (∃ K, ∀ i x, ‖A i x‖ ≤ K) → HasTrivialEnds X.frame pairTwist X.time A →
      insertionSign P C A x X.isTwist hs =
        ε * insertionSign P C A x X.isTwist X.isComplexField := by
  have := hX.preconnectedSpace_carrier
  have : Nonempty X := ⟨(X.ends ⟨0, hX.1⟩).toFun (1, 0)⟩
  have hτ : Continuous X.time := X.isEndSystem.contMDiff.continuous
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  have hsq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
      {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} {A : Fin 4 → X → ℍ[ℝ]} {x : ι → X}
      {s : X → ℍ[ℝ]} (hs : IsComplexField X.isLocalFrameOn (Fin 2 → ℤˣ) s),
      P.HasCompactDomain → C.IsAdmissible P → IsConnection (𝓡 4) pairTwist A →
      (∃ K, ∀ i x, ‖A i x‖ ≤ K) → IsRegularInsertion X.isLocalFrameOn P C A x →
      insertionSign P C A x X.isTwist hs = 1 ∨ insertionSign P C A x X.isTwist hs = -1 := by
    intro ι κ _ _ P C A x s hs hP hC hA hb h
    have hm := memLp_top_deformationPotential (he := X.isLocalFrameOn)
      (fun i => (hA i).1.continuous) hN hb.choose_spec
    obtain ⟨⟨D, l⟩, hl, hinv⟩ := h
    have hD := (hl.isLinearization.hasDeformationPart hP X.isTwist hA hm hK₀
      X.denseRange_smoothJet).isAlmostComplex X.isTwist (fun i => (hA i).1.continuous) hs
    rw [insertionSign_eq X.isTwist hA hm hK₀ X.denseRange_smoothJet hC hs hl hinv hD]
    exact complexSign_eq_one_or (prodMap_comp_self (leftJets_comp_self X.isTwist hs)
      (pointLeft_comp_self ι)) (prodMap_comp_self (leftLp_comp_self pairTwist hs)
        (valueLeft_comp_self ι ℂ)) hinv (hD.border _ _ _ _)
  by_cases h : ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
      (C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ) (A : Fin 4 → X → ℍ[ℝ]) (x : ι → X),
      (P.HasCompactDomain ∧ C.IsAdmissible P ∧ IsConnection (𝓡 4) pairTwist A ∧
        (∃ K, ∀ i x, ‖A i x‖ ≤ K) ∧ HasTrivialEnds X.frame pairTwist X.time A) ∧
      IsRegularInsertion X.isLocalFrameOn P C A x
  · obtain ⟨ι', κ', _, _, P', C', B, y, ⟨hP', hC', hB, hBb, hB0⟩, hy⟩ := h
    obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, insertionSign P' C' B y X.isTwist X.isComplexField *
        insertionSign P' C' B y X.isTwist hs = ε := by
      rcases hsq X.isComplexField hP' hC' hB hBb hy with h | h <;>
        rcases hsq hs hP' hC' hB hBb hy with h' | h' <;> rw [h, h']
      exacts [⟨1, rfl⟩, ⟨-1, rfl⟩, ⟨-1, rfl⟩, ⟨1, rfl⟩]
    refine ⟨ε, fun {ι κ} _ _ {P C A x} hP hC hA hb h0 => ?_⟩
    by_cases hx : IsRegularInsertion X.isLocalFrameOn P C A x
    · have h1 := (HasSameLimits.of_hasTrivialEnds h0 hB0 hτ).insertionSign_mul_eq X.isTwist
        X.isExhaustion X.isEndSystem.smul hA hB hb hBb hN hK₀ X.denseRange_smoothJet
        X.isComplexField hs hP hP' hC hC' hx hy
      rw [← hε, ← h1]
      rcases hsq X.isComplexField hP hC hA hb hx with h | h <;> simp [h]
    · rw [insertionSign, dif_neg hx, insertionSign, dif_neg hx, mul_zero]
  · refine ⟨1, fun {ι κ} _ _ {P C A x} hP hC hA hb h0 => ?_⟩
    have hx : ¬IsRegularInsertion X.isLocalFrameOn P C A x := fun hx =>
      h ⟨ι, κ, _, _, P, C, A, x, ⟨hP, hC, hA, hb, h0⟩, hx⟩
    rw [insertionSign, dif_neg hx, insertionSign, dif_neg hx, mul_zero]

/-- **The number of solutions** depends on the complex structure on forms only for a sign. -/
theorem exists_number_refield_eq (hX : X.IsConnected) {s : X → ℍ[ℝ]}
    (hs : IsComplexField X.isLocalFrameOn (Fin 2 → ℤˣ) s) :
    ∃ ε : ℤˣ, ∀ l : List (Place X.toPiece), IsSeparated l →
      number (X.refield hs) l = ε * number X l := by
  obtain ⟨ε, hε⟩ := hX.exists_insertionSign_eq hs
  refine ⟨ε, fun l hl => ?_⟩
  by_cases hA : ∃ A₀, IsTrivialFarOut X A₀ ∧ ∃ D, IsLinearization X.isLocalFrameOn
    (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * l.length
  · obtain ⟨A₀, hA₀, hind⟩ := hA
    obtain ⟨κ, _, P, C, h, -⟩ := exists_isCountData_off hX hl isCompact_empty (fun _ _ h => h)
      (by rw [compl_empty]; exact hX.isFreePart.isPreconnected) (fun i => disjoint_empty _) hA₀
      hind 0
    obtain ⟨W, hW, hCW⟩ := h.exists_isFreePart
    have h' : IsCountData (X.refield hs) l P C A₀ :=
      ⟨h.hasCompactDomain, h.exists_isSlicedBy, h.isAdmissible, h.isAt, ⟨W, { hW with }, hCW⟩,
        h.isInGeneralPosition, { hA₀ with }, h.exists_index_eq⟩
    rw [← h.insertionCount_eq hX hl, ← h'.insertionCount_eq hX hl]
    refine (finsum_congr fun c => ?_).trans (mul_finsum _ _).symm
    have h1 := c.out.2.1
    exact hε h.hasCompactDomain h.isAdmissible h1.1.isConnection
      (h1.2.exists_norm_le_of_bounded hA₀.exists_norm_le)
      (hA₀.hasTrivialEnds.of_inClass X.isEndSystem.contMDiff.continuous (.of_isNear h1.2))
  · have h0 : ∀ A₀, IsTrivialFarOut X A₀ → ¬∃ D, IsLinearization X.isLocalFrameOn
        (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧
          D.toLinearMap.index = 2 * l.length := fun A₀ h h' => hA ⟨A₀, h, h'⟩
    rw [number_eq_zero h0, mul_zero]
    exact number_eq_zero (X := X.refield hs) fun A₀ h => h0 A₀ { h with }

end FurtherProofs.PropertyP
