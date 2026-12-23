/-
The conditions of insertions near a regular solution, for another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Constants
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.EqualFrames
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Insertions
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ModelTransfer

/-!
# Conditions of insertions for two frames

Let two frames be equal on the regions of insertions.  The values of the conditions and their
derivatives are the same for both, and so are the estimates for the conditions near a solution.

## Main results

* `FurtherProofs.PropertyP.Insertions.isImage_push_refl`: the same insertions for two frames.
* `FurtherProofs.PropertyP.IsConditionModel.changeFrame`: the estimates.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e f : Fin 4 → (x : M) → TangentSpace I x}

variable (f) in
/-- The identity carries a frame to itself. -/
theorem isFrameDiffeo_refl (G : Type*) [Group G] [MulAction G M] :
    IsFrameDiffeo G f f (Diffeomorph.refl I M ∞) :=
  ⟨fun _ _ => rfl, fun x i => DFunLike.congr_fun (mfderiv_id (I := I)) (f i x)⟩

variable [IsManifold I ∞ M] {G : Type*} [Group G] [MulAction G M] {ι κ Φ : Type*}
  {C : Insertions e G ι κ Φ}

/-- **The same insertions for two frames** which are equal on the regions. -/
theorem Insertions.isImage_push_refl (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hef : ∀ x ∈ ⋃ i, C.region i, ∀ i, f i x = e i x) :
    C.IsImage id id (C.push (isFrameDiffeo_refl f G) he hf) where
  path i k :=
    { element_eq := rfl
      point_eq := fun _ _ => rfl
      velocity_eq := fun {x} hx m s => by
        have h1 : frameMatrix hf e ((C.path i k).point (s, x)) = 1 := frameMatrix_eq hf fun j => by
          simp [Matrix.one_apply, hef _ (mem_iUnion_of_mem i (hrun i k x hx s))]
        show ∑ l, frameMatrix hf e ((C.path i k).point (s, x)) l m *
          (C.path i k).velocity l (s, x) = (C.path i k).velocity m (s, x)
        simp [h1, Matrix.one_apply] }
  weight_eq _ _ _ _ := rfl
  place_eq _ _ _ := rfl
  region_eq _ := (image_id _).symm
  domain_eq _ := (image_id _).symm

end Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
    TwistedJets (twistForm q) imaginaryForms hf} {U : Set M}

omit [SigmaCompactSpace M] in
/-- Jets for two frames are equal where the frames are. -/
theorem ae_eq_of_jetTurn (hac : frameVolume e ≪ frameVolume f)
    (hT : ∀ J, (T J).1.1 =ᵐ[frameVolume f] fun x =>
      jetTurn FormSpace (frameMatrix he f x) (J.1.1 x)) (hef : ∀ x ∈ U, ∀ i, f i x = e i x)
    (J : TwistedJets (twistForm q) imaginaryForms hf) :
    ∀ᵐ x ∂frameVolume e, x ∈ U → (T.symm J).1.1 x = J.1.1 x := by
  filter_upwards [hac.ae_le (hT (T.symm J))] with x h1 hx
  have h2 : frameMatrix he f x = 1 := frameMatrix_eq he fun i => by
    simp [Matrix.one_apply, hef x hx i]
  rw [T.apply_symm_apply, h2] at h1
  rw [h1, jetTurn_apply]
  simp [Matrix.one_apply]

omit [SigmaCompactSpace M] in
/-- Jets which vanish where the frames are equal. -/
theorem symm_mem_vanishingJets (hac : frameVolume e ≪ frameVolume f)
    (hT : ∀ J, (T J).1.1 =ᵐ[frameVolume f] fun x =>
      jetTurn FormSpace (frameMatrix he f x) (J.1.1 x)) (hef : ∀ x ∈ U, ∀ i, f i x = e i x)
    {J : TwistedJets (twistForm q) imaginaryForms hf} (hJ : J ∈ vanishingJets hf U) :
    T.symm J ∈ vanishingJets he U := by
  filter_upwards [ae_eq_of_jetTurn hac hT hef J, hac.ae_le hJ] with x h1 h2 hx
  exact (h1 hx).trans (h2 hx)

variable {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} {C' : Insertions f G ι κ Φ} {ψ : (ι → ℍ[ℝ]) → ι → M}
  {z : (ι → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])}
  {z' : (ι → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms hf × (ι → ℍ[ℝ])}
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q} {A B : Fin 4 → M → ℍ[ℝ]}
  {ε δ c : ℝ}

/-- **The estimates for the conditions** near a solution hold for all frames which are equal on the
regions, and for nearby solutions of the linearised problem. -/
theorem IsConditionModel.changeFrame (h : IsConditionModel he A C ψ z ε δ) (hc : 1 ≤ c)
    (hTc : ∀ J, ‖T.symm J‖ ≤ c * ‖J‖) (hac : frameVolume e ≪ frameVolume f)
    (hT : ∀ J, (T J).1.1 =ᵐ[frameVolume f] fun x =>
      jetTurn FormSpace (frameMatrix he f x) (J.1.1 x))
    (hef : ∀ x ∈ ⋃ i, C.region i, ∀ i, f i x = e i x) (hC : C.IsAdmissible P)
    (hC' : C'.IsAdmissible P')
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hCC : C.IsImage id id C') (hB : IsConnection I q B)
    (hAB : ∀ x ∈ ⋃ i, C.region i, ∀ l, B l x = A l x)
    (hψ : ∀ v, ‖v‖ ≤ δ → ∀ a, ψ v a ∈ C.domain a)
    (hz : ∀ y, ‖z' y - (T (z y).1, (z y).2)‖ ≤ δ / (2 * c) * ‖y‖) :
    IsConditionModel hf B C' ψ z' ε (δ / (2 * c)) := by
  have hU : IsOpen (⋃ i, C.region i) := isOpen_iUnion hC.isOpen_region
  have hU' : ⋃ i, C'.region i = ⋃ i, C.region i := iUnion_congr fun i =>
    (hCC.region_eq i).trans (image_id _)
  have hj := isFrameIdentification_ofSet hU fun x hx i => (hef x hx i).symm
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  -- the jets for the first frame
  have hsm : ∀ {J : TwistedJets (twistForm q) imaginaryForms hf} {w : M → FormSpace},
      IsSmoothJet J w → IsSmoothJet (T.symm J) w := fun {J w} hw => hw.of_jetTurn hac (by
    filter_upwards [hac.ae_le (hT (T.symm J))] with x h1
    rw [T.apply_symm_apply] at h1
    rw [h1, ← jetTurn_mul, frameMatrix_mul_symm hf he]
    simp [jetTurn_apply, Matrix.one_apply])
  have hloc : ∀ {w : M → FormSpace}, IsLocalSolution hf B (⋃ i, C'.region i) w →
      IsLocalSolution he A (⋃ i, C.region i) w := fun {w} hw =>
    (hU' ▸ hw).comp hU hj hU subset_rfl (mapsTo_id _) hAB fun _ _ => rfl
  have hvan : ∀ {X : TwistedJets (twistForm q) imaginaryForms hf},
      X ∈ vanishingJets hf (⋃ i, C'.region i) → T.symm X ∈ vanishingJets he (⋃ i, C.region i) :=
    fun {X} hX => symm_mem_vanishingJets hac hT hef (hU' ▸ hX)
  have hδ : 0 ≤ δ / (2 * c) → 0 ≤ δ := fun h0 => by
    rwa [le_div_iff₀ (by positivity), zero_mul] at h0
  have hcδ : c * (δ / (2 * c)) = δ / 2 := by field_simp
  have hδ' : 0 ≤ δ / (2 * c) → δ / (2 * c) ≤ δ / 2 := fun h0 => by
    rw [← hcδ]
    exact le_mul_of_one_le_left h0 hc
  have hT' : ∀ {X : TwistedJets (twistForm q) imaginaryForms hf} {r : ℝ},
      ‖X‖ ≤ δ / (2 * c) * r → ‖T.symm X‖ ≤ δ / 2 * r := fun {X r} hX => by
    rw [← hcδ, mul_assoc]
    exact (hTc X).trans (mul_le_mul_of_nonneg_left hX hc0.le)
  -- solutions of the linearised problem for the first frame
  have hlin : ∀ {X F : TwistedJets (twistForm q) imaginaryForms hf} {y : ι → ℍ[ℝ] × Φ}
      {ξ : ι → ℍ[ℝ]} {r : ℝ}, 0 ≤ δ / (2 * c) → ‖y‖ ≤ r → ‖F‖ ≤ δ / (2 * c) * r →
      X - (z' y).1 - F ∈ vanishingJets hf (⋃ i, C'.region i) →
      ‖ξ - (z' y).2‖ ≤ δ / (2 * c) * r → ∃ F₁, ‖F₁‖ ≤ δ * r ∧
        T.symm X - (z y).1 - F₁ ∈ vanishingJets he (⋃ i, C.region i) ∧
          ‖ξ - (z y).2‖ ≤ δ * r := fun {X F y ξ r} h0 hy hF hX hξ => by
    have hr : 0 ≤ r := (norm_nonneg y).trans hy
    have h1 := (hz y).trans (mul_le_mul_of_nonneg_left hy h0)
    refine ⟨T.symm F + T.symm ((z' y).1 - T (z y).1), ?_, ?_, ?_⟩
    · have h2 : ‖(z' y).1 - T (z y).1‖ ≤ δ / (2 * c) * r :=
        (norm_fst_le (z' y - (T (z y).1, (z y).2))).trans h1
      linarith [norm_add_le (T.symm F) (T.symm ((z' y).1 - T (z y).1)), hT' hF, hT' h2]
    · convert hvan hX using 1
      simp only [map_sub, T.symm_apply_apply]
      abel
    · have h2 := (norm_snd_le (z' y - (T (z y).1, (z y).2))).trans h1
      have h3 := norm_add_le (ξ - (z' y).2) ((z' y).2 - (z y).2)
      rw [sub_add_sub_cancel] at h3
      have h4 : ‖(z' y).2 - (z y).2‖ ≤ δ / (2 * c) * r := h2
      nlinarith [mul_le_mul_of_nonneg_right (hδ' h0) hr]
  have hmem : ∀ {v : ι → ℍ[ℝ]}, ‖v‖ ≤ δ / (2 * c) → ∀ a, ψ v a ∈ C.region a := fun {v} hv a =>
    hC.domain_subset a (hψ v (hv.trans ((hδ' ((norm_nonneg v).trans hv)).trans
      (half_le_self (hδ ((norm_nonneg v).trans hv))))) a)
  have hadd : ∀ {w : M → FormSpace}, ∀ x ∈ ⋃ i, C.region i, ∀ l,
      (B + components w) l x = (A + components w) l x := fun {w} x hx l =>
    congrArg (· + w x l) (hAB x hx l)
  have hval : ∀ {w : M → FormSpace} {v : ι → ℍ[ℝ]}, ‖v‖ ≤ δ / (2 * c) →
      C'.value q (B + components w) (ψ v) = C.value q (A + components w) (ψ v) := fun {w v} hv =>
    funext fun a => hCC.value_eq hC.isTransportWeight hrun
      (fun x hx => hadd x (mem_iUnion_of_mem a hx)) (hmem hv a) rfl
  have hJle : ∀ {J : TwistedJets (twistForm q) imaginaryForms hf}, ‖J‖ ≤ δ / (2 * c) →
      ‖T.symm J‖ ≤ δ := fun {J} hJ => by
    have h1 := hT' (r := 1) (by rwa [mul_one])
    linarith [hδ ((norm_nonneg J).trans hJ)]
  have hvle : ∀ {v : ι → ℍ[ℝ]}, ‖v‖ ≤ δ / (2 * c) → ‖v‖ ≤ δ := fun {v} hv => by
    linarith [hδ' ((norm_nonneg v).trans hv), hδ ((norm_nonneg v).trans hv)]
  refine ⟨fun {J J' F w w' v v' y r} hJ hJ' hw hw' h1 h2 h3 h4 hr hy h5 h6 h7 => ?_,
    fun {J K F w u v ξ y r} hJ hw hu h1 h2 hr hy h3 h4 h5 => ?_⟩
  · obtain ⟨F₁, h8, h9, h10⟩ := hlin ((norm_nonneg J).trans h1) hy h5 h6 h7
    rw [hval h3, hval h4]
    rw [map_sub] at h9
    exact h.norm_value_sub_le (hsm hJ) (hsm hJ') (hloc hw) (hloc hw') (hJle h1) (hJle h2) (hvle h3)
      (hvle h4) hr hy h8 h9 h10
  · obtain ⟨F₁, h8, h9, h10⟩ := hlin ((norm_nonneg J).trans h1) hy h3 h4 h5
    have h11 : IsKernelValue he (A + components w) (⋃ i, C.region i) (T.symm K) (u ∘ id) :=
      (hU' ▸ hu).comp hU hj hU subset_rfl (mapsTo_id _) hadd (ae_eq_of_jetTurn hac hT hef K)
    have h12 := h.norm_deriv_sub_le (hsm hJ) (hloc hw) h11 (hJle h1) (hvle h2) hr hy h8 h9 h10
    convert h12 using 3
    refine congrArg₂ (· + ·) (funext fun a => ?_) (funext fun a => ?_)
    · exact hCC.derivForm_eq hC.isTransportWeight hrun
        (fun x hx => hadd x (mem_iUnion_of_mem a hx)) (fun _ _ _ => rfl) (hmem h2 a) rfl
    · exact hCC.derivPoints_eq hj hC.isTransportWeight hC'.isTransportWeight
        hC'.contMDiff_place hrun (hB.add hJ.isConnection)
        (fun x hx => hadd x (mem_iUnion_of_mem a hx)) (hC.isOpen_region a)
        (subset_iUnion C.region a) (hmem h2 a) rfl ξ

end FurtherProofs.PropertyP
