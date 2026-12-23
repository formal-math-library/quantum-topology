/-
The conditions of insertions near approximate solutions on manifolds which share the regions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ConditionModel
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionImage

/-!
# Conditions on manifolds which share the regions

Let a part of a framed manifold which contains the regions of insertions be identified with a part
of another one.  The estimates for the conditions near a solution only see the regions, so they are
carried over.

## Main results

* `FurtherProofs.PropertyP.IsLocalSolution.comp`, `FurtherProofs.PropertyP.IsKernelValue.comp`:
  solutions are carried over.
* `FurtherProofs.PropertyP.CutsJets.isSmoothJet`: smooth jets are cut off to smooth jets.
* `FurtherProofs.PropertyP.IsConditionModel.norm_value_apply_le`,
  `FurtherProofs.PropertyP.IsConditionModel.norm_deriv_apply_le`: the estimates are carried over.
* `FurtherProofs.PropertyP.IsConditionModel.of_eqOn`: they only depend on the connection on the
  regions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {e' : Fin 4 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {A : Fin 4 → M → ℍ[ℝ]} {B : Fin 4 → N → ℍ[ℝ]} {j : OpenPartialHomeomorph N M} {O : Set M}
  {U : Set N}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
/-- Derivatives of functions which are smooth on an open set and identified there. -/
private theorem frameDeriv_eq_of_eqOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hj : IsFrameIdentification e' e j) (hO : IsOpen O) (hU : IsOpen U) (hUj : U ⊆ j.source)
    (hUO : MapsTo j U O) {w : M → V} (hw : ContMDiffOn I 𝓘(ℝ, V) ∞ w O) {w' : N → V}
    (hww : ∀ z ∈ U, w' z = w (j z)) {x : N} (hx : x ∈ U) (k : Fin 4) :
    frameDeriv e' k w' x = frameDeriv e k w (j x) := by
  have h1 : w' =ᶠ[𝓝 x] w ∘ j := by
    filter_upwards [hU.mem_nhds hx] with z hz using hww z hz
  rw [← hj.frameDeriv_comp (hUj hx) k
    ((hw.contMDiffAt (hO.mem_nhds (hUO hx))).mdifferentiableAt (by simp))]
  unfold frameDeriv
  rw [h1.mfderiv_eq]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
private theorem contMDiffOn_of_eqOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hj : IsFrameIdentification e' e j) (hUj : U ⊆ j.source) (hUO : MapsTo j U O) {w : M → V}
    (hw : ContMDiffOn I 𝓘(ℝ, V) ∞ w O) {w' : N → V} (hww : ∀ z ∈ U, w' z = w (j z)) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ w' U :=
  (hw.comp (hj.contMDiffOn.mono hUj) hUO).congr hww

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N]
  [BorelSpace N] in
/-- **Solutions in the slice are carried over** by identifications. -/
theorem IsLocalSolution.comp {w : M → FormSpace} (h : IsLocalSolution he A O w) (hO : IsOpen O)
    (hj : IsFrameIdentification e' e j) (hU : IsOpen U) (hUj : U ⊆ j.source) (hUO : MapsTo j U O)
    (hAB : ∀ z ∈ U, ∀ l, A l (j z) = B l z) {w' : N → FormSpace}
    (hww : ∀ z ∈ U, w' z = w (j z)) : IsLocalSolution he' B U w' where
  isFrameSolution := ⟨contMDiffOn_of_eqOn hj hUj hUO h.isFrameSolution.contMDiffOn hww,
    fun x hx => by
      have h1 := h.isFrameSolution.eq (j x) (hUO hx)
      simp only [frameDeriv_eq_of_eqOn hj hO hU hUj hUO h.isFrameSolution.contMDiffOn hww hx,
        hww x hx, deformationPotential_comp (he := he) hj (hUj hx) (hAB x hx)]
      exact h1⟩
  re_eq_zero x hx l := by
    rw [hww x hx]
    exact h.re_eq_zero _ (hUO hx) l

variable [BoundarylessManifold I N]

/-- What holds almost everywhere holds almost everywhere on the part which is identified. -/
theorem ae_comp_of_isFrameIdentification [SigmaCompactSpace N] (hj : IsFrameIdentification e' e j)
    {p : M → Prop} (h : ∀ᵐ y ∂frameVolume e, p y) :
    ∀ᵐ x ∂frameVolume e', x ∈ j.source → p (j x) :=
  (hj.ae_eq_comp (F := p) (G := fun _ => True) (h.mono fun _ h => eq_true h)).mono
    fun _ h hx => of_eq_true (h hx)

/-- **Elements of the kernel are carried over** by identifications. -/
theorem IsKernelValue.comp [BoundarylessManifold I M] [SigmaCompactSpace N]
    {K : TwistedJets (twistForm q) imaginaryForms he} {u : M → FormSpace}
    (h : IsKernelValue he A O K u) (hO : IsOpen O) (hj : IsFrameIdentification e' e j)
    (hU : IsOpen U) (hUj : U ⊆ j.source) (hUO : MapsTo j U O)
    (hAB : ∀ z ∈ U, ∀ l, A l (j z) = B l z)
    {K' : TwistedJets (twistForm q) imaginaryForms he'}
    (hK : ∀ᵐ x ∂frameVolume e', x ∈ U → K'.1.1 x = K.1.1 (j x)) :
    IsKernelValue he' B U K' (u ∘ j) where
  contMDiffOn := contMDiffOn_of_eqOn hj hUj hUO h.contMDiffOn fun _ _ => rfl
  ae_eq := by
    filter_upwards [hK, ae_comp_of_isFrameIdentification hj h.ae_eq] with x h1 h2 hx
    rw [h1 hx, h2 (hUj hx) (hUO hx)]
    simp only [frameDeriv_eq_of_eqOn hj hO hU hUj hUO h.contMDiffOn (w' := u ∘ j)
      (fun _ _ => rfl) hx]
    rfl
  eq x hx := by
    have h1 := h.eq (j x) (hUO hx)
    simp only [frameDeriv_eq_of_eqOn hj hO hU hUj hUO h.contMDiffOn (w' := u ∘ j)
      (fun _ _ => rfl) hx, deformationPotential_comp (he := he) hj (hUj hx) (hAB x hx)]
    exact h1

private theorem norm_comp_le {ι ι' V : Type*} [Fintype ι] [Fintype ι'] [NormedAddCommGroup V]
    (f : ι → ι') (v : ι' → V) : ‖fun a => v (f a)‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => norm_le_pi_norm v (f a)

section Cut

variable [BoundarylessManifold I M] [SigmaCompactSpace N] {χ : N → ℝ} {χ' : M → ℝ} {δ₀ : ℝ}
  {cut : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms he'}

/-- **Smooth jets are cut off to smooth jets.** -/
theorem CutsJets.isSmoothJet (hc : CutsJets j χ cut) (hj : IsTwistedCutoff G e' e j δ₀ χ χ')
    {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (hw : IsSmoothJet J w) :
    IsSmoothJet (cut J) fun x => χ x • w (j x) where
  contMDiff := hj.contMDiff_smul_comp hw.contMDiff
  isCarried := ⟨fun x => imaginaryForms.smul_mem _ (hw.isCarried.mem _), fun g x => by
    by_cases hx : x ∈ j.source
    · simp only [hj.left_smul, hj.map_smul g x hx, hw.isCarried.smul, map_smul]
    · simp only [hj.left_smul, hj.cutoff.eq_zero hx, zero_smul, map_zero]⟩
  ae_eq := by
    filter_upwards [hc J, ae_comp_of_isFrameIdentification hj.identification hw.ae_eq]
      with x h1 h2
    refine h1.trans ?_
    simp only [hj.frameDeriv_smul_comp hw.contMDiff]
    by_cases hx : x ∈ j.source
    · rw [h2 hx]
    · have h3 : ∀ i, frameDeriv e' i χ x = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport e' i fun h' => hx (hj.cutoff.tsupport_subset h')
      simp [hj.cutoff.eq_zero hx, h3]

/-- The norm of jets which are cut off. -/
theorem CutsJets.norm_le_two [SigmaCompactSpace M] [T2Space M] (hc : CutsJets j χ cut)
    (hj : IsTwistedCutoff G e' e j δ₀ χ χ') (ht : IsTwist e' q) (hδ₀ : δ₀ ≤ 1)
    (J : TwistedJets (twistForm q) imaginaryForms he) : ‖cut J‖ ≤ 2 * ‖J‖ := by
  obtain ⟨C, hC, hC'⟩ := hj.exists_cutJets (r := twistForm q) (V₀ := imaginaryForms) ht he he'
  have h : cut J = C J := Subtype.ext (Subtype.ext (Lp.ext ((hc J).trans (hC' J).symm)))
  rw [h]
  exact (hC J).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg J))

omit [SigmaCompactSpace N] in
/-- Jets do not change where the cut-off is one. -/
theorem CutsJets.ae_eq (hc : CutsJets j χ cut) (hχ : ∀ x ∈ U, χ =ᶠ[𝓝 x] fun _ => 1)
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    ∀ᵐ x ∂frameVolume e', x ∈ U → (cut J).1.1 x = J.1.1 (j x) := by
  filter_upwards [hc J] with x h1 hx
  have h2 : ∀ i, frameDeriv e' i χ x = 0 := fun i => by
    unfold frameDeriv
    rw [(hχ x hx).mfderiv_eq, mfderiv_const]
    rfl
  refine h1.trans ?_
  simp only [(hχ x hx).self_of_nhds, h2, one_smul, zero_smul, add_zero]

theorem CutsJets.mem_vanishingJets (hc : CutsJets j χ cut) (hj : IsFrameIdentification e' e j)
    (hχ : ∀ x ∈ U, χ =ᶠ[𝓝 x] fun _ => 1) (hUj : U ⊆ j.source) (hUO : MapsTo j U O)
    {J : TwistedJets (twistForm q) imaginaryForms he} (hJ : J ∈ vanishingJets he O) :
    cut J ∈ vanishingJets he' U := by
  filter_upwards [hc.ae_eq hχ J, ae_comp_of_isFrameIdentification hj hJ] with x h1 h2 hx
  exact (h1 hx).trans (h2 (hUj hx) (hUO hx))

variable [SigmaCompactSpace M] [T2Space M] {ι ι' κ Φ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
  [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] {f : ι → ι'} {C' : Insertions e' G ι κ Φ}
  {C : Insertions e G ι' κ Φ} {ψ' : (ι → ℍ[ℝ]) → ι → N} {ψ : (ι' → ℍ[ℝ]) → ι' → M}
  {z' : (ι → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he' × (ι → ℍ[ℝ])}
  {z : (ι' → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he × (ι' → ℍ[ℝ])}
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) e' q} {ε δ : ℝ}

omit [Fintype ι] [Fintype ι'] [Fintype κ] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] [BoundarylessManifold I N] [SigmaCompactSpace N] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [NormedSpace ℂ Φ]
  [NormedAddCommGroup Φ] in
/-- The regions are mapped to the regions. -/
theorem Insertions.IsImage.mapsTo (hf : C'.IsImage j f C) :
    MapsTo j (⋃ a, C'.region a) (⋃ i, C.region i) := fun x hx => by
  obtain ⟨a, ha⟩ := mem_iUnion.1 hx
  exact mem_iUnion_of_mem (f a) (hf.region_eq a ▸ mem_image_of_mem j ha)

omit [BoundarylessManifold I M] [BoundarylessManifold I N] [SigmaCompactSpace N]
  [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] in
/-- The set where a cut-off is one lies in the part which is identified. -/
theorem IsTwistedCutoff.subset_source (hj : IsTwistedCutoff G e' e j δ₀ χ χ')
    (hχ : ∀ x ∈ U, χ =ᶠ[𝓝 x] fun _ => 1) : U ⊆ j.source := fun x hx => by
  by_contra h'
  exact zero_ne_one ((hj.cutoff.eq_zero h').symm.trans (hχ x hx).self_of_nhds)

variable (h : IsConditionModel he' B C' ψ' z' ε δ) (hj : IsTwistedCutoff G e' e j δ₀ χ χ')
  (ht : IsTwist e' q) (hδ₀ : δ₀ ≤ 1) (hc : CutsJets j χ cut) (hf : C'.IsImage j f C)
  (hχ : ∀ x ∈ ⋃ a, C'.region a, χ =ᶠ[𝓝 x] fun _ => 1)
  (hz : ∀ y, ∃ F, ‖F‖ ≤ δ / 4 * ‖y‖ ∧
    cut (z y).1 - (z' fun a => y (f a)).1 - F ∈ vanishingJets he' (⋃ a, C'.region a) ∧
      ‖(fun a => (z y).2 (f a)) - (z' fun a => y (f a)).2‖ ≤ δ / 4 * ‖y‖)
include hj ht hδ₀ hc hf hχ hz

omit [Fintype κ] in
/-- Solutions of the linearised problem which are cut off. -/
private theorem exists_cut_sub {X F : TwistedJets (twistForm q) imaginaryForms he}
    {ξ : ι' → ℍ[ℝ]} {y : ι' → ℍ[ℝ] × Φ} {r : ℝ} (hδ : 0 ≤ δ) (hy : ‖y‖ ≤ r) (hF : ‖F‖ ≤ δ / 4 * r)
    (hX : X - (z y).1 - F ∈ vanishingJets he (⋃ i, C.region i))
    (hξ : ‖ξ - (z y).2‖ ≤ δ / 4 * r) : ∃ F', ‖F'‖ ≤ δ * r ∧
      cut X - (z' fun a => y (f a)).1 - F' ∈ vanishingJets he' (⋃ a, C'.region a) ∧
        ‖(fun a => ξ (f a)) - (z' fun a => y (f a)).2‖ ≤ δ * r := by
  have hUj := hj.subset_source hχ
  have hUO := hf.mapsTo
  obtain ⟨F', hF', h1, h2⟩ := hz y
  have h3 := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ δ / 4)
  have hr := mul_nonneg hδ ((norm_nonneg y).trans hy)
  refine ⟨cut F + F', ?_, ?_, ?_⟩
  · linarith [norm_add_le (cut F) F', hc.norm_le_two hj ht hδ₀ F]
  · have h4 := add_mem (hc.mem_vanishingJets hj.identification hχ hUj hUO hX) h1
    simp only [map_sub] at h4
    convert h4 using 1
    abel
  · have h4 := norm_add_le (fun a => (ξ - (z y).2) (f a))
      ((fun a => (z y).2 (f a)) - (z' fun a => y (f a)).2)
    have h5 : (fun a => (ξ - (z y).2) (f a)) + ((fun a => (z y).2 (f a)) -
        (z' fun a => y (f a)).2) = (fun a => ξ (f a)) - (z' fun a => y (f a)).2 := by
      ext1 a
      simp
    rw [h5] at h4
    linarith [norm_comp_le f (ξ - (z y).2)]

variable (hC' : C'.IsAdmissible P')
  (hrun : ∀ a k, ∀ y ∈ (C'.path a k).source, ∀ s, (C'.path a k).point (s, y) ∈ C'.region a)
  (hC : C.IsAdmissible P) (hAB : ∀ x ∈ ⋃ a, C'.region a, ∀ l, A l (j x) = B l x)
  (hψ' : ∀ v, ‖v‖ ≤ δ → ∀ a, ψ' v a ∈ C'.domain a)
  (hψ : ∀ v a, ψ v (f a) = j (ψ' (fun b => v (f b)) a))
include h hC' hrun hC hAB hψ' hψ

/-- **The estimate for the values of the conditions is carried over.** -/
theorem IsConditionModel.norm_value_apply_le
    {J J' F : TwistedJets (twistForm q) imaginaryForms he} {w w' : M → FormSpace}
    {v v' : ι' → ℍ[ℝ]} {y : ι' → ℍ[ℝ] × Φ} {r : ℝ} (hw : IsSmoothJet J w) (hw' : IsSmoothJet J' w')
    (h0 : IsLocalSolution he A (⋃ i, C.region i) w)
    (h0' : IsLocalSolution he A (⋃ i, C.region i) w') (hJ : ‖J‖ ≤ δ / 4) (hJ' : ‖J'‖ ≤ δ / 4)
    (hv : ‖v‖ ≤ δ / 4) (hv' : ‖v'‖ ≤ δ / 4) (hr : 0 < r) (hy : ‖y‖ ≤ r) (hF : ‖F‖ ≤ δ / 4 * r)
    (hJF : J - J' - (z y).1 - F ∈ vanishingJets he (⋃ i, C.region i))
    (hvz : ‖v - v' - (z y).2‖ ≤ δ / 4 * r) (a : ι) :
    ‖(C.value q (A + components w) (ψ v) - C.value q (A + components w') (ψ v') - y) (f a)‖ ≤
      ε * r := by
  have hUj := hj.subset_source hχ
  have hUO := hf.mapsTo
  have hU : IsOpen (⋃ a, C'.region a) := isOpen_iUnion hC'.isOpen_region
  have hO : IsOpen (⋃ i, C.region i) := isOpen_iUnion hC.isOpen_region
  have hδ : 0 ≤ δ := by linarith [norm_nonneg J]
  have hcut := hc.norm_le_two hj ht hδ₀
  have hloc : ∀ {w : M → FormSpace}, IsLocalSolution he A (⋃ i, C.region i) w →
      IsLocalSolution he' B (⋃ a, C'.region a) fun x => χ x • w (j x) := fun h0 =>
    h0.comp hO hj.identification hU hUj hUO hAB fun x hx => by
      rw [(hχ x hx).self_of_nhds, one_smul]
  have hval : ∀ {w : M → FormSpace} {v : ι' → ℍ[ℝ]}, ‖v‖ ≤ δ / 4 →
      C.value q (A + components w) (ψ v) (f a) =
        C'.value q (B + components fun x => χ x • w (j x)) (ψ' fun b => v (f b)) a :=
    fun {w v} hv => hf.value_eq hC'.isTransportWeight hrun (fun x hx l => by
      have hx' := mem_iUnion_of_mem a hx
      show A l (j x) + w (j x) l = B l x + (χ x • w (j x)) l
      rw [hAB x hx', (hχ x hx').self_of_nhds, one_smul])
      (hC'.domain_subset a (hψ' _ ((norm_comp_le f v).trans (by linarith)) a)) (hψ v a)
  obtain ⟨F', hF', h1, h2⟩ := exists_cut_sub hj ht hδ₀ hc hf hχ hz hδ hy hF hJF hvz
  rw [map_sub] at h1
  refine le_trans ?_ (h.norm_value_sub_le (F := F') (v := fun a => v (f a))
    (v' := fun a => v' (f a)) (y := fun a => y (f a)) (hc.isSmoothJet hj hw)
    (hc.isSmoothJet hj hw') (hloc h0) (hloc h0') ((hcut J).trans (by linarith))
    ((hcut J').trans (by linarith)) ((norm_comp_le f v).trans (by linarith))
    ((norm_comp_le f v').trans (by linarith)) hr ((norm_comp_le f y).trans hy) hF' h1 h2)
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ a)
  simp only [Pi.sub_apply, hval hv, hval hv']

/-- **The estimate for the derivatives of the conditions is carried over.** -/
theorem IsConditionModel.norm_deriv_apply_le (hA : IsConnection I q A)
    {J K F : TwistedJets (twistForm q) imaginaryForms he} {w u : M → FormSpace}
    {v ξ : ι' → ℍ[ℝ]} {y : ι' → ℍ[ℝ] × Φ} {r : ℝ} (hw : IsSmoothJet J w)
    (h0 : IsLocalSolution he A (⋃ i, C.region i) w)
    (hu : IsKernelValue he (A + components w) (⋃ i, C.region i) K u) (hJ : ‖J‖ ≤ δ / 4)
    (hv : ‖v‖ ≤ δ / 4) (hr : 0 < r) (hy : ‖y‖ ≤ r) (hF : ‖F‖ ≤ δ / 4 * r)
    (hKF : K - (z y).1 - F ∈ vanishingJets he (⋃ i, C.region i))
    (hξ : ‖ξ - (z y).2‖ ≤ δ / 4 * r) (a : ι) :
    ‖(C.derivForm q (A + components w) (components u) (ψ v) +
      C.derivPoints q (A + components w) (ψ v) ξ - y) (f a)‖ ≤ ε * r := by
  have hUj := hj.subset_source hχ
  have hUO := hf.mapsTo
  have hU : IsOpen (⋃ a, C'.region a) := isOpen_iUnion hC'.isOpen_region
  have hO : IsOpen (⋃ i, C.region i) := isOpen_iUnion hC.isOpen_region
  have hδ : 0 ≤ δ := by linarith [norm_nonneg J]
  have hAB' : ∀ x ∈ ⋃ a, C'.region a, ∀ l, (A + components w) l (j x) =
      (B + components fun x => χ x • w (j x)) l x := fun x hx l => by
    show A l (j x) + w (j x) l = B l x + (χ x • w (j x)) l
    rw [hAB x hx, (hχ x hx).self_of_nhds, one_smul]
  have hab := fun x hx => hAB' x (mem_iUnion_of_mem a hx)
  have hx : ψ' (fun b => v (f b)) a ∈ C'.region a :=
    hC'.domain_subset a (hψ' _ ((norm_comp_le f v).trans (by linarith)) a)
  obtain ⟨F', hF', h1, h2⟩ := exists_cut_sub hj ht hδ₀ hc hf hχ hz hδ hy hF hKF hξ
  refine le_trans ?_ (h.norm_deriv_sub_le (F := F') (v := fun a => v (f a))
    (ξ := fun a => ξ (f a)) (y := fun a => y (f a)) (hc.isSmoothJet hj hw)
    (h0.comp hO hj.identification hU hUj hUO hAB fun x hx => by
      rw [(hχ x hx).self_of_nhds, one_smul])
    (hu.comp hO hj.identification hU hUj hUO hAB' (hc.ae_eq hχ K))
    ((hc.norm_le_two hj ht hδ₀ J).trans (by linarith))
    ((norm_comp_le f v).trans (by linarith)) hr ((norm_comp_le f y).trans hy) hF' h1 h2)
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ a)
  rw [Pi.sub_apply, Pi.add_apply, hf.derivForm_eq hC'.isTransportWeight hrun hab
    (v := components (u ∘ j)) (fun _ _ _ => rfl) hx (hψ v a), hf.derivPoints_eq hj.identification
    hC'.isTransportWeight hC.isTransportWeight hC.contMDiff_place hrun (hA.add hw.isConnection) hab
    (hC'.isOpen_region a) ((subset_iUnion C'.region a).trans hUj) hx (hψ v a)]
  rfl

end Cut

section Same

variable [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- The identity without a cut-off. -/
private theorem isTwistedCutoff_refl :
    IsTwistedCutoff G e e (.refl M) 0 (fun _ => 1) fun _ => 1 where
  identification := ⟨contMDiffOn_id, contMDiffOn_id, fun x _ i => by
    have h := mfderiv_id (I := I) (x := x)
    exact congrArg (fun L => L (e i x)) h⟩
  cutoff := ⟨contMDiff_const, contMDiff_const, subset_univ _, subset_univ _, fun _ _ => rfl,
    fun _ => by simp, le_rfl, fun i y => by
      rw [frameDeriv_fun_const, abs_zero]⟩
  smul_mem _ _ _ := mem_univ _
  map_smul _ _ _ := rfl
  apply_smul _ _ := rfl

private theorem cutsJets_refl :
    CutsJets (he := he) (he' := he) (r := twistForm q) (V₀ := imaginaryForms) (.refl M)
      (fun _ => 1) (.id ℝ _) := fun J => .of_forall fun x => by
  simp only [frameDeriv_fun_const, one_smul, zero_smul, add_zero]
  rfl

variable [SigmaCompactSpace M] [T2Space M] {ι κ Φ : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] {C : Insertions e G ι κ Φ} {ψ : (ι → ℍ[ℝ]) → ι → M}
  {z z' : (ι → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])}
  {P : Perturbation (I := I) e q} {A' : Fin 4 → M → ℍ[ℝ]} {ε δ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] in
private theorem isImage_refl : C.IsImage (OpenPartialHomeomorph.refl M) id C where
  path _ _ := ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  weight_eq _ _ _ _ := rfl
  place_eq _ _ _ := rfl
  region_eq _ := (image_id _).symm
  domain_eq _ := (image_id _).symm

variable (ht : IsTwist e q) (hC : C.IsAdmissible P)
  (hrun : ∀ a k, ∀ y ∈ (C.path a k).source, ∀ s, (C.path a k).point (s, y) ∈ C.region a)
  (hA' : IsConnection I q A') (hAA' : ∀ x ∈ ⋃ a, C.region a, ∀ l, A' l x = A l x)
include hC hrun hAA'

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype ι] in
/-- The values of the conditions only depend on the connection on the regions. -/
theorem Insertions.IsAdmissible.value_congr {x : ι → M} (hx : ∀ a, x a ∈ C.region a) :
    C.value q A' x = C.value q A x := funext fun a =>
  isImage_refl.value_eq hC.isTransportWeight hrun (fun z hz => hAA' z (mem_iUnion_of_mem a hz))
    (hx a) rfl

include hA'

omit [SigmaCompactSpace M] [T2Space M] [Fintype ι] in
/-- The derivatives in the points only depend on the connection on the regions. -/
theorem Insertions.IsAdmissible.derivPoints_congr {x : ι → M} (hx : ∀ a, x a ∈ C.region a) :
    C.derivPoints q A' x = C.derivPoints q A x :=
  ContinuousLinearMap.ext fun ξ => funext fun a =>
    isImage_refl.derivPoints_eq (isTwistedCutoff_refl (G := G)).identification hC.isTransportWeight
      hC.isTransportWeight hC.contMDiff_place hrun hA'
      (fun z hz => hAA' z (mem_iUnion_of_mem a hz)) (hC.isOpen_region a) (subset_univ _) (hx a)
      rfl ξ

include ht

/-- **The estimates only depend on the connection on the regions**, and they hold for nearby
solutions of the linearised problem. -/
theorem IsConditionModel.of_eqOn (h : IsConditionModel he A C ψ z ε δ) (hε : 0 ≤ ε)
    (hψ : ∀ v, ‖v‖ ≤ δ → ∀ a, ψ v a ∈ C.domain a) (hz : ∀ y, ‖z' y - z y‖ ≤ δ / 4 * ‖y‖) :
    IsConditionModel he A' C ψ z' ε (δ / 4) := by
  have hj := isTwistedCutoff_refl (I := I) (M := M) (e := e) (G := G)
  have hz' : ∀ y, ∃ F, ‖F‖ ≤ δ / 4 * ‖y‖ ∧ ContinuousLinearMap.id ℝ _ (z' y).1 -
      (z fun a => y (id a)).1 - F ∈ vanishingJets he (⋃ a, C.region a) ∧
        ‖(fun a => (z' y).2 (id a)) - (z fun a => y (id a)).2‖ ≤ δ / 4 * ‖y‖ := fun y =>
    ⟨(z' y - z y).1, (norm_fst_le _).trans (hz y), by
      have h1 : (z' y).1 - (z y).1 - (z' y - z y).1 = 0 := sub_self _
      exact h1 ▸ zero_mem _, (norm_snd_le (z' y - z y)).trans (hz y)⟩
  refine ⟨fun g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hε g9.le)).2 (h.norm_value_apply_le hj ht zero_le_one
      cutsJets_refl isImage_refl (fun _ _ => .rfl) hz' hC hrun hC hAA' hψ (fun _ _ => rfl) g1 g2 g3
      g4 g5 g6 g7 g8 g9 g10 g11 g12 g13), fun g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hε g6.le)).2 (h.norm_deriv_apply_le hj ht zero_le_one
      cutsJets_refl isImage_refl (fun _ _ => .rfl) hz' hC hrun hC hAA' hψ (fun _ _ => rfl) hA' g1 g2
      g3 g4 g5 g6 g7 g8 g9 g10)⟩

end Same

end FurtherProofs.PropertyP
