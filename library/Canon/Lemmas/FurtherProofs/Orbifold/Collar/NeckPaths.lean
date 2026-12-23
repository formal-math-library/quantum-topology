/-
Connections and one-forms on a neck as paths of connections and one-forms on the slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndAdjoint
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detection
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance

/-!
# Forms on a neck as paths

On a neck or an end of a four-orbifold a connection has a gauge transform without component in the
direction of the time, so that it is a path of connections on the slices.  Let the terms of the
equation of anti-self-duality only depend on the slices there.  Then a form orthogonal to the range
of the linearised equation is a path of one-forms on the slices, which are coclosed and solve the
adjoint of the linearised equation of gradient lines.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsNeckPath`: forms on a neck as paths.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.DependsOn.exists_isConnection_indicator`: forms
  orthogonal to the range are smooth.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isNeckPath`: the paths exist.
* `FurtherProofs.Orbifold.QuaternionBundle.IsNeckPath.velocity_eq`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsNeckPath.hasDerivAt`: their equations.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm headForm imaginarySymbol
  isDiracSymbol_imaginarySymbol pathForm pathVelocity timeSlice toForm toForm_imaginaryPart)
open FurtherProofs.InstantonKnot.QuaternionBundle (conjForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

open QuaternionBundle
  (isConnection_toForm isParallel_toForm_values isParallelSymbol_imaginarySymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace J N] {T' : MetricFrame J N 3} {G : QuaternionBundle T'}
  {j : OpenPartialHomeomorph (ℝ × N) M} {O K : Set ℝ} {A ψ : M → FormSpace} {u : ℝ × N → ℍ[ℝ]}
  {a w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Conjugation preserves inner products. -/
theorem QuaternionBundle.inner_conjForm {X : Type*} {n : ℕ} {u : X → ℍ[ℝ]} {x : X} (hu : ‖u x‖ = 1)
    (a b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : ⟪conjForm u a x, conjForm u b x⟫ = ⟪a x, b x⟫ := by
  have h (p q : ℍ[ℝ]) : ⟪(u x)⁻¹ * p * u x, (u x)⁻¹ * q * u x⟫ = ⟪p, q⟫ :=
    LinearIsometry.inner_map_map
      (⟨LinearMap.mulRight ℝ (u x) ∘ₗ LinearMap.mulLeft ℝ (u x)⁻¹, fun p => by
        simp [hu]⟩ : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ]) p q
  simp only [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => h _ _

section Smooth

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {t : M → ℝ} {L : Set M} {J' : Set ℝ} {Z : M → Set M} {P : Perturbation F} {C : ℝ≥0}
  {p : Lp (ImaginaryForm 4) 2 T.volume} {χ : ℝ → ℝ}

/-- **Forms orthogonal to the range of the linearised equation are smooth** on a neck on which the
derivatives of the terms are symmetric. -/
theorem QuaternionBundle.DependsOn.exists_isConnection_indicator [Nonempty M]
    (hP : F.DependsOn Z P.toFun) (hL : T.IsProduct t L J')
    (hZ : ∀ x, ∀ y ∈ Z x, x ∈ L ∨ y ∈ L → x ∈ L ∧ y ∈ L ∧ t y = t x)
    (hj : T'.cylinder.IsIdentification T j) (hk : L = j.target)
    (htk : ∀ q ∈ j.source, t (j q) = q.1) (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) (hp : ∀ K, ⟪p, P.sliceDeriv hA hb hC 0 K⟫ = 0)
    (hp0 : ∀ᵐ x ∂T.volume, toForm (p x) 0 = 0) (hPL : P.IsSymmetricOn L) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχJ : tsupport χ ⊆ J') :
    ∃ ψ : M → FormSpace, F.IsConnection ψ ∧ F.values.IsSmooth ψ ∧ (∀ x, ψ x 0 = 0) ∧
      ∀ᵐ x ∂T.volume, ψ x = L.indicator (fun x => χ (t x)) x • toForm (p x) := by
  have := secondCountableTopology_quotient J N
  obtain ⟨hm, he⟩ := P.exists_sliceDeriv_eq hA hC hb
  obtain ⟨f, w, -, hw, hw', hwp, -⟩ :=
    isParallelSymbol_imaginarySymbol.exists_isSmooth_indicator isDiracSymbol_imaginarySymbol
      hL (fun x hx => sum_frameDeriv_smul hL hj hk htk hx) hm
      (fun {χ} hχ => hP.valueDeriv_lpSmul hA hC hχ fun x y hy => by
        by_cases hxy : x ∈ L ∨ y ∈ L
        · obtain ⟨hx, hy, h⟩ := hZ x y hy hxy
          rw [indicator_of_mem hx, indicator_of_mem hy, h]
        · rw [indicator_of_notMem fun h => hxy (.inl h), indicator_of_notMem fun h => hxy (.inr h)])
      (fun K => by rw [← he]; exact hp K) (fun u hu =>
        InstantonKnot.QuaternionBundle.isSmooth_imaginaryBracket (F := F.onCover)
          (QuaternionBundle.isConnection_comp_proj_iff.2 hA) hu) hL.isOpen_times subset_rfl
      (fun m f hf => Perturbation.memLoc_valueDeriv hA hC hf)
      (fun {ψ} hψ hψ' hψc hψO f g => by
        obtain ⟨-, h2, h3⟩ := hL.contMDiff_indicator hψ' hψc hψO
        exact hPL.inner_valueDeriv hA hC hψ h2 (h3.trans inter_subset_left) f g)
      hχ hχc hχJ
  have hs := isParallel_toForm_values.isSmooth hw'
  refine ⟨fun x => toForm (w x), isConnection_toForm hw, hs, fun x => ?_, ?_⟩
  · have h1 : F.IsSmooth fun x => toForm (w x) 0 := F.isParallel_values_proj.isSmooth hs
    have h2 : (fun x => ‖toForm (w x) 0‖) =ᵐ[T.volume] fun _ => 0 := by
      filter_upwards [hp0, hwp] with x h3 h4
      rw [h4, map_smul, PiLp.smul_apply, h3, smul_zero, norm_zero]
    exact norm_eq_zero.1 (congrFun ((h1.continuous_norm.ae_eq_iff_eq _ continuous_const).1 h2) x)
  · filter_upwards [hwp] with x hx
    rw [hx, map_smul]

end Smooth

variable (A ψ G j K u a w) in
/-- **Forms on a neck as paths.**  At the times in `K` the gauge transformation `u` of the cylinder
turns the connection `A` into the path `a` of connections on the slices, and the one-form `ψ` into
the path `w`. -/
structure QuaternionBundle.IsNeckPath : Prop where
  isConnectionPath : G.IsConnectionPath a
  isConnectionPath_form : G.IsConnectionPath w
  mem_gaugeGroup : u ∈ G.cylinder.gaugeGroup
  eventuallyEq (q : ℝ × N) : q.1 ∈ K → pathForm a =ᶠ[𝓝 q] G.cylinder.gaugeTransform u (A ∘ j)
  pathForm_eq (q : ℝ × N) : q.1 ∈ K → pathForm w q = conjForm u (ψ ∘ j) q

/-- Forms without component in the direction of the time are paths. -/
private theorem pathForm_timeSlice {N : Type*} {B : ℝ × N → FormSpace} {q : ℝ × N} (h : B q 0 = 0) :
    pathForm (timeSlice B) q = B q :=
  PiLp.ext (Fin.cases h.symm fun _ => rfl)

/-- **The paths exist** on closed sets of times. -/
theorem QuaternionBundle.exists_isNeckPath [J.Boundaryless] [T2Space N]
    (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (hA : F.IsConnection A) (hψ : F.IsConnection ψ)
    (hψ0 : ∀ x, ψ x 0 = 0) (hK : IsClosed K) (hKO : K ⊆ O) :
    ∃ u a w, G.IsNeckPath j K A ψ u a w := by
  obtain ⟨B, hB, hBA⟩ := exists_isConnection_cylinder hj hO hA hK hKO
  obtain ⟨Ψ, hΨ, hΨψ⟩ := exists_isConnection_cylinder hj hO hψ hK hKO
  obtain ⟨u, hu, -, hu0⟩ := G.exists_temporalGauge hB
  refine ⟨u, _, _, (hB.gaugeTransform hu).isConnectionPath_timeSlice,
    (hΨ.conjForm hu).isConnectionPath_timeSlice, hu, fun q hq => ?_, fun q hq => ?_⟩
  · filter_upwards [hBA q hq] with q hq
    exact (pathForm_timeSlice (hu0 q)).trans (PiLp.ext fun i =>
      congrArg (fun v : FormSpace => (u q)⁻¹ * v i * u q + _) hq)
  · have h1 : conjForm u Ψ q = conjForm u (ψ ∘ j) q := PiLp.ext fun i =>
      congrArg (fun v : FormSpace => (u q)⁻¹ * v i * u q) (hΨψ q hq).eq_of_nhds
    rw [← h1]
    refine pathForm_timeSlice ?_
    rw [h1]
    show (u q)⁻¹ * ψ (j q) 0 * u q = 0
    rw [hψ0, mul_zero, zero_mul]

namespace QuaternionBundle.IsNeckPath

variable (h : G.IsNeckPath j K A ψ u a w) {r : ℝ} (hr : r ∈ K)
include h hr

/-- The connections on the slices. -/
theorem eq_gaugeTransform : a r = G.gaugeTransform (fun y => u (r, y)) (timeSlice (A ∘ j) r) := by
  rw [← timeSlice_gaugeTransform h.mem_gaugeGroup.1]
  exact funext fun y => PiLp.ext fun i =>
    congrArg (fun v : FormSpace => v i.succ) (h.eventuallyEq (r, y) hr).eq_of_nhds

/-- The one-forms on the slices. -/
theorem eq_conjForm : w r = conjForm (fun y => u (r, y)) (timeSlice (ψ ∘ j) r) :=
  funext fun y => PiLp.ext fun i =>
    congrArg (fun v : FormSpace => v i.succ) (h.pathForm_eq (r, y) hr)

variable [J.Boundaryless] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]

/-- **The velocity of a solution** is the gradient on the slices. -/
theorem velocity_eq (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    {Q : (M → FormSpace) → M → FormSpace} (hA : F.IsSolution Q A)
    (hs : ∀ y, (r, y) ∈ j.source) {S : SliceTerm G}
    (hQ : ∀ y, Q A (j (r, y)) = liftForm (S.toFun (timeSlice (A ∘ j) r) y)) (y : N) :
    pathVelocity a r y = -S.gradient (a r) y := by
  have hu := h.mem_gaugeGroup
  refine PiLp.ext fun i => ?_
  have h1 := selfDualCurvature_gaugeTransform (F := G.cylinder) (A := A ∘ j)
    ((hj.forms.isDiffAt_comp_iff (hs y)).2 (hA.isConnection.1.isDiffAt _))
    (hu.1.isSmoothAt (r, y)) (ne_zero_of_mem_gaugeGroup hu _) i
  have h2 : G.cylinder.selfDualCurvature (pathForm a) i (r, y) =
      G.cylinder.selfDualCurvature (G.cylinder.gaugeTransform u (A ∘ j)) i (r, y) := by
    simp only [selfDualCurvature, curvature_congr (h.eventuallyEq (r, y) hr)]
  have h3 : S.toFun (a r) y i =
      (u (r, y))⁻¹ * S.toFun (timeSlice (A ∘ j) r) y i * u (r, y) := by
    have h4 : G.IsConnection (timeSlice (A ∘ j) r) := isConnection_slice hj hs hA.isConnection
    rw [h.eq_gaugeTransform hr, S.toFun_gaugeTransform h4 (slice_mem_gaugeGroup hu r)]
  have h4 : Q A (j (r, y)) i.succ = S.toFun (timeSlice (A ∘ j) r) y i :=
    congrArg (fun a : FormSpace => a i.succ) (hQ y)
  have h5 := hA.selfDualCurvature_add i (j (r, y))
  rw [h1, selfDualCurvature_comp (F' := G.cylinder) hj (hs y) (hA.isConnection.1.isDiffAt _),
    h.isConnectionPath.selfDualCurvature_pathForm] at h2
  have h6 : pathVelocity a r y i +
      (G.curvature (a r) (i + 1) (i + 2) y + S.toFun (a r) y i) = 0 := by
    rw [← add_assoc, h2, h3, ← h4, ← add_mul, ← mul_add, h5, mul_zero, zero_mul]
  exact eq_neg_of_add_eq_zero_left h6

end QuaternionBundle.IsNeckPath

section Adjoint

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [J.Boundaryless]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] {t : M → ℝ} {L : Set M}
  {Z : M → Set M} {P : Perturbation F} {C : ℝ≥0} {p : Lp (ImaginaryForm 4) 2 T.volume}
  {s : Set ℝ} {φ : ℝ → ℝ} {S : SliceTerm G} {b B Ψ : ℝ × N → FormSpace} {c : M → FormSpace}
  (hP : F.DependsOn Z P.toFun) (hZ : ∀ x, ∀ y ∈ Z x, x ∈ L ∨ y ∈ L → x ∈ L ∧ y ∈ L ∧ t y = t x)
  (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
  (hO : j.source = O ×ˢ univ) (hk : L = j.target) (htk : ∀ q ∈ j.source, t (j q) = q.1)
  (hsO : s ⊆ O) (hS : ∀ B, F.IsConnection B → ∀ r ∈ s, ∀ y,
    P.toFun B (j (r, y)) = φ r • liftForm (S.toFun (timeSlice (B ∘ j) r) y))
  (hA : F.IsConnection A)
include hP hZ hj hO hk htk hsO hS hA

/-- **The derivative of a weighted slice term** in the direction of a form on a part of a neck. -/
private theorem ae_deriv_eq (hc : F.IsConnection c) (h2 : eLpNorm c 2 T.volume ≠ ⊤)
    (h0 : ∀ x ∉ j '' (Prod.fst ⁻¹' s), c x = 0) :
    ∀ᵐ x ∂T.volume, (x ∉ j '' (Prod.fst ⁻¹' s) → P.deriv A c x = 0) ∧
      ∀ r ∈ s, ∀ y, j (r, y) = x → P.deriv A c x = φ r •
        liftForm (S.deriv (timeSlice (A ∘ j) r) (timeSlice (c ∘ j) r) y) := by
  have hs {r : ℝ} (hr : r ∈ s) (y : N) : (r, y) ∈ j.source := hO ▸ ⟨hsO hr, mem_univ y⟩
  filter_upwards [Perturbation.ae_majorant_ne_top (P := P) hc.1 h2] with x hx
  have h1 := Perturbation.hasDerivAt_toFun hA hc x hx
  have hAc (r : ℝ) := hA.add (hc.const_smul r)
  refine ⟨fun hxs => h1.unique ((hasDerivAt_const (0 : ℝ) (P.toFun A x)).congr_of_eventuallyEq
    (.of_forall fun r => hP (hAc r) hA fun y hy => ?_)), ?_⟩
  · have h3 : c y = 0 := h0 y fun ⟨q, hq, hqy⟩ => by
      have h4 := hs hq q.2
      obtain ⟨h5, -, h6⟩ := hZ x y hy (.inr (hk.superset (hqy ▸ j.map_source h4)))
      obtain ⟨q', hq', rfl⟩ := (j.image_source_eq_target.trans hk.symm).superset h5
      rw [htk q' hq', ← hqy, htk q h4] at h6
      exact hxs ⟨q', (h6 ▸ hq : q'.1 ∈ s), rfl⟩
    show A y + r • c y = A y
    rw [h3, smul_zero, add_zero]
  · rintro r hr y rfl
    have h3 := S.hasDerivAt_line (QuaternionBundle.isConnection_slice hj (hs hr) hA)
      (QuaternionBundle.isConnection_slice hj (hs hr) hc) y
    exact h1.unique ((((headForm 3 ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      h3).const_smul (φ r)).congr_of_eventuallyEq (.of_forall fun s => hS _ (hAc s) r hr y))

variable [T2Space M] [CompactSpace N] [SecondCountableTopology N] (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  (hC : F.imaginaryForms.IsEmbedded C) (hp : ∀ K, ⟪p, P.sliceDeriv hA hb hC 0 K⟫ = 0)
  (hψ : F.values.IsSmooth ψ)
  (hψp : ∀ᵐ x ∂T.volume, x ∈ j '' (Prod.fst ⁻¹' s) → ψ x = toForm (p x))
include hp hψ hψp

/-- **The equation of the cokernel** on a part of a neck, over the cylinder. -/
private theorem integral_inner_eq_zero (hB : G.cylinder.IsConnection B)
    (hBA : ∀ q : ℝ × N, q.1 ∈ s → B q = A (j q)) (hΨ : ∀ q : ℝ × N, q.1 ∈ s → Ψ q = ψ (j q))
    (hbG : G.cylinder.IsConnection b) (hbc : HasCompactSupport b)
    (hbs : tsupport b ⊆ Prod.fst ⁻¹' s) :
    ∫ q, ⟪Ψ q, G.cylinder.deformation B b q + φ q.1 • S.line.deriv B b q⟫
      ∂T'.cylinder.volume = 0 := by
  have hs {q : ℝ × N} (hq : q.1 ∈ s) : q ∈ j.source := hO ▸ ⟨hsO hq, mem_univ q.2⟩
  obtain ⟨c, hcF, hcc, hct, hcb⟩ := hbG.exists_comp_eq hj hbc fun q hq => hs (hbs hq)
  have hct' : tsupport c ⊆ j '' (Prod.fst ⁻¹' s) := hct.trans (image_mono hbs)
  have hst : j '' (Prod.fst ⁻¹' s) ⊆ j.target := image_subset_iff.2 fun q hq => j.map_source (hs hq)
  have h2 := ae_deriv_eq hP hZ hj hO hk htk hsO hS hA hcF (hcF.1.memLp 2 hcc).eLpNorm_ne_top
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hct' h)
  have hd {x : M} (hx : x ∉ tsupport c) : F.deformation A c x = 0 :=
    QuaternionBundle.deformation_eq_zero A (notMem_tsupport_iff_eventuallyEq.1 hx)
  -- the equation over the four-orbifold
  have h3 : ∫ x, ⟪ψ x, F.deformation A c x + P.deriv A c x⟫ ∂T.volume = 0 := by
    obtain ⟨K, hK⟩ := hcF.isSmooth_imaginaryPart.exists_isJet
      (hcc.comp_left (map_zero InstantonKnot.imaginaryPart))
    have h4 (x : M) : toForm (InstantonKnot.imaginaryPart (c x)) = c x :=
      toForm_imaginaryPart (hcF.2 x)
    rw [← hp K, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [P.toForm_sliceDeriv hA hb hC hK, hψp, h2] with x h5 h6 h7
    rw [← toForm.inner_map_map, h5]
    simp only [h4]
    by_cases hx : x ∈ j '' (Prod.fst ⁻¹' s)
    · exact congrArg (⟪·, _⟫) (h6 hx)
    · have h8 : F.deformation A c x + P.deriv A c x = 0 := by
        rw [hd fun h => hx (hct' h), h7.1 hx, add_zero]
      exact (congrArg (⟪ψ x, ·⟫) h8).trans ((inner_zero_right _).trans
        ((congrArg (⟪toForm (p x), ·⟫) h8).trans (inner_zero_right _)).symm)
  have h0 {q : ℝ × N} (hq : q.1 ∉ s) :
      G.cylinder.deformation B b q + φ q.1 • S.line.deriv B b q = 0 := by
    rw [QuaternionBundle.deformation_eq_zero _ (notMem_tsupport_iff_eventuallyEq.1 fun h =>
      hq (hbs h)), S.line_deriv_eq_zero hB hbG fun y => image_eq_zero_of_notMem_tsupport fun h => hq
        (hbs h : (q.1, y) ∈ Prod.fst ⁻¹' s), smul_zero, add_zero]
  have hf : Continuous fun x => ⟪ψ x, F.deformation A c x + P.deriv A c x⟫ :=
    (hψ.contMDiff_inner ((MetricBundle.isSmooth_iff.2 fun x =>
      QuaternionBundle.isSmoothAt_deformation (hA.1.isSmoothAt x) (hcF.1.isSmoothAt x)).add
        (P.isSmooth_deriv hA hcF))).continuous
  rw [← h3, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := j.target)
    (h2.mono fun x hx hxk => by
      rw [hd fun h => hxk (hst (hct' h)), hx.1 fun h => hxk (hst h), zero_add, inner_zero_right]),
    ← hj.toIsIdentification.integral_comp hf.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := j.source) fun q hq => ?_]
  · refine setIntegral_congr_ae j.open_source.measurableSet ?_
    filter_upwards [hj.toIsIdentification.ae_comp h2] with q hq hqs
    by_cases hqO : q.1 ∈ s
    · have h4 : F.deformation A c (j q) = G.cylinder.deformation B b q := by
        have h5 : c ∘ j =ᶠ[𝓝 q] b := by
          filter_upwards [j.open_source.mem_nhds hqs] with q hq using hcb q hq
        rw [QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq, hcb q hqs, hBA q hqO]
        refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
        exact (hj.forms.deriv_comp hqs (hcF.1.isDiffAt _) i).symm.trans
          (MetricBundle.deriv_congr_of_eventuallyEq h5 i)
      have h5 : P.deriv A c (j q) = φ q.1 • S.line.deriv B b q := by
        have h6 : timeSlice (c ∘ j) q.1 = timeSlice b q.1 := funext fun y => PiLp.ext fun i =>
          congrArg (fun a : FormSpace => a i.succ) (hcb (q.1, y) (hs hqO))
        have h7 : timeSlice B q.1 = timeSlice (A ∘ j) q.1 := funext fun y => PiLp.ext fun i =>
          congrArg (fun a : FormSpace => a i.succ) (hBA (q.1, y) hqO)
        rw [SliceTerm.line_deriv, h7, ← h6]
        exact (hq hqs).2 q.1 hqO q.2 rfl
      rw [h4, h5, hΨ q hqO]
    · have h4 : j q ∉ j '' (Prod.fst ⁻¹' s) := fun ⟨q', hq', hqp⟩ =>
        hqO (j.injOn (hs hq') hqs hqp ▸ hq')
      rw [h0 hqO, inner_zero_right, hd fun h => h4 (hct' h), (hq hqs).1 h4, zero_add,
        inner_zero_right]
  · rw [h0 fun h => hq (hs h), inner_zero_right]

/-- **Forms orthogonal to the range of the linearised equation solve the adjoint equation** on the
slices of a neck. -/
theorem QuaternionBundle.IsNeckPath.hasDerivAt [T2Space N] (h : G.IsNeckPath j K A ψ u a w)
    (hs : IsOpen s) (hsK : s ⊆ K) (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : r ∈ s) :
    G.covDivergence (a r) (w r) = 0 ∧ ∀ y, HasDerivAt (fun r => w r y) (WithLp.toLp 2 fun i =>
      G.covExtDeriv (a r) (w r) (i + 1) (i + 2) y + φ r • S.deriv (a r) (w r) y i) r := by
  have hu := h.mem_gaugeGroup
  have hu' := inv_mem_gaugeGroup hu
  have hu0 := ne_zero_of_mem_gaugeGroup hu
  set v : ℝ × N → ℍ[ℝ] := fun q => (u q)⁻¹
  set B := G.cylinder.gaugeTransform v (pathForm a)
  have ha := h.isConnectionPath.isConnection_pathForm
  have hB : G.cylinder.IsConnection B := ha.gaugeTransform hu'
  have hBa : G.cylinder.gaugeTransform u B = pathForm a := by
    rw [← gaugeTransform_mul hu' hu, show v * u = 1 from funext fun q => inv_mul_cancel₀ (hu0 q),
      gaugeTransform_one]
  have hBA (q : ℝ × N) (hq : q.1 ∈ s) : B q = A (j q) := by
    have h1 : B q = G.cylinder.gaugeTransform v (G.cylinder.gaugeTransform u (A ∘ j)) q :=
      PiLp.ext fun i => congrArg (fun b : FormSpace => (v q)⁻¹ * b i * v q + _)
        (h.eventuallyEq q (hsK hq)).eq_of_nhds
    rw [h1, ← gaugeTransform_mul_apply (hu.1.isDiffAt q) (hu'.1.isDiffAt q) (hu0 q),
      show u * v = 1 from funext fun q => mul_inv_cancel₀ (hu0 q), gaugeTransform_one]
    rfl
  refine SliceTerm.hasDerivAt_of_hessian_path h.isConnectionPath h.isConnectionPath_form
    (SliceTerm.hessian_path_of_integral_eq_zero h.isConnectionPath hφ
      h.isConnectionPath_form.isConnection_pathForm hs (fun c hc hcc hcs => ?_) hr)
  have huv {c : ℝ × N → FormSpace} : conjForm u (conjForm v c) = c := funext fun q =>
    PiLp.ext fun i => by simp [conjForm, v, mul_assoc, hu0 q]
  have hvu {c : ℝ × N → FormSpace} : conjForm v (conjForm u c) = c := funext fun q =>
    PiLp.ext fun i => by simp [conjForm, v, mul_assoc, hu0 q]
  have hc' := hc.conjForm hu'
  have hc0 : Function.support (conjForm v c) ⊆ Function.support c := fun q hq hq' =>
    hq (PiLp.ext fun i => by simp [conjForm, hq'])
  have hcc' : HasCompactSupport (conjForm v c) := hcc.mono hc0
  refine Eq.trans (integral_congr_ae ?_) (integral_inner_eq_zero hP hZ hj hO hk htk hsO hS hA hb hC
    hp hψ hψp hB hBA (Ψ := conjForm v (pathForm w)) (fun q hq => ?_) hc' hcc'
      ((closure_mono hc0).trans hcs))
  · filter_upwards [Perturbation.ae_deriv_gaugeTransform (P := S.line) hB hc'
      (hc'.1.memLp 2 hcc').eLpNorm_ne_top hu] with q h1
    have h2 := deformation_gaugeTransform (A := B) (hu.1.isSmoothAt q) (hu0 q) (hc'.1.isDiffAt q)
    rw [hBa, huv] at h1 h2
    rw [h1, h2, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      ← inner_conjForm (hu.2 q) (conjForm v (pathForm w)),
      ← inner_conjForm (hu.2 q) (conjForm v (pathForm w)), huv]
  · exact (congrArg (fun c : FormSpace => (WithLp.toLp 2 fun i => (v q)⁻¹ * c i * v q : FormSpace))
      (h.pathForm_eq q (hsK hq))).trans (congrFun (hvu (c := ψ ∘ j)) q)

end Adjoint

end FurtherProofs.Orbifold
