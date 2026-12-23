/-
Bounded extensions of the linearised conditions of insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number

/-!
# Extensions of the linearised conditions

The derivative of the conditions of insertions in the connection makes sense for elements of the
kernel of the linearised equation, because these are continuous in the regions.  If the kernel has
finite dimension, it extends to a bounded operator on all forms of class `L²_1`.

## Main result

* `FurtherProofs.PropertyP.exists_isInsertionLinearization`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The first variation of the transport is linear in the form. -/
theorem PathSystem.holonomyDeriv_add_smul {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} {x₀ x : M} {γ : PathSystem e G x₀} {A a b : ι → M → ℍ[ℝ]}
    (hA : ∀ i, Continuous (A i)) (hx : x ∈ γ.source) {O : Set M}
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, γ.point (s, x) ∈ O) (ha : ∀ i, ContinuousOn (a i) O)
    (hb : ∀ i, ContinuousOn (b i) O) (r : ℝ) :
    γ.holonomyDeriv q A (a + r • b) x = γ.holonomyDeriv q A a x + r • γ.holonomyDeriv q A b x := by
  have hT := continuous_transport (continuous_along hA hx)
  have hi : ∀ {a : ι → M → ℍ[ℝ]}, (∀ i, ContinuousOn (a i) O) →
      IntervalIntegrable (dressed (γ.along A x) (γ.along a x)) volume 0 1 := fun ha => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ((continuous_star.comp hT).continuousOn.mul (continuousOn_finsetSum _ fun i _ =>
      (continuous_velocity hx i).continuousOn.smul ((ha i).comp
        (continuous_point hx).continuousOn hO))).mul hT.continuousOn
  have h : dressed (γ.along A x) (γ.along (a + r • b) x) = fun s =>
      dressed (γ.along A x) (γ.along a x) s + r • dressed (γ.along A x) (γ.along b x) s :=
    funext fun s => by
      simp only [dressed, along, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
        mul_add, add_mul, smul_comm _ r, ← Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
  have h1 := intervalIntegral.integral_add (hi ha) ((hi hb).smul r)
  simp only [Pi.smul_apply, intervalIntegral.integral_smul] at h1
  rw [holonomyDeriv, holonomyDeriv, holonomyDeriv, transportDeriv, h, h1, transportDeriv,
    transportDeriv]
  simp only [mul_add, neg_add, mul_smul_comm, smul_neg, mul_neg]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]}
  {ι κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] {C : Insertions e G ι κ Φ}
  {x : ι → M}

/-- The derivative of the conditions is linear in forms which are continuous in the regions. -/
theorem Insertions.IsAdmissible.derivForm_add_smul (hC : C.IsAdmissible P)
    (hA : IsConnection I q A) (hx : ∀ i, x i ∈ C.region i) {a b c : Fin 4 → M → ℍ[ℝ]}
    (ha : ∀ i j, ContinuousOn (a j) (C.region i)) (hb : ∀ i j, ContinuousOn (b j) (C.region i))
    (r : ℝ) (hc : ∀ i j, EqOn (c j) ((a + r • b) j) (C.region i)) :
    C.derivForm q A c x = C.derivForm q A a x + r • C.derivForm q A b x := by
  refine funext fun i => Prod.ext ?_ (by simp [derivForm])
  simp only [derivForm, transportSumDeriv, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : x i ∈ tsupport (C.weight i k)
  · have h1 := hC.point_mem i k (hx i) hk
    rw [PathSystem.holonomyDeriv_congr q A fun s hs j => hc i j (h1 s hs),
      PathSystem.holonomyDeriv_add_smul (fun j => (hA j).1.continuous)
        ((hC.isTransportWeight i).tsupport_subset k hk) h1 (ha i) (hb i), smul_add, smul_comm r]
  · simp [image_eq_zero_of_notMem_tsupport hk]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {K₀ : ℝ≥0}

/-- **The linearised conditions extend** from a kernel of finite dimension. -/
theorem exists_isInsertionLinearization [Finite ι] [FiniteDimensional ℂ Φ] (ht : IsTwist e q)
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hC : C.IsAdmissible P) (hx : ∀ i, x i ∈ C.region i)
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : IsLinearization he P A D)
    [FiniteDimensional ℝ D.ker] : ∃ l, IsInsertionLinearization P C A x D l := by
  have := isOpenPosMeasure_frameVolume he
  have := FiniteDimensional.complexToReal Φ
  choose! w hw using fun J (hJ : D J = 0) => exists_hasValueOn ht hA hm hK₀ hd hC hD hJ
  have hc : ∀ {J : TwistedJets (twistForm q) imaginaryForms he} {w i},
      HasValueOn J (C.region i) w → ∀ j, ContinuousOn (components w j) (C.region i) := fun h j =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) j).continuous.comp_continuousOn h.1
  have key : ∀ {J J' K : TwistedJets (twistForm q) imaginaryForms he} {w'} (r : ℝ), D J = 0 →
      D J' = 0 → K = J + r • J' → (∀ i, HasValueOn K (C.region i) w') →
        C.derivForm q A (components w') x =
          C.derivForm q A (components (w J)) x + r • C.derivForm q A (components (w J')) x := by
    rintro J J' _ w' r hJ hJ' rfl hw'
    refine hC.derivForm_add_smul hA hx (fun i => hc (hw J hJ i)) (fun i => hc (hw J' hJ' i)) r
      fun i j y hy => ?_
    have h1 : EqOn w' (fun y => w J y + r • w J' y) (C.region i) := by
      refine Measure.eqOn_open_of_ae_eq (μ := frameVolume e) ?_ (hC.isOpen_region i) (hw' i).1
        ((hw J hJ i).1.add ((hw J' hJ' i).1.const_smul r))
      filter_upwards [(hw' i).2, (hw J hJ i).2, (hw J' hJ' i).2,
        ae_restrict_of_ae (Lp.coeFn_add J.1.1 (r • J'.1.1)),
        ae_restrict_of_ae (Lp.coeFn_smul r J'.1.1)] with y h1 h2 h3 h4 h5
      rw [← h1, ← h2, ← h3]
      exact (congrArg Prod.fst h4).trans (congrArg (fun z => (J.1.1 y).1 + z.1) h5)
    exact congrArg (fun a : FormSpace => a j) (h1 hy)
  have h0 : C.derivForm q A (components (w 0)) x = 0 := by
    have h1 := key (J := 0) (J' := 0) 1 (map_zero D) (map_zero D) (by simp) (hw 0 (map_zero D))
    simpa using h1
  let f : D.ker →ₗ[ℝ] ι → ℍ[ℝ] × Φ :=
    { toFun := fun J => C.derivForm q A (components (w J)) x
      map_add' := fun J J' => by
        have h1 := key 1 J.2 J'.2 (by simp) (hw (J + J' : D.ker) (J + J').2)
        rwa [one_smul] at h1
      map_smul' := fun r J => by
        have h1 := key r (map_zero D) J.2 (by simp) (hw (r • J : D.ker) (r • J).2)
        rwa [h0, zero_add] at h1 }
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) D.ker
  refine ⟨f.toContinuousLinearMap ∘L π, hD, fun {J w'} hJ hw' => ?_⟩
  have h1 : π J = ⟨J, hJ⟩ := hπ ⟨J, hJ⟩
  have h2 := key 0 hJ hJ (by simp) hw'
  rw [zero_smul, add_zero] at h2
  rw [h2, ContinuousLinearMap.comp_apply, h1]
  rfl

end FurtherProofs.PropertyP
