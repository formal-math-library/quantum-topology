/-
Smooth slice terms are smooth perturbations of the equation on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlicePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothTerm

/-!
# Smooth slice terms on the cylinder

A term of the flow of the Chern–Simons function is a field on the slice for every connection there.
Spread out with a function of the time, it perturbs the equation of anti-self-duality on the
cylinder.  If the field is a smooth function of the connection, then so is the perturbation.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothFamily_cylinder_iff`: a family of sections
  over the cylinder is a family over the slice with one more parameter.
* `FurtherProofs.InstantonKnot.SliceField.IsSmoothTerm.hasSmoothBounds_perturbation`: smooth slice
  terms give perturbations with bounded derivatives of all orders.
* `FurtherProofs.InstantonKnot.SliceField.IsSmoothTerm.perturbation`: smooth slice terms give
  smooth perturbations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → ℝ × N → V}

/-- Families of sections over a cylinder are families over the slice with the time as a further
parameter. -/
theorem MetricBundle.isSmoothFamily_cylinder_iff : F.cylinder.IsSmoothFamily univ f ↔
    F.IsSmoothFamily univ fun (z : P × ℝ) y => f z.1 (z.2, y) := by
  refine forall_congr' fun k => ⟨fun h => ?_, fun h => ?_⟩
  · refine h.comp (t := univ ×ˢ T.cylinder.source k)
      (f := fun z : (P × ℝ) × N => (z.1.1, z.1.2, z.2)) ?_ fun z hz => ⟨mem_univ _, hz.2⟩
    exact ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn
  · refine h.comp (t := univ ×ˢ T.source k)
      (f := fun z : P × ℝ × N => ((z.1, z.2.1), z.2.2)) ?_ fun z hz => ⟨mem_univ _, hz.2⟩
    exact ((contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)).contMDiffOn

/-- Multiples with a function of the time. -/
private theorem isSmoothFamily_time_smul {G : MetricBundle T.cylinder V} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hf : G.IsSmoothFamily univ f) :
    G.IsSmoothFamily univ fun z p => φ p.1 • f z p :=
  fun k => ((hφ.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).contMDiffOn.smul (hf k)).congr
    fun _ _ => map_smul _ _ _

omit [IsManifold I ∞ N] [ChartedSpace H N] in
private theorem notMem_tsupport_time_smul {φ : ℝ → ℝ} {g : ℝ × N → V} {p : ℝ × N}
    (hp : p.1 ∉ tsupport φ) : p ∉ tsupport fun q => φ q.1 • g q := fun h =>
  hp (tsupport_comp_subset_preimage φ continuous_fst
    (tsupport_smul_subset_left (fun q => φ q.1) g h))

end Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  [I.Boundaryless] [CompactSpace N] [SecondCountableTopology N] {φ : ℝ → ℝ}

omit [CompactSpace N] [SecondCountableTopology N] in
/-- A smooth field on the slices of a smooth family of connections on the cylinder. -/
private theorem isSmoothFamily_timeSlice (hS : S.IsSmoothTerm) {d : ℕ}
    {A : (Fin d → ℝ) → ℝ × N → FormSpace} (hA : F.cylinder.forms.IsSmoothFamily univ A)
    (hA' : ∀ c, F.cylinder.IsConnection (A c)) :
    F.forms.cylinder.IsSmoothFamily univ fun c p => S.toFun (timeSlice (A c) p.1) p.2 := by
  let e : ((Fin d → ℝ) × ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ ((Fin d → ℝ) × ℝ)) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 := MetricBundle.isSmoothFamily_cylinder_iff.1
    (F.toMetricBundle.isParallel_tailForm.isSmoothFamily hA)
  have h2 := (hS.isSmoothFamily (h1.comp_param e.symm.contDiff.contDiffOn (mapsTo_univ _ _))
    fun c => (hA' (e.symm c).1).isConnectionPath_timeSlice.isConnection (e.symm c).2).comp_param
      e.contDiff.contDiffOn (mapsTo_univ _ univ)
  refine MetricBundle.isSmoothFamily_cylinder_iff.2 (h2.congr fun z _ y => ?_)
  rw [e.symm_apply_apply]
  rfl

/-- The perturbation of the cylinder by a smooth slice term has bounded derivatives. -/
theorem SliceField.IsSmoothTerm.hasSmoothBounds_perturbation (hS : S.IsSmoothTerm)
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ k, ∃ C, ∀ t, ‖iteratedDeriv k φ t‖ ≤ C) :
    (S.perturbation φ hφ hφ').HasSmoothBounds := by
  obtain ⟨K, hK, hKφ, hJ⟩ := S.exists_majorant_eq hφ hφ'
  have hL : IsParallel F.forms.cylinder F.cylinder.values (headForm 3 ℍ[ℝ]) :=
    F.toMetricBundle.cylinder_values ▸ F.toMetricBundle.isParallel_headForm
  have hJ1 {f : ℝ × N → ℝ≥0∞} {p : ℝ × N} (hp : p.1 ∈ tsupport φ) :
      S.majorant.toFun (fun y => f (p.1, y)) p.2 ≤
        (S.perturbation φ hφ hφ').majorant.toFun f p := by
    rw [hJ, indicator_of_mem (show p ∈ Prod.fst ⁻¹' tsupport φ from hp)]
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 hK)
  have hJa {a : ℝ × N → FormSpace} {p : ℝ × N} (hp : p.1 ∈ tsupport φ) :
      S.majorant.toFun (fun y => ‖timeSlice a p.1 y‖ₑ) p.2 ≤
        (S.perturbation φ hφ hφ').majorant.toFun (fun y => ‖a y‖ₑ) p :=
    (S.majorant.mono (fun y => enorm_le_iff_norm_le.2 (norm_tailForm_le (a (p.1, y)))) _).trans
      (hJ1 hp)
  have hJ₁ {a : ℝ × N → FormSpace} (ha : F.cylinder.IsConnection a) {p : ℝ × N}
      (hp : p.1 ∈ tsupport φ) : S.majorant.toFun (fun y => F.forms.cylinder.orderSize 1
          (fun q => timeSlice a q.1 q.2) (p.1, y)) p.2 ≤
        (S.perturbation φ hφ hφ').majorant.toFun (F.cylinder.forms.orderSize 1 a) p :=
    (S.majorant.mono (fun y => F.toMetricBundle.isParallel_tailForm.orderSize_le norm_tailForm_le 1
      ha.1 (p.1, y)) _).trans (hJ1 hp)
  have hn (b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ‖headForm 3 ℍ[ℝ] b‖ₑ = ‖b‖ₑ :=
    enorm_eq_iff_norm_eq.2 (norm_headForm b)
  -- derivatives along lines
  have hd (m : ℕ) {A a : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A)
      (ha : F.cylinder.IsConnection a) (p : ℝ × N) :
      iteratedDeriv m (fun s : ℝ => (S.perturbation φ hφ hφ').toFun (A + s • a) p) 0 =
        φ p.1 • headForm 3 ℍ[ℝ] (iteratedDeriv m (fun s : ℝ =>
          S.toFun (timeSlice A p.1 + s • timeSlice a p.1) p.2) 0) := by
    let L := φ p.1 • (headForm 3 ℍ[ℝ]).toContinuousLinearMap
    have h1 := (hS.contDiff_line hA.isConnectionPath_timeSlice ha.isConnectionPath_timeSlice p.1
      p.2).contDiffAt (x := 0)
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
    exact congrArg (fun M => M fun _ => 1) (L.iteratedFDeriv_comp_left h1 (i := m)
      (by exact_mod_cast le_top))
  exact
    { isSmoothFamily := fun hA hA' => isSmoothFamily_time_smul hφ
        (hL.isSmoothFamily (isSmoothFamily_timeSlice hS hA hA'))
      exists_isCompact := fun {C} hC => by
        refine ⟨(Prod.fst '' C) ×ˢ univ, (hC.image continuous_fst).prod isCompact_univ,
          fun f hf p hp => ?_⟩
        have h1 : (fun y => f (p.1, y)) = fun _ => 0 := funext fun y =>
          hf (p.1, y) fun h => hp ⟨⟨_, h, rfl⟩, mem_univ _⟩
        rw [hJ, indicator_apply_eq_zero.2 fun _ => ?_, mul_zero]
        rw [h1]
        simpa using congrFun (S.majorant.smul 0 (measurable_const (a := 0))) p.2
      exists_iteratedDeriv_le := fun m => by
        obtain ⟨C, hC⟩ := hS.exists_iteratedDeriv_le m
        refine ⟨K * C, fun A a p hA ha => ?_⟩
        by_cases hp : p.1 ∈ tsupport φ
        · rw [hd _ hA ha, enorm_smul, hn, ENNReal.coe_mul, mul_assoc]
          exact mul_le_mul' (hKφ _) ((hC _ _ _ (hA.isConnectionPath_timeSlice.isConnection _)
            (ha.isConnectionPath_timeSlice.isConnection _)).trans
              (mul_le_mul_right (pow_le_pow_left' (hJa hp) _) _))
        · rw [hd _ hA ha, image_eq_zero_of_notMem_tsupport hp, zero_smul, enorm_zero]
          exact zero_le
      exists_gradient_iteratedDeriv_le := fun m => by
        obtain ⟨C₀, h0⟩ := T.exists_orderSize_smul_le 1 hφ hφ'
        obtain ⟨C₁, h1⟩ := hS.exists_iteratedDeriv_le m
        obtain ⟨C₂, h2⟩ := hS.exists_gradient_iteratedDeriv_le m
        refine ⟨C₀ * (C₁ + C₂), fun A a p hA ha => ?_⟩
        have hA' := hA.isConnectionPath_timeSlice
        have ha' := ha.isConnectionPath_timeSlice
        simp only [hd _ hA ha]
        have hD := hS.isSmooth_iteratedDeriv hA' ha' (m + 1)
        set D := fun q : ℝ × N => iteratedDeriv (m + 1)
          (fun s : ℝ => S.toFun (timeSlice A q.1 + s • timeSlice a q.1) q.2) 0
        by_cases hp : p.1 ∈ tsupport φ
        · set J := (S.perturbation φ hφ hφ').majorant.toFun fun y => ‖a y‖ₑ
          set Ja := (S.perturbation φ hφ hφ').majorant.toFun (F.cylinder.forms.orderSize 1 a)
          set JA := (S.perturbation φ hφ hφ').majorant.toFun (F.cylinder.forms.orderSize 1 A)
          have h3 : F.forms.cylinder.orderSize 1 D p ≤
              (C₁ + C₂) * J p ^ m * (Ja p + JA p * J p) := by
            have h4 := h1 (timeSlice A p.1) (timeSlice a p.1) p.2 (hA'.isConnection _)
              (ha'.isConnection _)
            have h5 := h2 (fun t => timeSlice A t) (fun t => timeSlice a t) p.1 p.2 hA' ha'
            have h6 : J p ≤ Ja p :=
              (S.perturbation φ hφ hφ').majorant.mono (F.cylinder.forms.enorm_le_orderSize 1 a) p
            rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero, add_mul, add_mul]
            refine add_le_add (h4.trans ?_) (h5.trans ?_)
            · rw [pow_succ, ← mul_assoc]
              exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (hJa hp) _) _)
                ((hJa hp).trans (h6.trans le_self_add))
            · exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (hJa hp) _) _)
                (add_le_add (hJ₁ ha hp) (mul_le_mul' (hJ₁ hA hp) (hJa hp)))
          refine le_trans ?_ ((h0 _ F.cylinder.values _ (hL.isSmooth hD) p).trans
            ((mul_le_mul_right ((hL.orderSize_le (fun v => (norm_headForm v).le) 1 hD p).trans h3)
              _).trans_eq ?_))
          · rw [MetricBundle.orderSize_succ]
            exact le_add_self
          · push_cast
            ring
        · rw [MetricBundle.gradient_eq_zero_of_notMem_tsupport (notMem_tsupport_time_smul hp),
            enorm_zero]
          exact zero_le
      exists_majorant_le := by
        obtain ⟨C, hC⟩ := hS.exists_majorant_le
        refine ⟨K * C, fun a p ha => ?_⟩
        rw [hJ, ENNReal.coe_mul, mul_assoc]
        exact mul_le_mul_right ((indicator_le_self _ _ p).trans (hC a p ha)) _ }

/-- **Smooth slice terms are smooth perturbations** of the equation on the cylinder. -/
theorem SliceField.IsSmoothTerm.perturbation [T2Space N] (hS : S.IsSmoothTerm)
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ k, ∃ C, ∀ t, ‖iteratedDeriv k φ t‖ ≤ C) :
    (S.perturbation φ hφ hφ').IsSmoothTerm :=
  (hS.hasSmoothBounds_perturbation hφ hφ').isSmoothTerm

end FurtherProofs.InstantonKnot
