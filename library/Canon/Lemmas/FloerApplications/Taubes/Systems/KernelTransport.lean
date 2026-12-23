/-
The transport sign of an operator on a punctured surface with a kernel of dimension one.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.ComplexBorders
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndFramings
import Canon.Lemmas.FloerApplications.Taubes.Systems.KernelSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.OfficialTransport
import Canon.Lemmas.FloerApplications.Taubes.Systems.ShiftedSigns
import Canon.Lemmas.FloerApplications.Taubes.TranslationBorder

/-!
# The transport sign of an operator with a kernel of dimension one

Let the operator of a linear equation on a punctured surface be onto, with a kernel of dimension
one. It is carried to a complex linear operator, with framings at the ends. The sign of this
transport is given by the coherent sign of the equation with one further equation, which is not zero
on the kernel, and by the signs of the framings.

## Main results

* `FarFloer.Taubes.IsSurfacePotential.termOperator_eq`: two forms of the operator.
* `FarFloer.Taubes.AreSurfaceSigns.eventually_transportSign_of_kernel`
-/

universe u

open Complex EmbeddedContact Filter Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open SingularInstanton (Border relSign TransportSign)
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {t : v.Domain → ℂ} {β : Border (v.Domain → ℂ) (v.Domain → ℂ)} {Q₀ : Set ((v.Domain → ℂ) → ℝ)}

section Kernel

variable (hβ : β.IsFraming (surfaceOperator v X T) (surfaceSpace v σ) (surfaceSpace v σ) Q₀)
  (ht : t ∈ surfaceSpace v σ) (ht0 : surfaceOperator v X T t = 0)
  (hm : β.m = 0 ∧ β.n = 1) (hpos : ∀ i, 0 < β.Q t i)
include hβ hm

/-- The operator is onto. -/
private theorem exists_eq {f : v.Domain → ℂ} (hf : f ∈ surfaceSpace v σ) :
    ∃ u ∈ surfaceSpace v σ, surfaceOperator v X T u = f := by
  obtain ⟨m, n, ψ, Q, N⟩ := β
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 1 := hm
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hβ.2.2.2.2 f hf 0
  refine ⟨x.1, hx, ?_⟩
  have h := congrArg Prod.fst hx'
  simpa [Border.extend] using h

include ht ht0 hpos in
/-- The kernel is spanned by `t`. -/
private theorem exists_eq_smul [T1Space v.Domain] {f : v.Domain → ℂ} (hf : f ∈ surfaceSpace v σ)
    (hf0 : surfaceOperator v X T f = 0) : ∃ c : ℝ, f = c • t := by
  obtain ⟨m, n, ψ, Q, N⟩ := β
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 1 := hm
  have h0 : Q t 0 ≠ 0 := (hpos 0).ne'
  obtain ⟨x, -, hx⟩ := hβ.2.2.2.2 0 (zero_mem (surfaceSpace v σ)) (Q f)
  have h1 (u : v.Domain → ℂ) (hu : u ∈ surfaceSpace v σ) (hu0 : surfaceOperator v X T u = 0)
      (hQ : Q u = Q f) : (u, 0) = x :=
    hx _ ⟨hu, Prod.ext (by simpa [Border.extend] using hu0)
      (show Q u + Matrix.mulVec _ _ = Q f by simp [hQ])⟩
  refine ⟨Q f 0 / Q t 0, congrArg Prod.fst ((h1 f hf hf0 rfl).trans (h1 _
    ((surfaceSpace v σ).smul_mem _ ht) ?_ ?_).symm)⟩
  · have h2 := (isLinearMap_surfaceOperator (X := X) (T := T) (W := surfaceSpace v σ)
      fun _ hf => hf.2.1).map_smul (Q f 0 / Q t 0) ⟨t, ht⟩
    exact h2.trans ((congrArg _ ht0).trans (smul_zero _))
  · have h2 : Q ((Q f 0 / Q t 0) • t) = (Q f 0 / Q t 0) • Q t := hβ.2.2.2.1 _ t ht
    refine h2.trans (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact div_mul_cancel₀ _ h0

end Kernel

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {hX : IsSurfaceField v σ l X}

omit [CompactSpace v.Domain] in
/-- The integral of a product as a form on functions of class `L²_1`. -/
private theorem squareForm_eq {w f : v.Domain → ℂ}
    (hw : MemLp (fun z : surface v => w z) 2 (surfaceMetric hX).volume) {K : SobolevField hX}
    (hK : (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K =ᵐ[(surfaceMetric hX).volume]
      fun z => f z) :
    squareForm hX w K = ∫ z : surface v, ⟪w z, f z⟫ ∂(surfaceMetric hX).volume := by
  have h1 : squareVector hX w = hw.toLp _ := dif_pos hw
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  rw [h1]
  filter_upwards [hw.coeFn_toLp, hK] with z k1 k2
  exact congrArg₂ _ k1 k2

/-- The operator of the equation. -/
theorem IsSurfacePotential.termOperator_eq (hT : IsSurfacePotential v σ l T A) :
    termOperator hX hT.isBoundedTerm = surfaceMap hX (hT.memLp hX) := by
  refine ContinuousLinearMap.ext fun K => (termOperator_eq_iff _).2 ?_
  filter_upwards [surfaceMap_weakJet_ae (hT.memLp hX) K] with z hz
  rw [hz]
  exact (neg_add_cancel_comm_assoc _ _).symm

/-- **An operator with a kernel of dimension one** is uniquely solvable with one further equation
that is not zero on the kernel. -/
private theorem exists_isRegular (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
    (hβ : β.IsFraming (surfaceOperator v X T) (surfaceSpace v σ) (surfaceSpace v σ) Q₀)
    (ht : t ∈ surfaceSpace v σ) (ht0 : surfaceOperator v X T t = 0) (hm : β.m = 0 ∧ β.n = 1)
    (hpos : ∀ i, 0 < β.Q t i) : ∃ K : SobolevField hX, termOperator hX hT.isBoundedTerm K = 0 ∧
      (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K =ᵐ[(surfaceMetric hX).volume]
        (fun z => t z) ∧ ∀ w : v.Domain → ℂ, squareForm hX w K ≠ 0 → ∃ κ, SurfaceSystem.IsRegular
          ⟨fun z => -(T z).comp (.fst ℝ ℂ (ℂ × ℂ)), A, 0, 1, Fin.elim0, fun _ => w⟩ hX κ := by
  have h1 : t ∈ surfaceSpace v 1 := (mem_surfaceSpace_one σ).2 ⟨ht.1, ht.2.1, fun p hp =>
    hT.exists_isBigO hX hp (hA p hp) ht.2.1 (fun _ => isBigO_exp_abs_of_mem_surfaceFields ht hp)
      (ht0 ▸ ((mem_surfaceSpace_one σ).1 (zero_mem (surfaceSpace v 1))).2.2 p hp)⟩
  obtain ⟨K, hK, hK0⟩ := (realises_surfaceMap hX hT hA).exists_weak ⟨t, h1⟩ 0 ht0
  have hKt : (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K =ᵐ[(surfaceMetric hX).volume]
      fun z => t z :=
    (EventuallyEq.of_eq (congrArg (fun g : SquareField hX => (g : surface v → ℂ)) hK)).trans
      (coeFn_value_squareSpaces hX ⟨t, h1⟩)
  have h2 := hT.surjective_surfaceMap hX hA fun g hg => exists_eq hβ hm hg
  have hK0 : termOperator hX hT.isBoundedTerm K = 0 := by
    rw [hT.termOperator_eq, hK0, map_zero]
  refine ⟨K, hK0, hKt, fun w hw => ?_⟩
  set S : SurfaceSystem v :=
    ⟨fun z => -(T z).comp (.fst ℝ ℂ (ℂ × ℂ)), A, 0, 1, Fin.elim0, fun _ => w⟩
  have hS (k : SobolevField hX) (p : Fin 0 → ℝ) : S.operator hX hT.isBoundedTerm (k, p) =
      (surfaceMap hX (hT.memLp hX) k, fun _ => squareForm hX w k) := by
    rw [← hT.termOperator_eq]
    refine (borderedBy_apply ..).trans (Prod.ext ?_ ?_)
    · exact (congrArg (_ + ·) (Finset.sum_of_isEmpty _)).trans (add_zero _)
    · exact (congrArg (_ + ·) (Matrix.zero_mulVec p)).trans (add_zero _)
  have hi : Function.Bijective (S.operator hX hT.isBoundedTerm) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨k, p⟩ hk => ?_, fun ⟨g, y⟩ => ?_⟩
    · rw [hS] at hk
      obtain ⟨f, hf, hf0, hkf⟩ := hT.exists_mem_surfaceFields hX hA (zero_mem (surfaceSpace v σ))
        ((EventuallyEq.of_eq (congrArg (fun g : SquareField hX => (g : surface v → ℂ))
          (congrArg Prod.fst hk))).trans (Lp.coeFn_zero ..))
      obtain ⟨c, rfl⟩ := exists_eq_smul hβ ht ht0 hm hpos hf hf0
      have h3 : k = c • K := MetricBundle.injective_jetValue _ <| Lp.ext <| hkf.trans <| by
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul c ((MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue K),
          hKt] with z k1 k2
        rw [k1, Pi.smul_apply, Pi.smul_apply, k2]
      have h4 : squareForm hX w k = 0 := congrFun (congrArg Prod.snd hk) 0
      rw [h3, map_smul] at h4
      rw [h3, (smul_eq_zero.1 h4).resolve_right hw, zero_smul, Subsingleton.elim p 0]
      rfl
    · obtain ⟨k, rfl⟩ := h2 g
      refine ⟨(k + ((y 0 - squareForm hX w k) / squareForm hX w K) • K, 0), ?_⟩
      rw [hS, map_add, map_smul, map_add, map_smul, ← hT.termOperator_eq, hK0, smul_zero, add_zero]
      refine Prod.ext rfl (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      exact (congrArg (_ + ·) (div_mul_cancel₀ _ hw)).trans (add_sub_cancel _ _)
  have hi : (S.operator hX hT.isBoundedTerm).IsInvertible := ⟨.ofBijective _
    (LinearMap.ker_eq_bot.2 hi.1) (LinearMap.range_eq_top.2 hi.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  obtain ⟨κ, hκ, h3⟩ := FurtherProofs.PropertyP.exists_pos_le_norm hi
  exact ⟨κ, {
    isBoundedTerm := hT.isBoundedTerm
    norm_le := fun z P _ => by
      have h4 : S.term z (0, P) = 0 := by simp [S]
      rw [h4, norm_zero]
      positivity
    isSymmetricLoop := hT.isSymmetricLoop
    isNondegeneratePotential := hA
    hasEndLoops := hT.hasEndLoops
    even := .zero
    isInvertible := hi
    pos := hκ
    le_norm := h3 }⟩

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The complex linear part of the equation. -/
private theorem isSurfacePotential_complexPart (hT : IsSurfacePotential v σ l T A) :
    IsSurfacePotential v σ l (fun z => complexPart (T z)) fun p t => complexPart (A p t) := by
  simpa only [partlyComplex_one] using hT.partlyComplex (b := fun _ => 1) (c := fun _ => 1)
    contMDiffOn_const fun _ _ => .of_forall fun _ => rfl

section Weighted

variable {δ r : ℝ} {G : v.Domain → ℝ}

variable (hX) in
/-- A function of compact support has a positive integral with `t`. -/
private theorem exists_integral_pos (ht : t ∈ decayingSpace v σ δ) (ht0 : t ≠ 0) :
    ∃ w ∈ surfaceTests v, 0 < ∫ z : surface v, ⟪w z, t z⟫ ∂(surfaceMetric hX).volume := by
  by_contra! h
  refine ht0 (eq_zero_of_integralForms hX ht ?_)
  rintro _ ⟨w, hw, rfl⟩
  refine le_antisymm (h w hw) (neg_nonpos.1 (Eq.trans_le ?_ (h (-w) (neg_mem hw))))
  rw [← integral_neg]
  exact integral_congr_ae (.of_forall fun z => (inner_neg_left _ _).symm)

variable (hG : IsHeight v σ (fun _ => -r) G) (hr : 0 < r) (hrδ : r < δ)
  (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ)

omit [CompactSpace v.Domain] in
/-- The weights of one equation cancel. -/
private theorem weighted_scale_Q (w f : v.Domain → ℂ) (i : Fin 1) :
    ((ValueBorder.scale G ⟨0, 1, Fin.elim0, fun _ => w⟩).weighted hX G).Q f i =
      ∫ z : surface v, ⟪w z, f z⟫ ∂(surfaceMetric hX).volume := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  have h : Real.exp (G z) * Real.exp (-G z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : ⟪Real.exp (G z) • w z, Real.exp (-G z) • f z⟫ = ⟪w z, f z⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, h, one_mul]
  exact h1

include hr hrδ hT hA in
/-- One equation that is positive on the kernel orients the operator on decaying functions like
another one. -/
private theorem exists_isRegular_weighted {w : v.Domain → ℂ} (hw : w ∈ surfaceTests v)
    (hwt : 0 < ∫ z : surface v, ⟪w z, t z⟫ ∂(surfaceMetric hX).volume)
    (hβ : β.IsFraming (surfaceOperator v X T) (surfaceSpace v σ) (surfaceSpace v σ) Q₀)
    (ht : t ∈ surfaceSpace v σ) (ht0 : surfaceOperator v X T t = 0) (hm : β.m = 0 ∧ β.n = 1)
    (hpos : ∀ i, 0 < β.Q t i) :
    let b : ValueBorder v.Domain := .scale G ⟨0, 1, Fin.elim0, fun _ => w⟩
    (∃ κ, (weightedSystem hX hG T A b).IsRegular hX κ) ∧ relSign (surfaceOperator v X T)
      (decayingSpace v σ δ) (decayingSpace v σ δ) univ β (b.weighted hX G) = 1 := by
  intro b
  have hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v := by
    rintro _ (⟨i, -⟩ | ⟨i, rfl⟩)
    exacts [i.elim0, exp_smul_mem_surfaceTests hG hw]
  have hlin := isLinearMap_surfaceOperator (X := X) (T := T) (W := decayingSpace v σ δ)
    fun _ hf => hf.1.2.1
  have ht' : t ∈ decayingSpace v σ δ :=
    mem_decayingSpace hX hT hA (hr.trans hrδ) ht (ht0 ▸ zero_mem _)
  have hβ' : β.IsFraming (surfaceOperator v X T) (decayingSpace v σ δ) (decayingSpace v σ δ)
      univ := by
    have h1 : β.IsFraming (surfaceOperator v X T) (surfaceSpace v σ) (surfaceSpace v σ) univ :=
      ⟨hβ.1, fun _ => trivial, hβ.2.2⟩
    exact Gains.isFraming (fun f hf => mem_decayingSpace hX hT hA (hr.trans hrδ) hf)
      (fun f hf => hf.1) h1 fun j => (Fin.cast hm.1 j).elim0
  have hc : (b.weighted hX G).IsFraming (surfaceOperator v X T) (decayingSpace v σ δ)
      (decayingSpace v σ δ) univ := by
    have hl (i : Fin 1) : IsLinearMap ℝ fun u : decayingSpace v σ δ => (b.weighted hX G).Q u i := by
      obtain ⟨w', hw'⟩ :=
        exists_testIntegral_eq hX hG hr hrδ (mem_integralForms_weighted hX hG hb i)
      exact funext hw' ▸
        ((testIntegral hX w').toLinearMap ∘ₗ (weightedSpaces hX hG hr hrδ).value).isLinear
    refine isFraming_of_injective hlin hβ' ?_ (fun j => j.elim0) (fun _ => trivial)
      (fun f hf g hg => funext fun i => (hl i).map_add ⟨f, hf⟩ ⟨g, hg⟩)
      (fun c f hf => funext fun i => (hl i).map_smul c ⟨f, hf⟩) fun x hx hx0 => ?_
    · rw [hm.1, hm.2]
      rfl
    · have : IsEmpty (Fin (b.weighted hX G).m) := inferInstanceAs (IsEmpty (Fin 0))
      have h1 : surfaceOperator v X T x.1 = 0 := by
        have h2 := congrArg Prod.fst hx0
        exact (add_zero _).symm.trans ((congrArg (_ + ·) (Finset.sum_of_isEmpty _).symm).trans h2)
      obtain ⟨c, hc⟩ := exists_eq_smul hβ ht ht0 hm hpos hx.1 h1
      have h2 : ∫ z : surface v, ⟪w z, x.1 z⟫ ∂(surfaceMetric hX).volume = 0 :=
        (weighted_scale_Q w x.1 0).symm.trans ((add_zero _).symm.trans ((congrArg (_ + ·)
          (congrFun (Matrix.zero_mulVec x.2) (0 : Fin 1)).symm).trans
            (congrFun (congrArg Prod.snd hx0) (0 : Fin 1))))
      have h3 : ∫ z : surface v, ⟪w z, (c • t) z⟫ ∂(surfaceMetric hX).volume =
          c * ∫ z : surface v, ⟪w z, t z⟫ ∂(surfaceMetric hX).volume :=
        (weighted_scale_Q w (c • t) 0).symm.trans (((hl 0).map_smul c ⟨t, ht'⟩).trans
          (congrArg (c • ·) (weighted_scale_Q w t 0)))
      rw [hc, h3] at h2
      rw [(mul_eq_zero.1 h2).resolve_right hwt.ne', zero_smul] at hc
      exact Prod.ext hc (Subsingleton.elim _ _)
  refine ⟨(exists_isRegular_weightedSystem hX hG hr hrδ hT hA hb .zero).2
    ⟨hc.1, mem_integralForms_weighted hX hG hb, hc.2.2⟩, ?_⟩
  exact relSign_eq_one_of_pos hlin hβ' hc hm ⟨rfl, rfl⟩ ht' ht0 (zero_mem _) hpos fun i =>
    (weighted_scale_Q w t i).symm ▸ hwt

/-- The multiplication by `i`. -/
private def timesI : (v.Domain → ℂ) →ₗ[ℝ] v.Domain → ℂ where
  toFun f z := I * f z
  map_add' f g := funext fun z => mul_add I (f z) (g z)
  map_smul' c f := funext fun z => mul_smul_comm c I (f z)

omit [CompactSpace v.Domain] in
/-- Unknowns and equations that are followed by their multiples by `i` are complex. -/
private theorem isComplexFraming_double {D : (v.Domain → ℂ) → v.Domain → ℂ}
    {U : Set (v.Domain → ℂ)} {b : ValueBorder v.Domain}
    (hb : (b.double.weighted hX G).IsFraming D U U Q₀) :
    (b.double.weighted hX G).IsComplexFraming D timesI timesI U U Q₀ := by
  have h (f e : v.Domain → ℂ) (z : surface v) (x : ℝ) :
      ⟪e z, x * (I * f z)⟫ = -⟪I * e z, x * f z⟫ ∧ ⟪I * e z, x * (I * f z)⟫ = ⟪e z, x * f z⟫ := by
    simp [Complex.inner]
    ring
  refine ⟨b.m, b.n, fun i z => Real.exp (G z) * b.unknown i z, fun f i =>
    ⟨∫ z : surface v, ⟪b.equation i z, Real.exp (-G z) * f z⟫ ∂(surfaceMetric hX).volume,
      ∫ z : surface v, ⟪I * b.equation i z, Real.exp (-G z) * f z⟫ ∂(surfaceMetric hX).volume⟩, 0,
    ?_, fun f _ i => ?_, hb⟩
  · have h1 {k : ℕ} (i : Fin (k * 2)) (hi : (i.modNat : ℕ) ≠ 0) : (i.modNat : ℕ) = 1 := by omega
    refine congrArg (Sigma.mk (b.m * 2)) (congrArg (Sigma.mk (b.n * 2)) (Prod.ext
      (funext fun i => ?_) (Prod.ext (funext fun f => funext fun i => ?_)
        (Matrix.ext fun i j => ?_))))
    · dsimp only [ValueBorder.double]
      split_ifs with hi
      · simp [hi]
      · rw [h1 i hi, pow_one]
        exact funext fun z => mul_left_comm _ _ _
    · dsimp only [ValueBorder.double]
      split_ifs with hi
      · simp [hi]
      · simp [h1 i hi]
    · simp
      rfl
  · refine Complex.ext ?_ ?_
    · simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
      rw [← integral_neg]
      exact integral_congr_ae (.of_forall fun z => (h f _ z _).1)
    · simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
      exact integral_congr_ae (.of_forall fun z => (h f _ z _).2)

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Complex linear operators commute with the multiplication by `i`. -/
private theorem surfaceOperator_timesI (hTI : ∀ z w, T z (I * w) = I * T z w) {f : v.Domain → ℂ}
    (hf : ∀ z ∈ v.interior, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) :
    surfaceOperator v X T (timesI f) = timesI (surfaceOperator v X T f) := by
  funext z
  by_cases hz : z ∈ v.interior
  · have h1 := (hf z hz).hasMFDerivAt
    let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (timesI f) z ((ContinuousLinearMap.mul ℝ ℂ I).comp L) :=
      (ContinuousLinearMap.mul ℝ ℂ I).hasMFDerivAt.comp z h1
    change _ = I * surfaceOperator v X T f z
    rw [surfaceOperator_eq hz h2, surfaceOperator_eq hz h1]
    change I * L (X z) + I * (I * L (I * X z)) + T z (I * f z) = _
    rw [hTI]
    ring
  · rw [surfaceOperator_of_mem_punctures (not_not.1 hz)]
    exact (mul_eq_zero_of_right I (surfaceOperator_of_mem_punctures (not_not.1 hz))).symm

include hr hrδ hT in
/-- **Complex unknowns and equations** orient a complex linear operator like any others. -/
private theorem exists_isRegular_complex (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential fun t => complexPart (A p t) - c • .id ℝ ℂ)
    (hβ : IsBaseFraming v σ X T δ 1 β) (hβI : β.IsComplexFraming
      (surfaceOperator v X fun z => complexPart (T z)) (fun f z => I * f z) (fun f z => I * f z)
      (surfaceSpace v σ) (surfaceSpace v σ) Q₀) : ∃ b : ValueBorder v.Domain,
    (∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v) ∧
      (∃ κ, (weightedSystem hX hG (fun z => complexPart (T z)) (fun p t => complexPart (A p t))
        b.double).IsRegular hX κ) ∧ relSign (surfaceOperator v X fun z => complexPart (T z))
          (decayingSpace v σ δ) (decayingSpace v σ δ) univ β (b.double.weighted hX G) = 1 := by
  have hT' := isSurfacePotential_complexPart hT
  obtain ⟨b, hb, κ, hκ⟩ := exists_complexBorder hX hG hr hrδ hT' hA
    fun z _ => complexPart_commutes (T z)
  refine ⟨b, hb, ⟨κ, hκ⟩, ?_⟩
  have hI {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v) (k : ℕ) :
      (fun z => I ^ k * f z) ∈ surfaceTests v :=
    ⟨(ContinuousLinearMap.mul ℝ ℂ (I ^ k)).contMDiff.comp_contMDiffOn hf.1,
      fun p hp => (hf.2 p hp).mono fun z hz => by simp [hz]⟩
  have hb' : ∀ f ∈ range b.double.unknown ∪ range b.double.equation, f ∈ surfaceTests v := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hI (hb _ (.inl (mem_range_self _))) _, hI (hb _ (.inr (mem_range_self _))) _]
  have hlin := isLinearMap_surfaceOperator (X := X) (T := fun z => complexPart (T z))
    (W := decayingSpace v σ δ) fun _ hf => hf.1.2.1
  have h1 := (exists_isRegular_weightedSystem hX hG hr hrδ hT' hA hb' hκ.even).1 ⟨κ, hκ⟩
  have h2 : (b.double.weighted hX G).IsFraming (surfaceOperator v X fun z => complexPart (T z))
      (decayingSpace v σ δ) (decayingSpace v σ δ) univ := ⟨h1.1, fun _ => trivial, h1.2.2⟩
  have h3 : β.IsComplexFraming (surfaceOperator v X fun z => complexPart (T z)) timesI timesI
      (decayingSpace v σ δ) (decayingSpace v σ δ) univ := by
    obtain ⟨k, l, ψ, Q, N, rfl, hQ, h3⟩ := hβI
    refine ⟨k, l, ψ, Q, N, rfl, fun f hf => hQ f hf.1, ?_⟩
    exact Gains.isFraming (fun f hf => mem_decayingSpace hX hT' hA (hr.trans hrδ) hf)
      (fun f hf => hf.1) (Q₀ := univ) ⟨h3.1, fun _ => trivial, h3.2.2⟩ hβ.mem
  have hJ (f : v.Domain → ℂ) (hf : f ∈ decayingSpace v σ δ) : timesI f ∈ decayingSpace v σ δ :=
    ⟨⟨fun p hp => mul_eq_zero_of_right I (hf.1.1 p hp),
      (ContinuousLinearMap.mul ℝ ℂ I).contMDiff.comp_contMDiffOn hf.1.2.1, fun p hp =>
      ⟨fun h => ((hf.1.2.2 p hp).1 h).imp fun δ h => ⟨h.1, h.2.const_mul_left I⟩,
        fun h ε hε => ((hf.1.2.2 p hp).2 h ε hε).const_mul_left I⟩⟩,
      fun p hp h => (hf.2 p hp h).const_mul_left I⟩
  exact relSign_eq_one_of_isComplexFraming hlin hJ (fun f hf => surfaceOperator_timesI
    (fun z => complexPart_commutes (T z)) fun z hz => mdifferentiableAt_of_contMDiffOn hf.1.2.1 hz)
    hJ (fun f => funext fun z => by simp [timesI, ← mul_assoc]) h3 (isComplexFraming_double h2)
      (h3.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.index_eq hlin h2)

end Weighted

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {O : Type} [LinearOrder O] {rk : v.Domain → O}
  {ν : SurfaceSystem v → ℤ}

/-- **The transport sign of an operator with a kernel of dimension one** is given by the sign of a
system with one further equation, and by the signs of the framings of the ends. -/
theorem AreSurfaceSigns.eventually_transportSign_of_kernel (hν : AreSurfaceSigns σ₀ dg hX rk ν)
    (hσ : AreLoopSigns σ₀ dg) (hT : IsSurfacePotential v σ l T A) {m : ℤˣ → ℕ}
    {q : (s : ℤˣ) → Fin (m s) → v.Domain} (hq : ∀ s, StrictMono (fun j => rk (q s j)) ∧
      ∀ p, p ∈ range (q s) ↔ p ∈ v.punctures ∧ σ p = s)
    {β γ : Border (v.Domain → ℂ) (v.Domain → ℂ)} (hβγ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsBaseFraming v σ X T δ 0 β ∧ IsBaseFraming v σ X T δ 1 γ)
    (ht : t ∈ surfaceSpace v σ) (ht0 : surfaceOperator v X T t = 0) (hm : β.m = 0 ∧ β.n = 1)
    (hpos : ∀ i, 0 < β.Q t i) (hγ : γ.IsComplexFraming
      (surfaceOperator v X fun z => complexPart (T z)) (fun f z => I * f z) (fun f z => I * f z)
      (surfaceSpace v σ) (surfaceSpace v σ) Q₀) {g : v.Domain → Border CylinderField CylinderField}
    (hg : ∀ p ∈ v.punctures, (g p).IsFraming (cylinderOperator (switchedPotential (A p) fun t =>
      complexPart (A p t))) cylinderFields cylinderFields cylinderForms ∧ Even (g p).m ∧
        ∀ j, ∃ D : ℝ, ∀ s t, D < |s| → (g p).ψ j s t = 0)
    {f : (s : ℤˣ) → Fin (m s) → ℝ → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    (hf : ∀ s j, IsNearEnd v (q s j) s (l (q s j)) atTop (fun t => (s : ℤ) * t) (f s j)
      (g (q s j))) {B : ℤˣ → ℝ → v.Domain → ℝ}
    (hB : ∀ (s : ℤˣ) {K H R}, AreNecks σ l X (q s) K H R →
      AreSwitches v σ (fun p => switchValue (σ p)) (q s) H (switchValue (-s)) atTop (fun t _ => t)
        (B s)) {δ : ℝ} (hδ : 0 < δ) {E : v.Domain → ℝ → ℤ} (hE : ∀ p ∈ v.punctures,
      AreSlowSigns σ₀ (Icc 0 δ) (fun x t => A p t - x • .id ℝ ℂ) (E p)) {w : v.Domain → ℂ}
    (hw : MemLp (fun z : surface v => w z) 2 (surfaceMetric hX).volume)
    (hwt : ∫ z : surface v, ⟪w z, t z⟫ ∂(surfaceMetric hX).volume ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s : v.Domain → ℤ,
      (∀ p ∈ v.punctures, HasEndSign σ₀ r (A p) (g p) (s p)) →
      let a : ℤ := SignType.sign (∫ z : surface v, ⟪w z, t z⟫ ∂(surfaceMetric hX).volume) *
        (ν ⟨fun z => -(T z).comp (.fst ℝ ℂ (ℂ × ℂ)), A, 0, 1, Fin.elim0, fun _ => w⟩ *
          ∏ p ∈ v.punctures, E p 0 * E p r * s p)
      a ≠ 0 ∧ ∀ᶠ t in atTop, TransportSign (fun x => surfaceOperator v X fun z =>
        partlyComplex ((1 - x) * B (-1) t z + x * B 1 t z) (T z)) (surfaceSpace v σ)
          (surfaceSpace v σ) (surfaceForms v) (chain β fun j => f (-1) j t)
            (chain γ fun j => f 1 j t) a := by
  have hT' := isSurfacePotential_complexPart hT
  obtain ⟨d₁, hd₁, h1⟩ := hT.exists_forall_nondegenerate
  obtain ⟨d₂, hd₂, h2⟩ := hT'.exists_forall_nondegenerate
  obtain ⟨δ₁, hδ₁, hβ, hγ'⟩ :=
    ((eventually_mem_set.2 (Ioc_mem_nhdsGT (lt_min hd₁ hd₂))).and hβγ).exists
  have hA (p : v.Domain) (hp : p ∈ v.punctures) (c : ℝ) (hc : c ∈ Ioc 0 δ₁) :
      IsNondegeneratePotential (fun t => A p t - c • .id ℝ ℂ) ∧
        IsNondegeneratePotential fun t => complexPart (A p t) - c • .id ℝ ℂ :=
    ⟨h1 p hp c ⟨hc.1, hc.2.trans (hδ₁.2.trans (min_le_left ..))⟩,
      h2 p hp c ⟨hc.1, hc.2.trans (hδ₁.2.trans (min_le_right ..))⟩⟩
  have hA₀ (p : v.Domain) (hp : p ∈ v.punctures) : IsNondegeneratePotential (A p) := by
    obtain ⟨-, c, hc, h1⟩ := hE p hp
    have h2 := (h1 (fun _ => 0) (fun _ => 0) contDiff_const (fun s => ⟨⟨le_rfl, hδ.le⟩, by
      simpa using hc.le⟩) ⟨0, fun _ _ _ => rfl⟩).1.isNondegeneratePotential 1
    have h3 : (fun t => A p t - (0 : ℝ) • ContinuousLinearMap.id ℝ ℂ) = A p :=
      funext fun t => (congrArg (A p t - ·) (zero_smul ℝ _)).trans (sub_zero _)
    exact h3 ▸ h2
  have hβ₀ := hβ.isFraming
  simp only [partlyComplex_zero] at hβ₀
  obtain ⟨K, hK₀, hKt, hreg⟩ := exists_isRegular (hX := hX) hT hA₀ hβ₀ ht ht0 hm hpos
  have ht' : t ∈ decayingSpace v σ δ₁ :=
    mem_decayingSpace hX hT (fun p hp c hc => (hA p hp c hc).1) hδ₁.1 ht (ht0 ▸ zero_mem _)
  have ht₁ : t ≠ 0 := by
    rintro rfl
    have h1 := hβ₀.2.2.2.1 0 0 ht
    rw [zero_smul, zero_smul] at h1
    exact (hpos (Fin.cast hm.2.symm 0)).ne' (congrFun h1 _)
  obtain ⟨w₁, hw₁, hw₁t⟩ := exists_integral_pos hX ht' ht₁
  have hK₁ := squareForm_eq (memLp_of_mem_surfaceTests hX hw₁) hKt
  obtain ⟨κ, hκ⟩ := hreg w₁ (hK₁ ▸ hw₁t.ne')
  obtain ⟨κ', hκ', hνw⟩ := hν.of_kernel hκ hK₀ (w' := w) (squareForm_eq hw hKt ▸ hwt)
  obtain ⟨G, hG⟩ := exists_isHeight v σ fun _ => -1
  have hb : ∀ f ∈ range (Fin.elim0 : Fin 0 → v.Domain → ℂ) ∪ range fun _ : Fin 1 => w₁,
      f ∈ surfaceTests v := by
    rintro _ (⟨i, -⟩ | ⟨i, rfl⟩)
    exacts [i.elim0, hw₁]
  obtain ⟨r₀, hr₀, hshift⟩ := hν.exists_forall_weightedSystem_eq hG hT hb hδ hE hκ
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ hδ₁.1)] with r hr s hs a
  have hrδ : r < δ₁ := hr.2.trans_le (min_le_right ..)
  have hH : IsHeight v σ (fun _ => -r) fun z => r * G z :=
    ⟨contMDiffOn_const.mul hG.contMDiffOn, fun p hp => (hG.eventually_eq p hp).mono fun z hz => by
      rw [hz]
      ring⟩
  obtain ⟨⟨κ₁, h3⟩, h4⟩ := exists_isRegular_weighted hH hr.1 hrδ hT
    (fun p hp c hc => (hA p hp c hc).1) hw₁ hw₁t hβ₀ ht ht0 hm hpos
  obtain ⟨c, hc, ⟨κ₂, h5⟩, h6⟩ := exists_isRegular_complex (hX := hX) hH hr.1 hrδ hT
    (fun p hp c hc => (hA p hp c hc).2) hγ' hγ
  have hs₁ (p : v.Domain) (hp : p ∈ v.punctures) : s p ≠ 0 := by
    obtain ⟨s₀, -, h7, h8⟩ := hσ.exists_hasEndSign (hT.isSymmetricLoop p hp) (hA p hp) (hg p hp).1
      ⟨hr.1, hrδ⟩
    rw [h8 _ (hs p hp)]
    exact left_ne_zero_of_mul_eq_one h7
  have h7 := hshift r ⟨hr.1, hr.2.trans_le (min_le_left ..)⟩ hH κ₁ h3
  set S := weightedSystem hX hH T A (.scale (fun z => r * G z) ⟨0, 1, Fin.elim0, fun _ => w₁⟩)
  have ha : a = ν S * ∏ p ∈ v.punctures, s p := by
    have h8 : ((SignType.sign (squareForm hX w K) : SignType) : ℤ) *
        (SignType.sign (squareForm hX w K) : SignType) = 1 := by
      rw [squareForm_eq hw hKt]
      obtain h8 | h8 := hwt.lt_or_gt
      exacts [sign_neg h8 ▸ rfl, sign_pos h8 ▸ rfl]
    have h9 : SignType.sign (squareForm hX w₁ K) = 1 := sign_pos (hK₁ ▸ hw₁t)
    simp only [a]
    rw [h7, hνw, h9, ← squareForm_eq hw hKt, Finset.prod_mul_distrib, SignType.coe_one, one_mul]
    linear_combination (ν ⟨fun z => -(T z).comp (.fst ℝ ℂ (ℂ × ℂ)), A, 0, 1, Fin.elim0,
      fun _ => w₁⟩ * (∏ p ∈ v.punctures, E p 0 * E p r) * ∏ p ∈ v.punctures, s p) * h8
  rw [ha]
  refine ⟨mul_ne_zero (fun h8 => ?_) (Finset.prod_ne_zero_iff.2 hs₁), eventually_transportSign hX hH
    hr.1 hrδ hT hA hσ hν hq hβ hγ' hg hf hB ?_ h3 h5 h4 h6 fun p hp => ⟨hs₁ p hp, hs p hp⟩⟩
  · have h9 := hν.mul_eq_sign h3 h3 (fun _ _ => rfl) fun _ _ _ => rfl
    rw [h8, zero_mul, sign_self] at h9
    exact zero_ne_one h9
  · rintro _ (((⟨i, -⟩ | ⟨i, rfl⟩) | h8) | h8)
    exacts [i.elim0, exp_smul_mem_surfaceTests hH hw₁, hc _ (.inl h8), hc _ (.inr h8)]

end FarFloer.Taubes
