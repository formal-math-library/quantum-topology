/-
The linearised Kapustin–Witten equations in two charts and two trivialisations.
-/
import Canon.Lemmas.Gauge.NahmPole.Covariance.Coordinates
import Canon.Lemmas.Gauge.NahmPole.Covariance.Gauge
import Canon.Lemmas.Gauge.NahmPole.OrientedChange
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The linearised equations in two charts

Where two oriented charts of a four-manifold with boundary are defined and `y > 0`, the Gram
matrices differ by the Jacobian of the change of coordinates, the fields by the Jacobian and the
change of gauge, and the jets of the components of a pair of one-forms by the chain rule.  Hence
the values of the linearised equations are moved like two-forms and scalars.

## Main results

* `KapustinWitten.fderiv_carry`: the chain rule for the components of a one-form.
* `KapustinWitten.jetLinearization_change`: the linearised equations on moved jets.
* `KapustinWitten.jetLinearization_carry`: the linearised equations on the components of one pair.
-/

open Set Filter Module
open scoped Manifold ContDiff Bundle Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

section Carry

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {Φ : Coord → Coord} {σ τ : Coord → 𝔸}
  {p : Coord → Fin 4 → 𝔸} {z : Coord} (hΦ : ContDiffAt ℝ 2 Φ z) (hσ : DifferentiableAt ℝ σ z)
  (hτ : DifferentiableAt ℝ τ z) (hp : DifferentiableAt ℝ p (Φ z))
include hΦ hσ hτ hp

/-- The components of a one-form moved by a change of coordinates `Φ` and a change of gauge are
differentiable. -/
theorem differentiableAt_carry (κ : Fin 4) :
    DifferentiableAt ℝ (fun w => ∑ l, jacobianOf Φ w κ l • (σ w * p (Φ w) l * τ w)) z :=
  DifferentiableAt.fun_sum fun l _ => (differentiableAt_jacobianOf hΦ κ l).fun_smul
    ((hσ.fun_mul ((differentiableAt_pi.1 hp l).fun_comp' z
      (hΦ.differentiableAt (by norm_num)))).fun_mul hτ)

/-- **The chain rule for the components of a one-form** with values in an algebra, moved by a
change of coordinates `Φ` and a change of gauge with `σ = τ⁻¹`. -/
theorem fderiv_carry (h : ∀ᶠ w in 𝓝 z, σ w * τ w = 1) (h' : τ z * σ z = 1) (μ ν : Fin 4) :
    fderiv ℝ (fun w => fun κ => ∑ l, jacobianOf Φ w κ l • (σ w * p (Φ w) l * τ w)) z
        (Pi.single μ 1) ν =
      (conjJet (LinearMap.mulLeftRight ℝ (σ z, τ z))
        (fun μ => σ z * fderiv ℝ τ z (Pi.single μ 1))
        (pullJet (jacobianOf Φ z) (hessianOf Φ z)
          (p (Φ z), fun μ => fderiv ℝ p (Φ z) (Pi.single μ 1)))).2 μ ν := by
  have hJ : ∀ a b, DifferentiableAt ℝ (fun w => jacobianOf Φ w a b) z :=
    differentiableAt_jacobianOf hΦ
  have hΦd : DifferentiableAt ℝ Φ z := hΦ.differentiableAt (by norm_num)
  have hpd : ∀ l, DifferentiableAt ℝ (fun w => p w l) (Φ z) := differentiableAt_pi.1 hp
  have hpl : ∀ l, DifferentiableAt ℝ (fun w => p (Φ w) l) z := fun l => (hpd l).fun_comp' z hΦd
  have hm : ∀ l, DifferentiableAt ℝ (fun w => σ w * p (Φ w) l * τ w) z := fun l =>
    (hσ.fun_mul (hpl l)).fun_mul hτ
  have hpi : ∀ {f : Coord → Fin 4 → 𝔸} {w : Coord},
      (∀ i, DifferentiableAt ℝ (fun x => f x i) w) → ∀ v i,
        fderiv ℝ f w v i = fderiv ℝ (fun x => f x i) w v := fun hf v i =>
    congrFun (DFunLike.congr_fun (fderiv_pi hf) v) i
  have hσ' : fderiv ℝ σ z (Pi.single μ 1) = -(σ z * fderiv ℝ τ z (Pi.single μ 1) * σ z) := by
    have h2 : fderiv ℝ (fun w => σ w * τ w) z (Pi.single μ 1) = 0 := by
      rw [(show (fun w => σ w * τ w) =ᶠ[𝓝 z] fun _ => (1 : 𝔸) from h).fderiv_eq]; simp
    rw [fderiv_fun_mul' hσ hτ] at h2
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at h2
    have h3 := congrArg (· * σ z) (eq_neg_of_add_eq_zero_right h2)
    simp only [mul_assoc, neg_mul, h', mul_one] at h3
    rw [h3, ← mul_assoc]
  have hpc : ∀ l, fderiv ℝ (fun w => p (Φ w) l) z (Pi.single μ 1) =
      ∑ m, jacobianOf Φ z μ m • fderiv ℝ p (Φ z) (Pi.single m 1) l := fun l => by
    rw [fderiv_fun_comp (f := Φ) (g := fun w => p w l) z (hpd l) hΦd,
      ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℝ Φ z (Pi.single μ 1)), map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, hpi hpd]
    rfl
  rw [hpi (differentiableAt_carry hΦ hσ hτ hp),
    fderiv_fun_sum fun l _ => (hJ ν l).fun_smul (hm l), _root_.sum_apply]
  have key : ∀ l, fderiv ℝ (fun w => jacobianOf Φ w ν l • (σ w * p (Φ w) l * τ w)) z
      (Pi.single μ 1) = hessianOf Φ z μ ν l • (σ z * p (Φ z) l * τ z) +
        jacobianOf Φ z ν l • (σ z * fderiv ℝ (fun w => p (Φ w) l) z (Pi.single μ 1) * τ z +
          (σ z * p (Φ z) l * τ z * (σ z * fderiv ℝ τ z (Pi.single μ 1)) -
          σ z * fderiv ℝ τ z (Pi.single μ 1) * (σ z * p (Φ z) l * τ z))) := fun l => by
    rw [fderiv_fun_smul (hJ ν l) (hm l), fderiv_fun_mul' (hσ.fun_mul (hpl l)) hτ,
      fderiv_fun_mul' hσ (hpl l)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, ContinuousLinearMap.smulRight_apply, hessianOf, hσ']
    rw [← mul_assoc (σ z * p (Φ z) l * τ z), mul_assoc (σ z * p (Φ z) l) (τ z), h', mul_one,
      add_comm]
    congr 2
    simp only [neg_mul, mul_assoc, sub_eq_add_neg, add_mul]
    abel
  simp only [key, hpc, conjJet, pullJet, pullTwo, pullOne, LinearMap.mulLeftRight_apply,
    Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, smul_sub, smul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (jacobianOf Φ z ν _)]
  abel

end Carry

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i j : P.ι} {z : Coord}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The points with `y > 0` over a second chart form an open set. -/
theorem isOpen_overlap_pos (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) :
    IsOpen (domain φ ∩ {w | 0 < w 3} ∩ param φ ⁻¹' ψ.source) :=
  ((contMDiffOn_param hφ).continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (isOpen_domain_inter_pos φ) ψ.open_source

/-- **The linearised equations in two charts.**  The values on jets moved by the change of
coordinates and of gauge are the moved values. -/
theorem jetLinearization_change
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P)
    (hφ : IsOrientedChart o φ) (hψ : IsOrientedChart o ψ) (hi : φ.source ⊆ P.baseSet i)
    (hj : ψ.source ⊆ P.baseSet j) (hz : z ∈ domain φ) (hpos : 0 < z 3)
    (hzψ : param φ z ∈ ψ.source) (q : OneJet 𝔸 × OneJet 𝔸) :
    let Φ := coords ψ ∘ param φ
    let σ := LinearMap.mulLeftRight ℝ
      (P.transition i j (param φ z), P.transition j i (param φ z))
    let θ := fun μ => P.transition i j (param φ z) *
      fderiv ℝ (fun w => P.transition j i (param φ w)) z (Pi.single μ 1)
    jetLinearization (gram g φ z) (divCoeff (gram g φ) (domain φ) z) (F.connectionIn φ i z)
        (F.higgsIn φ i z)
        (conjJet σ θ (pullJet (jacobianOf Φ z) (hessianOf Φ z) q.1),
          conjJet σ θ (pullJet (jacobianOf Φ z) (hessianOf Φ z) q.2)) =
      conjTarget σ (pullTarget (jacobianOf Φ z)
        (jetLinearization (gram g ψ (Φ z)) (divCoeff (gram g ψ) (domain ψ) (Φ z))
          (F.connectionIn ψ j (Φ z)) (F.higgsIn ψ j (Φ z)) q)) := by
  intro Φ σ θ
  set O := domain φ ∩ {w | 0 < w 3} ∩ param φ ⁻¹' ψ.source
  have hO : O ∈ 𝓝 z := (isOpen_overlap_pos hφ.1 ψ).mem_nhds ⟨⟨hz, hpos⟩, hzψ⟩
  have hJ : ∀ w ∈ O, chartJacobian φ ψ w = jacobianOf Φ w := fun w hw =>
    chartJacobian_eq_jacobianOf hφ.1 hw.1.1 hw.1.2 hw.2
  have hzO : z ∈ O := mem_of_mem_nhds hO
  have hc := hi (param_mem_source hz)
  have hd := hj hzψ
  have hσ : ∀ X Y, σ (X * Y) = σ X * σ Y := fun X Y => by
    have h1 : P.transition j i (param φ z) * P.transition i j (param φ z) = 1 :=
      (P.transition_mul _ _ _ _ ⟨⟨hd, hc⟩, hd⟩).trans (P.transition_self _ _ hd)
    simp only [σ, LinearMap.mulLeftRight_apply, mul_assoc]
    rw [← mul_assoc (P.transition j i (param φ z)), h1, one_mul]
  -- the change of coordinates
  have hC2 : ContDiffAt ℝ 2 Φ z :=
    (((contDiffOn_coords_param hφ.1 hψ.1).mono fun w hw => ⟨hw.1.1, hw.2⟩).contDiffAt hO).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hdet : 0 < (jacobianOf Φ z).det := hJ z hzO ▸ det_chartJacobian_pos hφ hψ hz hzψ
  have hgram : ∀ w ∈ O, gram g φ w =
      jacobianOf Φ w * gram g ψ (Φ w) * (jacobianOf Φ w)ᵀ := fun w hw =>
    hJ w hw ▸ gram_eq_mul g hφ.1 hψ.1 hw.1.1 hw.2
  have hdφ : domain φ ∈ 𝓝 z := mem_of_superset hO fun w hw => hw.1.1
  have hdψ : domain ψ ∈ 𝓝 (Φ z) :=
    mem_of_superset ((isOpen_domain_inter_pos ψ).mem_nhds
      ⟨coords_mem_domain hzψ, (coords_param_pos_iff hφ.1 hψ.1 hz hzψ).2 hpos⟩) inter_subset_left
  have hgd : ∀ a b, DifferentiableAt ℝ (fun w => gram g ψ w a b) (Φ z) := fun a b =>
    ((contDiffOn_gram g hψ.1 a b).contDiffAt hdψ).differentiableAt (by simp)
  -- the fields
  have hsum : ∀ (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸) μ,
      component φ η z μ = pullOne (jacobianOf Φ z) (component ψ η (Φ z)) μ := fun η μ => by
    rw [component_eq_sum η hφ.1 hψ.1 hz hpos hzψ μ, ← hJ z hzO]
    rfl
  have hm : domain φ ∩ param φ ⁻¹' (P.baseSet j ∩ P.baseSet i) ∈ 𝓝 z :=
    mem_of_superset hO fun w hw => ⟨hw.1.1, hj hw.2, hi (param_mem_source hw.1.1)⟩
  have hA : F.connectionIn φ i z = fun μ =>
      σ (pullOne (jacobianOf Φ z) (F.connectionIn ψ j (Φ z)) μ) + θ μ := funext fun μ => by
    rw [connectionIn_change F hφ.1 hz hpos hc hd μ, fderivWithin_of_mem_nhds hm,
      show F.connectionIn φ j z μ = _ from hsum _ μ]
    rfl
  have hH : F.higgsIn φ i z = fun μ =>
      σ (pullOne (jacobianOf Φ z) (F.higgsIn ψ j (Φ z)) μ) := funext fun μ => by
    rw [higgsIn_change F hφ.1 hz hpos hc hd μ, show F.higgsIn φ j z μ = _ from hsum _ μ]
    rfl
  rw [hA, hH]
  refine (linearization_conjugate hσ _ _ _ _ _
    (pullJet _ _ q.1, pullJet _ _ q.2)).trans (congrArg _ ?_)
  exact linearization_pull hdet (hgram z hzO) (hessianOf_symm hC2)
    (divCoeff_pull hdφ hdψ hC2 hdet hgd (posDef_gram g hψ (coords_mem_domain hzψ)).det_pos
      (eventually_of_mem hO hgram)) _ _ _

/-- The derivatives of a function with values in a subspace are those of the function. -/
theorem coe_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Submodule ℝ E} [FiniteDimensional ℝ S] {u : Coord → S}
    (hu : DifferentiableAt ℝ (fun w => (u w : E)) z) (x : Coord) :
    (fderiv ℝ u z x : E) = fderiv ℝ (fun w => (u w : E)) z x := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  have h : DifferentiableAt ℝ u z :=
    (p.differentiableAt.comp z hu).congr_of_eventuallyEq (.of_forall fun w => (hp (u w)).symm)
  exact (DFunLike.congr_fun (S.subtypeL.hasFDerivAt.comp z h.hasFDerivAt).fderiv x).symm

/-- **The linearised equations of one pair in two charts.**  If the functions `u` and `v` of the
coordinates of two oriented charts are the components of the same pair of one-forms, with values in
a subspace, then the values of the linearised equations on them are the components of the same
two-form and scalars. -/
theorem jetLinearization_carry
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P)
    (hφ : IsOrientedChart o φ) (hψ : IsOrientedChart o ψ) (hi : φ.source ⊆ P.baseSet i)
    (hj : ψ.source ⊆ P.baseSet j) {S : Submodule ℝ ((Fin 4 → 𝔸) × (Fin 4 → 𝔸))}
    [FiniteDimensional ℝ S] {u v : Coord → S} :
    let Φ : Coord → Coord := fun z => coords ψ (param φ z)
    let J : Coord → Fin 4 → Fin 4 → ℝ := fun z μ ν => fderiv ℝ Φ z (Pi.single μ 1) ν
    let carry : Coord → 𝔸 → 𝔸 := fun z X =>
      P.transition i j (param φ z) * X * P.transition j i (param φ z)
    (∀ z ∈ domain φ, 0 < z 3 → param φ z ∈ ψ.source → ∀ μ,
      (u z).1.1 μ = ∑ ν, J z μ ν • carry z ((v (Φ z)).1.1 ν) ∧
        (u z).1.2 μ = ∑ ν, J z μ ν • carry z ((v (Φ z)).1.2 ν)) →
    z ∈ domain φ → 0 < z 3 → param φ z ∈ ψ.source → DifferentiableAt ℝ v (Φ z) →
      let w := jetLinearization (gram g φ z) (divCoeff (gram g φ) (domain φ) z)
        (F.connectionIn φ i z) (F.higgsIn φ i z)
        (((u z).1.1, fun μ => (fderiv ℝ u z (Pi.single μ 1)).1.1),
          ((u z).1.2, fun μ => (fderiv ℝ u z (Pi.single μ 1)).1.2))
      let w' := jetLinearization (gram g ψ (Φ z)) (divCoeff (gram g ψ) (domain ψ) (Φ z))
        (F.connectionIn ψ j (Φ z)) (F.higgsIn ψ j (Φ z))
        (((v (Φ z)).1.1, fun μ => (fderiv ℝ v (Φ z) (Pi.single μ 1)).1.1),
          ((v (Φ z)).1.2, fun μ => (fderiv ℝ v (Φ z) (Pi.single μ 1)).1.2))
      (∀ μ ν, w.1 μ ν = ∑ κ, ∑ l, (J z μ κ * J z ν l) • carry z (w'.1 κ l)) ∧
        w.2.1 = carry z w'.2.1 ∧ w.2.2 = carry z w'.2.2 := by
  intro Φ J carry huv hz hpos hzψ hv w w'
  set O := domain φ ∩ {w | 0 < w 3} ∩ param φ ⁻¹' ψ.source
  have hO : O ∈ 𝓝 z := (isOpen_overlap_pos hφ.1 ψ).mem_nhds ⟨⟨hz, hpos⟩, hzψ⟩
  have hC : ContDiffAt ℝ ∞ Φ z :=
    ((contDiffOn_coords_param hφ.1 hψ.1).mono fun w hw => ⟨hw.1.1, hw.2⟩).contDiffAt hO
  have hm : domain φ ∩ param φ ⁻¹' (P.baseSet i ∩ P.baseSet j) ∈ 𝓝 z :=
    mem_of_superset hO fun w hw => ⟨hw.1.1, hi (param_mem_source hw.1.1), hj hw.2⟩
  have hm' : domain φ ∩ param φ ⁻¹' (P.baseSet j ∩ P.baseSet i) ∈ 𝓝 z :=
    mem_of_superset hO fun w hw => ⟨hw.1.1, hj hw.2, hi (param_mem_source hw.1.1)⟩
  have hσ : DifferentiableAt ℝ (fun w => P.transition i j (param φ w)) z :=
    ((contDiffOn_transition_param hφ.1 i j).contDiffAt hm).differentiableAt (by simp)
  have hτ : DifferentiableAt ℝ (fun w => P.transition j i (param φ w)) z :=
    ((contDiffOn_transition_param hφ.1 j i).contDiffAt hm').differentiableAt (by simp)
  have hinv : ∀ {k l : P.ι} {x : W}, x ∈ P.baseSet k → x ∈ P.baseSet l →
      P.transition k l x * P.transition l k x = 1 := fun hk hl =>
    (P.transition_mul _ _ _ _ ⟨⟨hk, hl⟩, hk⟩).trans (P.transition_self _ _ hk)
  have hv' : DifferentiableAt ℝ (fun y => (v y).1) (Φ z) := S.subtypeL.differentiableAt.comp _ hv
  let σ : 𝔸 →ₗ[ℝ] 𝔸 := LinearMap.mulLeftRight ℝ
    (P.transition i j (param φ z), P.transition j i (param φ z))
  have key : ∀ {p q : Coord → Fin 4 → 𝔸}, DifferentiableAt ℝ p (Φ z) →
      (∀ w ∈ O, ∀ μ, q w μ = ∑ ν, J w μ ν • carry w (p (Φ w) ν)) →
      DifferentiableAt ℝ q z ∧ (q z, fun μ => fderiv ℝ q z (Pi.single μ 1)) =
        conjJet σ (fun μ => P.transition i j (param φ z) *
            fderiv ℝ (fun w => P.transition j i (param φ w)) z (Pi.single μ 1))
          (pullJet (jacobianOf Φ z) (hessianOf Φ z)
            (p (Φ z), fun μ => fderiv ℝ p (Φ z) (Pi.single μ 1))) := fun {p q} hp hq => by
    have hC2 : ContDiffAt ℝ 2 Φ z := hC.of_le (WithTop.coe_le_coe.2 le_top)
    have he : q =ᶠ[𝓝 z] fun w κ => ∑ ν, J w κ ν • carry w (p (Φ w) ν) :=
      eventually_of_mem hO fun w hw => funext (hq w hw)
    refine ⟨(differentiableAt_pi.2 (differentiableAt_carry hC2 hσ hτ hp)).congr_of_eventuallyEq he,
      Prod.ext (funext fun μ => ?_) (funext₂ fun μ ν => ?_)⟩
    · refine (hq z (mem_of_mem_nhds hO) μ).trans ?_
      simp only [conjJet, pullJet, pullOne, map_sum, map_smul]
      rfl
    · refine Eq.trans ?_ (fderiv_carry hC2 hσ hτ hp
        (eventually_of_mem hm fun w hw => hinv hw.2.1 hw.2.2)
        (hinv (hj hzψ) (hi (param_mem_source hz))) μ ν)
      exact congrFun (DFunLike.congr_fun he.fderiv_eq _) ν
  obtain ⟨h1, e1⟩ := key hv'.fst fun w hw μ => (huv w hw.1.1 hw.1.2 hw.2 μ).1
  obtain ⟨h2, e2⟩ := key hv'.snd fun w hw μ => (huv w hw.1.1 hw.1.2 hw.2 μ).2
  have hcoe : ∀ {f : Coord → S} {y : Coord}, DifferentiableAt ℝ (fun w => (f w).1) y → ∀ x,
      (fderiv ℝ f y x).1 = (fderiv ℝ (fun w => (f w).1.1) y x, fderiv ℝ (fun w => (f w).1.2) y x) :=
    fun hf x => (coe_fderiv_apply hf x).trans (by rw [fderiv.fst hf, fderiv.snd hf]; rfl)
  have hw : w = conjTarget σ (pullTarget (jacobianOf Φ z) w') := by
    refine (congrArg (jetLinearization _ _ _ _) ?_).trans
      ((jetLinearization_change g F hφ hψ hi hj hz hpos hzψ
        (((v (Φ z)).1.1, fun μ => fderiv ℝ (fun y => (v y).1.1) (Φ z) (Pi.single μ 1)),
          ((v (Φ z)).1.2, fun μ => fderiv ℝ (fun y => (v y).1.2) (Φ z) (Pi.single μ 1)))).trans ?_)
    · simp only [hcoe (h1.prodMk h2)]
      exact Prod.ext e1 e2
    · simp only [w', hcoe hv']
      rfl
  rw [hw]
  refine ⟨fun μ ν => ?_, rfl, rfl⟩
  simp only [conjTarget, pullTarget, pullTwo, map_sum, map_smul]
  rfl

end KapustinWitten

end
