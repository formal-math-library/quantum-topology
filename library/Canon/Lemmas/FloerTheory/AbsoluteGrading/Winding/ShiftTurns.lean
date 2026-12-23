/-
The turns of the shift along tethers and the transport of changes of tether.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.FieldIndependence
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TetherChange
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CycleClass
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.WindingShift

/-!
# The turns of the shift along tethers

The increments of a function without zeros along the paths of a chain add up to a linear function
of the chain.  For the shift of a diffeomorphism along a moved tether they are corrected at the
base points by the logarithms of the turns of the velocities; the corrected turns add under
composites.  The turns between the base angles of two tethers of a moved system differ from those
of the system by the difference of the corrected turns less the turns of the shift along the moved
cycle, and so the number of a change of tether moves by a function of the cycle alone.

## Main definitions

* `FloerTheory.AbsoluteGrading.chainIncrement f`: the increments along a chain.
* `FloerTheory.AbsoluteGrading.baseShift φ σ g base`: the correction at the base angles.
* `FloerTheory.AbsoluteGrading.shiftedTurns φ σ g τ`: the corrected turns along the moved tether.

## Main results

* `FloerTheory.AbsoluteGrading.chainIncrement_eq_chainClass`: the increments along a cycle.
* `FloerTheory.AbsoluteGrading.shiftedTurns_comp`: **the turns of a composite**.
* `FloerTheory.AbsoluteGrading.baseTurns_carry`: **the turns at moved base angles**.
* `FloerTheory.AbsoluteGrading.changeNumber_carry`: **the number of a moved change of tether**.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.AbsoluteGrading

section Increments

variable {S T : Type*} {d : ℕ}

/-- **The increments** of a function along the paths of a chain. -/
def chainIncrement (f : S → ℂ) : Chain S →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ fun γ => increment (fun t => f (γ t)) 0 1

/-- Along a moved chain they are those of the composite. -/
theorem chainIncrement_mapDomain (f : T → ℂ) (h : S → T) (P : Chain S) :
    chainIncrement f (Finsupp.mapDomain (h ∘ ·) P) = chainIncrement (f ∘ h) P := by
  simp only [chainIncrement, Finsupp.linearCombination_mapDomain]
  rfl

variable [TopologicalSpace S]

/-- Along the arcs of curves they are those between the angles. -/
theorem chainIncrement_arcs {f : S → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    {g : Fin d → Circle → S} (hg : ∀ k, Continuous (g k)) (p q : Fin d → ℝ) :
    chainIncrement f (arcs g p q) =
      ∑ k, increment (fun t => f (g k (Circle.exp t))) (p k) (q k) := by
  simp only [chainIncrement, arcs, map_sum, Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hm : MapsTo (fun t : ℝ => p k + t * (q k - p k)) (uIcc 0 1)
      (Icc (min (p k) (q k)) (max (p k) (q k))) := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    rcases le_total (p k) (q k) with h | h <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mem_Icc] <;>
      constructor <;> nlinarith [ht.1, ht.2]
  have hfc : Continuous fun t => f (g k (Circle.exp t)) :=
    hf.comp ((hg k).comp Circle.exp.continuous)
  have e := increment_comp (α := fun t : ℝ => p k + t * (q k - p k)) (by fun_prop) hm
    hfc.continuousOn fun _ _ => h0 _
  simpa [arc] using e

/-- The increments of a product add. -/
theorem chainIncrement_mul {f f' : S → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    (hf' : Continuous f') (h0' : ∀ x, f' x ≠ 0) {P : Chain S}
    (hP : ∀ γ ∈ P.support, Continuous γ) :
    chainIncrement (f * f') P = chainIncrement f P + chainIncrement f' P := by
  simp only [chainIncrement, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun γ hγ => congrArg _ ?_
  exact increment_mul (hf.comp (hP γ hγ)).continuousOn (fun _ _ => h0 _)
    (hf'.comp (hP γ hγ)).continuousOn fun _ _ => h0' _

/-- The increments of the exponential of a function are its values at the ends. -/
theorem chainIncrement_exp {L : S → ℂ} (hL : Continuous L) {f : S → ℂ}
    (hf : ∀ x, Complex.exp (L x) = f x) {P : Chain S} (hP : ∀ γ ∈ P.support, Continuous γ) :
    chainIncrement f P = Finsupp.linearCombination ℚ (fun γ => L (γ 1) - L (γ 0)) P := by
  simp only [chainIncrement, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun γ hγ => congrArg _ ?_
  exact increment_eq (hL.comp (hP γ hγ)).continuousOn fun _ _ => hf _

omit [TopologicalSpace S] in
/-- The differences over the ends of a chain from `d` times `z` to the points `b`. -/
theorem linearCombination_ends {M : Type*} [AddCommGroup M] [Module ℚ M] {P : Chain S} {z : S}
    {b : Fin d → S} (hP : ∀ f : S → ℚ, chainBoundary f P = ∑ k, f (b k) - d * f z) (L : S → M) :
    Finsupp.linearCombination ℚ (fun γ => L (γ 1) - L (γ 0)) P = ∑ k, (L (b k) - L z) := by
  classical
  set R : Chain S := P - ∑ k, Finsupp.single (fun t => if t = 0 then z else b k) 1
  have hR : ∀ f : S → ℚ, chainBoundary f R = 0 := fun f => by
    simp [R, map_sub, hP, chainBoundary_single, Finset.sum_sub_distrib]
  have h : Finsupp.linearCombination ℚ (fun γ => L (γ 1) - L (γ 0)) R = 0 := by
    rw [Finsupp.linearCombination_apply]
    exact sum_ends_eq_zero hR L
  simpa [R, map_sub, map_sum, sub_eq_zero] using h

omit [TopologicalSpace S] in
/-- The moved tethers differ by the moved cycle. -/
theorem tetherCycle_map (h : S → T) (g : Fin d → Circle → S) (τ τ₁ : Tether S d) :
    tetherCycle (fun k => h ∘ g k) (Tether.map h τ) (Tether.map h τ₁) =
      Finsupp.mapDomain (h ∘ ·) (tetherCycle g τ τ₁) := by
  simp only [tetherCycle, Tether.map, ← mapDomain_arcs, ← Finsupp.lmapDomain_apply ℚ ℚ, map_sub,
    map_add]

/-- **Along a cycle the increments are the value of its class** at the direction of the
function. -/
theorem chainIncrement_eq_chainClass {S : Type} [TopologicalSpace S] {f : C(S, ℂ)}
    (h0 : ∀ x, f x ≠ 0) {P : Chain S} (hP : IsCycle P) :
    chainIncrement f P = (chainClass P (Bruschlinsky.cls (Surface.Disc.directionFrom 0 f h0)) : ℂ) *
      (2 * π * Complex.I) := by
  set u := Surface.Disc.directionFrom 0 f h0
  set N : S → ℂ := fun x => (Real.log ‖f x‖ : ℂ) with hN
  have hNc : Continuous N := Complex.continuous_ofReal.comp
    (f.continuous.norm.log fun x => norm_ne_zero_iff.2 (h0 x))
  have hNe : ∀ x, Complex.exp (N x) = (‖f x‖ : ℂ) := fun x => by
    rw [hN, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 x))]
  have hf : (f : S → ℂ) = (fun x => (u x : ℂ)) * fun x => (‖f x‖ : ℂ) := funext fun x => by
    rw [Pi.mul_apply, Surface.Disc.coe_directionFrom, sub_zero,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x)))]
  have hu : Continuous fun x => (u x : ℂ) := continuous_subtype_val.comp u.continuous
  have hmul := chainIncrement_mul (f := fun x => (u x : ℂ)) (f' := fun x => (‖f x‖ : ℂ)) hu
    (fun x => coe_circle_ne_zero u x) (Complex.continuous_ofReal.comp f.continuous.norm)
    (fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))) hP.continuous
  rw [chainClass_mul_eq hP, hf, hmul, chainIncrement_exp hNc hNe hP.continuous]
  simp only [chainIncrement, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [sum_ends_eq_zero hP.boundary N, add_zero]
  exact Finset.sum_congr rfl fun γ _ => Rat.smul_def _ _

end Increments

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The correction at the base angles: the difference of the logarithms of the two ratios of the
velocities, less four times that of the turn of the velocity. -/
def baseShift (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (σ : S → ℂ) (g : Fin d → Circle → S)
    (base : Fin d → ℝ) : ℂ :=
  ∑ k, (Complex.log (velocityRatio σ (φ ∘ g k) (Circle.exp (base k))) -
    Complex.log (velocityRatio σ (g k) (Circle.exp (base k))) -
    4 * Complex.log (velocityQuotient φ (g k) (Circle.exp (base k))))

/-- **The turns of the shift along the moved tether**, less the correction at its base. -/
def shiftedTurns (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (σ : S → ℂ) (g : Fin d → Circle → S)
    (τ : Tether S d) : ℂ :=
  chainIncrement (shiftRatio φ σ) (Tether.map φ τ).chain - baseShift φ σ g τ.base

variable [RiemannSurface S] {I : IndexData S} {W : Set S} {z : S} {g : Fin d → Circle → S}

/-- **The turns between base angles** read from the velocities. -/
theorem baseTurns_mul_velocity (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (τ τ₁ : Tether S d) : (baseTurns I g τ τ₁ : ℂ) * (2 * π * Complex.I) =
      ∑ k, (increment (fun t => velocityRatio I.sect (g k) (Circle.exp t)) (τ₁.base k) (τ.base k) +
        Complex.log (velocityRatio I.sect (g k) (Circle.exp (τ₁.base k))) -
        Complex.log (velocityRatio I.sect (g k) (Circle.exp (τ.base k)))) := by
  rw [baseTurns_mul hI hg τ τ₁ τ.base, fieldLog, fieldLog, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  set v := velocity (g k) with hv
  set w : ℝ → ℂ := fun t => I.field (g k (Circle.exp t)) / v (Circle.exp t) with hw
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => g k (Circle.exp θ) :=
    hg.family.contMDiff k
  have hv0 : ∀ t, v t ≠ 0 := hg.family.velocity_ne_zero k
  have hwc : Continuous w :=
    (continuous_field_div_velocity hI.field hc hv0).comp Circle.exp.continuous
  have hwim : ∀ t, 0 < (w t).im := fun t => im_div_pos (by
    simpa only [one_mul] using hg.pointsTo k (Circle.exp t))
  have hw0 : ∀ t, w t ≠ 0 := fun t e => (hwim t).ne' (by rw [e, Complex.zero_im])
  have hr := (continuous_velocityRatio hI.sect hc (hg.sect_ne_zero k)).comp Circle.exp.continuous
  have hr0 : ∀ t, velocityRatio I.sect (g k) t ≠ 0 :=
    velocityRatio_ne_zero hv0 (hg.sect_ne_zero k)
  have e₁ := increment_eq (a := τ₁.base k) (b := τ.base k) (f := fun t => w t ^ 4)
    (L := fun t => 4 * Complex.log (w t))
    ((continuousOn_const (c := (4 : ℂ))).mul
      (hwc.continuousOn.clog fun t _ => Or.inr (hwim t).ne'))
    fun t _ => by rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
      Complex.exp_log (hw0 t)]
  have e₂ : increment (fieldRatio I.field I.sect (g k)) (τ₁.base k) (τ.base k) =
      increment (fun t => w t ^ 4 * velocityRatio I.sect (g k) (Circle.exp t))
        (τ₁.base k) (τ.base k) := increment_congr fun t _ => by
    have := hv0 (Circle.exp t)
    simp only [fieldRatio, hw, velocityRatio, hv] at this ⊢
    field_simp
  rw [e₂, increment_mul (f := fun t => w t ^ 4)
    (g := fun t => velocityRatio I.sect (g k) (Circle.exp t)) (hwc.pow 4).continuousOn
    (fun t _ => pow_ne_zero _ (hw0 t)) hr.continuousOn (fun t _ => hr0 _), e₁, increment_self]
  simp only [velocityRatio, hw, hv]
  ring

variable {φ ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det)

include hdet in
omit [RiemannSurface S] in
/-- The ratio of a moved curve. -/
theorem velocityRatio_carry {σ : S → ℂ} (hφ : IsFixedNearZeros φ σ) {c : Circle → S}
    (hσ0 : ∀ t, σ (c t) ≠ 0) (hv : ∀ t, velocity c t ≠ 0) (t : Circle) :
    velocityRatio σ (φ ∘ c) t = velocityRatio σ c t * shiftRatio φ σ (φ (c t)) *
      velocityQuotient φ c t ^ 4 := by
  have h1 := hσ0 t
  have h2 := hφ.apply_ne_zero h1
  have h3 := holFactor_ne_zero (hdet (c t))
  simp only [velocityRatio, shiftRatio, if_neg h2, moveSection_apply, velocityQuotient,
    Function.comp_apply]
  have h4 := hv t
  field_simp

variable {τ : Tether S d}

variable (hdet' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p : ℂ →L[ℝ] ℂ).det)

include hdet hdet' in
/-- **The turns of a composite**: along the moved tether they are those of the second map along
the tether moved by the first plus those of the first, when the maps agree with their composite
to first order at the basepoint. -/
theorem shiftedTurns_comp {σ : S → ℂ}
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (hφ : IsFixedNearZeros φ σ) (hψ : IsFixedNearZeros ψ σ) (hz : compFactor φ ψ z = 1)
    (hsm : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k)) (hv : ∀ k t, velocity (g k) t ≠ 0)
    (hT : ∀ γ ∈ τ.chain.support, Continuous γ)
    (hb : ∀ f : S → ℚ,
      chainBoundary f τ.chain = ∑ k, f (g k (Circle.exp (τ.base k))) - d * f z) :
    shiftedTurns (ψ.trans φ) σ g τ =
      shiftedTurns φ σ (fun k => ψ ∘ g k) (Tether.map ψ τ) + shiftedTurns ψ σ g τ := by
  have hc₁ := continuous_shiftRatio hσ hφ
  have hc₂ := continuous_shiftRatio hσ hψ
  have h₁ := shiftRatio_ne_zero hdet hφ
  have h₂ := shiftRatio_ne_zero hdet' hψ
  have hcF := continuous_compFactor hdet hdet'
  have hre := re_compFactor_pos hdet hdet'
  have h0 : ∀ p, compFactor φ ψ p ≠ 0 := fun p e => (hre p).ne' (by rw [e, Complex.zero_re])
  set L : S → ℂ := fun p => 4 * Complex.log (compFactor φ ψ p) with hLdef
  have hLc : Continuous L := continuous_const.mul (hcF.clog fun p => Or.inl (hre p))
  have hL : ∀ p, Complex.exp (L p) = compFactor φ ψ p ^ 4 := fun p => by
    rw [hLdef, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
      Complex.exp_log (h0 p)]
  have hchain : chainIncrement (shiftRatio (ψ.trans φ) σ) (Tether.map (ψ.trans φ) τ).chain =
      chainIncrement (shiftRatio φ σ) (Tether.map φ (Tether.map ψ τ)).chain +
        chainIncrement (shiftRatio ψ σ) (Tether.map ψ τ).chain +
        ∑ k, L (g k (Circle.exp (τ.base k))) := by
    simp only [Tether.map, chainIncrement_mapDomain]
    rw [show shiftRatio (ψ.trans φ) σ ∘ (ψ.trans φ) =
        (shiftRatio φ σ ∘ φ ∘ ψ) * (shiftRatio ψ σ ∘ ψ) * (compFactor φ ψ ^ 4) from
      funext fun p => shiftRatio_comp_apply hdet hdet' hφ hψ p,
      chainIncrement_mul ((hc₁.comp (φ.continuous.comp ψ.continuous)).mul
        (hc₂.comp ψ.continuous)) (fun p => mul_ne_zero (h₁ _) (h₂ _)) (hcF.pow 4)
        (fun p => pow_ne_zero _ (h0 p)) hT,
      chainIncrement_mul (hc₁.comp (φ.continuous.comp ψ.continuous)) (fun p => h₁ _)
        (hc₂.comp ψ.continuous) (fun p => h₂ _) hT,
      chainIncrement_exp (f := compFactor φ ψ ^ 4) hLc hL hT, linearCombination_ends hb L]
    have hLz : L z = 0 := by simp [L, hz]
    simp only [hLz, sub_zero]
    rfl
  have hlog : ∀ k, Complex.log (velocityQuotient φ (ψ ∘ g k) (Circle.exp (τ.base k))) +
      Complex.log (velocityQuotient ψ (g k) (Circle.exp (τ.base k))) =
      Complex.log (velocityQuotient (ψ.trans φ) (g k) (Circle.exp (τ.base k))) +
        Complex.log (compFactor φ ψ (g k (Circle.exp (τ.base k)))) := fun k => by
    set t := Circle.exp (τ.base k)
    have hv' : ∀ t, velocity (ψ ∘ g k) t ≠ 0 := fun t => by
      rw [MOV.velocity_comp (hsm k) ψ.contMDiff]
      exact fun e => hv k t (MOV.injective_mfderiv ψ _ (e.trans (map_zero _).symm))
    have r₁ := re_velocityQuotient_pos φ hdet (ψ.contMDiff.comp (hsm k)) hv' t
    have r₂ := re_velocityQuotient_pos ψ hdet' (hsm k) (hv k) t
    have r₃ := re_velocityQuotient_pos (ψ.trans φ) (det_mfderiv_trans_pos hdet hdet') (hsm k)
      (hv k) t
    have r₄ := hre (g k t)
    have key : ∀ {x y : ℂ}, 0 < x.re → 0 < y.re →
        Complex.log (x * y) = Complex.log x + Complex.log y := fun {x y} hx hy => by
      have ax := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
      have ay := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
      exact Complex.log_mul (fun e => hx.ne' (by rw [e, Complex.zero_re]))
        (fun e => hy.ne' (by rw [e, Complex.zero_re])) ⟨by linarith, by linarith⟩
    rw [← key r₁ r₂, ← key r₃ r₄]
    have n₁ := holFactor_ne_zero (hdet (ψ (g k t)))
    have n₂ := holFactor_ne_zero (hdet' (g k t))
    have n₃ := holFactor_ne_zero (det_mfderiv_trans_pos hdet hdet' (g k t))
    have n₄ := hv' t
    have n₅ := hv k t
    congr 1
    simp only [velocityQuotient, compFactor, Function.comp_apply] at n₄ ⊢
    rw [show (ψ.trans φ) ∘ g k = φ ∘ ψ ∘ g k from rfl]
    field_simp
  have hsum := congrArg (fun f : Fin d → ℂ => ∑ k, f k) (funext hlog)
  simp only [Finset.sum_add_distrib] at hsum
  rw [shiftedTurns, shiftedTurns, shiftedTurns, hchain]
  simp only [baseShift, Tether.map, L, Finset.sum_sub_distrib, ← Finset.mul_sum,
    show ∀ k, (ψ.trans φ) ∘ g k = φ ∘ ψ ∘ g k from fun _ => rfl]
  linear_combination -4 * hsum

variable {τ₁ : Tether S d} {I' : IndexData S} {W' : Set S} {z' : S}

include hdet in
/-- **The turns at moved base angles.** -/
theorem baseTurns_carry (hI : IsIndexData I W z) (hI' : IsIndexData I' W' z')
    (hsect : I'.sect = I.sect) (hφ : IsFixedNearZeros φ I.sect) (hg : IsSystemData I W z g)
    (hg' : IsSystemData I' W' z' fun k => φ ∘ g k)
    (hsm : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k)) :
    (baseTurns I' (fun k => φ ∘ g k) (Tether.map φ τ) (Tether.map φ τ₁) : ℂ) *
          (2 * π * Complex.I) +
        shiftedTurns φ I.sect g τ₁ - shiftedTurns φ I.sect g τ =
      (baseTurns I g τ τ₁ : ℂ) * (2 * π * Complex.I) +
        chainIncrement (shiftRatio φ I.sect) (Finsupp.mapDomain (φ ∘ ·) (tetherCycle g τ τ₁)) := by
  rw [baseTurns_mul_velocity hI' hg', baseTurns_mul_velocity hI hg]
  have hS := continuous_shiftRatio hI.sect hφ
  have hS0 := shiftRatio_ne_zero hdet hφ
  have hsplit := tetherCycle_map φ g τ τ₁
  simp only [tetherCycle, Tether.map] at hsplit
  simp only [shiftedTurns, baseShift, Tether.map, hsect, tetherCycle, ← hsplit, map_add, map_sub,
    chainIncrement_arcs hS hS0 fun k => φ.continuous.comp (hg.family.continuous k)]
  have key : ∀ k,
      increment (fun t => velocityRatio I.sect (φ ∘ g k) (Circle.exp t)) (τ₁.base k) (τ.base k) =
      increment (fun t => velocityRatio I.sect (g k) (Circle.exp t)) (τ₁.base k) (τ.base k) +
        increment (fun t => shiftRatio φ I.sect ((φ ∘ g k) (Circle.exp t))) (τ₁.base k)
          (τ.base k) +
        4 * (Complex.log (velocityQuotient φ (g k) (Circle.exp (τ.base k))) -
          Complex.log (velocityQuotient φ (g k) (Circle.exp (τ₁.base k)))) := fun k => by
    have hc := hsm k
    have hc1 := hg.family.contMDiff k
    have hv := hg.family.velocity_ne_zero k
    have hρ : Continuous fun t : ℝ => velocityQuotient φ (g k) (Circle.exp t) :=
      (continuous_velocityQuotient φ hdet hc hv).comp Circle.exp.continuous
    have hρre : ∀ t : ℝ, 0 < (velocityQuotient φ (g k) (Circle.exp t)).re :=
      fun t => re_velocityQuotient_pos φ hdet hc hv _
    have hρ0 : ∀ t : ℝ, velocityQuotient φ (g k) (Circle.exp t) ≠ 0 :=
      fun t e => (hρre t).ne' (by rw [e, Complex.zero_re])
    have hr := (continuous_velocityRatio hI.sect hc1 (hg.sect_ne_zero k)).comp
      Circle.exp.continuous
    have hr0 := velocityRatio_ne_zero hv (hg.sect_ne_zero k)
    have hSc := hS.comp ((φ.continuous.comp (hg.family.continuous k)).comp Circle.exp.continuous)
    have e := increment_eq (a := τ₁.base k) (b := τ.base k)
      (f := fun t => velocityQuotient φ (g k) (Circle.exp t) ^ 4)
      (L := fun t => 4 * Complex.log (velocityQuotient φ (g k) (Circle.exp t)))
      ((continuousOn_const (c := (4 : ℂ))).mul
        (hρ.continuousOn.clog fun t _ => Or.inl (hρre t)))
      fun t _ => by rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
        Complex.exp_log (hρ0 t)]
    rw [increment_congr (g := fun t => velocityRatio I.sect (g k) (Circle.exp t) *
        shiftRatio φ I.sect ((φ ∘ g k) (Circle.exp t)) *
          velocityQuotient φ (g k) (Circle.exp t) ^ 4)
        fun t _ => velocityRatio_carry hdet hφ (hg.sect_ne_zero k) hv _,
      increment_mul (f := fun t => velocityRatio I.sect (g k) (Circle.exp t) *
          shiftRatio φ I.sect ((φ ∘ g k) (Circle.exp t)))
        (g := fun t => velocityQuotient φ (g k) (Circle.exp t) ^ 4) (hr.mul hSc).continuousOn
        (fun t _ => mul_ne_zero (hr0 _) (hS0 _)) (hρ.pow 4).continuousOn
        (fun t _ => pow_ne_zero _ (hρ0 t)),
      increment_mul (f := fun t => velocityRatio I.sect (g k) (Circle.exp t))
        (g := fun t => shiftRatio φ I.sect ((φ ∘ g k) (Circle.exp t))) hr.continuousOn
        (fun t _ => hr0 _) hSc.continuousOn (fun t _ => hS0 _), e]
    ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
  ring

variable [Nonempty S]

include hdet in
/-- **The number of a moved change of tether**, for a push that agrees through the map: with the
turns along the two moved tethers it moves by those of the shift along the moved cycle. -/
theorem changeNumber_carry (hI : IsIndexData I W z) (hI' : IsIndexData I' W' z')
    (hsect : I'.sect = I.sect) (hφ : IsFixedNearZeros φ I.sect) (hg : IsSystemData I W z g)
    (hg' : IsSystemData I' W' z' fun k => φ ∘ g k)
    (hsm : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k))
    (hτ : IsTether I.push I.time W g z τ) (hτ₁ : IsTether I.push I.time W g z τ₁)
    (htime : I'.time = I.time)
    (hpush : ∀ u, |u| = |I.time| → ∀ x, I'.push u (φ x) = φ (I.push u x)) :
    (changeNumber I' (fun k => φ ∘ g k) (Tether.map φ τ) (Tether.map φ τ₁) : ℂ) *
          (2 * π * Complex.I) -
        (shiftedTurns φ I.sect g τ₁ - shiftedTurns φ I.sect g τ) / 4 =
      (changeNumber I g τ τ₁ : ℂ) * (2 * π * Complex.I) - chainIncrement (shiftRatio φ I.sect)
        (Finsupp.mapDomain (φ ∘ ·) (tetherCycle g τ τ₁)) / 4 := by
  have hpair : ∀ {P Q : Chain S}, IsPushable I.push I.time W P → IsPushable I.push I.time W Q →
      pairing I'.push I.time (Finsupp.mapDomain (φ ∘ ·) P) (Finsupp.mapDomain (φ ∘ ·) Q) =
        pairing I.push I.time P Q := fun hP hQ =>
    pairing_mapDomain isOpen_univ (φ.contMDiff.of_le (by simp)).contMDiffOn
      (fun p _ => hdet p) φ.injective.injOn hI.push hI.ne_zero hP hQ (fun _ _ => subset_univ _)
      fun u hu δ _ t => ⟨mem_univ _, hpush u hu (δ t)⟩
  have e₁ := hpair (isPushable_tetherCycle hg hτ hτ₁) hτ.pushable
  have e₂ := hpair hτ₁.pushable
    (isPushable_arcs hg.family.continuous hg.points hτ₁.base_mem hτ.base_mem)
  have e := baseTurns_carry (τ := τ) (τ₁ := τ₁) hdet hI hI' hsect hφ hg hg' hsm
  rw [changeNumber, changeNumber, tetherCycle_map]
  simp only [tetherShift, htime, Tether.map, ← mapDomain_arcs, e₁, e₂] at e ⊢
  push_cast
  linear_combination -(1 / 4 : ℂ) * e

end FloerTheory.AbsoluteGrading
