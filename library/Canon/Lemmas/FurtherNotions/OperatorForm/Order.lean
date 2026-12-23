/-
Operators of order at most two on the sections over the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.FurtherNotions.OperatorForm.ComplexField
import Canon.Lemmas.FurtherNotions.OperatorForm.SmoothModule

/-!
# Operators of order at most two on the sections over the moduli space

An operator on the smooth sections of a power of the prequantum line bundle has order at most two
exactly if it is a sum `∑ ∇_X ∇_Y + ∇_Z + f` for complex vector fields and a complex function.

## Main results

* `FurtherNotions.OperatorForm.exists_multiplier`: the operators of order zero.
* `FurtherNotions.OperatorForm.exists_fields`: operators of order two in terms of vector fields.
* `FurtherNotions.OperatorForm.hasOrderAtMostTwo_of_fields`: the converse.
-/

open Filter FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open FurtherNotions.ExplicitFormula
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace FurtherNotions.OperatorForm

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (k : ℕ+)

/-- The smooth sections of a power of the line bundle are a module over the smooth functions. -/
abbrev sectionModule : letI := Q.charted
    Module C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ (Q.smoothSections k) :=
  letI := Q.charted
  { smul := fun f s => ⟨fun p => (f (Q.projIrr p) : ℂ) * s.1 p,
      complex_mul_mem_smoothSections Q (Complex.ofRealCLM.contMDiff.comp f.contMDiff) s.2⟩
    one_smul := fun s => Subtype.ext (funext fun p => by
      change ((1 : ℝ) : ℂ) * s.1 p = s.1 p
      rw [Complex.ofReal_one, one_mul])
    mul_smul := fun f h s => Subtype.ext (funext fun p => by
      change ((f (Q.projIrr p) * h (Q.projIrr p) : ℝ) : ℂ) * s.1 p =
        f (Q.projIrr p) * (h (Q.projIrr p) * s.1 p)
      rw [Complex.ofReal_mul, mul_assoc])
    smul_zero := fun f => Subtype.ext (funext fun p => mul_zero _)
    smul_add := fun f s s' => Subtype.ext (funext fun p => mul_add _ _ _)
    add_smul := fun f h s => Subtype.ext (funext fun p => by
      change ((f (Q.projIrr p) + h (Q.projIrr p) : ℝ) : ℂ) * s.1 p =
        f (Q.projIrr p) * s.1 p + h (Q.projIrr p) * s.1 p
      rw [Complex.ofReal_add, add_mul])
    zero_smul := fun s => Subtype.ext (funext fun p => by
      change ((0 : ℝ) : ℂ) * s.1 p = 0
      rw [Complex.ofReal_zero, zero_mul]) }

variable {Q k}

/-- The real numbers act on the sections through the functions. -/
theorem isScalarTower_sections : letI := Q.charted; letI := sectionModule Q k
    IsScalarTower ℝ C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ (Q.smoothSections k) :=
  letI := Q.charted
  letI := sectionModule Q k
  ⟨fun r f s => Subtype.ext (funext fun p => by
    change ((r * f (Q.projIrr p) : ℝ) : ℂ) * s.1 p = (r : ℂ) * (f (Q.projIrr p) * s.1 p)
    rw [Complex.ofReal_mul, mul_assoc])⟩

/-- The multiplications of sections by functions and by complex numbers commute. -/
theorem smulCommClass_sections : letI := Q.charted; letI := sectionModule Q k
    SMulCommClass C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ ℂ (Q.smoothSections k) :=
  letI := Q.charted
  letI := sectionModule Q k
  ⟨fun _ _ _ => Subtype.ext (funext fun _ => mul_left_comm _ _ _)⟩

/-- Two sections have the same quotient at the points of a fibre. -/
theorem mul_comm_of_projIrr_eq {s e : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    (he : e ∈ Q.smoothSections k) {p q : Q.CircleBundle} (hpq : Q.projIrr p = Q.projIrr q) :
    s p * e q = s q * e p := by
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
  rw [← hs.2 c p q hc, ← he.2 c p q hc]
  ring

section Zero

variable {D : Q.smoothSections k →ₗ[ℂ] Q.smoothSections k}
  (hD : letI := Q.charted; letI := sectionModule Q k;
    ∀ p, ∀ f : C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯, f (Q.projIrr p) = 0 →
      ∀ s, (D (f • s)).1 p = 0)

include hD

/-- An operator of order zero is local. -/
theorem apply_eq_zero_of_eventually {s : Q.smoothSections k} {p : Q.CircleBundle}
    (h : ∀ᶠ q in (𝓝 (Q.projIrr p)).comap Q.projIrr, s.1 q = 0) : (D s).1 p = 0 := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 (moduliDim g n))
    (Q.projIrr p)).mem_iff.1 (eventually_comap.1 h)
  let f : C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ :=
    ⟨fun x => 1 - ρ x, contMDiff_const.sub ρ.contMDiff⟩
  let := sectionModule Q k
  have h1 : s = f • s := Subtype.ext (funext fun q => by
    change s.1 q = ((1 - ρ (Q.projIrr q) : ℝ) : ℂ) * s.1 q
    by_cases hq : Q.projIrr q ∈ Function.support ρ
    · rw [hρ (subset_tsupport _ hq) q rfl, mul_zero]
    · rw [Function.notMem_support.1 hq, sub_zero, Complex.ofReal_one, one_mul])
  rw [h1]
  exact hD p f ((congrArg (1 - ·) ρ.eq_one).trans (sub_self 1)) s

/-- An operator of order zero commutes with the multiplication by functions. -/
theorem apply_mul_comm {s e : Q.smoothSections k} {p : Q.CircleBundle}
    (he : ∀ᶠ q in (𝓝 (Q.projIrr p)).comap Q.projIrr, e.1 q ≠ 0) :
    (D s).1 p * e.1 p = (D e).1 p * s.1 p := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  let := sectionModule Q k
  have := isScalarTower_sections (Q := Q) (k := k)
  obtain ⟨φ, hφ, hφs⟩ := exists_coefficient (π := Q.projIrr) Q.contMDiff_proj
    Q.surjective_mfderiv_proj (surjective_projIrr Q) s.2.1 e.2.1
    (fun p q => mul_comm_of_projIrr_eq s.2 e.2) he
  let a : C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ :=
    ⟨fun x => (φ x).re, Complex.reCLM.contMDiff.comp hφ⟩
  let b : C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ :=
    ⟨fun x => (φ x).im, Complex.imCLM.contMDiff.comp hφ⟩
  have h1 : ∀ f : C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯,
      (D (f • e)).1 p = f (Q.projIrr p) * (D e).1 p := fun f =>
    (apply_smul_eq_add ((LinearMap.proj p ∘ₗ (Q.smoothSections k).subtype) ∘ₗ D) (Q.projIrr p) f
      e).trans (add_eq_left.2 (hD p _ (sub_self _) e))
  have h2 := apply_eq_zero_of_eventually hD (s := s - (a • e + Complex.I • b • e)) (p := p)
    (hφs.mono fun q hq => by
      change s.1 q - (((φ (Q.projIrr q)).re : ℂ) * e.1 q +
        Complex.I * ((φ (Q.projIrr q)).im * e.1 q)) = 0
      rw [hq]
      linear_combination -e.1 q * Complex.re_add_im (φ (Q.projIrr q)))
  have h3 : (D s).1 p - ((D (a • e)).1 p + Complex.I * (D (b • e)).1 p) = 0 := by
    rw [← h2, map_sub, map_add, D.map_smul Complex.I]
    rfl
  have h4 : s.1 p = φ (Q.projIrr p) * e.1 p :=
    (eventually_comap.1 hφs).self_of_nhds p rfl
  have h5 : ((a (Q.projIrr p) : ℝ) : ℂ) + (b (Q.projIrr p) : ℝ) * Complex.I = φ (Q.projIrr p) :=
    Complex.re_add_im _
  rw [h1, h1] at h3
  rw [h4]
  linear_combination e.1 p * h3 + (D e).1 p * e.1 p * h5

/-- **The operators of order zero** are the multiplications by smooth functions. -/
theorem exists_multiplier : ∃ c : irreducibleModuli g n d → ℂ,
    (letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ c) ∧
      ∀ (p : Q.CircleBundle) s, (D s).1 p = c (Q.projIrr p) * s.1 p := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  choose e he hev using fun m => exists_frame Q (C.lift 0) (C.isTeichmullerPoint_lift 0) k m
  choose σ hσ using surjective_projIrr Q
  have h0 : ∀ p, e (Q.projIrr p) p ≠ 0 := fun p =>
    ((eventually_comap.1 (hev _)).self_of_nhds p rfl).1
  have hc : ∀ (p : Q.CircleBundle) s, (D s).1 p = (D ⟨_, he (Q.projIrr p)⟩).1 (σ (Q.projIrr p)) /
      e (Q.projIrr p) (σ (Q.projIrr p)) * s.1 p := fun p s => by
    have h1 := apply_mul_comm hD (s := s) (e := ⟨_, he (Q.projIrr p)⟩) (p := p)
      ((hev _).mono fun q hq => hq.1)
    have h2 := mul_comm_of_projIrr_eq (D ⟨_, he (Q.projIrr p)⟩).2 (he (Q.projIrr p))
      (hσ (Q.projIrr p)).symm
    have h3 := h0 (σ (Q.projIrr p))
    rw [hσ] at h3
    rw [div_mul_eq_mul_div, eq_div_iff h3]
    refine mul_right_cancel₀ (h0 p) ?_
    linear_combination e (Q.projIrr p) (σ (Q.projIrr p)) * h1 + s.1 p * h2
  refine ⟨fun m => (D ⟨_, he m⟩).1 (σ m) / e m (σ m), fun m => ?_, hc⟩
  obtain ⟨φ, hφ, hφs⟩ := exists_coefficient (π := Q.projIrr) Q.contMDiff_proj
    Q.surjective_mfderiv_proj (surjective_projIrr Q) (D ⟨_, he m⟩).2.1 (he m).1
    (fun p q => mul_comm_of_projIrr_eq (D ⟨_, he m⟩).2 (he m)) ((hev m).mono fun q hq => hq.1)
  refine (hφ m).congr_of_eventuallyEq ?_
  filter_upwards [eventually_comap.1 hφs, eventually_comap.1 (hev m)] with x h1 h2
  have h3 := hc (σ x) ⟨_, he m⟩
  rw [hσ] at h3
  refine mul_right_cancel₀ (h2 (σ x) (hσ x)).1 (h3.symm.trans ((h1 (σ x) (hσ x)).trans ?_))
  rw [hσ]

end Zero

section Frame

variable {r : ℕ} {H : Fin r → irreducibleModuli g n d → ℝ}
  {V Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)

include hF

/-- The combinations of the dual fields of a frame with complex functions are complex fields. -/
theorem exists_complexField {b : Fin r → irreducibleModuli g n d → ℂ}
    (hb : letI := Q.charted; ∀ i, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (b i)) :
    ∃ X : Q.ComplexField, ∀ s ∈ Q.smoothSections k, ∀ p, Q.covField k X s p =
      ∑ i, b i (Q.projIrr p) * Q.covAlong k s p (Y i (Q.projIrr p)) := by
  let := Q.charted
  let := Q.isManifold
  have h1 : ∀ {a : Fin r → irreducibleModuli g n d → ℝ},
      (∀ i, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ (a i)) →
        ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞ fun m =>
          (⟨m, ∑ i, a i m • Y i m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)) :=
    fun ha => ContMDiff.sum_section fun i _ => (ha i).smul_section (hF.contMDiff_dual i)
  refine ⟨⟨fun m => ∑ i, (b i m).re • Y i m, fun m => ∑ i, (b i m).im • Y i m,
    h1 fun i => Complex.reCLM.contMDiff.comp (hb i),
    h1 fun i => Complex.imCLM.contMDiff.comp (hb i)⟩, fun s hs p => ?_⟩
  obtain ⟨α, hα⟩ := exists_covAlong_eq hs p
  simp only [QuantumModuli.covField, hα, map_sum, map_smul, Complex.real_smul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination α (Y i (Q.projIrr p)) * Complex.re_add_im (b i (Q.projIrr p))

/-- **Operators of order two** on the smooth sections are sums of products of covariant derivatives
along complex fields, with terms of order one and zero. -/
theorem exists_fields {D : (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}
    (hDS : ∀ s ∈ Q.smoothSections k, D s ∈ Q.smoothSections k)
    (hD : HasOrderAtMostTwo Q.projIrr Q.IsSmoothFunction (Q.smoothSections k) D) :
    ∃ (X Y : Fin r → Q.ComplexField) (Z : Q.ComplexField) (f : irreducibleModuli g n d → ℂ),
      (letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f) ∧
        ∀ s ∈ Q.smoothSections k, ∀ p, D s p = ∑ i, Q.covField k (X i) (Q.covField k (Y i) s) p +
          Q.covField k Z s p + f (Q.projIrr p) * s p := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  let := sectionModule Q k
  have := isScalarTower_sections (Q := Q) (k := k)
  have := smulCommClass_sections (Q := Q) (k := k)
  let h : Fin r → C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ :=
    fun i => ⟨H i, hF.contMDiff_function i⟩
  let A : Fin r → C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ →
      C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ := fun i f =>
    ⟨fun m => mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m (Y i m),
      contMDiff_mfderiv_apply f.contMDiff (hF.contMDiff_dual i)⟩
  have hV : ∀ m (f : C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯),
      rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m =
        ∑ i, A i f m • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) m := fun m f =>
    ContinuousLinearMap.ext fun v => by
      have h1 := congrArg (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m) (hF.sum_smul_dual m v)
      simp only [map_sum, map_smul, smul_eq_mul] at h1
      rw [sum_apply, ← h1]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let N : Fin r → Q.smoothSections k →ₗ[ℂ] Q.smoothSections k := fun i =>
    { toFun := fun s => ⟨fun p => Q.covAlong k s.1 p (Y i (Q.projIrr p)),
        QuantumModuli.covAlong_mem hF (hF.contMDiff_dual i) s.2⟩
      map_add' := fun s s' => Subtype.ext (funext fun p => QuantumModuli.covAlong_add s.2 s'.2 p _)
      map_smul' := fun a s => Subtype.ext (funext fun p => QuantumModuli.covAlong_smul s.2 a p _) }
  obtain ⟨a, b, c, ha, hb, hc, habc⟩ := exists_eq_sum_of_order_two (h := h) (V := A) (N := N)
    (π := Q.projIrr) (ev := fun p => LinearMap.proj p ∘ₗ (Q.smoothSections k).subtype)
    hV (fun i f s => Subtype.ext (funext fun p => by
      have h1 : dComplex (𝓡 (moduliDim g n)) (fun m => (f m : ℂ)) (Q.projIrr p)
          (Y i (Q.projIrr p)) = (A i f (Q.projIrr p) : ℂ) :=
        fieldDeriv_clm_comp Complex.ofRealCLM (Y i) (f.contMDiff.mdifferentiableAt (by simp))
      exact (QuantumModuli.covAlong_mul (Complex.ofRealCLM.contMDiff.comp f.contMDiff) s.2 p
        _).trans (congrArg (· * s.1 p + _) h1))) (fun p f s => rfl)
    (fun D hD => exists_multiplier hD) (D := D.restrict hDS)
    (fun p a b e ha hb he s => by
      refine Eq.trans (congrArg (D · p) (funext fun q => ?_))
        (hD s.1 s.2 a b e a.contMDiff b.contMDiff e.contMDiff p ha hb he)
      change (a (Q.projIrr q) : ℂ) * (b (Q.projIrr q) * (e (Q.projIrr q) * s.1 q)) = _
      push_cast
      ring)
  choose X hX using fun i => exists_complexField (k := k) hF (ha i)
  choose X' hX' using fun i : Fin r => exists_complexField (k := k) hF
    (b := fun j _ => if j = i then 1 else 0) fun j => contMDiff_const
  obtain ⟨Z, hZ⟩ := exists_complexField (k := k) hF hb
  have h1 : ∀ i, ∀ s ∈ Q.smoothSections k, Q.covField k (X' i) s =
      fun p => Q.covAlong k s p (Y i (Q.projIrr p)) := fun i s hs => funext fun p => by
    simp only [hX' i s hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨X, X', Z, c, hc, fun s hs p => (habc p ⟨s, hs⟩).trans ?_⟩
  simp only [hZ s hs, h1 _ s hs,
    fun i => hX i _ (QuantumModuli.covAlong_mem hF (hF.contMDiff_dual i) hs) p]
  rfl

/-- Sums of products of covariant derivatives along complex fields, with terms of order one and
zero, have order at most two. -/
theorem hasOrderAtMostTwo_of_fields {R : ℕ} {X X' : Fin R → Q.ComplexField} {Z : Q.ComplexField}
    {f : irreducibleModuli g n d → ℂ} {D : (Q.CircleBundle → ℂ) → Q.CircleBundle → ℂ}
    (hD : ∀ s ∈ Q.smoothSections k, ∀ p, D s p =
      ∑ i, Q.covField k (X i) (Q.covField k (X' i) s) p + Q.covField k Z s p +
        f (Q.projIrr p) * s p) :
    HasOrderAtMostTwo Q.projIrr Q.IsSmoothFunction (Q.smoothSections k) D := by
  let := Q.charted
  have := Q.isManifold
  intro s hs a b e ha hb he p ha0 hb0 he0
  have hr : ∀ {f : irreducibleModuli g n d → ℝ}, Q.IsSmoothFunction f →
      ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ fun m => (f m : ℂ) :=
    fun hf => Complex.ofRealCLM.contMDiff.comp hf
  have h1 := complex_mul_mem_smoothSections Q (hr he) hs
  have h2 := complex_mul_mem_smoothSections Q (hr hb) h1
  have h3 := complex_mul_mem_smoothSections Q (hr ha) h2
  have h4 : (fun q => ((a (Q.projIrr q) * b (Q.projIrr q) * e (Q.projIrr q) : ℝ) : ℂ) * s q) =
      fun q => (a (Q.projIrr q) : ℂ) * (b (Q.projIrr q) * (e (Q.projIrr q) * s q)) :=
    funext fun q => by push_cast; ring
  have h5 := fun X => QuantumModuli.covField_mul_eq_zero (hr hb) h1 X (p := p)
    (by rw [hb0, Complex.ofReal_zero]) (by rw [he0, Complex.ofReal_zero, zero_mul])
  have h6 := fun X => QuantumModuli.covField_mul_eq_zero (hr ha) h2 X (p := p)
    (by rw [ha0, Complex.ofReal_zero]) (by rw [hb0, Complex.ofReal_zero, zero_mul])
  have h7 : ∀ X X' : Q.ComplexField, Q.covField k X (Q.covField k X' fun q =>
      (a (Q.projIrr q) : ℂ) * (b (Q.projIrr q) * (e (Q.projIrr q) * s q))) p = 0 := fun X X' => by
    have h8 : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ fun m =>
        dComplex (𝓡 (moduliDim g n)) (fun m => (a m : ℂ)) m (X'.re m) +
          Complex.I * dComplex (𝓡 (moduliDim g n)) (fun m => (a m : ℂ)) m (X'.im m) :=
      (contMDiff_mfderiv_apply (hr ha) X'.contMDiff_re).add (contMDiff_complex_mul contMDiff_const
        (contMDiff_mfderiv_apply (hr ha) X'.contMDiff_im))
    have h9 := QuantumModuli.covField_mem hF X' h2
    rw [funext fun q => QuantumModuli.covField_mul (hr ha) h2 X' q]
    refine (QuantumModuli.covField_add (complex_mul_mem_smoothSections Q h8 h2)
      (complex_mul_mem_smoothSections Q (hr ha) h9) X p).trans ?_
    rw [QuantumModuli.covField_mul_eq_zero (hr ha) h9 X (by rw [ha0, Complex.ofReal_zero]) (h5 X'),
      QuantumModuli.covField_mul h8 h2, h5, hb0, Complex.ofReal_zero]
    ring
  rw [h4, hD _ h3, h6, Finset.sum_eq_zero fun i _ => h7 _ _, ha0, Complex.ofReal_zero]
  ring

end Frame

end FurtherNotions.OperatorForm

/-- The operators `u(v)` on the smooth sections without a bound on their order: they depend on the
tangent vector `v` of Teichmüller space, linearly and smoothly, and keep the sections smooth. -/
structure QuantumRep.SUn.QuantumModuli.IsOperatorFamily {g n : ℕ} {d : ZMod n}
    (Q : QuantumModuli g n d) (k : ℕ+) (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)) : Prop where
  mem_smoothSections : ∀ c, IsSmoothMarkingCurve c → ∀ t : ℝ, ∀ s ∈ Q.smoothSections k,
    u (c t) (markingVelocity c t) s ∈ Q.smoothSections k
  congr_marking : ∀ c c', IsSmoothMarkingCurve c → IsSmoothMarkingCurve c' →
    (∀ t, SameMarkedStructure (c t) (c' t)) → ∀ t : ℝ, ∀ s ∈ Q.smoothSections k,
      u (c' t) (markingVelocity c' t) s = u (c t) (markingVelocity c t) s
  linear_velocity : IsLinearAlong IsSmoothMarkingCurve markingVelocity (Q.smoothSections k)
    fun h v s => u h v s
  smooth_velocity : ∀ Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ),
    (∀ τ, IsSmoothMarkingCurve (Γ τ)) →
    (∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j) →
    ∀ s : ℝ → Q.CircleBundle → ℂ, (∀ τ, s τ ∈ Q.smoothSections k) →
      ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × Q.CircleBundle => s q.1 q.2) →
      ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × Q.CircleBundle => u (Γ q.1 0) (markingVelocity (Γ q.1) 0) (s q.1) q.2

end
