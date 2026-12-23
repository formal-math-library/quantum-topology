/-
The tensor of a variation of the complex structure on the ratios of holomorphic sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Twists
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.HolomorphicPairing
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.RatioForm

/-!
# The tensor of a variation of the complex structure on ratios of sections

The tensor of a variation of the complex structures of the moduli space has values on the
differentials of the ratios of holomorphic sections of the prequantum line bundle.  Without
denominators these values are holomorphic sections of the fourth power of the line bundle.

## Main definitions and results

* `FurtherTheory.Faithful.ratioPairing`: the values.
* `FurtherTheory.Faithful.ratioPairing_mem_smoothSections`: they are holomorphic sections.
* `FurtherTheory.Faithful.ratioPairing_twist`: they are compatible with the twists.
-/

open Complex Filter FlatConnection QuantumRep.SUn Disproofs Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

section Ratio

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

/-- Ratios of holomorphic sections are holomorphic functions. -/
theorem exists_isHolomorphicFunctionAt_ratio {s e : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre 1 h hh) (he : e ∈ Q.verlindeFibre 1 h hh) {p₀ : IrrTotal Q}
    (h0 : e p₀ ≠ 0) :
    letI := Q.charted
    ∃ φ : irreducibleModuli g n d → ℂ, (∀ᶠ x in 𝓝 (Q.projIrr p₀),
      IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) φ x) ∧
        ∀ᶠ p in (𝓝 (Q.projIrr p₀)).comap Q.projIrr, e p ≠ 0 ∧ s p = φ (Q.projIrr p) * e p := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have hne : ∀ᶠ p in (𝓝 (Q.projIrr p₀)).comap Q.projIrr, e p ≠ 0 := by
    have hU : IsOpen {p : IrrTotal Q | e p ≠ 0} :=
      isOpen_ne_fun he.1.1.continuous continuous_const
    filter_upwards [preimage_mem_comap (exists_projIrr_eq_mem_nhds Q hU (p := p₀) h0)]
      with p ⟨q, hq, hqp⟩ h0
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff q.1 p.1).1 (congrArg Subtype.val hqp)
    exact hq (by rw [← he.1.2 c q p hc, h0, zero_mul])
  obtain ⟨φ, hφ, hφs⟩ := exists_coefficient hπ Q.surjective_mfderiv_proj
    (surjective_projIrr Q) hs.1.1 he.1.1 (fun p q hpq => by
      obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
      rw [← hs.1.2 c p q hc, ← he.1.2 c p q hc]
      ring) hne
  refine ⟨φ, ?_, hne.and hφs⟩
  filter_upwards [(eventually_comap.1 hφs).eventually_nhds, eventually_comap.1 hne] with x h1 h2
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  have h4 : s =ᶠ[𝓝 p] fun q => φ (Q.projIrr q) * e q :=
    (hπ.continuous.continuousAt.eventually h1).mono fun q hq => hq q rfl
  exact (isHolomorphicSectionAt_mul_iff Q.θ (1 : ℕ+)
    ((hπ p).mdifferentiableAt (by simp)) (Q.surjective_mfderiv_proj p) (hφ _)
    ((he.1.1 p).mdifferentiableAt (by simp)) (h2 p rfl) (he.2.1 p)).1
      ((isHolomorphicSectionAt_congr h4).1 (hs.2.1 p))

end Ratio

section Pairing

variable (Q) (C : TeichmullerCoordinates g N)

/-- The value of the tensor of the variation of the complex structure in the `i`-th direction on the
covectors of the ratios `s' / s` and `t' / t`. -/
def ratioPairing (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (s s' t t' : IrrTotal Q → ℂ)
    (p : IrrTotal Q) : ℂ :=
  variationPairing Q C y i (Q.projIrr p) (ratioForm s s' p) (ratioForm t t' p)

variable {Q C} {y : EuclideanSpace ℝ (Fin N)} {i : Fin N} {s s' t t' e : IrrTotal Q → ℂ}
  (hs : s ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
  (hs' : s' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
  (ht : t ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
  (ht' : t' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
  (he : e ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))

include hs hs' ht ht' he

/-- Near a point the values are the products of the fourth power of a section with a holomorphic
function. -/
theorem exists_ratioPairing_eq {p₀ : IrrTotal Q} (h0 : e p₀ ≠ 0) :
    letI := Q.charted
    ∃ ψ : irreducibleModuli g n d → ℂ, (∀ᶠ x in 𝓝 (Q.projIrr p₀),
      IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) ψ x) ∧
        ∀ᶠ p in (𝓝 (Q.projIrr p₀)).comap Q.projIrr,
          e p ≠ 0 ∧ ratioPairing Q C y i s s' t t' p = ψ (Q.projIrr p) * e p ^ 4 := by
  let := Q.charted
  have hπ : Continuous Q.projIrr := Q.contMDiff_proj.continuous
  obtain ⟨φ, hφ, hsφ⟩ := exists_isHolomorphicFunctionAt_ratio hs he h0
  obtain ⟨φ', hφ', hsφ'⟩ := exists_isHolomorphicFunctionAt_ratio hs' he h0
  obtain ⟨χ, hχ, htχ⟩ := exists_isHolomorphicFunctionAt_ratio ht he h0
  obtain ⟨χ', hχ', htχ'⟩ := exists_isHolomorphicFunctionAt_ratio ht' he h0
  let V : (irreducibleModuli g n d → ℂ) → (irreducibleModuli g n d → ℂ) →
      irreducibleModuli g n d → ℂ := fun f f' x =>
    variationPairing Q C y i x (dComplex (𝓡 (moduliDim g n)) f x)
      (dComplex (𝓡 (moduliDim g n)) f' x)
  refine ⟨fun x => φ x * χ x * V φ' χ' x - φ x * χ' x * V φ' χ x - φ' x * χ x * V φ χ' x +
    φ' x * χ' x * V φ χ x, ?_, ?_⟩
  · filter_upwards [hφ, hφ', hχ, hχ', isHolomorphicFunctionAt_variationPairing (i := i) hφ' hχ',
      isHolomorphicFunctionAt_variationPairing (i := i) hφ' hχ,
      isHolomorphicFunctionAt_variationPairing (i := i) hφ hχ',
      isHolomorphicFunctionAt_variationPairing (i := i) hφ hχ] with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ((((h1.mul h3).mul h5).sub ((h1.mul h4).mul h6)).sub ((h2.mul h3).mul h7)).add
      ((h2.mul h4).mul h8)
  · have hn : ∀ {s : IrrTotal Q → ℂ} {φ : irreducibleModuli g n d → ℂ},
        (∀ᶠ p in (𝓝 (Q.projIrr p₀)).comap Q.projIrr, e p ≠ 0 ∧ s p = φ (Q.projIrr p) * e p) →
        ∀ᶠ p in (𝓝 (Q.projIrr p₀)).comap Q.projIrr,
          s =ᶠ[𝓝 p] fun q => φ (Q.projIrr q) * e q := fun h => by
      filter_upwards [preimage_mem_comap (eventually_comap.1 h).eventually_nhds] with p hp
      exact (hπ.continuousAt.eventually hp).mono fun q hq => (hq q rfl).2
    filter_upwards [hsφ, hn hsφ, hn hsφ', hn htχ, hn htχ', preimage_mem_comap hφ,
      preimage_mem_comap hφ', preimage_mem_comap hχ, preimage_mem_comap hχ']
      with p h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hd : ∀ {φ : irreducibleModuli g n d → ℂ}, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) φ (Q.projIrr p) →
        MDifferentiableAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) φ (Q.projIrr p) := fun h =>
      h.1.mdifferentiableAt (by simp)
    have hed := he.1.1.mdifferentiable (by simp) p
    refine ⟨h1.1, ?_⟩
    rw [ratioPairing, ratioForm_mul (hs.2.1 p) (hs'.2.1 p) hed (hd h6) (hd h7) h2 h3,
      ratioForm_mul (ht.2.1 p) (ht'.2.1 p) hed (hd h8) (hd h9) h4 h5]
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
      variationPairing_sub h7.2 h6.2 h9.2 h8.2]
    ring

omit he in
/-- **The values of the tensor are holomorphic sections** of the fourth power of the line bundle. -/
theorem ratioPairing_mem_smoothSections
    (hne : ∀ p, ∃ e ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y), e p ≠ 0) :
    ratioPairing Q C y i s s' t t' ∈ Q.smoothSections 4 ∧ ∀ p, Q.IsHolomorphicAt (C.lift y)
      (C.isTeichmullerPoint_lift y) 4 (ratioPairing Q C y i s s' t t') p := by
  let := Q.charted
  let := Q.isManifold
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have key : ∀ p₀, ∃ e ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y), e p₀ ≠ 0 ∧
      ∃ ψ : irreducibleModuli g n d → ℂ, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) ψ (Q.projIrr p₀) ∧
        (∀ p, Q.projIrr p = Q.projIrr p₀ →
          ratioPairing Q C y i s s' t t' p = ψ (Q.projIrr p₀) * e p ^ 4) ∧
        ratioPairing Q C y i s s' t t' =ᶠ[𝓝 p₀] fun p => ψ (Q.projIrr p) * (e ^ 4) p := fun p₀ => by
    obtain ⟨e, he, h0⟩ := hne p₀
    obtain ⟨ψ, hψ, h⟩ := exists_ratioPairing_eq (i := i) hs hs' ht ht' he h0
    refine ⟨e, he, h0, ψ, hψ.self_of_nhds, fun p hp => ?_, ?_⟩
    · rw [← hp]
      exact ((eventually_comap.1 h).self_of_nhds p hp).2
    · exact (hπ.continuous.continuousAt.eventually (eventually_comap.1 h)).mono
        fun p hp => (hp p rfl).2
  refine ⟨⟨fun p => ?_, fun c p q hpq => ?_⟩, fun p => ?_⟩
  · obtain ⟨e, he, -, ψ, hψ, -, h⟩ := key p
    exact ContMDiffAt.congr_of_eventuallyEq (contDiff_mul.contMDiff.contMDiffAt.comp p
      ((hψ.1.comp p (hπ p)).prodMk_space ((contDiff_id.pow 4).contMDiff.contMDiffAt.comp p
        (he.1.1 p)))) h
  · obtain ⟨e, he, -, ψ, -, h, -⟩ := key p
    have h1 : Q.projIrr q = Q.projIrr p :=
      Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨c, hpq⟩).symm
    have h2 := he.1.2 c p q hpq
    rw [PNat.one_coe, pow_one] at h2
    rw [h q h1, h p rfl, ← h2, mul_pow, mul_assoc]
    rfl
  · obtain ⟨e, he, h0, ψ, hψ, -, h⟩ := key p
    have h1 := isHolomorphicSectionAt_pow (he.1.1.mdifferentiable (by simp) p) (he.2.1 p) 4
    exact (isHolomorphicSectionAt_congr h).2 ((isHolomorphicSectionAt_mul_iff Q.θ 4
      (hπ.mdifferentiable (by simp) p) (Q.surjective_mfderiv_proj p) hψ.1 h1.1
        (pow_ne_zero 4 h0) h1.2).2 hψ)

end Pairing

section Twist

/-- The twists act on the covariant derivatives of sections. -/
theorem sectionForm_twist {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {χ : Fin g × Fin 2 → ZMod n} (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre 1 h hh) (p : IrrTotal Q) :
    letI := Q.charted
    sectionForm (s ∘ Ψ.restrict) p = (sectionForm s (Ψ.restrict p)).comp
      (dSelf (𝓡 (moduliDim g n)) (twistModuli χ) (Q.projIrr p)) := by
  let := Q.charted
  obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
  refine ContinuousLinearMap.ext fun X => ?_
  obtain ⟨v, rfl⟩ := hD X
  rw [← hDp, sectionForm_dproj ((comp_twist_mem_verlindeFibre Ψ hs).2.1 p),
    cov_comp_restrict Ψ hs.1, ContinuousLinearMap.comp_apply]
  refine (sectionForm_dproj (hs.2.1 _) _).symm.trans ?_
  rw [dproj_twist]
  rfl

variable {C : TeichmullerCoordinates g N} {y : EuclideanSpace ℝ (Fin N)} {i : Fin N}

/-- The twists preserve the tensor. -/
theorem variationPairing_twistModuli {m : irreducibleModuli g n d}
    {lam mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ} (χ : Fin g × Fin 2 → ZMod n) :
    letI := Q.charted
    variationPairing Q C y i (twistModuli χ m) lam mu = variationPairing Q C y i m
      (lam.comp (dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m))
      (mu.comp (dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m)) := by
  let := Q.charted
  let := Q.isManifold
  set ℓ := dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m with hℓ
  set X := formVector Q m (reCLM.comp (mu.comp ℓ))
  have h1 : formVector Q (twistModuli χ m) (reCLM.comp mu) = ℓ X := by
    have h2 : reCLM.comp mu = curvatureMap Q (twistModuli χ m) (ℓ X) :=
      ContinuousLinearMap.ext fun w => by
        obtain ⟨w, rfl⟩ := (bijective_dSelf_twistModuli Q χ m).2 w
        have h3 : curvatureMap Q (twistModuli χ m) (ℓ X) (ℓ w) = curvatureMap Q m X w :=
          congrArg (fun x : ℝ => 2 * Real.pi * x) (IsAtiyahBottForm.apply_mfderiv_twistModuli χ
            Q.symplecticForm_eq Q.smooth_iff (two_pos.trans_le Q.two_le_genus) m X w)
        rw [← hℓ, h3, curvatureMap_formVector]
        rfl
    rw [h2]
    exact (formVector Q _).apply_symm_apply (ℓ X)
  rw [variationPairing, h1, ← dSelf_coordVariation (differentiable_complexStructure_lift Q C)]
  rfl
/-- **The twists preserve the values of the tensor.** -/
theorem ratioPairing_twist {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) {s s' t t' : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (hs' : s' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (ht : t ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (ht' : t' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y)) (p : IrrTotal Q) :
    ratioPairing Q C y i s s' t t' (Ψ.restrict p) = ratioPairing Q C y i (s ∘ Ψ.restrict)
      (s' ∘ Ψ.restrict) (t ∘ Ψ.restrict) (t' ∘ Ψ.restrict) p := by
  let := Q.charted
  have h : ∀ {s t : IrrTotal Q → ℂ},
      s ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y) →
      t ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y) →
      ratioForm (s ∘ Ψ.restrict) (t ∘ Ψ.restrict) p = (ratioForm s t (Ψ.restrict p)).comp
        (dSelf (𝓡 (moduliDim g n)) (twistModuli χ) (Q.projIrr p)) := fun hs ht => by
    rw [ratioForm, sectionForm_twist Ψ hs, sectionForm_twist Ψ ht]
    rfl
  rw [ratioPairing, projIrr_twist, variationPairing_twistModuli, ← h hs hs', ← h ht ht']
  rfl

/-- The values of the tensor on linear combinations. -/
theorem ratioPairing_sum {ι : Type*} [Fintype ι] {s : ι → IrrTotal Q → ℂ}
    (hs : ∀ j, s j ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (a b c e : ι → ℂ) (p : IrrTotal Q) :
    ratioPairing Q C y i (fun q => ∑ j, a j * s j q) (fun q => ∑ j, b j * s j q)
      (fun q => ∑ j, c j * s j q) (fun q => ∑ j, e j * s j q) p =
      ∑ j, ∑ k, ∑ l, ∑ o, a j * b k * c l * e o *
        ratioPairing Q C y i (s j) (s k) (s l) (s o) p := by
  rw [ratioPairing, ratioForm_sum fun j => (hs j).1.1 p, ratioForm_sum fun j => (hs j).1.1 p,
    variationPairing_sum]
  · simp only [Fintype.sum_prod_type, ← mul_assoc]
    rfl
  · exact fun x => ratioForm_complexStructure ((hs _).2.1 p) ((hs _).2.1 p)
  · exact fun x => ratioForm_complexStructure ((hs _).2.1 p) ((hs _).2.1 p)
end Twist

section Algebra

variable {C : TeichmullerCoordinates g N} {y : EuclideanSpace ℝ (Fin N)} {i : Fin N}

theorem ratioPairing_swap (s s' t t' : IrrTotal Q → ℂ) (p : IrrTotal Q) :
    ratioPairing Q C y i s' s t t' p = -ratioPairing Q C y i s s' t t' p := by
  simp only [ratioPairing, variationPairing, ratioForm, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- The relation of Koszul. -/
theorem ratioPairing_koszul (r s s' t t' : IrrTotal Q → ℂ) (p : IrrTotal Q) :
    r p * ratioPairing Q C y i s s' t t' p + s p * ratioPairing Q C y i s' r t t' p +
      s' p * ratioPairing Q C y i r s t t' p = 0 := by
  simp only [ratioPairing, variationPairing]
  generalize coordVariation Q C y i (Q.projIrr p) _ = v
  simp only [ratioForm, sub_apply, smul_apply, smul_eq_mul]
  ring

theorem ratioPairing_comm {s s' t t' : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (hs' : s' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (ht : t ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y))
    (ht' : t' ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y)) (p : IrrTotal Q) :
    ratioPairing Q C y i t t' s s' p = ratioPairing Q C y i s s' t t' p :=
  variationPairing_comm (ratioForm_complexStructure (ht.2.1 p) (ht'.2.1 p))
    (ratioForm_complexStructure (hs.2.1 p) (hs'.2.1 p))

/-- The value of the tensor at a covector. -/
theorem ratioPairing_self {ι : Type*} [Fintype ι] {z : ι → IrrTotal Q → ℂ}
    (hz : ∀ a, z a ∈ Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y)) {p : IrrTotal Q}
    {β : ι → ℂ} (hβ : ∑ a, β a * z a p = 0) (a : ι) :
    ∑ b, ∑ c, β b * β c * ratioPairing Q C y i (z a) (z b) (z a) (z c) p =
      z a p ^ 2 * variationPairing Q C y i (Q.projIrr p) (∑ b, β b • sectionForm (z b) p)
        (∑ b, β b • sectionForm (z b) p) := by
  have h1 : ∑ b, β b • ratioForm (z a) (z b) p = ∑ b, (z a p * β b) • sectionForm (z b) p := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 : ∑ b, β b * (z b p * sectionForm (z a) p v) = 0 := by
      simp only [← mul_assoc, ← Finset.sum_mul, hβ, zero_mul]
    simp only [ratioForm, sum_apply, smul_apply, sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, h2, sub_zero]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hS : ∀ b v, sectionForm (z b) p (Q.complexStructure (C.lift y)
      (C.isTeichmullerPoint_lift y) (Q.projIrr p) v) = I * sectionForm (z b) p v := fun b =>
    sectionForm_complexStructure ((hz b).2.1 p)
  have h3 := variationPairing_sum (i := i) Finset.univ Finset.univ β β
    (fun b => ratioForm_complexStructure ((hz a).2.1 p) ((hz b).2.1 p))
    (fun b => ratioForm_complexStructure ((hz a).2.1 p) ((hz b).2.1 p))
  rw [h1, variationPairing_sum _ _ _ _ hS hS] at h3
  rw [variationPairing_sum _ _ _ _ hS hS]
  refine h3.symm.trans ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

end Algebra

end FurtherTheory.Faithful

end
