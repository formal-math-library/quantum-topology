/-
Hitchin's formula does not depend on the decomposition of the tensor.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation
import Canon.Lemmas.Manifold.KahlerKoszul
import Canon.Lemmas.FurtherNotions.HitchinFormula.SecondOrderTerm
import Canon.QuantumRep.SUn.HitchinConnection

/-!
# Decompositions of Hitchin's tensor

Hitchin's formula for the operator of a tangent vector of Teichmüller space uses Hamiltonian fields
that decompose Hitchin's tensor near a point.  Its value does not depend on them, nor on the vectors
that lift them to the line bundle.  So one decomposition near every point defines the operator.

## Main definition and result

* `FurtherNotions.HitchinFormula.IsHamiltonianDecomposition`: these decompositions.
* `FurtherNotions.HitchinFormula.hitchinFormulaValue_eq`: two of them give the same value.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- Two decompositions of one bivector for a form that is not degenerate agree on all pairs of
covectors. -/
theorem sum_eq_of_isBivectorDecomposition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v, (∀ w, B v w = 0) → v = 0)
    (hs : ∀ v w, B v w = -B w v) {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)} {N N' : ℕ}
    {a : Fin N → Fin N → ℂ} {X : Fin N → E} {a' : Fin N' → Fin N' → ℂ} {X' : Fin N' → E}
    (h : IsBivectorDecomposition G (complexCovector B) (fun v w => B v w) a X)
    (h' : IsBivectorDecomposition G (complexCovector B) (fun v w => B v w) a' X')
    (α β : E →L[ℝ] ℂ) :
    ∑ i, ∑ j, a i j * α (X i) * β (X j) = ∑ i, ∑ j, a' i j * α (X' i) * β (X' j) := by
  have hB' : LinearMap.BilinForm.Nondegenerate B.toLinearMap₁₂ :=
    ⟨hB, fun v hv => hB v fun w => (hs v w).trans (neg_eq_zero.2 (hv w))⟩
  have h1 : ∀ φ : E →L[ℝ] ℝ, ∃ Z, ∀ v, φ v = B v Z := fun φ => by
    refine ⟨-(LinearMap.BilinForm.toDual _ hB').symm φ.toLinearMap, fun v => ?_⟩
    rw [hs, map_neg, neg_apply, neg_neg]
    exact (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB') φ.toLinearMap v).symm
  obtain ⟨Z, hZ⟩ := h1 (Complex.reCLM.comp β)
  obtain ⟨Z', hZ'⟩ := h1 (Complex.imCLM.comp β)
  have h2 : ∀ v, β v = (B v Z : ℂ) + Complex.I * (B v Z' : ℂ) := fun v => by
    rw [← hZ, ← hZ', mul_comm]
    exact (Complex.re_add_im (β v)).symm
  have h3 := (h α Z).symm.trans (h' α Z)
  have h4 := congrArg (Complex.I * ·) ((h α Z').symm.trans (h' α Z'))
  simp only [Finset.mul_sum] at h4
  simp only [h2, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) h3 (Eq.trans ?_ (h4.trans ?_))
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
  (G : irreducibleModuli g n d →
    LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ))

/-- Near `p` the vectors `W i` lie over the Hamiltonian fields of the functions `H i`, and with the
coefficients `a` these fields decompose the bivector `G`. -/
structure IsHamiltonianDecomposition (p : IrrTotal Q) {N : ℕ}
    (a : Fin N → Fin N → irreducibleModuli g n d → ℂ) (H : Fin N → irreducibleModuli g n d → ℝ)
    (W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))) : Prop where
  isSmoothFunction_coefficient : ∀ i j, Q.IsSmoothFunction (fun m => (a i j m).re) ∧
    Q.IsSmoothFunction fun m => (a i j m).im
  isSmoothFunction : ∀ i, Q.IsSmoothFunction (H i)
  form_eq : ∀ᶠ q in 𝓝 p, ∀ i Y, Q.form (Q.projIrr q) (Q.dproj q (W i q)) Y =
    Q.dFunction (H i) (Q.projIrr q) Y
  isBivectorDecomposition : ∀ᶠ q in 𝓝 p, IsBivectorDecomposition (G (Q.projIrr q))
    (Q.formCovector (Q.projIrr q)) (Q.form (Q.projIrr q)) (fun i j => a i j (Q.projIrr q))
    fun i => Q.dproj q (W i q)

variable {Q G} {p : IrrTotal Q} {N N' : ℕ}
  {a : Fin N → Fin N → irreducibleModuli g n d → ℂ} {H : Fin N → irreducibleModuli g n d → ℝ}
  {W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
  {a' : Fin N' → Fin N' → irreducibleModuli g n d → ℂ} {H' : Fin N' → irreducibleModuli g n d → ℝ}
  {W' : Fin N' → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))}

/-- A function with smooth real and imaginary parts is smooth. -/
theorem contMDiff_of_re_im {f : irreducibleModuli g n d → ℂ}
    (hf : Q.IsSmoothFunction (fun m => (f m).re) ∧ Q.IsSmoothFunction fun m => (f m).im) :
    letI := Q.charted
    ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f := by
  let := Q.charted
  refine ((Complex.ofRealCLM.contDiff.contMDiff.comp hf.1).add (contMDiff_complex_mul
    (Complex.ofRealCLM.contDiff.contMDiff.comp hf.2) (contMDiff_const (c := Complex.I)))).congr
      fun m => ?_
  exact (Complex.re_add_im (f m)).symm

/-- **Hitchin's formula does not depend on the decomposition of the tensor.** -/
theorem hitchinFormulaValue_eq (h : IsHamiltonianDecomposition Q G p a H W)
    (h' : IsHamiltonianDecomposition Q G p a' H' W') {k : ℕ+} {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) (l : ℕ) (F : irreducibleModuli g n d → ℝ) (f : ℂ) :
    hitchinFormulaValue (Q.cov k) k l (fun i j q => a i j (Q.projIrr q)) W
      (fun j => (Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) : ℂ)) f s p =
    hitchinFormulaValue (Q.cov k) k l (fun i j q => a' i j (Q.projIrr q)) W'
      (fun j => (Q.dFunction F (Q.projIrr p) (Q.dproj p (W' j p)) : ℂ)) f s p := by
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hc := isCircleConnection Q.toPrequantumModuli
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  let Ω : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ := fun m => Q.symplecticForm m
  have hnd : ∀ m v, (∀ w, Ω m v w = 0) → v = 0 := fun m v hv =>
    σ.nondegenerate m v fun w => (hσ m v w).trans (hv w)
  have hskew : ∀ m v w, Ω m v w = -Ω m w v := form_swap
  have hsr : ∀ t p, s (rotation Q.toPrequantumModuli t p) *
      Complex.exp ((k : ℕ) * t * Complex.I) = s p := fun t p => by
    rw [← hs.2 (Circle.exp t) p (rotation Q.toPrequantumModuli t p) rfl, Circle.coe_exp,
      ← Complex.exp_nat_mul, mul_assoc]
  have hT : ∀ᶠ q in 𝓝 p, ∀ α β : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ,
      ∑ i, ∑ j, a i j (Q.projIrr q) * α (Q.dproj q (W i q)) * β (Q.dproj q (W j q)) =
        ∑ i, ∑ j, a' i j (Q.projIrr q) * α (Q.dproj q (W' i q)) * β (Q.dproj q (W' j q)) := by
    filter_upwards [h.isBivectorDecomposition, h'.isBivectorDecomposition] with q hq hq'
    exact sum_eq_of_isBivectorDecomposition (hnd _) (hskew _) hq hq'
  have ha := fun i j => contMDiff_of_re_im (h.isSmoothFunction_coefficient i j)
  have ha' := fun i j => contMDiff_of_re_im (h'.isSmoothFunction_coefficient i j)
  have h1 := sum_covDeriv_eq (r := rotation Q.toPrequantumModuli) (π := Q.projIrr) (θ := Q.θ)
    (Ω := Ω) hc rfl (fun Z Z' hZ hZ' m => (σ.contMDiffAt_apply (hZ m) (hZ' m)).congr_of_eventuallyEq
      (.of_forall fun x => (hσ x _ _).symm)) hnd hs.1 hsr hskew ha h.isSmoothFunction h.form_eq ha'
        h'.isSmoothFunction h'.form_eq hT
  obtain ⟨α, hα⟩ := exists_covector hc rfl hs.1 hsr p
  have h2 := hT.self_of_nhds α (Complex.ofRealCLM.comp
    (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) F (Q.projIrr p)))
  refine congrArg₂ (fun x y => hitchinCombination k l x y f (s p)) h1 (Eq.trans ?_ (h2.trans ?_))
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (mul_right_comm _ _ _).trans (congrArg (a i j (Q.projIrr p) * · * _) (hα (W i p)))
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (congrArg (a' i j (Q.projIrr p) * · * _) (hα (W' i p)).symm).trans (mul_right_comm _ _ _)

end FurtherNotions.HitchinFormula

end
