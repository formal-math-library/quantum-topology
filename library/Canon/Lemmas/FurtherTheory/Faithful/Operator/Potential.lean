/-
The functions of order zero of Hitchin's operators over a closed moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Data
import Canon.Lemmas.FurtherTheory.Faithful.Operator.FramePotential
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Twists
import Canon.Lemmas.FurtherTheory.Faithful.Relator.ClosedForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumForm
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates

/-!
# The functions of order zero of Hitchin's operators

On a closed moduli space every closed one-form is exact, so the closed one-form of the variation of
the connection form of a Hamiltonian frame gives the functions of order zero of Hitchin's operators.

## Main results

* `FurtherTheory.Faithful.exists_isPotentialFamily`
-/

open FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The matrix of a variation of the complex structure is smooth in a holomorphic chart. -/
theorem IsKahlerForm.contDiffOn_variationMatrix {m r : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    {J : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {c : OpenPartialHomeomorph M (Fin r → ℂ)} {G : Matrix (Fin r) (Fin r) ((Fin r → ℂ) → ℂ)}
    (h : IsKahlerForm (𝓡 m) J Ω₀) (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
    (hc : IsHolomorphicChart (𝓡 m) (fun x => J x) c)
    (hG : ∀ a b, ContDiffOn ℝ ∞ (G a b) c.target) (a d : Fin r) :
    ContDiffOn ℝ ∞ (fun x => variationMatrix (chartForm Ω c) G x a d) c.target := by
  obtain ⟨σ, hσ, -, hσ₀⟩ := h.exists_form
  refine ContDiffOn.sum fun e _ => ContDiffOn.mul (fun x hx => ?_) (hG e d)
  simp only [metricMatrix_chartForm hΩ, Matrix.smul_apply, smul_eq_mul]
  exact (contDiffAt_const.mul (contDiffAt_kahlerMatrix hσ hσ₀
    (hc.isHolomorphicParam hx).contMDiffAt e a)).contDiffWithinAt

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

/-- **The functions of order zero of Hitchin's operators** exist over a closed moduli space. -/
theorem exists_isPotentialFamily (hirr : irreducibleModuli g n d = Set.univ)
    (hr : moduliDim g n = 2 * r) {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    (hφ : IsDensityFamily Q C r φ) : ∃ ψ, IsPotentialFamily Q C r φ ψ := by
  let := Q.charted
  let := Q.isManifold
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have hQ := hasHolomorphicFamilies_charted Q.toPrequantumModuli
  obtain ⟨q, H, hH, h0, -⟩ := exists_functions_twistModuli Q
  obtain ⟨X, Y, W, hF⟩ := exists_isHamiltonianFrame Q hH h0
  have hJ := fun i j => contMDiff_dFunction_complexStructure hQ C.isTeichmullerPoint_lift
    C.contDiff_lift (hF.contMDiff_function j) (hF.contMDiff_dual i)
  have hh := C.isTeichmullerPoint_lift
  have hφy : ∀ y, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ (φ y) := fun y =>
    hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h0 : ∀ B : (Fin r → ℂ) → (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] ℝ, ∀ x a b,
      variationMatrix B 0 x a b = 0 := fun B x a b => by simp [variationMatrix]
  have hchart : ∀ y (c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ)),
      IsHolomorphicChart (𝓡 (moduliDim g n)) (Q.complexStructure (C.lift y) (hh y)) c →
        IsHitchinChart (curvatureMap Q) (fun m => Q.complexStructure (C.lift y) (hh y) m) 0 (φ y) 0
          (Nat.gcd n d.val) c 0 := fun y c hc =>
    hc.isHitchinChart (isKahlerForm_form Q (hh y)) (fun _ _ _ => rfl) (hφy y) contMDiff_const
      (fun x hx => hφ.levi_logDensity y _ _ (hc.isHolomorphicParam hx))
      { contDiffOn := fun _ _ => contDiffOn_const
        symm := fun _ _ => rfl
        holomorphic := fun x _ a b e => by simp [typePart]
        variation := fun x _ v e => by simp [h0] } fun x _ e => by simp [h0, typePart]
  have hfam : ∀ a : Fin N, IsHamiltonianFamily Q.projIrr Q.θ (curvatureMap Q) H X Y W
      (fun y m => Q.complexStructure (C.lift y) (hh y) m) (fun y => coordVariation Q C y a) φ
      (fun y m => deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0)
      (EuclideanSpace.single a 1) := fun a =>
    { frame := hF
      contMDiff_form := contMDiff_curvatureMap_dual hF
      contMDiff_complexStructure := hJ
      contMDiff_variation := contMDiff_coordVariation hF hJ a
      contMDiff_density := hφ.contMDiff
      contMDiff_deriv_density := contMDiff_lineDeriv_family hφ.contMDiff _
      isLinearMap := fun y m => isLinearMap_complexStructure (hh y) m
      sq := fun y m => (Q.complexStructureData (C.lift y) (hh y) m).2.1
      hasDerivAt_complexStructure := fun y m v =>
        hasDerivAt_coordVariation (differentiable_complexStructure hF hJ) y a m v
      hasDerivAt_density := fun y m => by
        have h1 : ContDiff ℝ ∞ fun y => φ y m := contMDiff_iff_contDiff.1
          (hφ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))
        have h2 : ContDiff ℝ ∞ fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m :=
          h1.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
        exact (h2.differentiable (by simp) 0).hasDerivAt }
  have key := fun a => (hfam a).exists_potential (κ := Fin r) (l := Nat.gcd n d.val)
    (isCircleConnection Q.toPrequantumModuli) (surjective_projIrr Q) (Ω₀ := Q.symplecticForm)
    Q.curvature (fun _ _ _ => rfl) (fun y m => by
      obtain ⟨c, hmc, hc⟩ := exists_isHolomorphicChart
        (HasHolomorphicCoordinates.hasHolomorphicFunctionsAt hQ.hasHolomorphicCoordinates (hh y) m)
        (finrank_euclideanSpace_fin.trans hr)
      exact ⟨c, hmc, hchart y c hc⟩) fun γ hγ hγ' => by
        obtain ⟨f, hf, hfγ⟩ :=
          exists_primitive_irreducibleModuli Q.two_le_genus Q.rank_pos hirr hγ hγ'
        exact ⟨f, hf.mdifferentiable (by simp), hfγ⟩
  choose ψ hψ hψ' using key
  exact ⟨fun y a => ψ a y, hψ, fun y a c G hc hG x hx b => hψ' a y c (hchart y c hc)
    (fun a b x => variationMatrix (chartForm (curvatureMap Q) c) G x a b)
    ((isKahlerForm_form Q (hh y)).contDiffOn_variationMatrix (fun _ _ _ => rfl) hc hG.contDiffOn)
    hG.variation x hx b⟩

end FurtherTheory.Faithful
