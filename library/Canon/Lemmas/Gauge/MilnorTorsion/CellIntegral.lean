/-
The integrals of a closed form over lifted simplices as a cellular cochain.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.CellFrames
import Canon.Lemmas.Gauge.MilnorTorsion.LiftIntegral

/-!
# The integrals of a form as a cellular cochain

Let `P` be the parallel transport of a flat connection on the universal covering.  The integrals of
`P η P⁻¹` over the simplices of the covering are a cellular cochain with coefficients in the adjoint
representation of the holonomy.  In the basis given by lifts of the simplices and an orthonormal
basis of the Lie algebra its coordinates are the integrals of the coordinates of `η` in the parallel
frames.

## Main results

* `Gauge.coverIntegral I p P η σ`: the integral of `P η P⁻¹` over `σ`.
* `Gauge.coverIntegral_smul`: the integral over a simplex moved by a covering transformation.
* `Gauge.eq_coverIntegral_of_lifts`: the integrals are a cochain.
* `Gauge.coverIntegral_eq_sum`: the coordinates of the integrals.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Set AlgebraicTopology MeasureTheory Manifold.DeRhamPeriods Topology.CWComplex
  Topology.RelCWComplex EquivariantCochains Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n r q : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The inverse of a unitary matrix of the group is its conjugate transpose. -/
theorem star_coe_units (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (a : G.units) :
    star a.1.1 = a.1⁻¹.1 :=
  (Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.1
    (hG ((Submonoid.mem_units_iff _ _).1 a.2).1))).symm

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M X : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace X] {p : X → M} {Γ : Type*} [Group Γ] [MulAction Γ X]

variable (I) in
/-- The integral over a simplex `σ` of the covering of the form `P η P⁻¹`, where `η` is a form on
`M` and `P` a function with unitary values on the covering. -/
def coverIntegral (p : X → M) (P : X → Matrix (Fin n) (Fin n) ℂ)
    (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (σ : C(stdSimplex ℝ (Fin (q + 1)), X)) : Matrix (Fin n) (Fin n) ℂ :=
  ∫ x in Manifold.affineSimplex q, P (readAffine σ x) * (η (p (readAffine σ x)) fun j =>
    mfderivWithin 𝓘(ℝ, Fin q → ℝ) I (fun y => p (readAffine σ y)) (Manifold.affineSimplex q) x
      (Pi.single j (1 : ℝ))) * star (P (readAffine σ x))

/-- The integral over a simplex moved by a covering transformation. -/
theorem coverIntegral_smul (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) {P : X → G.units} {a : G.units}
    {γ : Γ} (hp : ∀ x, p (γ • x) = p x) (hP : ∀ x, P (γ • x) = a * P x)
    {σ σ' : C(stdSimplex ℝ (Fin (q + 1)), X)} (hσ : ∀ x, σ' x = γ • σ x)
    (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    coverIntegral I p (fun x => (P x).1.1) η σ' =
      a.1.1 * coverIntegral I p (fun x => (P x).1.1) η σ * a.1⁻¹.1 := by
  have hr : ∀ y, readAffine σ' y = γ • readAffine σ y := fun y => by
    unfold readAffine
    split_ifs <;> exact hσ _
  have hr' : (fun y => p (readAffine σ' y)) = fun y => p (readAffine σ y) :=
    funext fun y => by rw [hr, hp]
  let L := (MulSemiringAction.toAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ)
    (ConjAct.toConjAct a.1)).toLinearEquiv.toContinuousLinearEquiv
  have hL : ∀ Y, L Y = a.1.1 * Y * a.1⁻¹.1 := fun Y => ConjAct.units_smul_def _ _
  unfold coverIntegral
  rw [← hL, ← L.integral_comp_comm]
  refine Eq.trans ?_ (congrArg (fun u : (Fin q → ℝ) → M => ∫ x in Manifold.affineSimplex q,
      L ((P (readAffine σ x)).1.1 * η (u x) (fun j =>
        mfderivWithin 𝓘(ℝ, Fin q → ℝ) I u (Manifold.affineSimplex q) x (Pi.single j (1 : ℝ))) *
          star (P (readAffine σ x)).1.1)) hr')
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [hL, hr, hP, star_coe_units hG, star_coe_units hG]
  simp [mul_assoc]

end Integral

variable {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M X : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [TopologicalSpace X] {p : X → M} {Γ : Type} [Group Γ] [MulAction Γ X]

/-- The chains of two lifts of a cell differ by a covering transformation. -/
theorem cellularBasis_eq_smul {K : TriangulationB M} (hp : IsQuotientCoveringMap p Γ)
    {f f' : @FundamentalFamily X M _ _ K.cwComplex p} {s : K.Simplex q} {γ : Γ}
    (h : ∀ x, liftSimplex f' q s x = γ • liftSimplex f q s x) :
    letI := K.cwComplex
    f'.cellularBasis hp (fun _ _ => 1) q ⟨s⟩ =
      MonoidAlgebra.of ℤ Γ γ • f.cellularBasis hp (fun _ _ => 1) q ⟨s⟩ := by
  let _ := K.cwComplex
  have _ := hp.toContinuousConstSMul
  have h1 : f'.lift q ⟨s⟩ = (smulMap Γ γ).comp (f.lift q ⟨s⟩) := by
    rw [← ballLift_liftSimplex f', ← ballLift_liftSimplex f]
    exact ContinuousMap.ext fun y => h _
  have h2 := fun f : FundamentalFamily p => (Module.Basis.mk_apply
    (linearIndependent_units_smul_equivariantCellClass hp f q fun _ => 1)
    (top_le_span_units_smul_equivariantCellClass hp f q fun _ => 1) ⟨s⟩).trans (one_smul ℤˣ _)
  refine (h2 f').trans (Eq.trans ?_ (congrArg _ (h2 f)).symm)
  rw [h1]
  exact (of_smul_equivariantCellClass ℤ (univ : Set M) Γ (fun g _ => hp.map_smul g) q γ _).symm

/-- **The integrals are a cochain.**  Let `P (γ x) = ρ(γ) P(x)`.  A cellular cochain with
coefficients in the adjoint representation of `ρ` that has the integral of `P η P⁻¹` as its value at
one lift of every simplex has it at every lift. -/
theorem eq_coverIntegral_of_lifts (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) {K : TriangulationB M}
    (hp : IsQuotientCoveringMap p Γ) {P : X → G.units} {a : Γ → G.units}
    (hP : ∀ γ x, P (γ • x) = a γ * P x) {ρ : Γ →* G}
    (hρ : ∀ γ, (ρ γ : Matrix (Fin n) (Fin n) ℂ) = (a γ).1.1)
    (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    {φ : cochains (conjRepresentation ρ)
      ((@coveringCellularChainComplex X M _ _ _ K.cwComplex p Γ _ _ hp).X q)}
    {f : @FundamentalFamily X M _ _ K.cwComplex p}
    (hφ : letI := K.cwComplex
      ∀ s : K.Simplex q, (φ.1 (f.cellularBasis hp (fun _ _ => 1) q ⟨s⟩) :
        Matrix (Fin n) (Fin n) ℂ) = coverIntegral I p (fun x => (P x).1.1) η (liftSimplex f q s))
    (f' : @FundamentalFamily X M _ _ K.cwComplex p) (s : K.Simplex q) :
    letI := K.cwComplex
    (φ.1 (f'.cellularBasis hp (fun _ _ => 1) q ⟨s⟩) : Matrix (Fin n) (Fin n) ℂ) =
      coverIntegral I p (fun x => (P x).1.1) η (liftSimplex f' q s) := by
  let _ := K.cwComplex
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_comp_eq hp fun x =>
    (apply_liftSimplex f' q s x).trans (apply_liftSimplex f q s x).symm
  have hinv : (ρ γ⁻¹ : Matrix (Fin n) (Fin n) ℂ) = (a γ).1⁻¹.1 := by
    refine Eq.symm (Units.inv_eq_of_mul_eq_one_right ?_)
    rw [← hρ, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, Submonoid.coe_one]
  rw [cellularBasis_eq_smul hp hγ, φ.2 γ, coe_conjRepresentation_apply, hφ, hρ, hinv,
    ← coverIntegral_smul hG (fun x => hp.map_smul γ) (hP γ) hγ]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] {A : Connection I M G}
  {K : TriangulationB M} {e : Finset (Fin K.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
  {g : Finset (Fin K.numVertices) → Finset (Fin K.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  (hK : K.IsOfClass I 1) (hA : HasLocalFrames A B r) (hFS : IsFrameSystem A B K e g)
  (hB : IsInvariantInnerProduct G B) (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
  {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
  (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) {P : X → G.units}

include hK hA hFS hB hG hv in
/-- **The coordinates of the integrals over lifted simplices.** -/
theorem coverIntegral_eq_sum {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ]
      Matrix (Fin n) (Fin n) ℂ} (hη : η ∈ lieAlgebraForms I M G q) {s : K.Simplex q}
    {ℓ : C(stdSimplex ℝ (Fin (q + 1)), X)} (hℓ : ∀ x, p (ℓ x) = s.toSingular x)
    (he : ∀ x : stdSimplex ℝ (Fin (q + 1)), (∀ i, x i ≠ 0) → ∀ j,
      e s.1 j (s.toSingular x) = (P (ℓ x)).1⁻¹.1 * v j * (P (ℓ x)).1.1) :
    coverIntegral I p (fun x => (P x).1.1) η ℓ =
      ∑ j, integralCochain I B e η s.1 j • (v j : Matrix (Fin n) (Fin n) ℂ) := by
  have : CompactSpace M := K.toHomeomorph.compactSpace (X := K.complex.stdRealization)
  have hr : (fun y => p (readAffine ℓ y)) = readAffine s.toSingular := by
    funext y
    unfold readAffine
    split_ifs <;> exact hℓ _
  rw [← setIntegral_lift_eq_sum hK hA hFS hB hG hv hη s he]
  refine Eq.trans ?_ (congrArg (fun u : (Fin q → ℝ) → M => ∫ x in Manifold.affineSimplex q,
    (P (readAffine ℓ x)).1.1 * η (u x) (fun j =>
      mfderivWithin 𝓘(ℝ, Fin q → ℝ) I u (Manifold.affineSimplex q) x (Pi.single j (1 : ℝ))) *
        (P (readAffine ℓ x)).1⁻¹.1) hr)
  exact integral_congr_ae (.of_forall fun x => congrArg _ (star_coe_units hG _))

include hK hA hFS hB hG hv in
/-- The coordinates of a cellular cochain whose values at the lifted simplices are the integrals of
a form. -/
theorem faceBasis_equivFun_of_coverIntegral {f : @FundamentalFamily X M _ _ K.cwComplex p}
    (he : ∀ q (s : K.Simplex q) (x : stdSimplex ℝ (Fin (q + 1))), (∀ i, x i ≠ 0) → ∀ j,
      e s.1 j (s.toSingular x) =
        (P (liftSimplex f q s x)).1⁻¹.1 * v j * (P (liftSimplex f q s x)).1.1)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : η ∈ lieAlgebraForms I M G q)
    (hp : IsQuotientCoveringMap p Γ) {ρ : Γ →* G} (φ : cochains (conjRepresentation ρ)
      ((@coveringCellularChainComplex X M _ _ _ K.cwComplex p Γ _ _ hp).X q)) :
    letI := K.cwComplex
    (∀ s : K.Simplex q, (φ.1 (f.cellularBasis hp (fun _ _ => 1) q ⟨s⟩) : Matrix (Fin n) (Fin n) ℂ) =
      coverIntegral I p (fun x => (P x).1.1) η (liftSimplex f q s)) ↔
    ∀ s j, (faceBasis hp (conjRepresentation ρ) v f q).equivFun φ (s, j) =
      integralCochain I B e η s.1 j := by
  let _ := K.cwComplex
  have h3 : ∀ (s : K.Simplex q) j, (faceBasis hp (conjRepresentation ρ) v f q).equivFun φ
      (⟨s.1, mem_faces.2 s.2.1, s.2.2⟩, j) =
        v.repr (φ.1 (f.cellularBasis hp (fun _ _ => 1) q ⟨s⟩)) j := fun s j =>
    (basis_repr (conjRepresentation ρ) _ v φ _).trans
      (congrArg (fun x => v.repr (φ.1 x) j) (Module.Basis.reindex_apply _ _ _))
  have h4 : ∀ (x : Submodule.span ℝ (lieAlgebra G)) (c : Fin r → ℝ),
      (x : Matrix (Fin n) (Fin n) ℂ) = ∑ j, c j • (v j : Matrix (Fin n) (Fin n) ℂ) ↔
        ∀ j, v.repr x j = c j := fun x c => by
    rw [show ∑ j, c j • (v j : Matrix (Fin n) (Fin n) ℂ) = (∑ j, c j • v j : Submodule.span ℝ _) by
      simp, Subtype.coe_inj]
    refine ⟨fun h j => by rw [h, v.repr_sum_self], fun h => ?_⟩
    rw [← v.sum_repr x]
    exact Finset.sum_congr rfl fun j _ => by rw [h]
  constructor
  · intro h ⟨s, hs⟩ j
    have h5 := (h ⟨s, mem_faces.1 hs.1, hs.2⟩).trans
      (coverIntegral_eq_sum hK hA hFS hB hG hv hη (apply_liftSimplex f q _) (he q _))
    exact (h3 ⟨s, mem_faces.1 hs.1, hs.2⟩ j).trans ((h4 _ _).1 h5 j)
  · intro h s
    exact ((h4 _ _).2 fun j => (h3 s j).symm.trans (h _ j)).trans
      (coverIntegral_eq_sum hK hA hFS hB hG hv hη (apply_liftSimplex f q s) (he q s)).symm

end Gauge
