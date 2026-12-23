/-
Families of marked surfaces with representations, and harmonic primitives over them.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.TangentMap
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AdjointFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive

/-!
# Families of marked surfaces with representations

Over a smooth family of points of Teichmüller space with irreducible representations the harmonic
primitives of a smooth family of tangent cocycles are smooth in the parameter and the point.

## Main definition

* `FurtherTheory.Faithful.IsSurfaceFamily`

## Main results

* `FurtherTheory.Faithful.IsSurfaceFamily.exists_harmonicPrimitive`
* `FurtherTheory.Faithful.IsSurfaceFamily.exists_harmonicPrimitive_variation`
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Over the open set `U` the points `h` of Teichmüller space and the representations `F` are
smooth. -/
structure IsSurfaceFamily (h : P → SurfaceGroupExtension g →* SL(2, ℝ))
    (F : P → IrreducibleRep g n d) (U : Set P) : Prop where
  isOpen : IsOpen U
  isTeichmullerPoint : ∀ q ∈ U, IsTeichmullerPoint (h q)
  contDiffAt_marking : ∀ q ∈ U, ∀ x i j,
    ContDiffAt ℝ ∞ (fun p => (markedGenerator (h p) x).1 i j) q
  isSmoothFamilyAt : ∀ q ∈ U, IsSmoothFamilyAt 𝓘(ℝ, P) F q

variable {h : P → SurfaceGroupExtension g →* SL(2, ℝ)} {F : P → IrreducibleRep g n d} {U : Set P}

/-- The action of the surface group is smooth in the parameter. -/
theorem IsSurfaceFamily.contDiffAt_markingHom (hS : IsSurfaceFamily h F U) (hg : 2 ≤ g) {q : P}
    (hq : q ∈ U) (γ : RelatorGroup g) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun p => (markingHom (h p) γ).1 i j) q := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  have e : (fun p => (markingHom (h p) (PresentedGroup.mk _ w)).1 i j) =ᶠ[𝓝 q]
      fun p => (FreeGroup.lift (markedGenerator (h p)) w).1 i j :=
    eventually_of_mem (hS.isOpen.mem_nhds hq) fun p hp => by
      beta_reduce
      rw [markingHom_mk hg (hS.isTeichmullerPoint p hp)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  clear e
  induction w using FreeGroup.induction_on generalizing i j with
  | C1 => simpa using contDiffAt_const
  | of x => simpa using hS.contDiffAt_marking q hq x i j
  | inv_of x hx =>
    simp only [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    exacts [hx 1 1, (hx 0 1).neg, (hx 1 0).neg, hx 0 0]
  | mul v w hv hw =>
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hv _ _).mul (hw _ _)

/-- **Harmonic primitives in families**: those of a smooth family of cocycles are smooth in the
parameter and the point. -/
theorem IsSurfaceFamily.exists_harmonicPrimitive (hS : IsSurfaceFamily h F U) (hg : 2 ≤ g)
    {c : P → FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ}
    (hc : ∀ q ∈ U, c q ∈ (F q).tangentCocycles)
    (hcs : ∀ q ∈ U, ∀ w i j, ContDiffAt ℝ ∞ (fun p => c p w i j) q) :
    ∃ Ψ : P → ℂ → EuclideanSpace ℂ (Fin n × Fin n),
      ContDiffOn ℝ ∞ (Function.uncurry Ψ) (U ×ˢ upperHalfPlaneSet) ∧
      ∀ q ∈ U, IsHarmonicPrimitive (h q) (F q) (c q) (Ψ q) := by
  have hT := hS.isTeichmullerPoint
  have hloc : ∀ q₀ ∈ U, ∃ (U' : Set P) (Ψ : P → ℂ → EuclideanSpace ℂ (Fin n × Fin n)),
      IsOpen U' ∧ q₀ ∈ U' ∧ U' ⊆ U ∧
      ContDiffOn ℝ ∞ (Function.uncurry Ψ) (U' ×ˢ upperHalfPlaneSet) ∧
      ∀ q ∈ U', IsHarmonicPrimitive (h q) (F q) (c q) (Ψ q) := fun q₀ hq₀ => by
    obtain ⟨U', Φ, hU', hq₀', hU'U, hΦ, hΦ'⟩ := exists_harmonicFamily_subspace
      (ι := fun q => markingHom (h q)) (R := fun q => adjointRep (F q)) hS.isOpen
      (fun q hq => isProperCocompact_markingHom hg (hT q hq))
      (fun q hq γ i j => hS.contDiffAt_markingHom hg hq γ i j)
      (fun q hq γ => (hS.isSmoothFamilyAt q hq).contDiffAt_repMap γ) (traceFreeSpace n)
      (fun q γ v hv => adjointRep_mem_traceFreeSpace (F q) γ hv)
      (fun q _ v hv => eq_zero_of_adjointRep (F q) hv) (c := fun q => surfaceCocycle (c q))
      (fun q hq γ => (contDiffAt_piLp (E := fun _ : Fin n × Fin n => ℂ) 2).2 fun x =>
        hcs q hq _ x.1 x.2)
      (fun q hq => surfaceCocycle_mul ⟨c q, hc q hq⟩)
      (fun q hq γ => ((hc q hq).1 _).2) hq₀
    refine ⟨U', fun q z => (2⁻¹ : ℂ) • (Φ q z - starVec n (Φ q z)), hU', hq₀', hU'U,
      (hΦ.sub ((starVec n).contDiff.comp_contDiffOn hΦ)).const_smul _, fun q hq => ?_⟩
    exact isHarmonicPrimitive_of_affine hg (hT q (hU'U hq)) (hc q (hU'U hq))
      (hΦ.comp (f := fun z => (q, z)) (by fun_prop) fun z hz => ⟨hq, hz⟩) (hΦ' q hq).1
      (hΦ' q hq).2.1 (hΦ' q hq).2.2
  have hex : ∀ q, ∃ Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n),
      q ∈ U → IsHarmonicPrimitive (h q) (F q) (c q) Ψ := fun q => by
    by_cases hq : q ∈ U
    · obtain ⟨U', Ψ, -, hq', -, -, hΨ⟩ := hloc q hq
      exact ⟨Ψ q, fun _ => hΨ q hq'⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose Ψ hΨ using hex
  refine ⟨Ψ, fun p hp => ?_, hΨ⟩
  obtain ⟨U', Ψ', hU', hq', hU'U, hs, hΨ'⟩ := hloc p.1 hp.1
  refine ((hs.contDiffAt ((hU'.prod isOpen_upperHalfPlaneSet).mem_nhds
    ⟨hq', hp.2⟩)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(hU'.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨hq', hp.2⟩] with r hr
  exact (hΨ r.1 (hU'U hr.1)).eqOn hg (hT _ (hU'U hr.1)) (hΨ' r.1 hr.1) hr.2

open scoped Matrix.Norms.Operator in
/-- **Harmonic primitives of the variation** of the representations along a vector. -/
theorem IsSurfaceFamily.exists_harmonicPrimitive_variation (hS : IsSurfaceFamily h F U) (hg : 2 ≤ g)
    (e : P) : ∃ Ψ : P → ℂ → EuclideanSpace ℂ (Fin n × Fin n),
      ContDiffOn ℝ ∞ (Function.uncurry Ψ) (U ×ˢ upperHalfPlaneSet) ∧
      ∀ q ∈ U, IsHarmonicPrimitive (h q) (F q) (variation (fun q => holonomyHom (F q)) q e)
        (Ψ q) := by
  refine hS.exists_harmonicPrimitive hg (fun q hq => variation_mem_tangentCocycles
    (eventually_of_mem (hS.isOpen.mem_nhds hq) hS.isSmoothFamilyAt) e) fun q hq w i j => ?_
  have h1 := (hS.isSmoothFamilyAt q hq).contDiffAt_holonomyHom
  exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.contDiffAt.comp q
    ((((h1 w).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).mul (h1 w⁻¹))

end FurtherTheory.Faithful
