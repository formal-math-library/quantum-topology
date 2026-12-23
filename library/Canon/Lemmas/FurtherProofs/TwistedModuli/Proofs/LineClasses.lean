/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.TwistedModuli.Classes
import Canon.Lemmas.FurtherProofs.TwistedModuli.FinerCovers
import Canon.Lemmas.FurtherProofs.TwistedModuli.FlatHoms
import Canon.Lemmas.FurtherProofs.TwistedModuli.Proofs.FamilyMorphism
import Canon.Lemmas.FurtherProofs.TwistedModuli.GeneratedBundles
import Canon.Lemmas.FurtherProofs.TwistedModuli.ProjectiveFrames
import Canon.Lemmas.FurtherProofs.TwistedModuli.TensorMembers
import Canon.Lemmas.FurtherProofs.TwistedModuli.TwistedFamily
import Canon.Lemmas.FurtherProofs.TwistedModuli.TwistedUnique
import Canon.Lemmas.FurtherProofs.TwistedModuli.WeightZero

/-!
# Line bundles on the moduli space

The bundles of all representations with a fixed central holonomy are extensions of one line bundle
by a trivial bundle.  So an open part of a vector space covers the moduli space, and the line
bundles on it form a cyclic group.

## Main results

* `TwistedModuli.isCyclic_lineClass_moduli`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands StatementNotions FlatConnection ComplementaryLemmas
open UnitaryBundles HopfAlgebra LowDimensionalTopology.TwistedHodge QuantumRep.SUn LaszloRoute FurtherTheory
open FurtherTheory.Faithful FurtherProofs.LaszloSection StatementNotions.SchemePoints
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open CurveField.Complex LaszloLoops StackVerlinde.Bridge
open scoped Manifold ContDiff MatrixGroups

namespace TwistedModuli

section

open Matrix ClassicalLanglands.Picard

variable {g n : ℕ} {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {j : RelatorGroup g →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C}
  {ρ₀ ρ : centralHolonomyVariety g _ ζ} {e₀ : {z // z ∉ U.D₀} → GL (Fin n) ℂ} {G : GL (Fin n) C.A}
  {M : Matrix (Fin n) (Fin n) C.A}

/-- Conjugate representations have the same bundles. -/
theorem IsTwistedFlat.smul (h : IsTwistedFlat U ρ₀ e₀ G ρ M)
    (k : ConjAct (specialUnitaryGroup (Fin n) ℂ)) : IsTwistedFlat U ρ₀ e₀ G (k • ρ) M := by
  obtain ⟨h₀, h₁, hh₀, hh₁, hd₀, hd₁, h⟩ := h
  have key (D : Set UpperHalfPlane) : IsFlatHom j ρ (k • ρ) fun _ : {z // z ∉ D} =>
      (ConjAct.ofConjAct k).1 :=
    ⟨fun a b => ⟨0, hasPoles_const _⟩, fun x _ _ _ => congrArg Subtype.val
      (inv_mul_cancel_right (ConjAct.ofConjAct k * ρ.1 (some x)) (ConjAct.ofConjAct k)).symm⟩
  have hk : (ConjAct.ofConjAct k).1.det = 1 := (ConjAct.ofConjAct k).2.2
  refine ⟨_, _, (key _).mul hh₀, (key _).mul hh₁, fun z => by rw [det_mul, hk, hd₀, mul_one],
    fun z => by rw [det_mul, hk, hd₁, mul_one], fun z => ?_⟩
  rw [h]
  exact (mul_assoc _ _ _).symm

end

variable {g n r L b : ℕ} [NeZero n] [NeZero r] [NeZero L] {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {C₀ : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve C₀.hom]
  {P : ℂ → Surface (RationalFunctions C₀)} {C : TwoChartCover C₀.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {d : ZMod n} {d' : ZMod r}
  {σ : centralHolonomyVariety g _ (specialUnitaryCentre r d')} {e : Fin n × Fin r ≃ Fin L}

/-- **The line bundles on the moduli space form a cyclic group.**  Here the moduli space is a normal
variety `X`, and `μ` is the tensor product with the representation `σ`, a finite morphism to the
moduli space of bundles with trivial determinant. -/
theorem isCyclic_lineClass_moduli (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hP : IsUniformisation (mirrorMarking h) P) (hU : U.IsPointed b) (hUP : U.IsInduced P)
    (hσ : IsAdjointIrreducible fun x => (σ.1 x).1) (hr : n ^ 2 + 1 < r ^ 2)
    (he : kroneckerHom e (specialUnitaryCentre n d, specialUnitaryCentre r d') =
      specialUnitaryCentre L 0) (S : Scheme.SemistableModuli C₀ L)
    {Φ₁ : analyticPoints S.space.pt ≃ₜ SpecialUnitaryModuli g L 0}
    (hΦ₁ : ∀ (ρ : Rep g L) (T : TwoChartTorsor (SpecialLinearFunctions ℂ L) C.toTwoChartCurve ℂ)
      (M : Model T), U.IsFlatAt (unitaryPoint L) (surfaceHom ρ) T (AlgHom.id ℂ ℂ) →
        ∃ hM : semistableFamilies C₀ L M.obj, ∀ p : analyticPoints S.space.pt,
          p.1 = (S.space.ι.app ⟨M.obj, hM⟩).left → Φ₁ p = ρ.toModuli)
    {X : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType X.hom] [IsIntegral X.left]
    (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) (μ : X ⟶ S.space.pt) [IsFinite μ.left]
    {Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d}
    (hμ : ∀ x, Φ₁ (AnalyticPoints.map μ x) = combineModuli he σ (Φ x)) {W : X.left.Opens}
    (hW : ∀ p, p ∈ pointsIn W ↔ Φ p ∈ irreducibleModuli g n d) :
    IsCyclic X.left.LineClass := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  -- the family of extensions
  have := connectedSpace_moduli (d := d) hg m.succ_pos
  obtain ⟨_, ρ₀, hρ₀, rfl⟩ := (LaszloCone.hasConeCharts (d := d) hg m.succ_pos).dense.nonempty
  obtain ⟨C', U', e₀, e₁, G, h₀, h₁, hU', hE⟩ := exists_isProjectiveFrame hg hh hP C ρ₀
  obtain ⟨G, N, w, hE, hw, hfam⟩ := hE.exists_familyMatrix hg hh
  obtain ⟨T', hT₁, hT₂, hT₃⟩ := hE.exists_family hg hh w σ e he
  obtain ⟨T, hT, hT₀⟩ := exists_family_of_finer hg hh (isComplexification_unitaryPoint (N := L)) hUP
    hU' h₀ h₁ T'
  have hinj := hσ.injective_combineModuli hr he
  have hμ' : Function.Injective (AnalyticPoints.map μ) := fun x y hxy =>
    Φ.injective (hinj (by rw [← hμ, hxy, hμ]))
  -- the morphism to the moduli space
  obtain ⟨Y, φ, hφ₁, hφ₂, hφ₃⟩ := exists_hom_of_family hg hh hU (hUP.mem_iff_ne hg hh hP hU) S hΦ₁ μ
    hμ' T (by
      obtain ⟨v, -, hv⟩ := hfam ρ₀
      exact ⟨_, _, (hσ.isIrreducible_combine hr he).2 hρ₀, (hT _ _).2 (hT₁ v ρ₀ hv)⟩) (by
      intro χ τ hτ hχ
      obtain ⟨ρ, -, h⟩ := hT₂ (χ ∘ MvPolynomial.X) τ (by
        rw [← MvPolynomial.aeval_unique]
        exact (hT _ _).1 hχ)
      refine ⟨Φ.symm (Quotient.mk'' ρ), ?_⟩
      rw [hμ, Φ.apply_symm_apply]
      exact h.symm)
  refine isCyclic_lineClass (G.isUnit.map Matrix.detMonoidHom) hw hX φ (fun x => ?_)
    (fun p v v' hp h => ?_) (X₀ := W) ?_ fun p p' v v' hp hp' hpp' hpW => ?_
  · obtain ⟨ρ, hρ⟩ : ∃ ρ, Quotient.mk'' ρ = Φ x := Quotient.exists_rep _
    obtain ⟨v, -, hv⟩ := hfam ρ
    obtain ⟨p, -, hp⟩ := hφ₁ _ _ ((hT _ _).2 (hT₁ v ρ hv))
    exact ⟨p, hμ' (Φ₁.injective (hp.trans (by rw [hμ, ← hρ]; rfl)))⟩
  · obtain ⟨T₀', h1, h2⟩ := hT₃ v v' h
    obtain ⟨T₀, h3⟩ := hT₀ T₀'
    exact hφ₃ p _ _ T₀ hp (h3 _ h1) (h3 _ h2)
  · exact ⟨basePoint (Φ.symm (Quotient.mk'' ρ₀)), mem_pointsIn_iff.1 ((hW _).2 (by
      rw [Φ.apply_symm_apply]
      exact ⟨ρ₀, hρ₀, rfl⟩))⟩
  · obtain ⟨ρ, hρ⟩ : ∃ ρ, Quotient.mk'' ρ = Φ (AnalyticPoints.map φ p) := Quotient.exists_rep _
    have hρ' := isIrreducible_of_mk_mem (hρ ▸ (hW _).1 hpW)
    have key {q} {x : Fin m × Fin N → ℂ}
        (hq : q.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom))
        (hqp : AnalyticPoints.map φ p = AnalyticPoints.map φ q) :
        IsTwistedFlat U' ρ₀ e₀ G ρ (familyMatrix G.1.det w x) := by
      obtain ⟨ρ', h1, h2⟩ := hT₂ x (combine he σ ρ) ((hT _ _).1 (hφ₂ q _ _ hq
        ((hσ.isIrreducible_combine hr he).2 hρ') (by rw [hμ, ← hqp, ← hρ]; rfl)))
      obtain ⟨k, rfl⟩ := Quotient.exact (hinj h2)
      exact h1.smul k
    obtain ⟨v₀, h1, h2⟩ := hfam ρ
    have h3 := key hp rfl
    exact ⟨(h2.isEquivalent hE h3).isGenerated h1, h3.isEquivalent hE (key hp' hpp')⟩

end TwistedModuli
