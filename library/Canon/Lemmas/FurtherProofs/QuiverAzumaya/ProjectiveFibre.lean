/-
Elements of the quantised quiver algebra killed by the moment ideal, near a stable point.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FibreDeformation
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FromSection
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.ReflectionSection
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.TangentVectors

/-!
# Elements killed by the moment ideal, near a stable point

Let `A` be the quantised algebra of a quiver at a primitive root of unity of odd order `ℓ`, with
its Frobenius embedding `Fr`, and let `x` be a stable point of the classical fibre `I` of `ξ`.  The
module `A / A Fr(ker x)` deforms along every tangent vector at `x`, so the projection of
`A / A Fr(I)` onto it has a section which commutes with the moment matrices.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_of_isStablePoint`: an element `p`, with `N p ⊆ A Fr(I)` for
  the left ideal `N` of the moment matrices at `ξ`, that is modulo `N` the value of `Fr` at a
  function which does not vanish at `x`.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius FurtherTheory.QuiverAzumaya

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}

omit [Fintype Q.I₀] in
/-- Moment matrices at different vertices commute. -/
theorem commute_momentMap {v w : Q.I₀} (h : v ≠ w) (i j k l) :
    Commute (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v i j)
      (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d w k l) := by
  let a := DetLocalizedQuantumQuiverAlgebra.momentMap q Q d w k l
  have hΛ : ∀ σ, detLambdaHom q Q d v σ a = Matrix.diagonal fun _ => a := fun σ => by
    have e := isGauged_momentMap (q := q) (d := d) v w σ
    rw [vertexFamily_ne d v _ h.symm, vertexFamily_ne d v _ h.symm, IsGauged, scalarBlocks,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one] at e
    exact congrFun (congrFun e k) l
  have e := momentMap_mul_detLambdaHom (q := q) v a
  rw [hΛ, hΛ] at e
  exact (Matrix.mul_diagonal _ _ _ _).symm.trans
    ((congrFun (congrFun e i) j).trans (Matrix.diagonal_mul _ _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- **Elements killed by the moment ideal**: near a stable point of the classical fibre, some
element is killed by the moment ideal, modulo the fibre, and is the image of a function that does
not vanish at the point, modulo the moment ideal. -/
theorem exists_of_isStablePoint (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Q.I₀ → ℂˣ) {θ : Q.I₀ → ℤ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : ∀ z ∈ reductionFibre ℓ ξ, x z = 0) (hs : FramedCoordinateRing.IsStablePoint θ x) :
    ∃ (p : DetLocalizedQuantumQuiverAlgebra q Q d) (g : FramedCoordinateRing ℂ Q d), x g ≠ 0 ∧
      p - frobeniusEmbedding Q d hℓ hℓ1 hq g ∈ reductionIdeal q ξ ∧
      ∀ b ∈ reductionIdeal q ξ, b * p ∈ Submodule.span (DetLocalizedQuantumQuiverAlgebra q Q d)
        (frobeniusEmbedding Q d hℓ hℓ1 hq ''
          (reductionFibre ℓ ξ : Ideal (FramedCoordinateRing ℂ Q d))) := by
  let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
  have hcen := frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq
  have hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      Fr z * a = a * Fr z := fun z a => (Subalgebra.mem_center_iff.1 (hcen z) a).symm
  have H : HasMatrixFibres hℓ hℓ1 hq hc := hasMatrixFibres_of_hasLargeModules hℓ hℓ1 hq hc
    (hasLargeModules_of_hasLargeLoops hℓ hℓ1 hq
      (fun N => hasLargeLoops hℓ hℓ1 hq (hasLargeEdges_of_isPrimitiveRoot hℓ hℓ1 hq N N)) Q d)
  let := Fr.toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (FramedCoordinateRing ℂ Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    .of_algebraMap_eq fun c => (Fr.commutes c).symm
  obtain ⟨a, ha⟩ := ShortProofs.QuiverFinite.exists_span_frobeniusEmbedding hℓ hℓ1 hq hc
  let b : Module.Basis _ (FramedCoordinateRing ℂ Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    .mk (linearIndependent_of_hasMatrixPoint (K := ℂ) ha (card_exponents ℓ) momentMinors_ne_zero
      H.hasMatrixPoint) ha.ge
  choose N hN hNc using ShortProofs.QuiverMoment.exists_momentHom_frobeniusEmbedding (Q := Q)
    (d := d) hℓ hℓ1 hq
  replace hN : ∀ v i j, N v (reflGen q _ i j) =
      DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v i j := fun v i j =>
    congrFun (congrFun (hN v) i) j
  replace hNc : ∀ v i j, N v (reflectionCoeff q _ ℓ i j) =
      Fr (FramedCoordinateRing.momentMap ℂ Q d v i j) := fun v i j =>
    congrFun (congrFun (hNc v) i) j
  have hmem : ∀ v i j, FramedCoordinateRing.momentMap ℂ Q d v i j -
      algebraMap ℂ _ (if i = j then (ξ v : ℂ) ^ ℓ else 0) ∈ reductionFibre ℓ ξ := fun v i j => by
    refine Eq.mpr (congrArg (· ∈ reductionFibre ℓ ξ) ?_) (Ideal.subset_span ⟨v, i, j, rfl⟩)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Algebra.algebraMap_eq_smul_one,
      ite_smul, zero_smul, smul_ite, smul_zero]
  have hxm : ∀ v i j, x (FramedCoordinateRing.momentMap ℂ Q d v i j) =
      if i = j then (ξ v : ℂ) ^ ℓ else 0 := fun v i j => by
    have h := hx _ (hmem v i j)
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h
  let K (J : Ideal (FramedCoordinateRing ℂ Q d)) :=
    Submodule.span (DetLocalizedQuantumQuiverAlgebra q Q d) (Fr '' J)
  have hK : ∀ J, reductionFibre ℓ ξ ≤ J → ∀ v i j
      (y : DetLocalizedQuantumQuiverAlgebra q Q d ⧸ K J), N v (reflectionCoeff q _ ℓ i j) • y =
        algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)
          (if i = j then (ξ v : ℂ) ^ ℓ else 0) • y := fun J hJ v i j y => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [hNc, ← Fr.commutes, ← sub_eq_zero, ← sub_smul, ← map_sub, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hJ (hmem v i j), rfl⟩)
  have hle : K (reductionFibre ℓ ξ) ≤ K (RingHom.ker x) := Submodule.span_mono (Set.image_mono hx)
  obtain ⟨s, hsπ, hsc, hsN⟩ := exists_section_of_tangent hℓ hℓ1 hq ξ N
    (fun v w h i j k l => by
      rw [hN, hN]
      exact commute_momentMap h i j k l)
    (hK (RingHom.ker x) hx) (hK (reductionFibre ℓ ξ) le_rfl)
    (fun r hr => by
      obtain ⟨D, hD, hDm⟩ := exists_tangent ξ hx hs r hr
      obtain ⟨W, _, _, ι, p, hι, hp, hex, hW⟩ := exists_fibre_deformation b x D hD
      refine ⟨W, inferInstance, inferInstance, ι, p, hι, hp, hex, fun v i j w => ?_⟩
      rw [hNc, ← hxm, ← hDm, ← Fr.commutes, ← Fr.commutes]
      exact hW _ w)
    (Submodule.factor hle).toAddMonoidHom (Submodule.factor_surjective hle)
    (fun c => (Submodule.factor hle).map_smul _) fun v i j => (Submodule.factor hle).map_smul _
  refine exists_of_section hℓ hℓ1 hq ξ hx s (fun v i j y => ?_) (fun c y => ?_) fun a b h => ?_
  · rw [← hN]
    exact hsN v i j y
  · exact (congrArg s (algebraMap_smul _ c y).symm).trans
      ((hsc c y).trans (algebraMap_smul _ c (s y)))
  · exact (Submodule.Quotient.eq _).1
      ((hsπ (Submodule.Quotient.mk a)).symm.trans (congrArg (Submodule.factor hle) h))

end FurtherProofs.QuiverAzumaya
