/-
The number of vacua of a compact Riemann surface with one insertion of the vacuum.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Number
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.VacuaFunctor
import Canon.Lemmas.FurtherProofs.LevelVacua.IsomorphicModules
import Canon.Lemmas.FurtherProofs.LevelVacua.OfDatum
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Modular
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Operators
import Canon.Lemmas.FurtherProofs.LevelVacua.TwistSum
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Exchange
import Canon.Lemmas.FurtherProofs.PushPull.Normalised

/-!
# The dimension of the vacua

The vacua of a simple Lie algebra at a level form a modular functor.  The operators of its torus
give the modular matrix, and so the number of vacua of a compact Riemann surface of genus `g` with
one point, at which the representation of weight zero is inserted: it is Verlinde's number.

## Main results

* `LevelVacua.finrank_conformalBlocks_levelData`: the data of a level.
* `FurtherProofs.VerlindeRow.finrank_conformalBlocks_vacuum`: any affine Lie algebra.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB CFT LieAlgebra LieAlgebra.AffineDatum Module QuantumGroup Verlinde
open BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

/-- **The number of vacua** of a compact Riemann surface with one point of weight zero. -/
theorem finrank_conformalBlocks_levelData {D : LevelData} {C : CartanDatum D.index}
    (hC : C.IsSimple) (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i)
    (hcm : D.datum.comark = C.comark) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (P : InsertionData S Unit) :
    Module.Finite ℂ (conformalBlocks P fun _ => D.rep LabelSet.one) ∧
      (finrank ℂ (conformalBlocks P fun _ => D.rep LabelSet.one) : ℂ) = number C D.level g := by
  have := Fintype.ofFinite D.Label
  have := Classical.decEq D.Label
  obtain ⟨V, e, he⟩ := exists_isVacuaIdentification_level D
  obtain ⟨b, X, hb, hX, hq⟩ := exists_torusOperators V he.hasSymmetricUnion
  obtain ⟨T, l, θ, c, hθ, hdet, hT, hTT, hST⟩ := he.exists_modularMatrix hb hX hq
  obtain ⟨ε, hε⟩ := LevelData.exists_labelEquiv hC hcm
  have hε' : ∀ x, (ε x).1 = fun i => (x.1 i : ℤ) := fun x => funext (hε x)
  have hθ' : ∀ x, θ x = FurtherProofs.LevelVacua.twist C D.level (ε x).1 := fun x => by
    rw [hθ, D.conformalWeight_eq hC hA hcm, hε', FurtherProofs.LevelVacua.twist, ← mul_div_assoc,
      mul_assoc 2, mul_assoc 2, mul_div_mul_left _ _ two_ne_zero]
  refine ⟨(finrank_conformalBlocks_one e hS P).1,
    finrank_conformalBlocks_eq_number hC hA hcm e hdet hT hTT (θ := θ) (fun x => ?_) hST ?_ hS P⟩
  · rw [hθ, show (2 : ℂ) * Real.pi * Complex.I * D.conformalWeight x =
      (2 * Real.pi * D.conformalWeight x : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · simp only [hθ', ← hε']
    rw [ε.sum_comp fun x => FurtherProofs.LevelVacua.twist C D.level x.1 *
      (projectorTrace C D.level x.1 : ℂ)]
    exact FurtherProofs.LevelVacua.norm_sum_twist_mul_projectorTrace_sq hC D.level

end LevelVacua

namespace FurtherProofs.VerlindeRow

open _root_.LevelVacua

/-- **The number of vacua** with one insertion of the vacuum. -/
theorem finrank_conformalBlocks_vacuum {I : Type} [Fintype I] [DecidableEq I] {g : Type} [LieRing g]
    [LieAlgebra ℂ g] [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g] (A : AffineDatum I g)
    {C : CartanDatum I} (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (hA : ∀ i j, A.gen.A i j = C.cartan j i) (hm : A.comark = C.comark) {K : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V] {ρ : A.LevelModule (K : ℂ) V} {v : V} (h : A.IsIntegrable ρ 0 v)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    [ConnectedSpace S] {γ : ℕ} (hS : Surface.IsOfType S γ 0 0) (P : InsertionData S Unit) :
    Module.Finite ℂ (conformalBlocks P fun _ => ρ) ∧
      (finrank ℂ (conformalBlocks P fun _ => ρ) : ℂ) = Verlinde.number C K γ := by
  obtain ⟨C', m, hCC, hC'⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  have hcm : A.comark = C'.comark := hm.trans <| funext fun i => by
    simp only [CartanDatum.comark, hCC.corootPairing_eq, hCC.highestRoot_eq]
  let D := A.levelData K fun i => by
    rw [hcm]
    exact C'.comark_pos (hC'.1.exists_isGreatest_roots hC'.2.1) i
  obtain ⟨hfin, hrank⟩ := finrank_conformalBlocks_levelData (D := D) hC'
    (fun i j => by rw [hCC.cartan_eq]; exact hA i j) hcm hS P
  have hone := A.isIntegrable_integrableVector K ⟨0, by simp⟩
  have h0 : (fun i => (((0 : I → ℕ) i : ℕ) : ℂ)) = 0 := funext fun _ => Nat.cast_zero
  obtain ⟨F, -, hF⟩ := h.exists_equiv (h0 ▸ hone)
  obtain ⟨E⟩ : Nonempty ((conformalBlocks P fun _ => D.rep LabelSet.one) ≃ₗ[ℂ]
    conformalBlocks P fun _ => ρ) := nonempty_conformalBlocks_equiv P (fun _ => F) fun _ => hF
  exact ⟨Module.Finite.equiv E, by rw [← E.finrank_eq, hrank]; exact hCC.number_eq K γ⟩

end FurtherProofs.VerlindeRow
