/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Spinors.SpinOrientation
import Canon.Lemmas.FurtherProofs.PushForward.PowerPush
import Canon.Lemmas.FurtherProofs.PushForward.PowerSpan
import Canon.Lemmas.FurtherProofs.PushForward.PowerUnit
import Canon.Lemmas.FurtherProofs.PushForward.Ranks
import Canon.Lemmas.FurtherProofs.PushForward.RingValues
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.InfiniteFibre
import Canon.Lemmas.FurtherProofs.PushForward.UnitClass

/-!
# Twisted classes of circles as tensors over the Verlinde ring

Let `G` be a simply connected compact group with simple Lie algebra, with a twisting of level
`h + h^∨`.  The twisted group of the flat connections on `k` circles is the `k`-th tensor power of
the Verlinde ring of level `h`.

## Main results

* `FurtherProofs.PushForward.exists_powers`: the isomorphisms, with the values of classes.
-/

noncomputable section

open Topology LieAlgebra.IsKilling QuantumGroup Module
open scoped Matrix.Norms.L2Operator TensorProduct

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle PushPull

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section tensor

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ} {T : PowerSystem τ d}

set_option maxHeartbeats 1000000 in
/-- The values of tensors are those of characters, if this holds for the classes of one circle. -/
private theorem exists_repAct_tensor {Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) →ₗ[ℤ] T.CirclesK k}
    (hΨ : ∀ k x z, T.IsPowerClass k x z ↔ z = Ψ k (PiTensorProduct.tprod ℤ x))
    {x₁ : τ.TwistedKDegree d} (h₁ : ∀ x : τ.TwistedKDegree d, ∃ r, x.val = repAct r x₁.val)
    {W : Type*} {f : W → τ.TwistedKDegree d →+ ℂ} {t : W → G}
    (hf : ∀ (x : τ.TwistedKDegree d) r, x.val = repAct r x₁.val →
      ∀ w, f w x = equivariantK0.character (t w) r) {k : ℕ} (w : ⨂[ℤ]^k (τ.TwistedKDegree d)) :
    ∃ r, (Ψ k w).val = repAct r (Ψ k (PiTensorProduct.tprod ℤ fun _ => x₁)).val ∧
      ∀ σ, tensorValue f σ w = equivariantK0.character (fun i => t (σ i)) r := by
  have h (x : Fin k → τ.TwistedKDegree d) :
      ∃ r', (Ψ k (PiTensorProduct.tprod ℤ x)).val =
        repAct r' (Ψ k (PiTensorProduct.tprod ℤ fun _ => x₁)).val ∧
      ∀ σ : Fin k → W, ∏ i, f (σ i) (x i) = equivariantK0.character (fun i => t (σ i)) r' := by
    choose r hr using fun i => h₁ (x i)
    have hz := (hΨ k x (Ψ k (PiTensorProduct.tprod ℤ x))).2 rfl
    have hE := (hΨ k (fun _ => x₁) (Ψ k (PiTensorProduct.tprod ℤ fun _ => x₁))).2 rfl
    obtain ⟨r', hr', hv⟩ := exists_repAct_power T hr hz hE
    exact ⟨r', hr', fun σ =>
      (Finset.prod_congr rfl fun i _ => hf (x i) (r i) (hr i) (σ i)).trans (hv _).symm⟩
  exact exists_character_of_tprod f
    ((T.twisting k).twistedK.subtype.comp (Ψ k).toAddMonoidHom) (repAct.flip _)
    (fun σ => equivariantK0.character fun i => t (σ i)) h w

end tensor

set_option maxHeartbeats 2000000 in
/-- **The twisted classes of circles are the tensors over the Verlinde ring.**  Every class of `k`
circles is a multiple `r E` of one class `E`, the push-forward of a Thom class from the trivial
connection, and its values are those of the character of `r`, up to a sign. -/
theorem exists_powers {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ) (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : IsOpenEmbedding (unitTube G (finrank ℂ L) ε₀).1)
    (hε : ∀ k, IsOpenEmbedding (circlesTube G (finrank ℂ L) ε₀ k).1)
    (S : ∀ k, SpinorModule (Fin k → G) (Fin k → ThomSpace G (finrank ℂ L)) powerForm) :
    ∃ η : ℕ → ℤˣ, ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
      [LieModule.IsTriangularizable ℂ H L] (b : (rootSystem H).Base) (N : ℕ)
      (C : CartanDatum (Fin N)) (e : (Σ _ : Unit, Fin N) ≃ ↥b.support),
      IsFactorDecomposition H b (fun _ => C) e →
      (∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
        Gauge.lieAlgebra (matrixSubmonoid G)) →
    ∀ (h : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [Nontrivial K] (P : Type) [TopologicalSpace P] [MulAction G P]
      (τ : CompactOperatorBundle G (Conjugation G) K P),
      HasLevel φ H (fun _ => C) e τ (fun _ => (h : ℤ) + C.dualCoxeterNumber) →
    ∀ (T : PowerSystem τ (finrank ℂ L)) (t : Point C h → G),
      (∀ w, IsLevelPoint φ H (fun _ => C) e (fun _ => h) (fun _ => w.1) (t w)) →
      ∃ (Φ : Verlinde.ring C h ≃+ τ.TwistedKDegree (finrank ℂ L))
        (Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree (finrank ℂ L))) ≃+ T.CirclesK k)
        (E : ∀ k, T.CirclesK k),
        (∀ k x z, T.IsPowerClass k x z ↔ z = Ψ k (PiTensorProduct.tprod ℤ x)) ∧
        (∀ k, (T.twisting k).IsStablePush (hε k) (S k).thomClass (E k).val) ∧
        (∀ k w, ∃ r, (Ψ k w).val = repAct r (E k).val) ∧
        ∀ k w r, (Ψ k w).val = repAct r (E k).val → ∀ σ : Fin k → Point C h,
          tensorValue (fun x => (ringValue C h x).comp Φ.symm.toAddMonoidHom) σ w =
            (η k : ℤ) * equivariantK0.character (fun i => t (σ i)) r := by
  have := hG.simplyConnectedSpace
  have S₁ : SpinOrientation G (finrank ℂ L) := (Spinors.nonempty_spinOrientation hG).some
  have hη := exists_powerPush hG S₁.lie S hε₁ hε
  obtain ⟨η, hη⟩ := hη
  refine ⟨η, fun H _ _ b N C e hC hint h K _ _ _ _ P _ _ τ hτ T t ht => ?_⟩
  have hA : IsAdaptedDecomposition G φ H b (fun _ => C) e := ⟨hC, fun x => hint _ (e x).2⟩
  have hK := hτ.not_finiteDimensional (j := ()) (hC.isFiniteType ()) (hC.isIndecomposable ())
    (hC.isIndecomposable ()).1.some (by simp only [CartanDatum.dualCoxeterNumber]; omega)
  have hu := exists_unitRing_addEquiv C h
  have hx₁ := exists_unitClass (k := fun _ : Unit => h) hA hG hτ hK S₁ hε₀ hε₁
  have hΨ := exists_powerMap T
  obtain ⟨u, hu⟩ := hu
  obtain ⟨Φ, x₁, hx₁, hgen, hval⟩ := hx₁
  obtain ⟨Ψ, hΨ⟩ := hΨ
  let F k := Ψ k (PiTensorProduct.tprod ℤ fun _ => x₁)
  have hE k := hη T x₁ hx₁ k (F k) ((hΨ k _ _).2 rfl)
  have h7 k := exists_repAct_eq hG hA hτ hK T (hε k) (S k) (E := (η k : ℤ) • F k) (hE k)
  have hsmul k (r : equivariantK0 (1 : (Fin k → G) →* (ℂ →ₐ[ℂ] ℂ))) :
      repAct r ((η k : ℤ) • F k : T.CirclesK k).val = repAct ((η k : ℤ) • r) (F k).val :=
    ((repAct r).map_zsmul _ _).trans (DFunLike.congr_fun (repAct.map_zsmul _ r).symm _)
  have hb k := bijective_of_surjective (hC.isFiniteType ()) (hC.isIndecomposable ()) (u.trans Φ)
    (h7 k).1.some (Ψ k) (surjective_powerMap hΨ
      (fun k x => ((h7 k).2.1 x).elim fun r hr => ⟨_, hr.trans (hsmul k r)⟩) k)
  refine ⟨u.trans Φ, fun k => .ofBijective (Ψ k).toAddMonoidHom (hb k), fun k => (η k : ℤ) • F k,
    hΨ, hE, fun k w => (h7 k).2.1 _, fun k w r₀ hr₀ σ => ?_⟩
  have hw := exists_repAct_tensor hΨ hgen (t := t)
    (f := fun x => (ringValue C h x).comp (u.trans Φ).symm.toAddMonoidHom) (fun x r hr w =>
      ((hu _ _).trans (congrFun (congrArg Subtype.val (u.apply_symm_apply _)) _)).trans
        (hval x r hr (fun _ => w) _ (ht w))) w
  obtain ⟨r, hr, hv⟩ := hw
  have hr' := exists_eq_units_smul (η k) r
  obtain ⟨r', rfl⟩ := hr'
  have h0 : repAct (r₀ - r') ((η k : ℤ) • F k : T.CirclesK k).val = 0 := by
    rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero]
    exact hr₀.symm.trans (hr.trans (hsmul k r').symm)
  have h1 := (h7 k).2.2 _ h0 σ (fun i => t (σ i)) fun i => ht (σ i)
  rw [map_sub, sub_eq_zero] at h1
  exact (hv σ).trans (((equivariantK0.character _).map_zsmul _ _).trans
    ((zsmul_eq_mul _ _).trans (congrArg _ h1.symm)))

end FurtherProofs.PushForward
