/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LevelClasses
import Canon.Lemmas.KTheory.FHT.SplitClass
import Canon.Lemmas.KTheory.FHT.TorusCharacter
import Canon.Lemmas.KTheory.FHT.TorusWeight
import Canon.Lemmas.KTheory.FHT.TubeProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The Pontryagin ring from the push-forwards of representations

Let an isomorphism of the cokernel of the complex of the alcove with the twisted group take, up to
a sign, the class `e^ρ f` of an invariant `f` to the push-forward from the identity of the
representations with character `f` on the torus.  If Pontryagin products are additive, unique and
take two such push-forwards to that of the tensor product, then the twisted group with the
Pontryagin product is the Verlinde ring, and the class of a weight is its push-forward.

## Main results

* `KTheory.ConjugationTwisting.exists_ringEquiv_of_pushforward`: the conclusion of the theorem.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {r : ℕ}
  {N : Fin r → ℕ} {C : ∀ j, CartanDatum (Fin (N j))} {e : (Σ j, Fin (N j)) ≃ ↥b.support}
  {k : Fin r → ℕ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] {P : Type} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **The theorem from the push-forwards of representations.**  Here `a` parametrises the
maximal torus, a representation has character `f` when its trace at `a y` is the value of `f`,
and `Θ` is the isomorphism with the cokernel of the complex of the alcove. -/
theorem exists_ringEquiv_of_pushforward {d : ℕ} {μ : MultiplicationIso τ} {S : SpinOrientation G d}
    (hC : ∀ j, (C j).IsSimple) {a : ((Σ j, Fin (N j)) → ℝ) → G}
    (Θ : (((∀ j, Fin (N j) → ℤ) →₀ ℤ) ⧸ relations (invariants C (shiftedLevelInt C k))) ≃+
      τ.TwistedKDegree d)
    {ε : ℤ} (hε : ε * ε = 1)
    (pushforward_iff : ∀ (m : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ)
      (f : AddMonoidAlgebra ℤ (∀ j, Fin (N j) → ℤ)), Continuous V → IsInvariant C f →
      (∀ y, (V (a y)).trace = AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f) →
      ∀ w, IsPushforwardOfSplitClass τ S V w ↔ w = ε • Θ (Submodule.Quotient.mk (rhoShift C f)))
    (product_tensor : ∀ (m m' : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ)
      (W : G →* Matrix (Fin m') (Fin m') ℂ) (U : G →* Matrix (Fin (m * m')) (Fin (m * m')) ℂ),
      Continuous V → Continuous W →
      (∀ g, U g = (Matrix.kroneckerMap (· * ·) (V g) (W g)).reindex finProdFinEquiv
        finProdFinEquiv) →
      ∀ u v w, IsPushforwardOfSplitClass τ S V u → IsPushforwardOfSplitClass τ S W v →
        IsPushforwardOfSplitClass τ S U w → IsTubeProduct τ μ S u v w)
    (zero_left : ∀ v, IsTubeProduct τ μ S 0 v 0)
    (zero_right : ∀ u, IsTubeProduct τ μ S u 0 0)
    (add_left : ∀ {u u' v w w'}, IsTubeProduct τ μ S u v w →
      IsTubeProduct τ μ S u' v w' → IsTubeProduct τ μ S (u + u') v (w + w'))
    (add_right : ∀ {u v v' w w'}, IsTubeProduct τ μ S u v w →
      IsTubeProduct τ μ S u v' w' → IsTubeProduct τ μ S u (v + v') (w + w'))
    (neg_left : ∀ {u v w}, IsTubeProduct τ μ S u v w →
      IsTubeProduct τ μ S (-u) v (-w))
    (neg_right : ∀ {u v w}, IsTubeProduct τ μ S u v w →
      IsTubeProduct τ μ S u (-v) (-w))
    (unique : ∀ {u v w w'}, IsTubeProduct τ μ S u v w →
      IsTubeProduct τ μ S u v w' → w = w')
    (character_exists : ∀ x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)},
      ∃ (m : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ), Continuous V ∧
        ∀ y, (V (a y)).trace =
          AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) (tupleCharacter C fun j => (x j).1))
    (character_highest : ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) (m : ℕ)
      (V : G →* Matrix (Fin m) (Fin m) ℂ)
      (V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ)
      (lam : Dual ℂ H),
      (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) →
      (∀ (g : G) (h : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
        (h : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) → V' h = V g) →
      IsHighestWeightRepresentation H b φ V' lam →
      ∀ y, (V (a y)).trace =
        AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) (tupleCharacter C fun j => (x j).1)) :
    (∀ u v : τ.TwistedKDegree d, ∃! w, IsTubeProduct τ μ S u v w) ∧
      ∃ Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree d,
        (∀ u v, IsTubeProduct τ μ S (Φ u) (Φ v) (Φ (u * v))) ∧
        ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) (m : ℕ)
          (V : G →* Matrix (Fin m) (Fin m) ℂ)
          (V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ)
          (lam : Dual ℂ H),
          (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) →
          (∀ (g : G) (h : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
            (h : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) → V' h = V g) →
          IsHighestWeightRepresentation H b φ V' lam →
          ∀ y, IsPushforwardOfSplitClass τ S V y ↔ y = Φ (Verlinde.levelClass C k x) := by
  obtain ⟨Φ, -, hΦ⟩ := Verlinde.exists_addEquiv_of_quotient hC Θ hε
  -- the class of a weight is the push-forward of any representation with its character
  have hclass : ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) (m : ℕ)
      (V : G →* Matrix (Fin m) (Fin m) ℂ), Continuous V →
      (∀ y, (V (a y)).trace =
        AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) (tupleCharacter C fun j => (x j).1)) →
      ∀ w, IsPushforwardOfSplitClass τ S V w ↔ w = Φ (Verlinde.levelClass C k x) := by
    intro x m V hV htr w
    rw [pushforward_iff m V _ hV (isInvariant_tupleCharacter _) htr w,
      hΦ _ (isInvariant_tupleCharacter _) (Verlinde.levelClass C k x)
        fun σ => (productEval_tupleCharacter _ σ).symm]
  have hgen : ∀ x x', IsTubeProduct τ μ S (Φ (Verlinde.levelClass C k x))
      (Φ (Verlinde.levelClass C k x'))
      (Φ (Verlinde.levelClass C k x * Verlinde.levelClass C k x')) := by
    intro x x'
    obtain ⟨m, V, hV, htV⟩ := character_exists x
    obtain ⟨m', W, hW, htW⟩ := character_exists x'
    let T : G → Matrix (Fin (m * m')) (Fin (m * m')) ℂ := fun g =>
      (Matrix.kroneckerMap (· * ·) (V g) (W g)).reindex finProdFinEquiv finProdFinEquiv
    let U : G →* Matrix (Fin (m * m')) (Fin (m * m')) ℂ :=
      { toFun := T
        map_one' := by
          simp only [T, map_one, Matrix.one_kronecker_one, Matrix.reindex_apply,
            Matrix.submatrix_one_equiv]
        map_mul' := fun g g' => by
          simp only [T, map_mul, Matrix.mul_kronecker_mul, Matrix.reindex_apply,
            Matrix.submatrix_mul_equiv] }
    have hU : Continuous U :=
      continuous_pi fun i => continuous_pi fun i' =>
        ((hV.matrix_elem _ _).mul (hW.matrix_elem _ _) :
          Continuous fun g => V g (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i').1 *
            W g (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i').2)
    refine product_tensor m m' V W U hV hW (fun _ => rfl) _ _ _
      ((hclass x m V hV htV _).2 rfl) ((hclass x' m' W hW htW _).2 rfl) ?_
    refine (pushforward_iff _ U
      (tupleCharacter C (fun j => (x j).1) * tupleCharacter C fun j => (x' j).1) hU (fun w => by
        rw [map_mul, isInvariant_tupleCharacter _ w, isInvariant_tupleCharacter _ w])
      (fun y => ?_) _).2 ?_
    · rw [map_mul, ← htV, ← htW]
      refine Eq.trans ?_ (Matrix.trace_kronecker (V (a y)) (W (a y)))
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
    · refine hΦ _ (fun w => by
        rw [map_mul, isInvariant_tupleCharacter _ w, isInvariant_tupleCharacter _ w]) _ fun σ => ?_
      rw [map_mul, productEval_tupleCharacter, productEval_tupleCharacter]
      rfl
  have hmul : ∀ u v, IsTubeProduct τ μ S (Φ u) (Φ v) (Φ (u * v)) := fun u v =>
    Verlinde.forall_mul_of_levelClass hC Φ.toAddMonoidHom (IsTubeProduct τ μ S) zero_left
      zero_right (fun h h' => add_left h h') (fun h h' => add_right h h') (fun h => neg_left h)
      (fun h => neg_right h) hgen u v
  refine ⟨fun u v => ?_, Φ, hmul, fun x m V V' lam hlam hVV hV' => ?_⟩
  · obtain ⟨u, rfl⟩ := Φ.surjective u
    obtain ⟨v, rfl⟩ := Φ.surjective v
    exact ⟨_, hmul u v, fun w hw => unique hw (hmul u v)⟩
  · refine hclass x m V ?_ (character_highest x m V V' lam hlam hVV hV')
    have hcont : Continuous fun g : G =>
        (⟨((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ), Submonoid.mem_map.2 ⟨g, g.2, rfl⟩⟩ :
          G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) := by
      fun_prop
    exact (hV'.continuous.comp hcont).congr fun g => hVV g _ rfl

end KTheory.ConjugationTwisting
