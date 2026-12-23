/-
Base change of the quantised algebra of a quiver along points of the classical locus.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Centre
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Induction
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopLarge
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.MatrixFibres
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.Fibre

/-!
# Base change along points of the classical locus

At a primitive root of unity of odd order `ℓ` the quantised algebra of a quiver is free over the
coordinate ring of the classical locus, with a basis of sorted monomials.  So it has a base change
along every point with values in a commutative ring.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_isFibre`: base changes exist.
* `FurtherProofs.QuiverAzumaya.IsFibre.exists_algHom`: their universal property.
* `FurtherProofs.QuiverAzumaya.IsFibre.exists_map`: the base change along a quotient of the ring
  of values is the quotient by the image of the kernel.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius FurtherTheory.QuiverAzumaya
open scoped TensorProduct

namespace FurtherProofs.QuiverAzumaya

variable {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₁] [LinearOrder P.I₁]
  {d : P.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- The values of the Frobenius embedding commute with all elements. -/
theorem frobeniusEmbedding_mul_comm (z : FramedCoordinateRing ℂ P d)
    (a : DetLocalizedQuantumQuiverAlgebra q P d) :
    frobeniusEmbedding P d hℓ hℓ1 hq z * a = a * frobeniusEmbedding P d hℓ hℓ1 hq z :=
  (Subalgebra.mem_center_iff.1 (frobeniusEmbedding_mem_center P d hℓ hℓ1 hq z) a).symm

set_option backward.isDefEq.respectTransparency false in
/-- Every point of the classical locus has a base change. -/
theorem exists_isFibre [Fintype P.I₀] {T : Type} [CommRing T] [Algebra ℂ T]
    (y : FramedCoordinateRing ℂ P d →ₐ[ℂ] T) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B) (_ : Algebra T B)
      (j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B), IsFibre hℓ hℓ1 hq y j := by
  let R := FramedCoordinateRing ℂ P d
  let A := DetLocalizedQuantumQuiverAlgebra q P d
  let Fr := frobeniusEmbedding P d hℓ hℓ1 hq
  have hc : ∀ (z : R) (a : A), Fr z * a = a * Fr z := frobeniusEmbedding_mul_comm hℓ hℓ1 hq
  have H : HasMatrixFibres hℓ hℓ1 hq hc := hasMatrixFibres_of_hasLargeModules hℓ hℓ1 hq hc
    (hasLargeModules_of_hasLargeLoops hℓ hℓ1 hq
      (fun N => hasLargeLoops hℓ hℓ1 hq (hasLargeEdges_of_isPrimitiveRoot hℓ hℓ1 hq N N)) P d)
  let := Fr.toRingHom.toAlgebra' hc
  let := y.toRingHom.toAlgebra
  have : IsScalarTower ℂ R A := .of_algebraMap_eq fun c => (Fr.commutes c).symm
  have : IsScalarTower ℂ R T := .of_algebraMap_eq fun c => (y.commutes c).symm
  let b := (Module.Basis.mk H.linearIndependent_monomial
    (span_monomial_frobenius hℓ hℓ1 hq hc).ge).baseChange T
  have hb : ∀ m, b m = 1 ⊗ₜ monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d)
      fun e => (m e : ℕ) := fun m => by
    rw [Module.Basis.baseChange_apply, Module.Basis.mk_apply]
  let j : A →ₐ[R] T ⊗[R] A := Algebra.TensorProduct.includeRight
  exact ⟨T ⊗[R] A, inferInstance, inferInstance, inferInstance, j.restrictScalars ℂ, j.commutes,
    (funext hb : ⇑b = _) ▸ b.linearIndependent, (funext hb : ⇑b = _) ▸ b.span_eq⟩

/-- Every element is a combination of sorted monomials with central coefficients. -/
theorem exists_eq_sum_monomial (a : DetLocalizedQuantumQuiverAlgebra q P d) :
    ∃ z : (P.Entry d → Fin ℓ) → FramedCoordinateRing ℂ P d,
      a = ∑ m, frobeniusEmbedding P d hℓ hℓ1 hq (z m) *
        monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e => (m e : ℕ) := by
  have hc := frobeniusEmbedding_mul_comm (P := P) (d := d) hℓ hℓ1 hq
  let := (frobeniusEmbedding P d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  have ha : a ∈ (⊤ : Submodule (FramedCoordinateRing ℂ P d) _) := Submodule.mem_top
  rw [← span_monomial_frobenius hℓ hℓ1 hq hc, Submodule.mem_span_range_iff_exists_fun] at ha
  obtain ⟨z, hz⟩ := ha
  exact ⟨z, hz.symm⟩

variable {hℓ hℓ1 hq} {T B : Type} [CommRing T] [Algebra ℂ T] [Ring B] [Algebra ℂ B] [Algebra T B]
  {y : FramedCoordinateRing ℂ P d →ₐ[ℂ] T} {j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B}

/-- Complex numbers act on a base change through the ring of values. -/
theorem IsFibre.algebraMap_algebraMap (h : IsFibre hℓ hℓ1 hq y j) (c : ℂ) :
    algebraMap T B (algebraMap ℂ T c) = algebraMap ℂ B c := by
  rw [← y.commutes, ← h.frobenius, AlgHom.commutes, AlgHom.commutes]

/-- **The universal property of a base change**: a homomorphism to an algebra over `T'` whose values
at the Frobenius embedding come from a homomorphism `g` of `T` to `T'` factors through the base
change. -/
theorem IsFibre.exists_algHom (h : IsFibre hℓ hℓ1 hq y j) {T' B' : Type} [CommRing T']
    [Algebra ℂ T'] [Ring B'] [Algebra ℂ B'] [Algebra T' B'] (g : T →ₐ[ℂ] T')
    {j' : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B'}
    (hj' : ∀ z, j' (frobeniusEmbedding P d hℓ hℓ1 hq z) = algebraMap T' B' (g (y z))) :
    ∃ π : B →ₐ[ℂ] B', (∀ a, π (j a) = j' a) ∧
      ∀ r, π (algebraMap T B r) = algebraMap T' B' (g r) := by
  let b := Module.Basis.mk h.linearIndependent h.span.ge
  let b' := fun m : P.Entry d → Fin ℓ =>
    j' (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e => (m e : ℕ))
  have hb : ∀ m, b m = j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d)
      fun e => (m e : ℕ)) := Module.Basis.mk_apply _ _
  let f : B →+ B' :=
    { toFun := fun x => ∑ m, g (b.repr x m) • b' m
      map_zero' := by simp
      map_add' := fun x x' => by simp [add_smul, Finset.sum_add_distrib] }
  have hf : ∀ r a, f (algebraMap T B r * j a) = algebraMap T' B' (g r) * j' a := fun r a => by
    obtain ⟨z, hz⟩ := exists_eq_sum_monomial hℓ hℓ1 hq a
    have e : algebraMap T B r * j a = ∑ m, (r * y (z m)) • b m := by
      rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, h.frobenius, hb, Algebra.smul_def, map_mul, mul_assoc]
    have e' : algebraMap T' B' (g r) * j' a = ∑ m, g (r * y (z m)) • b' m := by
      rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, hj', Algebra.smul_def, map_mul, map_mul, mul_assoc]
    rw [e, e']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [b.repr_sum_self]
  have hj : ∀ a, f (j a) = j' a := fun a => by simpa using hf 1 a
  have hT : ∀ r, f (algebraMap T B r) = algebraMap T' B' (g r) := fun r => by simpa using hf r 1
  have ind : ∀ p : B → Prop, p 0 → (∀ x x', p x → p x' → p (x + x')) →
      (∀ r a, p (algebraMap T B r * j a)) → ∀ x, p x := fun p h0 ha hp x => by
    rw [← b.sum_repr x]
    refine Finset.sum_induction _ p ha h0 fun m _ => ?_
    rw [hb, Algebra.smul_def]
    exact hp _ _
  have hmul : ∀ x x', f (x * x') = f x * f x' := fun x x' => by
    refine ind (fun x => f (x * x') = f x * f x') (by simp)
      (fun _ _ h h' => by rw [add_mul, map_add, h, h', map_add, add_mul]) (fun r a => ?_) x
    refine ind (fun x' => f (algebraMap T B r * j a * x') = f (algebraMap T B r * j a) * f x')
      (by simp) (fun _ _ h h' => by rw [mul_add, map_add, h, h', map_add, mul_add])
      (fun r' a' => ?_) x'
    rw [(Algebra.commute_algebraMap_right r' (j a)).mul_mul_mul_comm, ← map_mul, ← map_mul, hf, hf,
      hf, (Algebra.commute_algebraMap_right (g r') (j' a)).mul_mul_mul_comm, map_mul, map_mul,
      map_mul]
  exact ⟨{ f with
    map_one' := by simpa using hT 1
    map_mul' := hmul
    commutes' := fun c => by
      rw [← j.commutes c, ← j'.commutes c]
      exact hj _ }, hj, hT⟩

/-- **Base changes along quotients**: for a surjective homomorphism `g` of the rings of values, the
base change along `g ∘ y` is the quotient of the base change along `y` by the image of the kernel
of `g`. -/
theorem IsFibre.exists_map (h : IsFibre hℓ hℓ1 hq y j) {T' B' : Type} [CommRing T'] [Algebra ℂ T']
    [Ring B'] [Algebra ℂ B'] [Algebra T' B'] {y' : FramedCoordinateRing ℂ P d →ₐ[ℂ] T'}
    {j' : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B'} (h' : IsFibre hℓ hℓ1 hq y' j')
    (g : T →ₐ[ℂ] T') (hg : g.comp y = y') (hgs : Function.Surjective g) :
    ∃ π : B →ₐ[ℂ] B', (∀ a, π (j a) = j' a) ∧
      (∀ r, π (algebraMap T B r) = algebraMap T' B' (g r)) ∧ Function.Surjective π ∧
        ∀ b, π b = 0 ↔ b ∈ Submodule.span B (algebraMap T B '' {r | g r = 0}) := by
  obtain ⟨π, hj, hT⟩ := h.exists_algHom g fun z =>
    (h'.frobenius z).trans (congrArg (algebraMap T' B') (DFunLike.congr_fun hg z).symm)
  let b := Module.Basis.mk h.linearIndependent h.span.ge
  let b' := Module.Basis.mk h'.linearIndependent h'.span.ge
  have hb : ∀ (r : (P.Entry d → Fin ℓ) → T), π (∑ m, r m • b m) = ∑ m, g (r m) • b' m := fun r => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def, map_mul, hT, Module.Basis.mk_apply, hj, Algebra.smul_def,
      Module.Basis.mk_apply]
  refine ⟨π, hj, hT, fun x' => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · choose r hr using fun m => hgs (b'.repr x' m)
    exact ⟨∑ m, r m • b m, by simp only [hb, hr, b'.sum_repr]⟩
  · rw [← b.sum_repr x, hb] at hx
    have h0 := Fintype.linearIndependent_iff.1 b'.linearIndependent _ hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [Algebra.smul_def, Algebra.commutes]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h0 m, rfl⟩)
  · have hle : Submodule.span B (algebraMap T B '' {r | g r = 0}) ≤ RingHom.ker π := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, hr, rfl⟩
      exact (hT r).trans (by rw [show g r = 0 from hr, map_zero])
    exact hle hx

end FurtherProofs.QuiverAzumaya
