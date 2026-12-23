/-
The scheme of framed representations is smooth where there are no automorphisms.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.CoordinateRing
import Canon.Lemmas.FockGoncharov.ModuliStack.SurfaceWord
import Canon.Lemmas.RingTheory.SmoothDerivation
import Canon.Lemmas.RingTheory.SmoothReduced

/-!
# Smooth points of the scheme of framed representations

-/

open Matrix MvPolynomial DualNumber TrivSqZeroExt
open scoped MatrixGroups commutatorElement

noncomputable section

namespace FockGoncharov

variable {m g n : ℕ}

instance : Algebra.Smooth ℚ (GenericRing m g n) :=
  have : Algebra.Smooth ℚ (MvPolynomial (MatrixVar m g n) ℚ) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth (MvPolynomial (MatrixVar m g n) ℚ) (GenericRing m g n) :=
    .of_isLocalization_Away (variableDet m g n)
  .comp ℚ (MvPolynomial (MatrixVar m g n) ℚ) _

section Derivation

variable {k P K : Type*} [CommRing k] [CommRing P] [Algebra k P] [Field K] [Algebra k K]
  [Algebra P K]
  [IsScalarTower k P K]

/-- A derivation gives a homomorphism from matrices to dual numbers over matrices. -/
def derivationHom (D : Derivation k P K) :
    Matrix (Fin m) (Fin m) P →+* (Matrix (Fin m) (Fin m) K)[ε] where
  toFun A := inl (A.map (algebraMap P K)) + inr (A.map D)
  map_one' := by
    ext i j <;> simp [one_apply, apply_ite D]
  map_zero' := by
    ext i j <;> simp
  map_add' A B := by
    ext i j <;> simp
  map_mul' A B := by
    ext i j
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply, Finset.sum_add_distrib, Algebra.smul_def, mul_comm]

end Derivation

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra (GenericRing m g n) K]

/-- There are derivations with given values at the entries of the generic matrices. -/
theorem exists_derivation_eq (v : MatrixIndex g n → Matrix (Fin m) (Fin m) K) :
    ∃ D : Derivation ℚ (GenericRing m g n) K, D (genericUnit m g n).1 = 0 ∧
      ∀ j, (genericMatrix j).1.map D = v j := by
  let _ : Algebra (MvPolynomial (MatrixVar m g n) ℚ) K :=
    ((algebraMap (GenericRing m g n) K).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower (MvPolynomial (MatrixVar m g n) ℚ) (GenericRing m g n) K :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ (MvPolynomial (MatrixVar m g n) ℚ) K :=
    .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.FormallyEtale (MvPolynomial (MatrixVar m g n) ℚ) (GenericRing m g n) :=
    .of_isLocalization (.powers (variableDet m g n))
  obtain ⟨D, hD⟩ := Algebra.exists_derivation_localization (Q := GenericRing m g n)
    (mkDerivation ℚ fun x : MatrixVar m g n => x.elim (0 : K) fun x => v x.1 x.2.1 x.2.2)
  refine ⟨D, (hD _).trans (mkDerivation_X ℚ _ _), fun j => ?_⟩
  ext p q
  exact (hD _).trans (mkDerivation_X ℚ _ _)

/-- orthogonal -/
theorem isOrthogonal_of_forall_derivation [IsScalarTower ℚ (GenericRing m g n) K]
    {y : FramedMatrices m g n K}
    (hy : ∀ j, GeneralLinearGroup.map (algebraMap (GenericRing m g n) K) (genericMatrix j) =
      Sum.elim y.a (Sum.elim y.b (Sum.elim y.h y.t)) j)
    {ξ : (Fin m × Fin m) ⊕ (Fin n × {p : Fin m × Fin m // p.2 < p.1}) → K}
    (hξ : ∀ D : Derivation ℚ (GenericRing m g n) K, ∑ i, ξ i * D (framedRelation m g n i) = 0) :
    IsOrthogonal y.a y.b y.h y.t (of fun p q => ξ (.inl (q, p))) := by
  intro a' b' h' t' ha hb hh ht ht'
  obtain ⟨D, hDc, hD⟩ := exists_derivation_eq (m := m) (g := g) (n := n)
    (Sum.elim (fun i => (a' i).1.snd) (Sum.elim (fun i => (b' i).1.snd)
      (Sum.elim (fun i => (h' i).1.snd) fun i => (t' i).1.snd)))
  have key (j : MatrixIndex g n) {u' : (Matrix (Fin m) (Fin m) K)[ε]ˣ}
      (h1 : IsLift u' (Sum.elim y.a (Sum.elim y.b (Sum.elim y.h y.t)) j))
      (h2 : (genericMatrix j).1.map D = u'.1.snd) :
      Units.map (derivationHom D).toMonoidHom (genericMatrix j) = u' := by
    refine Units.ext (TrivSqZeroExt.ext ?_ ?_)
    · refine Eq.trans ?_ h1.symm
      rw [← hy]
      simp [derivationHom]
    · rw [← h2]
      simp [derivationHom]
  have hw : (surfaceWord a' b' fun k => h' k * t' k * (h' k)⁻¹) =
      Units.map (derivationHom D).toMonoidHom (genericWord m g n) := by
    rw [genericWord, map_surfaceWord]
    congr 1
    · exact funext fun i => (key (.inl i) (ha i) (hD _)).symm
    · exact funext fun i => (key (.inr (.inl i)) (hb i) (hD _)).symm
    · funext k
      rw [map_mul, map_mul, map_inv, key (.inr (.inr (.inl k))) (hh k) (hD _),
        key (.inr (.inr (.inr k))) (ht k) (hD _)]
  have hs : (surfaceWord a' b' fun k => h' k * t' k * (h' k)⁻¹).1.snd =
      (genericWord m g n).1.map D := by
    rw [hw]
    simp [derivationHom]
  have h1 (p q : Fin m) : D (framedRelation m g n (.inl (p, q))) = D (genericWord m g n p q) := by
    refine (map_sub D _ _).trans ((congrArg _ ?_).trans (sub_zero _))
    simp [diagonal_apply, apply_ite D, hDc]
  have h2 (x : Fin n × {p : Fin m × Fin m // p.2 < p.1}) :
      D (framedRelation m g n (.inr x)) = 0 :=
    congr($(hD (.inr (.inr (.inr x.1)))) x.2.1.1 x.2.1.2).trans (ht' x.1 x.2.2)
  have h3 := hξ D
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm] at h3
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero] at h3
  rw [hs, Matrix.trace]
  simpa [Matrix.mul_apply] using h3

namespace FramedMatrices

omit [Algebra ℚ K] [Algebra (GenericRing m g n) K] in
/-- The matrices `y` have **no automorphisms**: an invertible matrix that commutes with those of the
loops and keeps the flags is scalar. -/
def IsRigid (y : FramedMatrices m g n K) : Prop :=
  ∀ x : GL (Fin m) K, (∀ i, Commute x (y.a i)) → (∀ i, Commute x (y.b i)) →
    (∀ k, Commute x (y.h k * y.t k * (y.h k)⁻¹)) →
    (∀ k, ((y.h k)⁻¹ * x * y.h k).1.BlockTriangular id) → ∃ c : K, x.1 = c • 1

omit [Algebra ℚ K] [Algebra (GenericRing m g n) K] in
/-- **The scheme of matrices of framed representations is smooth where there are no
automorphisms.** -/
theorem isSmoothAt (k : Fin n) (f : Ring m g n →+* K) (hf : ((universal m g n).map f).IsRigid)
    (q : Ideal (Ring m g n)) [q.IsPrime] (hq : q = RingHom.ker f) : Algebra.IsSmoothAt ℚ q := by
  let _ := (f.comp (algebraMap ℚ (Ring m g n))).toAlgebra
  let _ := f.toAlgebra
  let _ := (f.comp (Ideal.Quotient.mk (Ideal.span (Set.range (framedRelation m g n))))).toAlgebra
  have : IsScalarTower ℚ (GenericRing m g n) K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : @IsScalarTower (GenericRing m g n) (Ring m g n) K Algebra.toSMul Algebra.toSMul
      Algebra.toSMul := .of_algebraMap_eq fun _ => rfl
  refine Algebra.IsSmoothAt.of_forall_derivation (P := GenericRing m g n) (K := K)
    Ideal.Quotient.mk_surjective (f := framedRelation m g n) Ideal.mk_ker (fun ξ hξ => ?_) q hq
  have h1 := (isOrthogonal_of_forall_derivation (y := (universal m g n).map f) (fun j => by
    rcases j with i | i | k | k <;> rfl) hξ).eq_zero (relation _) (blockTriangular _) k hf
  have h2 (p q : Fin m) : ξ (.inl (p, q)) = 0 := congr($h1 q p)
  funext i
  rcases i with ⟨p, q⟩ | ⟨k, p⟩
  · exact h2 p q
  obtain ⟨D, -, hD⟩ := exists_derivation_eq (m := m) (g := g) (n := n) (K := K)
    (Pi.single (.inr (.inr (.inr k))) (single p.1.1 p.1.2 1))
  have h3 (x : Fin n × {p : Fin m × Fin m // p.2 < p.1}) :
      D (framedRelation m g n (.inr x)) = if x = (k, p) then 1 else 0 := by
    refine congr($(hD (.inr (.inr (.inr x.1)))) x.2.1.1 x.2.1.2).trans ?_
    rcases x with ⟨l, ⟨⟨i, j⟩, hij⟩⟩
    rcases eq_or_ne l k with rfl | hl
    · simp [single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]
    · simp [hl]
  have h4 := hξ D
  rw [Fintype.sum_sum_type] at h4
  simpa [h2, h3] using h4

omit [Algebra ℚ K] [Algebra (GenericRing m g n) K] in
/-- **The scheme of matrices of framed representations is reduced where there are no
automorphisms.** -/
theorem exists_isReduced (k : Fin n) (f : Ring m g n →+* K)
    (hf : ((universal m g n).map f).IsRigid) :
    ∃ δ, f δ ≠ 0 ∧ IsReduced (Localization.Away δ) := by
  have := RingHom.ker_isPrime f
  have := isSmoothAt k f hf (RingHom.ker f) rfl
  have : Algebra.FinitePresentation ℚ (Ring m g n) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨δ, hδ, _⟩ := Algebra.IsSmoothAt.exists_notMem_smooth ℚ (RingHom.ker f)
  exact ⟨δ, hδ, Algebra.Smooth.isReduced_of_field ℚ⟩

end FramedMatrices

end FockGoncharov
