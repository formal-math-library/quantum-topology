/-
Finiteness of the cohomology of roots of unity of smooth affine curves.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.CurveClasses
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LineCharts
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.Rigidity
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionComplex
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Finiteness of the cohomology of affine curves

The cohomology of roots of unity of a smooth affine curve over an algebraically closed field is
finite in every degree and vanishes in large degrees.
-/

universe u v

open CategoryTheory Polynomial TensorProduct Algebra.TensorProduct StatementNotions.EtaleCohomology
  FunctorComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k) {K : Type u} [Field K]
  [IsAlgClosed K] [Algebra k K] {N : ℕ} (hN : (N : K) ≠ 0)

/-- Domains have finitely many roots of unity. -/
theorem exists_hasClassesLE_zero [NeZero N] (D : Type u) [CommRing D] [IsDomain D] [Algebra k D] :
    ∃ m, HasClassesLE (J.torsionComplex N) (.negSucc 0) m (.of k D) := by
  refine exists_hasClassesLE_of_finite (ι := rootsOfUnity N D)
    (fun ζ ↦ ⟨J.ε D (.ofMul ζ.1), ?_⟩) fun x hx ↦ ?_
  · change N • J.ε D (.ofMul ζ.1) = 0
    rw [← map_nsmul, ← ofMul_pow, (mem_rootsOfUnity N ζ.1).1 ζ.2, ofMul_one, map_zero]
  · obtain ⟨a, ha⟩ := (J.d_eq_zero_iff x.1).1 (congrArg Subtype.val hx)
    have hNa : N • a = 0 := J.ε_injective D (by
      rw [map_nsmul, ha, map_zero]
      exact x.2)
    exact ⟨⟨a.toMul, hNa⟩, PUnit.unit, Subtype.ext (sub_eq_zero.2 ha.symm).symm⟩

section Domain

variable (D : Type u) [CommRing D] [IsDomain D] [Algebra k D] [Algebra K D] [Algebra K[X] D]
  [IsScalarTower k K D] [IsScalarTower K K[X] D] [Algebra.Etale K[X] D]

include hN

/-- A domain étale over the line has finitely many first cohomology classes of roots of unity. -/
theorem exists_hasClassesLE_one :
    ∃ m, HasClassesLE (J.torsionComplex N) (.ofNat 0) m (.of k D) := by
  classical
  have := isDedekindDomain_of_formallyUnramified K[X] D
  obtain ⟨s, hs⟩ := exists_finset_isTorsionBoundary_sub J hN fun K' _ _ _ _ _ ↦
    isTorsionEquiv_includeRight_of_field J hN K' D
  refine exists_hasClassesLE_of_finite (ι := {b : s // N • b.1 = 0}) (fun b ↦ ⟨b.1.1, b.2⟩)
    fun x hx ↦ ?_
  obtain ⟨b, hb, y, hNy, hy⟩ := hs x.1 x.2 (congrArg Subtype.val hx)
  refine ⟨⟨⟨b, hb⟩, ?_⟩, ⟨y, hNy⟩, Subtype.ext hy⟩
  have hxb : N • (x.1 - b) = 0 := by rw [← hy, ← map_nsmul, hNy, map_zero]
  rwa [smul_sub, show N • x.1 = 0 from x.2, zero_sub, neg_eq_zero] at hxb

end Domain

section Etale

variable (E : Type u) [CommRing E] [Algebra k E] [Algebra K E] [Algebra K[X] E]
  [IsScalarTower k K E] [IsScalarTower K K[X] E] [Algebra.Etale K[X] E]

include hN in
/-- Étale algebras over the line have no cohomology in degrees at least two. -/
theorem isExactAt_of_etale_polynomial (n : ℕ) :
    (J.torsionComplex N).IsExactAt (.ofNat (n + 1)) (.of k E) := by
  have : IsScalarTower k K[X] E := .to₁₃₄ k K K[X] E
  intro x hx
  obtain ⟨y, hNy, hy⟩ := J.isTorsionBoundary_of_etale_polynomial hN x.2 (congrArg Subtype.val hx)
  exact ⟨⟨y, hNy⟩, Subtype.ext hy⟩

include hN in
/-- Étale algebras over the line have finite cohomology. -/
theorem exists_hasClassesLE_of_etale_polynomial (n : ℤ) :
    ∃ m, HasClassesLE (J.torsionComplex N) n m (.of k E) := by
  have : NeZero N := ⟨fun h ↦ hN (by rw [h, Nat.cast_zero])⟩
  obtain ⟨ι, _, D, _, _, e, hD⟩ := exists_algEquiv_pi_isDomain K[X] E
  let (i : ι) : Algebra K (D i) := Algebra.compHom _ (algebraMap K K[X])
  have (i : ι) : IsScalarTower K K[X] (D i) := .of_algebraMap_eq' rfl
  let (i : ι) : Algebra k (D i) := Algebra.compHom _ (algebraMap k K)
  have (i : ι) : IsScalarTower k K (D i) := .of_algebraMap_eq' rfl
  have h (i : ι) : ∃ m, HasClassesLE (J.torsionComplex N) n m (.of k (D i)) := by
    obtain ⟨_, _⟩ := hD i
    match n with
    | .ofNat 0 => exact exists_hasClassesLE_one J hN (D i)
    | .ofNat (n + 1) =>
      exact ⟨1, hasClassesLE_one_iff.2 (isExactAt_of_etale_polynomial J hN (D i) n)⟩
    | .negSucc 0 => exact exists_hasClassesLE_zero J (D i)
    | .negSucc (n + 1) => exact ⟨1, hasClassesLE_one_iff.2 fun _ _ ↦ ⟨0, rfl⟩⟩
  choose m hm using h
  have := Fintype.ofFinite ι
  have : IsScalarTower k K[X] E := .to₁₃₄ k K K[X] E
  have (i : ι) : IsScalarTower k K[X] (D i) := .to₁₃₄ k K K[X] (D i)
  exact ⟨_, (HasClassesLE.pi (J.isFlasque_torsionComplex N) hm).of_iso
    (CommAlgCat.isoMk (e.symm.restrictScalars k))⟩

end Etale

section Curve

variable {C : Type u} [CommRing C] [Algebra k C] [Algebra K C] [IsScalarTower k K C]
  (hC : IsLocallyEtaleOverLine K C)

include hN hC

/-- **Finiteness of the cohomology of roots of unity of smooth affine curves.** The cohomology
vanishes in large degrees. -/
theorem exists_hasClassesLE_curve :
    (∀ n, ∃ m, HasClassesLE (J.torsionComplex N) n m (.of k C)) ∧
      ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → HasClassesLE (J.torsionComplex N) n 1 (.of k C) := by
  let G := (J.torsionComplex N).restrictScalars K
  have hG (n : ℤ) : IsFlasque (G.X n) := (J.isFlasque_torsionComplex N n).restrictScalars K
  have h := hC.induction (Q := fun E _ _ ↦ (∀ n, ∃ m, HasClassesLE G n m (.of K E)) ∧
    ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → HasClassesLE G n 1 (.of K E)) (fun E _ _ hE ↦ ?_)
    fun E _ _ a b hab hb ha hba ↦ ?_
  · obtain ⟨h, n₀, h'⟩ := h
    refine ⟨fun n ↦ ?_, n₀, fun n hn ↦ ?_⟩
    · obtain ⟨m, hm⟩ := h n
      exact ⟨m, HasClassesLE.of_iso (G := J.torsionComplex N) hm (restrictScalarsIso K C)⟩
    · exact HasClassesLE.of_iso (G := J.torsionComplex N) (h' n hn) (restrictScalarsIso K C)
  · obtain ⟨_, _, _⟩ := hE
    let : Algebra k E := Algebra.compHom E (algebraMap k K)
    have : IsScalarTower k K E := .of_algebraMap_eq' rfl
    refine ⟨fun n ↦ ?_, 1, fun n hn ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_hasClassesLE_of_etale_polynomial J hN E n
      exact ⟨m, HasClassesLE.of_iso (G := J.torsionComplex N) hm (restrictScalarsIso K E).symm⟩
    · obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
      have h := hasClassesLE_one_iff.2 (isExactAt_of_etale_polynomial J hN E n)
      exact HasClassesLE.of_iso (G := J.torsionComplex N) h (restrictScalarsIso K E).symm
  · obtain ⟨hb, nb, hb'⟩ := hb
    obtain ⟨ha, na, ha'⟩ := ha
    obtain ⟨hba, nba, hba'⟩ := hba
    refine ⟨fun n ↦ ?_, max nb (max na nba) + 1, fun n hn ↦ ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m, hm⟩ := hb (n + 1)
      obtain ⟨m₁, hm₁⟩ := ha (n + 1)
      obtain ⟨m₂, hm₂⟩ := hba n
      exact ⟨_, .of_isCoprime hG hab hm hm₁ hm₂⟩
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact .of_isCoprime hG hab (hb' _ (by omega)) (ha' _ (by omega)) (hba' _ (by omega))

end Curve

end ComparisonTheorems.GeometricCanonicalBasis
