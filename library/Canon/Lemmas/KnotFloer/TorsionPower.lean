/-
The torsion of the minus grid homology is killed by a power of the variable.
-/
import Canon.Lemmas.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.MonomialModel
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The torsion of the minus grid homology

Multiplication by a variable lowers the Maslov grading by two and the grading is bounded above,
so a class which is a multiple of every power of the variable is zero.  Hence a class killed by a
nonzero polynomial in one variable is killed by a power of the variable, and since the homology
is Noetherian one power serves for all.

These are auxiliary results for the bounds on the torsion order of knot Floer homology.

* `Grid.Diagram.exists_pow_smul_eq_zero_of_torsion_marked`.
-/

open MvPolynomial

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)

/-- The classes of Maslov grading at most `b`. -/
noncomputable def maslovBelow (b : ℤ) : AddSubgroup (G.minusHomology k S) :=
  ⨆ p ∈ {p : ℤ × (G.Component → ℚ) | p.1 ≤ b}, G.minusHomologyPiece k S p.1 p.2

/-- The classes below a grading lie below every larger one. -/
theorem maslovBelow_mono {b b' : ℤ} (h : b ≤ b') :
    G.maslovBelow k S b ≤ G.maslovBelow k S b' :=
  biSup_mono fun _ hp => le_trans hp h

/-- All classes lie below some Maslov grading. -/
theorem exists_mem_maslovBelow : ∃ b, ∀ ξ : G.minusHomology k S, ξ ∈ G.maslovBelow k S b := by
  classical
  obtain ⟨b, hb⟩ := (Set.finite_range G.maslov).bddAbove
  refine ⟨b, fun ξ => ?_⟩
  obtain ⟨f, rfl⟩ := (G.minusHomologyPiece_isInternal k S).2 ξ
  induction f using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | of p η =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases hp : p.1 ≤ b
    · exact le_iSup₂ (f := fun q _ => G.minusHomologyPiece k S q.1 q.2) p hp η.2
    · have hbot : G.minusHomologyPiece k S p.1 p.2 = ⊥ :=
        G.endHomologyClasses_bigradedPiece_eq_bot k _ p.1 p.2 fun x m h => hp (by
          rw [← congrArg Prod.fst h]
          have h1 : G.maslov x ≤ b := hb ⟨x, rfl⟩
          have h2 : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
          simp only [generatorDegree]
          omega)
      have h0 := η.2
      simp only [hbot, AddSubgroup.mem_bot] at h0
      rw [h0]
      exact zero_mem _

/-- A variable lowers the Maslov grading by two. -/
theorem X_pow_smul_mem_maslovBelow (i : Fin n) (N : ℕ) {b : ℤ} {ξ : G.minusHomology k S}
    (hξ : ξ ∈ G.maslovBelow k S b) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ N • ξ ∈ G.maslovBelow k S (b - 2 * N) := by
  induction N generalizing ξ b with
  | zero => simpa using hξ
  | succ N ih =>
    rw [pow_succ, mul_smul, show b - 2 * ((N + 1 : ℕ) : ℤ) = b - 2 - 2 * N by push_cast; ring]
    refine ih ?_
    have h : G.maslovBelow k S b ≤ (G.maslovBelow k S (b - 2)).comap
        (DistribSMul.toAddMonoidHom (G.minusHomology k S)
          (MvPolynomial.X i : MvPolynomial (Fin n) k)) := by
      refine iSup₂_le fun p hp η hη => ?_
      exact le_iSup₂ (f := fun q _ => G.minusHomologyPiece k S q.1 q.2)
        (p.1 - 2, p.2 - Pi.single (G.comp i) 1) (show p.1 - 2 ≤ b - 2 from sub_le_sub_right hp 2)
        (G.X_smul_mem_minusHomologyPiece k S i hη)
    exact h hξ

/-- A class below every Maslov grading is zero. -/
theorem eq_zero_of_forall_mem_maslovBelow {ξ : G.minusHomology k S}
    (h : ∀ b, ξ ∈ G.maslovBelow k S b) : ξ = 0 := by
  classical
  obtain ⟨hinj, hsurj⟩ := G.minusHomologyPiece_isInternal k S
  obtain ⟨f, rfl⟩ := hsurj ξ
  have hle : ∀ b, G.maslovBelow k S b ≤ AddSubgroup.map
      (DirectSum.coeAddMonoidHom fun q : ℤ × (G.Component → ℚ) =>
        G.minusHomologyPiece k S q.1 q.2)
      (⨅ p ∈ {p : ℤ × (G.Component → ℚ) | b < p.1},
        (DFinsupp.evalAddMonoidHom p).ker) := by
    intro b
    refine iSup₂_le fun p hp η hη =>
      ⟨DirectSum.of _ p ⟨η, hη⟩, ?_, DirectSum.coeAddMonoidHom_of _ _ _⟩
    simp only [SetLike.mem_coe, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    intro q hq
    exact DirectSum.of_eq_of_ne p q _ fun e => not_lt.2 hp (show b < p.1 from e ▸ hq)
  suffices f = 0 by rw [this, map_zero]
  refine DirectSum.ext fun p => ?_
  obtain ⟨g, hg, hgf⟩ := hle (p.1 - 1) (h (p.1 - 1))
  obtain rfl := hinj hgf
  simp only [SetLike.mem_coe, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker] at hg
  exact hg p (sub_one_lt p.1)

/-- A polynomial in one variable is a constant and a multiple of the variable. -/
theorem exists_eq_C_add_X_mul (p : MvPolynomial (Fin 1) k) :
    ∃ (a : k) (r : MvPolynomial (Fin 1) k), p = C a + MvPolynomial.X 0 * r := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, r, rfl⟩ := hp
    obtain ⟨a', r', rfl⟩ := hq
    exact ⟨a + a', r + r', by rw [map_add]; ring⟩
  | mul_X p i _ =>
    exact ⟨0, p, by rw [Subsingleton.elim i 0, map_zero, zero_add, mul_comm]⟩

/-- An element killed by a unit and a multiple of `x` is a multiple of every power of `x`. -/
theorem exists_eq_pow_smul_of_add_mul_smul_eq_zero {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {u v x r : A} (hu : v * u = 1) {ξ : M} (h : (u + x * r) • ξ = 0) (N : ℕ) :
    ∃ η : M, ξ = x ^ N • η := by
  have hstep : ξ = (x * -(v * r)) • ξ := by
    have h' : ξ + (v * (x * r)) • ξ = 0 := by
      calc ξ + (v * (x * r)) • ξ = (v * u) • ξ + (v * (x * r)) • ξ := by rw [hu, one_smul]
        _ = 0 := by rw [← add_smul, ← mul_add, mul_smul, h, smul_zero]
    refine (eq_neg_of_add_eq_zero_left h').trans ?_
    rw [← neg_smul]
    congr 1
    ring
  induction N with
  | zero => exact ⟨ξ, by simp⟩
  | succ N ih =>
    obtain ⟨η, hη⟩ := ih
    refine ⟨-(v * r) • η, ?_⟩
    calc ξ = (x * -(v * r)) • ξ := hstep
      _ = (x * -(v * r)) • x ^ N • η := by rw [← hη]
      _ = x ^ (N + 1) • (-(v * r) • η) := by
        simp only [smul_smul]
        congr 1
        ring

/-- A class killed by a polynomial with an invertible constant in one variable is zero. -/
theorem eq_zero_of_C_add_X_mul_smul_eq_zero {marked : Fin 1 → Fin n} {a : k} (ha : IsUnit a)
    {r : MvPolynomial (Fin 1) k} {ξ : G.minusHomology k S}
    (h : rename marked (C a + MvPolynomial.X 0 * r) • ξ = 0) : ξ = 0 := by
  obtain ⟨u, rfl⟩ := ha
  rw [map_add, rename_C, map_mul, rename_X] at h
  obtain ⟨b, hb⟩ := G.exists_mem_maslovBelow k S
  refine G.eq_zero_of_forall_mem_maslovBelow k S fun b' => ?_
  set N := (b - b').toNat
  have hv : (C ((u⁻¹ : kˣ) : k) * C (u : k) : MvPolynomial (Fin n) k) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  obtain ⟨η, hη⟩ := exists_eq_pow_smul_of_add_mul_smul_eq_zero (A := MvPolynomial (Fin n) k)
    (M := G.minusHomology k S) (x := MvPolynomial.X (marked 0)) (r := rename marked r) hv h N
  have hle : G.maslovBelow k S (b - 2 * N) ≤ G.maslovBelow k S b' :=
    G.maslovBelow_mono k S (show b - 2 * (N : ℤ) ≤ b' by omega)
  have h1 := G.X_pow_smul_mem_maslovBelow k S (marked 0) N (hb η)
  rw [← hη] at h1
  exact hle h1

/-- **The torsion of the homology of a knot is killed by a power of the variable.** -/
theorem exists_pow_smul_eq_zero_of_torsion_marked {F : Type*} [Field F] (marked : Fin 1 → Fin n) :
    ∃ m : ℕ, ∀ ξ ∈ Submodule.torsion (MvPolynomial (Fin 1) F)
        (G.markedMinusHomology F S marked),
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) ^ m • ξ = 0 := by
  classical
  set c := marked 0
  have key : ∀ (N : ℕ) (p : MvPolynomial (Fin 1) F), p.totalDegree ≤ N → p ≠ 0 →
      ∀ ξ : G.minusHomology F S, rename marked p • ξ = 0 →
        ∃ j : ℕ, (MvPolynomial.X c : MvPolynomial (Fin n) F) ^ j • ξ = 0 := by
    intro N
    induction N with
    | zero =>
      intro p hp hp0 ξ h
      rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hp)] at h hp0
      have hu : IsUnit (coeff 0 p) := isUnit_iff_ne_zero.2 fun e => hp0 (by rw [e, map_zero])
      refine ⟨0, ?_⟩
      rw [pow_zero, one_smul]
      exact G.eq_zero_of_C_add_X_mul_smul_eq_zero F S (r := 0) hu
        (by rw [mul_zero, add_zero]; exact h)
    | succ N ih =>
      intro p hp hp0 ξ h
      obtain ⟨a, r, rfl⟩ := exists_eq_C_add_X_mul F p
      rcases eq_or_ne a 0 with rfl | ha
      · rw [map_zero, zero_add] at hp hp0 h
        have hr : r ≠ 0 := right_ne_zero_of_mul hp0
        rw [totalDegree_mul_of_isDomain (X_ne_zero 0) hr, totalDegree_X] at hp
        rw [map_mul, rename_X, mul_comm, mul_smul] at h
        obtain ⟨j, hj⟩ := ih r (by omega) hr _ h
        exact ⟨j + 1, by rw [pow_succ, mul_smul]; exact hj⟩
      · refine ⟨0, ?_⟩
        rw [pow_zero, one_smul]
        exact G.eq_zero_of_C_add_X_mul_smul_eq_zero F S (isUnit_iff_ne_zero.2 ha) h
  let T : Submodule (MvPolynomial (Fin n) F) (G.minusHomology F S) :=
    ⨆ j : ℕ, Submodule.torsionBy (MvPolynomial (Fin n) F) (G.minusHomology F S)
      (MvPolynomial.X c ^ j)
  have hdir : Monotone fun j : ℕ =>
      Submodule.torsionBy (MvPolynomial (Fin n) F) (G.minusHomology F S)
        (MvPolynomial.X c ^ j) := by
    intro i j hij ξ hξ
    rw [Submodule.mem_torsionBy_iff] at hξ ⊢
    rw [← Nat.sub_add_cancel hij, pow_add, mul_smul, hξ, smul_zero]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, T ≤
      Submodule.torsionBy (MvPolynomial (Fin n) F) (G.minusHomology F S)
        (MvPolynomial.X c ^ m) := by
    have hnoe : IsNoetherian (MvPolynomial (Fin n) F) (G.minusHomology F S) :=
      inferInstanceAs (IsNoetherian (MvPolynomial (Fin n) F)
        (endHomology (G.minusDifferential F S)))
    obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 hnoe ⟨_, hdir⟩
    exact ⟨m, iSup_le fun j => (hdir (le_max_right m j)).trans
      (hm _ (le_max_left m j)).ge⟩
  have hm' : ∀ (j : ℕ) (ζ : G.minusHomology F S),
      (MvPolynomial.X c : MvPolynomial (Fin n) F) ^ j • ζ = 0 →
      rename marked (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) F) • ζ = 0 := fun j ζ hj => by
    rw [map_pow, rename_X]
    exact (Submodule.mem_torsionBy_iff _ _).1
      (hm (Submodule.mem_iSup_of_mem j ((Submodule.mem_torsionBy_iff _ _).2 hj)))
  refine ⟨m, fun ξ hξ => ?_⟩
  obtain ⟨⟨p, hp⟩, hpξ⟩ := (Submodule.mem_torsion_iff _).1 hξ
  obtain ⟨j, hj⟩ := key _ p le_rfl (nonZeroDivisors.ne_zero hp) ξ
    ((G.markedMinusHomology_smul S marked p ξ).symm.trans hpξ)
  exact (G.markedMinusHomology_smul S marked (MvPolynomial.X 0 ^ m) ξ).trans (hm' j ξ hj)

end Diagram

end Grid
