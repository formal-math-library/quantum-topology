import Canon.Lemmas.NilHecke.StrandDifferential
import Canon.Lemmas.NilHecke.StrandPDG
import Canon.Published2.NilHecke.Differential
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Properties of the differentials of the nilHecke algebra

The derivation `∂_a` has degree `2`, and over a ring of characteristic `p` its `p`-th iterate is
zero when `a` is a residue modulo `p`.
-/

namespace Published2.NilHecke

open _root_.NilHecke

variable {k : Type*} [CommRing k] {n : ℕ} (a : k)

theorem differentialHom_fst (z : StrandAlgebra k n) : (differentialHom a z).fst = z := by
  have h : (TrivSqZeroExt.fstHom k _ _).comp (differentialHom (n := n) a) = AlgHom.id k _ :=
    RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun g => by
      cases g <;> simp [differentialHom, dot, crossing]))
  exact AlgHom.congr_fun h z

theorem isLeibniz_differential : PDG.IsLeibniz (differential (n := n) a) := fun y z => by
  show (differentialHom a (y * z)).snd = _
  rw [map_mul, DualNumber.snd_mul, differentialHom_fst, differentialHom_fst, add_comm]
  rfl

theorem differential_algebraMap (r : k) : differential (n := n) a (algebraMap k _ r) = 0 := by
  have h : differential a (1 : StrandAlgebra k n) = 0 := by
    simpa using isLeibniz_differential a (1 : StrandAlgebra k n) 1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]

theorem differential_dot (i : Fin n) : differential a (dot k i) = dot k i ^ 2 := by
  simp [differential, differentialHom, dot, differentialValue]

theorem differential_crossing (j : Fin (n - 1)) : differential a (crossing k j) =
    algebraMap k _ a - (a + 1) • (dot k (leftStrand j) * crossing k j) +
      (a - 1) • (dot k (rightStrand j) * crossing k j) := by
  simp [differential, differentialHom, dot, crossing, differentialValue]

/-- A derivation with the same values on dots and crossings is `∂_a`. -/
theorem eq_differential {D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n} (hD : PDG.IsLeibniz D)
    (hx : ∀ i, D (dot k i) = dot k i ^ 2)
    (hd : ∀ j, D (crossing k j) =
      algebraMap k _ a - (a + 1) • (dot k (leftStrand j) * crossing k j) +
        (a - 1) • (dot k (rightStrand j) * crossing k j)) : D = differential a :=
  linearMap_leibniz_ext (adjoin_range_dot_union_range_crossing k n) hD (isLeibniz_differential a)
    (by rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> simp [hx, hd, differential_dot, differential_crossing])

/-- The derivation `∂_a` has degree `2`. -/
theorem differential_mem_strandGrading {d : ℤ} {z : StrandAlgebra k n}
    (hz : z ∈ strandGrading k n d) : differential a z ∈ strandGrading k n (d + 2) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun y z _ _ hy hz => by rw [map_add]; exact add_mem hy hz)
    (fun r z _ hz => by rw [map_smul]; exact Submodule.smul_mem _ r hz) hz
  rintro _ ⟨l, rfl, rfl⟩
  clear hz
  induction l with
  | nil =>
    have h1 := differential_algebraMap (n := n) a 1
    rw [map_one] at h1
    simp [h1]
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, isLeibniz_differential]
    refine add_mem ?_ ?_
    · rw [add_right_comm]
      refine (gradedMonoid_strandGrading k n).mul_mem ?_ (Submodule.subset_span ⟨l, rfl, rfl⟩)
      rcases g with i | j
      · exact Submodule.subset_span ⟨[.inl i, .inl i], by simp [differential_dot, pow_two]⟩
      · rw [Sum.elim_inr, Sum.elim_inr, differential_crossing, Algebra.algebraMap_eq_smul_one]
        exact add_mem (sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨[.inl (leftStrand j), .inr j], by simp⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨[.inl (rightStrand j), .inr j], by simp⟩))
    · rw [add_assoc]
      exact (gradedMonoid_strandGrading k n).mul_mem (Submodule.subset_span ⟨[g], by simp⟩) ih

/-- A homomorphism of nilHecke algebras that comes from one of coefficient rings commutes with the
differentials. -/
theorem map_differential {R k : Type*} [CommRing R] [CommRing k] {f : R →+* k} (a : R)
    {φ : StrandAlgebra R n →+* StrandAlgebra k n}
    (hr : ∀ r, φ (algebraMap R _ r) = algebraMap k _ (f r)) (hx : ∀ i, φ (dot R i) = dot k i)
    (hd : ∀ j, φ (crossing R j) = crossing k j) (z : StrandAlgebra R n) :
    φ (differential a z) = differential (f a) (φ z) := by
  have hs (r : R) (z : StrandAlgebra R n) : φ (r • z) = f r • φ z := by
    rw [Algebra.smul_def, map_mul, hr, ← Algebra.smul_def]
  induction (adjoin_range_dot_union_range_crossing R n ▸ Algebra.mem_top :
      z ∈ Algebra.adjoin R (Set.range (dot R) ∪ Set.range (crossing R)))
    using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [differential_dot, hx, differential_dot, map_pow, hx]
    · rw [differential_crossing, hd, differential_crossing]
      simp only [map_add, map_sub, map_mul, hr, hs, hx, hd, map_one]
  | algebraMap r => rw [differential_algebraMap, hr, differential_algebraMap, map_zero]
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | mul y z _ _ hy hz =>
    simp only [isLeibniz_differential _ _ _, map_add, map_mul, hy, hz]

/-- In characteristic `p` the `p`-th iterate of `∂_a`, for a residue `a` modulo `p`, is zero. -/
theorem differential_pow_char (p : ℕ) [Fact p.Prime] [CharP k p] (a : ℕ) :
    differential (n := n) (a : k) ^ p = 0 := by
  obtain ⟨D, hD, hx, hu, hp, -⟩ := exists_strandDifferential p (ZMod p) n a
  obtain rfl := eq_differential (a : ZMod p) hD hx fun j => by
    rw [hu, Algebra.algebraMap_eq_smul_one]
  obtain ⟨φ, hr, hx, hd⟩ := exists_baseChange (ZMod.castHom (dvd_refl p) k) n
  have hφ (m : ℕ) (z) : φ ((differential (a : ZMod p) ^ m) z) =
      (differential (a : k) ^ m) (φ z) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, map_differential _ hr hx hd, ih, map_natCast, pow_succ',
        Module.End.mul_apply]
  refine LinearMap.ext fun z => ?_
  have hz : z ∈ Submodule.span k (Set.range φ) := by
    refine (?_ : (⊤ : Submodule k (StrandAlgebra k n)) ≤ _) Submodule.mem_top
    rw [← (isInternal_strandGrading k n).submodule_iSup_eq_top, iSup_le_iff]
    refine fun d => Submodule.span_mono ?_
    rintro _ ⟨l, -, rfl⟩
    refine ⟨(l.map (Sum.elim (dot _) (crossing _))).prod, ?_⟩
    rw [map_list_prod, List.map_map]
    congr 2
    funext g
    cases g <;> simp [hx, hd]
  refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz => by simp [hy, hz])
    (fun r z _ hz => by simp [hz]) hz
  rintro _ ⟨w, rfl⟩
  rw [← hφ, hp]
  simp

theorem differential_cast_pow {p : ℕ} [Fact p.Prime] [CharP k p] (a : ZMod p) :
    differential (n := n) (a.cast : k) ^ p = 0 := by
  rw [← ZMod.natCast_val]
  exact differential_pow_char p a.val

end Published2.NilHecke
