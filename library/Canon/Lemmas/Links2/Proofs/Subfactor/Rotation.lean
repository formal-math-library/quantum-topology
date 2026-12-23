/-
The rotation of a standard λ-lattice by half a turn is a power of the official rotation.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.HalfTurn
import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Lemmas.Subfactor.TowerRotationExpectation
import Canon.Subfactor.Rotation
import Canon.Subfactor.Witnesses.RelativeCommutantFinite

/-!
# The rotation of a λ-lattice and the rotation of a Jones tower

Let a standard λ-lattice be matched with the lattice of higher relative commutants of a Jones
tower. The rotation of the level `k` of the lattice, by half a turn, is the power `⌈k / 2⌉` of the
official rotation, which turns by two strings.

## Main results

* `Published2.Links.Rotation.coe_rotation_eq_turn`: the official rotation in the lattice.
* `Published2.Links.Rotation.iterate_rotation_eq_rotationLinear`
-/

universe u

namespace Published2.Links.Rotation

open Subfactor Subfactor.Tower HalfTurn

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  (h : IsJonesTower N M T e tr)
  {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
  (hφ : ∀ i j x, x ∈ L.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
  (hφe : ∀ j, (φ (L.e j) : B) = e j) (hφtr : ∀ x, L.tr x = tr (φ x))

include h hφe hφtr in
/-- The modulus of the lattice is the square root of the index. -/
theorem modulus_eq_jonesDelta : L.modulus = jonesDelta N M := by
  have h1 := jonesDelta_sq_mul_tr_e_one h
  rw [← hφe 1, ← hφtr, L.tr_e le_rfl, inv_pow, mul_inv_eq_one₀ (modulus_sq_ne_zero L)] at h1
  exact (sq_eq_sq₀ L.modulus_pos.le (Real.sqrt_nonneg _)).1 (by exact_mod_cast h1.symm)

include h hφe hφtr in
/-- The product of the renormalised Jones projections comes from the lattice. -/
theorem coe_renormalizedProduct_eq (n : ℕ) :
    (renormalizedProduct h n : B) = φ ((L.modulus : ℂ) ^ n • star (L.asc 0 n)) := by
  have hd : (φ (star (L.asc 0 n)) : B) = down e 1 n := by
    induction n with
    | zero => simp [down]
    | succ n ih =>
      rw [L.asc_succ, star_mul, (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq,
        map_mul, MulMemClass.coe_mul, hφe, ih, down_succ_right]
      congr 2
      omega
  rw [coe_renormalizedProduct, map_smul, modulus_eq_jonesDelta h φ hφe hφtr, ← hd]
  rfl

include h hφ hφtr in
/-- The expectation onto the relative commutant of the level `T 1` comes from the lattice. -/
theorem traceExpectationOnto_commutant (k : ℕ) {z : 𝔄} (hz : z ∈ L.alg 0 (k + 2)) :
    traceExpectationOnto tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) (φ z) =
      (φ (L.cond 1 (k + 2) z) : B) := by
  have hfin := h.finite_relativeCommutant (k + 2)
  have hle : relativeCommutant (T 1) (T (k + 2)) ≤ relativeCommutant (T 0) (T (k + 2)) :=
    fun x hx => mem_relativeCommutant_of_le (h.level_le_succ 0) le_rfl hx
  have hfin' : Module.Finite ℂ (relativeCommutant (T 1) (T (k + 2))) :=
    Module.Finite.of_injective (StarSubalgebra.inclusion hle).toAlgHom.toLinearMap
      (StarSubalgebra.inclusion_injective hle)
  have hE := isTraceExpectation_traceExpectationOnto
    (exists_isTraceExpectation_of_finite (S := relativeCommutant (T 1) (T (k + 2)))
      (fun x hx => mem_of_mem_relativeCommutant hx)
      (h.isAlgebraic.tr_mul_comm (k + 2)) (h.isAlgebraic.tr_star_mul_self_pos (k + 2)))
  refine hE.apply_eq_of_forall_tr_mul (mem_of_mem_relativeCommutant ((hφ 0 _ z).1 hz))
    ((hφ 1 _ _).1 (L.cond_mem _ _ _)) fun w hw => ?_
  obtain ⟨w, rfl⟩ : ∃ w', (φ w' : B) = w :=
    ⟨φ.symm ⟨w, mem_iSup_relativeCommutant h.isAlgebraic hw⟩, by rw [φ.apply_symm_apply]⟩
  have hw' := (hφ 1 _ w).2 hw
  rw [← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← map_mul, ← map_mul, ← hφtr, ← hφtr,
    L.tr_mul_comm, L.tr_cond_mul _ _ _ _ hw', L.tr_mul_comm]

include hφ hφe hφtr in
/-- **The official rotation in the lattice**: on the relative commutants it is the rotation by two
strings of the λ-lattice. -/
theorem coe_rotation_eq_turn (k : ℕ) {a : 𝔄} (ha : a ∈ L.alg 0 (k + 1)) {x : T (k + 1)}
    (hx : (x : B) = φ a) : (rotation h k x : B) = φ (turn L (k + 1) a) := by
  set v := (L.modulus : ℂ) ^ (k + 1) • star (L.asc 0 (k + 1)) with hv
  have hvm : v ∈ L.alg 0 (k + 2) := (L.alg 0 (k + 2)).smul_mem
    (star_mem (L.alg_mono _ _ _ _ le_rfl (by omega) (L.asc_mem 0 (k + 1)))) _
  have hav : a * v ∈ L.alg 0 (k + 2) := mul_mem (L.mem_alg_zero_of_le (by omega) ha) hvm
  have hw : v * L.cond 1 (k + 2) (a * v) ∈ L.alg 0 (k + 2) :=
    mul_mem hvm (L.alg_mono _ _ _ _ (by omega) le_rfl (L.cond_mem _ _ _))
  change (jonesDelta N M : ℂ) ^ 2 • traceExpectationOnto tr (T (k + 1)) (T (k + 2))
    ((renormalizedProduct h (k + 1) : B) *
      traceExpectationOnto tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2))
        ((x : B) * (renormalizedProduct h (k + 1) : B))) = _
  rw [coe_renormalizedProduct_eq h φ hφe hφtr, ← hv, hx, ← MulMemClass.coe_mul, ← map_mul,
    traceExpectationOnto_commutant h φ hφ hφtr k hav, ← MulMemClass.coe_mul, ← map_mul,
    (isTraceExpectation_cexp h.isAlgebraic (k + 1)).traceExpectationOnto_apply
      (mem_of_mem_relativeCommutant ((hφ 0 _ _).1 hw)),
    ← apply_cond_eq_cexp_of_matching h φ hφ hφtr (Nat.zero_le _) hw,
    ← modulus_eq_jonesDelta h φ hφe hφtr, turn, map_smul]
  rfl

include hφ hφe hφtr in
/-- The powers of the official rotation in the lattice. -/
theorem coe_iterate_rotation_eq (k : ℕ) {a : 𝔄} (ha : a ∈ L.alg 0 (k + 1)) {x : T (k + 1)}
    (hx : (x : B) = φ a) : ∀ m : ℕ, ((rotation h k)^[m] x : B) = φ ((turn L (k + 1))^[m] a)
  | 0 => hx
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact coe_rotation_eq_turn h φ hφ hφe hφtr k (iterate_turn_mem L ha m)
      (coe_iterate_rotation_eq k ha hx m)

include h hφ in
/-- A λ-lattice matched with the relative commutants of a Jones tower is standard. -/
theorem isStandard_of_matching : L.IsStandard := fun i j k l hjk _ _ x hx y hy => by
  have hx' := mem_relativeCommutant_iff.1 ((hφ i j x).1 hx)
  have hy' := mem_relativeCommutant_iff.1 ((hφ k l y).1 hy)
  refine φ.injective (Subtype.ext ?_)
  rw [map_mul, map_mul]
  exact hy'.2 _ (h.isAlgebraic.mono_le hjk hx'.1)

include hφ hφe hφtr in
/-- **The rotation of a λ-lattice by half a turn and the official rotation.** Let `L` be matched
with the relative commutants of a Jones tower. On the levels `A 0 k` of `L`, for `k = 2 m + 1` and
`k = 2 m + 2`, the rotation `SmallIndexSubfactors.rotationLinear L k` is the power `m + 1` of the
official rotation of the level `T (2 m + 2)` of the tower. -/
theorem iterate_rotation_eq_rotationLinear {k m : ℕ} (hk : k = 2 * m + 1 ∨ k = 2 * m + 2) {a : 𝔄}
    (ha : a ∈ L.alg 0 k) {x : T (2 * m + 2)} (hx : (x : B) = φ a) :
    ((rotation h (2 * m + 1))^[m + 1] x : B) =
      φ (SmallIndexSubfactors.rotationLinear L k a) := by
  have ha' : a ∈ L.alg 0 (2 * (m + 1)) := L.mem_alg_zero_of_le (by omega) ha
  have h1 : SmallIndexSubfactors.rotationLinear L k a =
      SmallIndexSubfactors.rotation L (2 * (m + 1)) a := by
    rcases hk with rfl | rfl
    · exact (SmallIndexSubfactors.rotation_succ_of_odd ⟨m, rfl⟩ ha).symm
    · rfl
  rw [h1, ← iterate_turn (isStandard_of_matching h φ hφ) (by omega) ha']
  exact coe_iterate_rotation_eq h φ hφ hφe hφtr (2 * m + 1) ha' hx (m + 1)

end Published2.Links.Rotation
