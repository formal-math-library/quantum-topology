/-
Principal triples as principal embeddings of `su(2)`.
-/
import Canon.Gauge.PrincipalTriple
import Canon.Lemmas.StatementNotions.NahmPole.TripleKnot
import Mathlib.Algebra.Lie.BaseChange

/-!
# Principal triples and embeddings of `su(2)`

A principal triple of a compact simple group `G` is the image of the standard basis of `su(2)`
under an embedding into the Lie algebra `𝔤` of `G` that is principal in the sense of Kostant: the
nilpotent element `t₁ + i t₂` is regular in `ℂ ⊗ 𝔤`.

## Main results

* `FurtherTheory.PrincipalTriple.finrank_ker_ad`: centralisers in `ℂ ⊗ 𝔤` and in the complex span
  of `𝔤` have the same dimension.
* `FurtherTheory.PrincipalTriple.isPrincipalTriple_iff_exists_embedding`: principal triples are
  principal embeddings of `su(2)`.
-/

open Gauge KapustinWitten.SU2Knot KapustinWitten.TripleKnot Matrix Module
open scoped Matrix.Norms.Frobenius TensorProduct

noncomputable section

namespace FurtherTheory.PrincipalTriple

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {L : LieSubalgebra ℝ (Matrix n n ℂ)}

/-- The linear map from the complexification of a real Lie algebra of matrices to the matrices. -/
def toSpan (L : LieSubalgebra ℝ (Matrix n n ℂ)) : ℂ ⊗[ℝ] L →ₗ[ℂ] Matrix n n ℂ :=
  L.toSubmodule.subtype.liftBaseChange ℂ

theorem toSpan_tmul (a : ℂ) (X : L) : toSpan L (a ⊗ₜ X) = a • (X : Matrix n n ℂ) :=
  LinearMap.liftBaseChange_tmul ..

theorem range_toSpan : LinearMap.range (toSpan L) = Submodule.span ℂ (L : Set (Matrix n n ℂ)) := by
  rw [toSpan, LinearMap.range_liftBaseChange]
  congr 1
  ext X
  simp

theorem toSpan_lie (x y : ℂ ⊗[ℝ] L) :
    toSpan L ⁅x, y⁆ = toSpan L x * toSpan L y - toSpan L y * toSpan L x := by
  induction x with
  | zero => simp
  | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_mul, mul_add]; abel
  | tmul a X =>
    induction y with
    | zero =>
      have h0 : ⁅a ⊗ₜ[ℝ] X, (0 : ℂ ⊗[ℝ] L)⁆ = 0 := lie_zero (L := ℂ ⊗[ℝ] L) (M := ℂ ⊗[ℝ] L) _
      simp [h0]
    | add y y' hy hy' =>
      have h0 : ⁅a ⊗ₜ[ℝ] X, y + y'⁆ = ⁅a ⊗ₜ[ℝ] X, y⁆ + ⁅a ⊗ₜ[ℝ] X, y'⁆ :=
        lie_add (L := ℂ ⊗[ℝ] L) (M := ℂ ⊗[ℝ] L) _ _ _
      rw [h0, map_add, hy, hy', map_add, add_mul, mul_add]
      abel
    | tmul b Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, toSpan_tmul, toSpan_tmul, toSpan_tmul]
      simp [LieRing.of_associative_ring_bracket, smul_sub, smul_smul, mul_comm]

theorem toSpan_injective (hL : ∀ X ∈ L, Xᴴ = -X) : Function.Injective (toSpan L) := by
  have hd : finrank ℂ (ℂ ⊗[ℝ] L) = finrank ℂ (LinearMap.range (toSpan L)) := by
    rw [range_toSpan, ← finrank_span_real_eq_finrank_span_complex hL, finrank_baseChange]
    change _ = finrank ℝ (Submodule.span ℝ (L.toSubmodule : Set (Matrix n n ℂ)))
    rw [Submodule.span_eq]
    rfl
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2
    (toSpan L).surjective_rangeRestrict
  exact fun x y h => hi (Subtype.ext h)

/-- The centraliser of an element of the complexified Lie algebra has the dimension of the
centraliser of the matrix. -/
theorem finrank_ker_ad (hG : G ≤ unitaryGroup n ℂ) (hL : (L : Set (Matrix n n ℂ)) = lieAlgebra G)
    (x : ℂ ⊗[ℝ] L) :
    finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) x)) =
      finrank ℂ (complexCentralizer G (toSpan L x)) := by
  have hi := toSpan_injective (L := L) fun X hX =>
    conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun s => hG (hL.le hX s)
  have h : (LinearMap.ker (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) x)).map (toSpan L) =
      complexCentralizer G (toSpan L x) := by
    ext X
    simp only [complexCentralizer, ← hL, ← range_toSpan, Submodule.mem_map, Submodule.mem_inf,
      LinearMap.mem_ker, LinearMap.mem_range, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LieAlgebra.ad_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, by rw [← toSpan_lie, hy, map_zero]⟩
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, hi (by rw [toSpan_lie, hy, map_zero]), rfl⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective _ hi _).finrank_eq

/-- The triple of a group that is not commutative has no linear relation. -/
theorem eq_zero_of_tripleMap_eq_zero
    (hG : ∃ X ∈ lieAlgebra G, ∃ Y ∈ lieAlgebra G, X * Y ≠ Y * X) {t : Fin 3 → Matrix n n ℂ}
    (ht : IsPrincipalTriple G t) {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ SU2Rep.su2)
    (h : tripleMap t X = 0) : X = 0 := by
  obtain ⟨-, ⟨h2, h0, h1⟩, hr⟩ := ht
  have ht0 : t 0 ≠ 0 := by
    intro ht0
    have ht1 : t 1 = 0 := by rw [← h1, ht0, mul_zero, zero_mul, sub_zero]
    obtain ⟨A, hA, B, hB, hAB⟩ := hG
    have hle : complexCentralizer G A ≤ Submodule.span ℂ (lieAlgebra G) := inf_le_left
    have h0 : complexCentralizer G 0 = Submodule.span ℂ (lieAlgebra G) := by
      ext Y
      simp [complexCentralizer]
    have he := hr A (Submodule.subset_span hA)
    rw [ht0, ht1, smul_zero, add_zero, h0] at he
    have hB' := (Submodule.eq_of_le_of_finrank_le hle he).ge (Submodule.subset_span hB)
    exact hAB (sub_eq_zero.1 hB'.2)
  have ht2 : t 2 ≠ 0 := fun ht2 => ht0 (by rw [← h0, ht2, mul_zero, zero_mul, sub_zero])
  obtain ⟨a, b, c, rfl⟩ := SU2Rep.mem_su2_iff_exists.1 hX
  rw [tripleMap_su2Mat] at h
  have e1 : (2 * b) • t 2 - (2 * c) • t 1 = 0 := by
    have h' : t 0 * ((2 * a) • t 0 + (2 * b) • t 1 + (2 * c) • t 2) -
        ((2 * a) • t 0 + (2 * b) • t 1 + (2 * c) • t 2) * t 0 =
        (2 * b) • (t 0 * t 1 - t 1 * t 0) - (2 * c) • (t 2 * t 0 - t 0 * t 2) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      module
    rwa [h, mul_zero, zero_mul, sub_zero, h2, h1, eq_comm] at h'
  have e2 : (2 * b) • t 1 + (2 * c) • t 2 = 0 := by
    have h' : ((2 * b) • t 2 - (2 * c) • t 1) * t 0 - t 0 * ((2 * b) • t 2 - (2 * c) • t 1) =
        (2 * b) • (t 2 * t 0 - t 0 * t 2) + (2 * c) • (t 0 * t 1 - t 1 * t 0) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      module
    rwa [e1, mul_zero, zero_mul, sub_zero, h2, h1, eq_comm] at h'
  have ha : a = 0 := by
    rw [add_assoc, e2, add_zero] at h
    simpa using (smul_eq_zero.1 h).resolve_right ht0
  have hbc : (b ^ 2 + c ^ 2) • t 2 = 0 := by
    have h' : (b ^ 2 + c ^ 2) • t 2 = (b / 2) • ((2 * b) • t 2 - (2 * c) • t 1) +
        (c / 2) • ((2 * b) • t 1 + (2 * c) • t 2) := by module
    rw [h', e1, e2, smul_zero, smul_zero, add_zero]
  have hbc' := (smul_eq_zero.1 hbc).resolve_right ht2
  have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hc : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
  subst ha hb hc
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat]

/-- **Principal triples are principal embeddings of `su(2)`.**  Let `G` be a compact simple group
with Lie algebra `L`, and `s` the standard basis of the Lie algebra `K = su(2)`.  A triple is
principal exactly when it is the image of `s` under an embedding `ϱ` of Lie algebras for which
`ϱ(s₀) + i ϱ(s₁)` is regular in the complexification: its centraliser has the least dimension. -/
theorem isPrincipalTriple_iff_exists_embedding (hG : IsCompactSimpleUnitaryGroup G)
    (hL : (L : Set (Matrix n n ℂ)) = lieAlgebra G)
    {K : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hK : (K : Set (Matrix (Fin 2) (Fin 2) ℂ)) = lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))
    {s : Fin 3 → K} (hs : ∀ a, (s a : Matrix (Fin 2) (Fin 2) ℂ) = diagonalTriple a)
    {t : Fin 3 → Matrix n n ℂ} :
    IsPrincipalTriple G t ↔ ∃ ϱ : K →ₗ⁅ℝ⁆ L, Function.Injective ϱ ∧
      (∀ a, (ϱ (s a) : Matrix n n ℂ) = t a) ∧
      ∀ x : ℂ ⊗[ℝ] L, finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L)
          (1 ⊗ₜ ϱ (s 0) + Complex.I ⊗ₜ ϱ (s 1)))) ≤
        finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) x)) := by
  have hreg (ϱ : K →ₗ⁅ℝ⁆ L) (hϱ : ∀ a, (ϱ (s a) : Matrix n n ℂ) = t a) :
      (∀ x ∈ Submodule.span ℂ (lieAlgebra G),
        finrank ℂ (complexCentralizer G (t 0 + Complex.I • t 1)) ≤
          finrank ℂ (complexCentralizer G x)) ↔
      ∀ x : ℂ ⊗[ℝ] L, finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L)
          (1 ⊗ₜ ϱ (s 0) + Complex.I ⊗ₜ ϱ (s 1)))) ≤
        finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) x)) := by
    have he : finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L)
        (1 ⊗ₜ ϱ (s 0) + Complex.I ⊗ₜ ϱ (s 1)))) =
          finrank ℂ (complexCentralizer G (t 0 + Complex.I • t 1)) :=
      (finrank_ker_ad hG.mem_unitaryGroup hL _).trans <|
        congrArg (fun z => finrank ℂ (complexCentralizer G z)) <|
          (map_add (toSpan L) _ _).trans (by rw [toSpan_tmul, toSpan_tmul, one_smul, hϱ, hϱ])
    rw [← hL, ← range_toSpan, he]
    simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      finrank_ker_ad hG.mem_unitaryGroup hL]
  constructor
  · intro h
    have ⟨ht, ⟨h0, h1, h2⟩, hr⟩ := h
    have hsu {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ K) : X ∈ SU2Rep.su2 :=
      lieAlgebra_specialUnitaryGroup_two.le (hK.le hX)
    have hmem {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ K) : tripleMap t X ∈ L := by
      obtain ⟨a, b, c, rfl⟩ := SU2Rep.mem_su2_iff_exists.1 (hsu hX)
      rw [tripleMap_su2Mat]
      have ht' (a) : t a ∈ L := hL.ge (ht a)
      exact add_mem (add_mem (L.smul_mem _ (ht' 0)) (L.smul_mem _ (ht' 1))) (L.smul_mem _ (ht' 2))
    let ϱ : K →ₗ⁅ℝ⁆ L :=
      { toFun := fun X => ⟨tripleMap t X, hmem X.2⟩
        map_add' := fun X Y => Subtype.ext (map_add (tripleMap t) _ _)
        map_smul' := fun c X => Subtype.ext (map_smul (tripleMap t) _ _)
        map_lie' := fun {X Y} => Subtype.ext (tripleMap_commutator h0 h1 h2 (hsu X.2) (hsu Y.2)) }
    have hϱ (a) : (ϱ (s a) : Matrix n n ℂ) = t a :=
      (congrArg (tripleMap t) (hs a)).trans (tripleMap_diagonalTriple a)
    refine ⟨ϱ, (injective_iff_map_eq_zero ϱ).2 fun X hX => Subtype.ext ?_, hϱ, (hreg ϱ hϱ).1 hr⟩
    exact eq_zero_of_tripleMap_eq_zero hG.exists_mul_ne_mul h (hsu X.2) (congrArg Subtype.val hX)
  · rintro ⟨ϱ, -, hϱ, hr⟩
    have hlie (a b c : Fin 3) (h : diagonalTriple a * diagonalTriple b -
        diagonalTriple b * diagonalTriple a = diagonalTriple c) : t a * t b - t b * t a = t c := by
      have h' : ⁅s a, s b⁆ = s c := Subtype.ext (by
        rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, hs, hs, hs, h])
      rw [← hϱ, ← hϱ, ← hϱ, ← h', LieHom.map_lie, LieSubalgebra.coe_bracket,
        LieRing.of_associative_ring_bracket]
    exact ⟨fun a => hϱ a ▸ hL.le (ϱ (s a)).2, ⟨hlie 0 1 2 diagonalTriple_rel.1,
      hlie 1 2 0 diagonalTriple_rel.2.1, hlie 2 0 1 diagonalTriple_rel.2.2⟩, (hreg ϱ hϱ).2 hr⟩

end FurtherTheory.PrincipalTriple
