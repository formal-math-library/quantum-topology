/-
Representations over a point of a central subring.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Charts
import Canon.Lemmas.Unicity.DimBound
import Mathlib.RingTheory.Nakayama

/-!
# Representations over a point of a central subring

Let an algebra over `Z` be spanned by `m ^ 2` elements, with `Z` acting faithfully.  Over every
point of `Z` it has an irreducible representation, and it maps onto the `m × m` matrices over a
point if and only if all representations over that point have dimension at least `m`.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheory.QuiverAzumaya

/-- Homomorphisms out of an Azumaya algebra over a field are injective. -/
theorem injective_of_isAzumaya {K B C : Type*} [Field K] [Ring B] [Algebra K B] [Ring C]
    [Nontrivial C] [hB : IsAzumaya K B] (ψ : B →+* C) : Function.Injective ψ := by
  refine (injective_iff_map_eq_zero ψ).2 fun b hb => by_contra fun hb0 => ?_
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hb0
  obtain ⟨t, ht⟩ := hB.bij.2 (f.smulRight 1)
  have key : ∀ t : B ⊗[K] Bᵐᵒᵖ, ψ (AlgHom.mulLeftRight K B t b) = 0 := fun t => by
    induction t with
    | zero => simp
    | tmul u v => simp [hb]
    | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add, hu, hv, add_zero]
  have := key t
  rw [ht] at this
  simp [hf] at this

variable {K Z A : Type*} [Field K] [CommRing Z] [Ring A] [Algebra Z A] [Algebra K Z] [Algebra K A]
  [IsScalarTower K Z A]

/-- **A point of a central subring has an irreducible representation.** -/
theorem exists_surjective_matrix [IsAlgClosed K] [Module.Finite Z A] [FaithfulSMul Z A]
    (x : Z →ₐ[K] K) : ∃ (r : ℕ) (ρ : A →ₐ[K] Matrix (Fin r) (Fin r) K), r ≠ 0 ∧
      Function.Surjective ρ ∧ ∀ z, ρ (algebraMap Z A z) = Matrix.scalar (Fin r) (x z) := by
  let I : Ideal A := Ideal.span (algebraMap Z A '' (RingHom.ker x))
  have hI : I ≠ ⊤ := by
    intro h
    have hle : (⊤ : Submodule Z A) ≤ RingHom.ker x • ⊤ := fun y _ => by
      have hy : y ∈ I := h ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hz, rfl⟩ := hy
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem_smul hz Submodule.mem_top
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ (hy trivial) (hz trivial)
      | smul a y _ hy =>
        refine Submodule.smul_induction_on (hy trivial) (fun c hc n _ => ?_) fun y z hy hz => ?_
        · rw [smul_comm]
          exact Submodule.smul_mem_smul hc Submodule.mem_top
        · rw [smul_add]
          exact Submodule.add_mem _ hy hz
    obtain ⟨z, hz, hz'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _
      Module.Finite.fg_top hle
    have h0 : z = 0 := FaithfulSMul.eq_of_smul_eq_smul fun a : A => by
      rw [hz' a trivial, zero_smul]
    have := RingHom.mem_ker.1 hz
    simp [h0] at this
  obtain ⟨L, hL, hIL⟩ := Ideal.exists_le_maximal I hI
  have hs : IsSimpleModule A (A ⧸ L) := isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hL)
  have hx : ∀ (z : Z) (m : A ⧸ L), z • m = x z • m := fun z m => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L m
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
      ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    have e : z • y - x z • y = y * algebraMap Z A (z - algebraMap K Z (x z)) := by
      rw [map_sub, ← IsScalarTower.algebraMap_apply K Z A, mul_sub, ← Algebra.commutes,
        ← Algebra.commutes, Algebra.smul_def, Algebra.smul_def]
    rw [e]
    exact Ideal.mul_mem_left _ _ (hIL (Ideal.subset_span ⟨_, by simp [RingHom.mem_ker], rfl⟩))
  have hfin : Module.Finite K (A ⧸ L) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Z) (M := A ⧸ L)
    refine ⟨s, top_le_iff.1 fun m _ => ?_⟩
    have hm : m ∈ Submodule.span Z (s : Set (A ⧸ L)) := hs ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ (hy trivial) (hz trivial)
    | smul z y _ hy =>
      rw [hx]
      exact Submodule.smul_mem _ _ (hy trivial)
  have hnt : Nontrivial (A ⧸ L) := IsSimpleModule.nontrivial A _
  let b := Module.finBasis K (A ⧸ L)
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul K K (A ⧸ L)),
    Module.finrank_pos.ne', (LinearMap.toMatrixAlgEquiv b).surjective.comp
      (Unicity.lsmul_surjective K), fun z => ?_⟩
  have e : Algebra.lsmul K K (A ⧸ L) (algebraMap Z A z) = algebraMap K _ (x z) :=
    LinearMap.ext fun m => (algebraMap_smul A z m).trans (hx z m)
  exact (congrArg (LinearMap.toMatrixAlgEquiv b) e).trans
    ((LinearMap.toMatrixAlgEquiv b).commutes _)

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] {a : ι → A}
  (ha : Submodule.span Z (Set.range a) = ⊤) (hcard : Fintype.card ι = Fintype.card n ^ 2)

omit [Fintype ι] [Algebra K Z] [Algebra K A] [IsScalarTower K Z A] in
include ha in
/-- A linear map on a representation over a point that is given on a spanning family is given
everywhere. -/
theorem map_eq_of_span {m : Type*} [Fintype m] [DecidableEq m] {V : Type*} [AddCommGroup V]
    [Module K V] {x : Z →+* K} {ρ : A →+* Matrix m m K}
    (hx : ∀ z, ρ (algebraMap Z A z) = Matrix.scalar m (x z)) (f : Matrix m m K →ₗ[K] V)
    {g : A →+ V} (hg : ∀ z y, g (z • y) = x z • g y) (h : ∀ i, f (ρ (a i)) = g (a i)) (y : A) :
    f (ρ y) = g y := by
  have hy : y ∈ Submodule.span Z (Set.range a) := ha ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
  | smul r y _ hy =>
    rw [Algebra.smul_def, map_mul, hx, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, map_smul,
      hy, ← hg, Algebra.smul_def]

include ha hcard

/-- **An algebra maps onto the matrices over a point** if and only if all its representations over
the point are large enough. -/
theorem hasMatrixPoint_iff_forall_le [IsAlgClosed K] [FaithfulSMul Z A] (x : Z →ₐ[K] K) :
    HasMatrixPoint A n (x : Z →+* K) ↔
      ∀ (r : ℕ) (ρ : A →ₐ[K] Matrix (Fin r) (Fin r) K), r ≠ 0 →
        (∀ z, ρ (algebraMap Z A z) = Matrix.scalar (Fin r) (x z)) → Fintype.card n ≤ r := by
  constructor
  · rintro ⟨ρ, hρ, hx⟩ r π hr hπ
    rcases isEmpty_or_nonempty n with hn | hn
    · simp
    have : NeZero r := ⟨hr⟩
    obtain ⟨c, hc⟩ := exists_basis_matrix ha hcard hρ hx
    have key := map_eq_of_span ha hx (c.constr K fun i => π (a i)) (g := π.toRingHom.toAddMonoidHom)
      (fun z y => show π (z • y) = x z • π y by
        rw [Algebra.smul_def, map_mul, hπ, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul])
      fun i => by
        rw [hc, c.constr_basis]
        rfl
    let φ : Matrix n n K →ₐ[K] Matrix (Fin r) (Fin r) K :=
      AlgHom.ofLinearMap (c.constr K fun i => π (a i))
        (by simpa using key 1) fun y z => by
          obtain ⟨y, rfl⟩ := hρ y
          obtain ⟨z, rfl⟩ := hρ z
          rw [← map_mul, key, key, key]
          exact map_mul π y z
    have e := LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.toRingHom.injective
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
    simpa only [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, ← sq] using e
  · intro h
    have : Module.Finite Z A := ⟨ha ▸ Submodule.fg_span (Set.finite_range a)⟩
    obtain ⟨r, ρ, hr, hρ, hx⟩ := exists_surjective_matrix (A := A) x
    have h₁ := h r ρ hr hx
    have h₂ : r ^ 2 ≤ Fintype.card n ^ 2 := by
      have e := finrank_range_le_card (R := K) (b := fun i => ρ (a i))
      have ht : Submodule.span K (Set.range fun i => ρ (a i)) = ⊤ := top_le_iff.1 fun y _ => by
        obtain ⟨y, rfl⟩ := hρ y
        refine (Submodule.Quotient.mk_eq_zero _).1 (map_eq_of_span (ρ := ρ.toRingHom) ha hx
          (Submodule.mkQ _) (g := 0) (by simp) (fun i => ?_) y)
        exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)
      rw [Set.finrank, ht, finrank_top, Module.finrank_matrix, hcard] at e
      simpa [← sq] using e
    have e : Fintype.card (Fin r) = Fintype.card n := by
      rw [Fintype.card_fin]
      exact le_antisymm ((Nat.pow_le_pow_iff_left two_ne_zero).1 h₂) h₁
    let E := Matrix.reindexAlgEquiv K K (Fintype.equivOfCardEq e)
    exact ⟨(E.toAlgHom.comp ρ).toRingHom, E.surjective.comp hρ, fun z =>
      (congrArg E (hx z)).trans (E.commutes _)⟩

/-- **The matrices in codimension one.**  If an algebra maps onto the matrices over the points where
`h` and one of two coprime functions do not vanish, then it does over all points where `h` does not
vanish. -/
theorem hasMatrixPoint_of_coprime [IsAlgClosed K] [FaithfulSMul Z A] [IsDomain Z]
    [Algebra.FiniteType K Z] [Nonempty n] {h f g : Z} (hf : f ≠ 0) (hfg : ∀ c, f ∣ g * c → f ∣ c)
    (H : ∀ x : Z →ₐ[K] K, x h ≠ 0 → x f ≠ 0 ∨ x g ≠ 0 → HasMatrixPoint A n (x : Z →+* K))
    (x : Z →ₐ[K] K) (hx : x h ≠ 0) : HasMatrixPoint A n (x : Z →+* K) := by
  refine (hasMatrixPoint_iff_forall_le ha hcard x).2 fun r π hr hπ => ?_
  have hh : h ≠ 0 := fun h0 => hx (by rw [h0, map_zero])
  let := (x : Z →+* K).toAlgebra
  have := isAzumaya_tensor_of_hasMatrixPoint ha hcard hh hf hfg H K (IsUnit.mk0 _ hx)
  have H' : ∀ y : Z →ₐ[K] K, y (h * f) ≠ 0 → HasMatrixPoint A n (y : Z →+* K) := fun y hy => by
    rw [map_mul] at hy
    exact H y (left_ne_zero_of_mul hy) (.inl (right_ne_zero_of_mul hy))
  let b : Module.Basis ι Z A :=
    .mk (linearIndependent_of_hasMatrixPoint ha hcard (mul_ne_zero hh hf) H') ha.ge
  let ψ : K ⊗[Z] A →ₐ[K] Matrix (Fin r) (Fin r) K :=
    Algebra.TensorProduct.lift (Algebra.ofId K _)
      ({ π.toRingHom with commutes' := hπ } : A →ₐ[Z] Matrix (Fin r) (Fin r) K)
      fun c y => Algebra.commutes c _
  have : NeZero r := ⟨hr⟩
  have e := LinearMap.finrank_le_finrank_of_injective (f := ψ.toLinearMap)
    (injective_of_isAzumaya (K := K) ψ.toRingHom)
  refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
  rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis K b), hcard] at e
  simpa only [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, ← sq] using e

end FurtherTheory.QuiverAzumaya

end
