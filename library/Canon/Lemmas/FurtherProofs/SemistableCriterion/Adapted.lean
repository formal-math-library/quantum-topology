/-
Bases adapted to a subspace, and lattices at a place.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Basic
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Determinant

/-!
# Adapted bases

A basis in two parts is adapted to a subspace when its first part is a basis of the subspace.  The
lattice of any basis at a place is the lattice of an adapted one, because the local ring is a
principal ideal domain: so a lattice cuts out lattices in subspaces and in quotients.

## Main results

* `CurveField.exists_isAdapted`: adapted bases of lattices.
* `CurveField.IsAdapted.det`: the determinant of two adapted bases.
-/

open AlgebraicSet Module

namespace CurveField

section Field

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {m n : Type*}
  {W : Submodule K V}

/-- A basis in two parts, the first of which is one of the subspace. -/
def IsAdapted (W : Submodule K V) (b : Basis (m ⊕ n) K V) : Prop :=
  ∀ v, v ∈ W ↔ ∀ j, b.repr v (Sum.inr j) = 0

/-- A basis of a subspace and one of the quotient make an adapted basis. -/
theorem isAdapted_sumQuot (c : Basis m K W) (d : Basis n K (V ⧸ W)) :
    IsAdapted W (c.sumQuot d) := fun v => by
  simp only [Basis.sumQuot_repr_inr]
  rw [← Submodule.Quotient.mk_eq_zero W, ← Submodule.mkQ_apply, ← d.repr.map_eq_zero_iff,
    Finsupp.ext_iff]
  rfl

namespace IsAdapted

variable {b : Basis (m ⊕ n) K V}

/-- The members of the first part lie in the subspace. -/
theorem inl_mem (h : IsAdapted W b) (i : m) : b (Sum.inl i) ∈ W :=
  (h _).2 fun j => by simp

section Sub

variable [Fintype m]

/-- The first part as a basis of the subspace. -/
noncomputable def subBasis (h : IsAdapted W b) : Basis m K W :=
  Basis.ofEquivFun <| LinearEquiv.ofBijective
    ((LinearMap.pi fun i => b.coord (Sum.inl i)).comp W.subtype) ⟨fun v w hvw => Subtype.ext <|
      b.ext_elem fun i => by
        rcases i with i | j
        · exact congrFun hvw i
        · rw [(h _).1 v.2, (h _).1 w.2], fun f =>
      ⟨∑ i, f i • ⟨b (Sum.inl i), h.inl_mem i⟩, funext fun i => by
        classical
        simp [Finsupp.single_apply]⟩⟩

/-- The coordinates in the subspace. -/
@[simp]
theorem subBasis_repr (h : IsAdapted W b) (w : W) (i : m) :
    h.subBasis.repr w i = b.repr w (Sum.inl i) :=
  rfl

/-- The members of the basis of the subspace. -/
@[simp]
theorem coe_subBasis (h : IsAdapted W b) (i : m) : (h.subBasis i : V) = b (Sum.inl i) := by
  classical
  have : h.subBasis i = ⟨b (Sum.inl i), h.inl_mem i⟩ := h.subBasis.ext_elem fun j => by
    simp [Finsupp.single_apply]
  rw [this]

end Sub

section Quotient

variable [Fintype n]

/-- The second part as a basis of the quotient. -/
noncomputable def quotBasis (h : IsAdapted W b) : Basis n K (V ⧸ W) :=
  Basis.ofEquivFun <| LinearEquiv.ofBijective
    (W.liftQ (LinearMap.pi fun j => b.coord (Sum.inr j)) fun v hv => funext ((h v).1 hv))
    ⟨(injective_iff_map_eq_zero _).2 fun v hv => by
      obtain ⟨v, rfl⟩ := W.mkQ_surjective v
      exact (Submodule.Quotient.mk_eq_zero W).2 ((h v).2 fun j => congrFun hv j), fun f =>
      ⟨W.mkQ (∑ j, f j • b (Sum.inr j)), funext fun j => by
        classical
        change b.repr (∑ j, f j • b (Sum.inr j)) (Sum.inr j) = f j
        simp [Finsupp.single_apply]⟩⟩

/-- The coordinates in the quotient. -/
@[simp]
theorem quotBasis_repr (h : IsAdapted W b) (v : V) (j : n) :
    h.quotBasis.repr (Submodule.Quotient.mk v) j = b.repr v (Sum.inr j) :=
  rfl

/-- The members of the basis of the quotient. -/
theorem quotBasis_apply (h : IsAdapted W b) (j : n) : h.quotBasis j = W.mkQ (b (Sum.inr j)) := by
  classical
  exact h.quotBasis.ext_elem fun i => by simp [Finsupp.single_apply]

end Quotient

/-- **The determinant of two adapted bases** is the product of those of their parts. -/
theorem det [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {b' : Basis (m ⊕ n) K V}
    (h : IsAdapted W b) (h' : IsAdapted W b') :
    b.det b' = h.subBasis.det h'.subBasis * h.quotBasis.det h'.quotBasis := by
  have hM : b.toMatrix b' = Matrix.fromBlocks (h.subBasis.toMatrix h'.subBasis)
      (Matrix.of fun i j => b.repr (b' (Sum.inr j)) (Sum.inl i)) 0
      (h.quotBasis.toMatrix h'.quotBasis) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Basis.toMatrix_apply]
    · simp [Basis.toMatrix_apply]
    · simpa [Basis.toMatrix_apply] using (h _).1 (h'.inl_mem j) i
    · simp [Basis.toMatrix_apply, h'.quotBasis_apply]
  rw [Basis.det_apply, hM, Matrix.det_fromBlocks_zero₂₁, ← Basis.det_apply, ← Basis.det_apply]

end IsAdapted

/-- Over a principal ideal domain with fraction field `K` the vectors with integral coordinates in
one basis are those with integral coordinates in an adapted basis. -/
theorem exists_isAdapted_forall_repr {R ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Algebra R K] [IsFractionRing R K] [Finite ι] (W : Submodule K V)
    (b : Basis ι K V) : ∃ (p q : ℕ) (b' : Basis (Fin p ⊕ Fin q) K V), IsAdapted W b' ∧
      ∀ v, (∀ i, b'.repr v i ∈ (algebraMap R K).range) ↔
        ∀ i, b.repr v i ∈ (algebraMap R K).range := by
  let _ := Module.compHom V (algebraMap R K)
  have _ : IsScalarTower R K V := .of_algebraMap_smul fun _ _ => rfl
  let M : Submodule R V := Submodule.span R (Set.range b)
  have hMb : ∀ v, v ∈ M ↔ ∀ i, b.repr v i ∈ (algebraMap R K).range := fun v =>
    b.mem_span_iff_repr_mem R v
  have hM : Submodule.IsLattice K M :=
    ⟨Submodule.fg_span (Set.finite_range b), by rw [Submodule.span_span_of_tower, b.span_eq]⟩
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  let N : Submodule R M := (W.restrictScalars R).comap M.subtype
  have hN : Module.IsTorsionFree R (M ⧸ N) := .of_smul_eq_zero fun r v hv => by
    obtain ⟨v, rfl⟩ := N.mkQ_surjective v
    rw [← map_smul] at hv
    have h1 : algebraMap R K r • (v : V) ∈ W := (Submodule.Quotient.mk_eq_zero N).1 hv
    rw [or_iff_not_imp_left]
    exact fun hr => (Submodule.Quotient.mk_eq_zero N).2
      ((W.smul_mem_iff (by simpa using hr)).1 h1)
  let b₀ := (Module.finBasis R N).sumQuot (Module.finBasis R (M ⧸ N))
  have hb₀ : ∀ (v : M) i, (b₀.extendOfIsLattice K).repr (v : V) i =
      algebraMap R K (b₀.repr v i) := fun v i => by
    have h : (v : V) = ∑ i, algebraMap R K (b₀.repr v i) • b₀.extendOfIsLattice K i := by
      conv_lhs => rw [← b₀.sum_repr v, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Basis.extendOfIsLattice_apply]; rfl
    rw [h, Basis.repr_sum_self]
  refine ⟨_, _, b₀.extendOfIsLattice K, fun v => ⟨fun hv j => ?_, fun hv => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
      fun i => b.repr v i
    have hav : algebraMap R K a • v ∈ M := (hMb _).2 fun i => by
      obtain ⟨r, hr⟩ := ha i
      exact ⟨r, by rw [hr, map_smul, Finsupp.smul_apply, algebraMap_smul]⟩
    have h1 := hb₀ ⟨_, hav⟩ (Sum.inr j)
    rw [Basis.sumQuot_repr_inr_of_mem _ _ _ (show (⟨_, hav⟩ : M) ∈ N from W.smul_mem _ hv),
      map_zero, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simp)
  · rw [← (b₀.extendOfIsLattice K).sum_repr v, Fintype.sum_sum_type]
    simp only [hv, zero_smul, Finset.sum_const_zero, add_zero]
    refine W.sum_mem fun i _ => W.smul_mem _ ?_
    rw [Basis.extendOfIsLattice_apply, Basis.sumQuot_inl]
    exact (Module.finBasis R N i).2
  · rw [← hMb]
    refine ⟨fun h => ?_, fun h i => hb₀ ⟨v, h⟩ i ▸ ⟨_, rfl⟩⟩
    rw [← (b₀.extendOfIsLattice K).sum_repr v]
    refine M.sum_mem fun i _ => ?_
    obtain ⟨r, hr⟩ := h i
    rw [← hr, Basis.extendOfIsLattice_apply]
    exact M.smul_mem r (b₀ i).2

end Field

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {m n : Type*} {W : Submodule K V} {b : Basis (m ⊕ n) K V}

/-- The lattice cut out in the subspace. -/
theorem IsAdapted.comap_basisLattice [Fintype m] (h : IsAdapted W b) (x : Place k K) :
    (basisLattice b x).comap (W.subtype.restrictScalars k) = basisLattice h.subBasis x := by
  ext w
  simp only [Submodule.mem_comap, LinearMap.coe_restrictScalars, Submodule.subtype_apply,
    mem_basisLattice, subBasis_repr, Sum.forall, and_iff_left_iff_imp]
  exact fun _ j => ((h _).1 w.2 j).symm ▸ zero_mem x.ring

/-- The lattice cut out in the quotient. -/
theorem IsAdapted.map_basisLattice [Fintype n] (h : IsAdapted W b) (x : Place k K) :
    (basisLattice b x).map (W.mkQ.restrictScalars k) = basisLattice h.quotBasis x := by
  ext v
  constructor
  · rintro ⟨v, hv, rfl⟩ j
    exact hv (Sum.inr j)
  · intro hv
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    refine ⟨∑ j, b.repr v (Sum.inr j) • b (Sum.inr j), ?_, h.quotBasis.ext_elem fun j => ?_⟩
    · classical
      rintro (i | i)
      · simp [zero_mem]
      · simpa [Finsupp.single_apply] using hv i
    · classical
      simp [Finsupp.single_apply]

/-- **Adapted bases of a lattice.** -/
theorem exists_isAdapted {ι : Type*} [Finite ι] (W : Submodule K V) (b : Basis ι K V)
    (x : Place k K) : ∃ b' : Basis (Fin (finrank K W) ⊕ Fin (finrank K (V ⧸ W))) K V,
      IsAdapted W b' ∧ basisLattice b x = basisLattice b' x := by
  obtain ⟨p, q, b', h, hb'⟩ := exists_isAdapted_forall_repr (R := x.ring) W b
  have hp : p = finrank K W := by rw [finrank_eq_card_basis h.subBasis, Fintype.card_fin]
  have hq : q = finrank K (V ⧸ W) := by rw [finrank_eq_card_basis h.quotBasis, Fintype.card_fin]
  subst hp hq
  refine ⟨b', h, Submodule.ext fun v => ?_⟩
  have hr : ∀ f : K, f ∈ x.ring ↔ f ∈ (algebraMap x.ring K).range := fun f =>
    ⟨fun hf => ⟨⟨f, hf⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  simp only [mem_basisLattice, hr]
  exact (hb' v).symm

end CurveField
