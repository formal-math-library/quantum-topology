/-
Ideals of different components of a Dynkin diagram commute.
-/
import Canon.Published2.DynkinComponent

/-!
# Ideals of the components of a Dynkin diagram

The ideals that belong to the components of the Dynkin diagram of a Lie algebra with Chevalley
generators commute with each other.
-/

namespace Published2.DynkinComponent

/-- In a finite-dimensional Lie algebra an element that commutes with two members of an `sl₂`-triple
commutes with the third. -/
theorem lie_eq_zero (K : Type*) {L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {h x y z : L} (hs : IsSl2Triple h x y) (hy : ⁅y, z⁆ = 0)
    (hh : ⁅h, z⁆ = 0) : ⁅x, z⁆ = 0 := by
  by_contra hne
  have P : hs.symm.HasPrimitiveVectorWith ⁅x, z⁆ (-2 : K) := by
    refine ⟨hne, ?_, ?_⟩
    · rw [neg_lie, leibniz_lie, hh, lie_zero, add_zero, hs.lie_h_e_smul K, smul_lie, neg_smul]
    · rw [leibniz_lie, hy, lie_zero, add_zero, ← lie_skew y x, hs.lie_e_f, neg_lie, hh, neg_zero]
  obtain ⟨n, hn⟩ := P.exists_nat
  have : ((n + 2 : ℕ) : K) = 0 := by
    push_cast
    rw [← hn]
    ring
  exact absurd (Nat.cast_eq_zero.1 this) (by omega)

variable {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [Fintype ι] {H : LieSubalgebra K L} {α : ι → Module.Dual K H} {e f : ι → L} {C : Matrix ι ι ℤ}

omit [CharZero K] [FiniteDimensional K L] in
/-- A Lie subalgebra with generators `T` is an ideal if the brackets of generators of the whole Lie
algebra with `T` lie in it. -/
theorem lie_mem_lieSpan {G T : Set L} (hG : LieSubalgebra.lieSpan K L G = ⊤)
    (h : ∀ x ∈ G, ∀ t ∈ T, ⁅x, t⁆ ∈ LieSubalgebra.lieSpan K L T) (x : L) {y : L}
    (hy : y ∈ LieSubalgebra.lieSpan K L T) : ⁅x, y⁆ ∈ LieSubalgebra.lieSpan K L T := by
  have hx : x ∈ (LieSubalgebra.lieSpan K L T).normalizer := by
    have : (⊤ : LieSubalgebra K L) ≤ (LieSubalgebra.lieSpan K L T).normalizer := by
      rw [← hG, LieSubalgebra.lieSpan_le]
      refine fun x hx => (LieSubalgebra.mem_normalizer_iff _ x).2 fun y hy => ?_
      induction hy using LieSubalgebra.lieSpan_induction with
      | mem t ht => exact h x hx t ht
      | zero => rw [lie_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
      | smul a u _ hu => rw [lie_smul]; exact LieSubalgebra.smul_mem _ a hu
      | lie u v hu' hv' hu hv =>
        rw [leibniz_lie]
        exact add_mem (LieSubalgebra.lie_mem _ hu hv') (LieSubalgebra.lie_mem _ hu' hv)
    exact this trivial
  exact (LieSubalgebra.mem_normalizer_iff _ x).1 hx y hy

variable (K L) in
omit [CharZero K] [FiniteDimensional K L] in
/-- The elements that commute with an ideal are an ideal. -/
def centralizer (I : LieIdeal K L) : LieIdeal K L where
  carrier := {x | ∀ y ∈ I, ⁅x, y⁆ = 0}
  add_mem' hx hy z hz := by rw [add_lie, hx z hz, hy z hz, add_zero]
  zero_mem' z _ := zero_lie z
  smul_mem' a x hx z hz := by rw [smul_lie, hx z hz, smul_zero]
  lie_mem {x y} hy z hz := by
    rw [lie_lie, hy z hz, lie_zero, hy _ (lie_mem_right K L I x z hz), sub_zero]

/-- Chevalley generators of different components commute. -/
theorem lie_eq_zero_of_ne (h : H.IsChevalleyGenerators α e f)
    (hC : ∀ i j, ⁅⁅e i, f i⁆, e j⁆ = (C i j : K) • e j) {c c' : C.dynkinGraph.ConnectedComponent}
    (hc : c ≠ c') {x y : L} (hx : x ∈ e '' c.supp ∪ f '' c.supp)
    (hy : y ∈ e '' c'.supp ∪ f '' c'.supp) : ⁅x, y⁆ = 0 := by
  obtain ⟨-, h1, h2, -⟩ := h
  have hne : ∀ i ∈ c.supp, ∀ j ∈ c'.supp, i ≠ j ∧ C i j = 0 := by
    rintro i rfl j rfl
    have hij : i ≠ j := fun h => hc (congrArg _ h)
    refine ⟨hij, ?_⟩
    by_contra h
    exact hc (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl h⟩)))
  have hee : ∀ i ∈ c.supp, ∀ j ∈ c'.supp, ⁅⁅e i, f i⁆, e j⁆ = 0 := fun i hi j hj => by
    rw [hC, (hne i hi j hj).2, Int.cast_zero, zero_smul]
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hy with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · refine lie_eq_zero K (h1 i).2.1 ?_ (hee i hi j hj)
    rw [← lie_skew, h2 j i (hne i hi j hj).1.symm, neg_zero]
  · exact h2 i j (hne i hi j hj).1
  · rw [← lie_skew, h2 j i (hne i hi j hj).1.symm, neg_zero]
  · refine lie_eq_zero K (h1 i).2.1.symm (h2 i j (hne i hi j hj).1) ?_
    have h3 := (h1 j).2.2 ⟨_, (h1 i).1⟩
    rw [hee i hi j hj] at h3
    have h0 : α j ⟨_, (h1 i).1⟩ = 0 := (smul_eq_zero.1 h3.1.symm).resolve_right (h1 j).2.1.e_ne_zero
    rw [neg_lie, h3.2, h0, zero_smul, neg_zero, neg_zero]

/-- The ideals of different components commute. -/
theorem lie_ideal_ideal (h : H.IsChevalleyGenerators α e f)
    (hC : ∀ i j, ⁅⁅e i, f i⁆, e j⁆ = (C i j : K) • e j) {c c' : C.dynkinGraph.ConnectedComponent}
    (hc : c ≠ c') : ⁅ideal h hC c, ideal h hC c'⁆ = ⊥ := by
  set T := e '' c'.supp ∪ f '' c'.supp with hT
  -- the generators of a component span an ideal
  have hS : ∀ x : L, ∀ y ∈ LieSubalgebra.lieSpan K L T, ⁅x, y⁆ ∈ LieSubalgebra.lieSpan K L T := by
    refine fun x y hy => lie_mem_lieSpan h.2.2.2 (fun x hx t ht => ?_) x hy
    rcases hx with (hx | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · rcases ht with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · rw [((h.2.1 j).2.2 ⟨x, hx⟩).1]
        exact LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨j, hj, rfl⟩))
      · rw [((h.2.1 j).2.2 ⟨x, hx⟩).2]
        exact neg_mem (LieSubalgebra.smul_mem _ _
          (LieSubalgebra.subset_lieSpan (Or.inr ⟨j, hj, rfl⟩)))
    · by_cases hi : C.dynkinGraph.connectedComponentMk i = c'
      · exact LieSubalgebra.lie_mem _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, hi, rfl⟩))
          (LieSubalgebra.subset_lieSpan ht)
      · rw [lie_eq_zero_of_ne h hC hi (Or.inl ⟨i, rfl, rfl⟩) ht]
        exact zero_mem _
    · by_cases hi : C.dynkinGraph.connectedComponentMk i = c'
      · exact LieSubalgebra.lie_mem _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, hi, rfl⟩))
          (LieSubalgebra.subset_lieSpan ht)
      · rw [lie_eq_zero_of_ne h hC hi (Or.inr ⟨i, rfl, rfl⟩) ht]
        exact zero_mem _
  let S : LieIdeal K L := { LieSubalgebra.lieSpan K L T with lie_mem := fun {x y} hy => hS x y hy }
  have hle : ideal h hC c' ≤ S := LieSubmodule.lieSpan_le.2 LieSubalgebra.subset_lieSpan
  have hZ : ideal h hC c ≤ centralizer K L S := LieSubmodule.lieSpan_le.2 fun x hx y hy => by
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem t ht => exact lie_eq_zero_of_ne h hC hc hx ht
    | zero => exact lie_zero x
    | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
    | smul a u _ hu => rw [lie_smul, hu, smul_zero]
    | lie u v _ _ hu hv => rw [leibniz_lie, hu, hv, zero_lie, lie_zero, add_zero]
  exact LieSubmodule.lie_eq_bot_iff _ _ |>.2 fun x hx y hy => hZ hx y (hle hy)

end Published2.DynkinComponent
