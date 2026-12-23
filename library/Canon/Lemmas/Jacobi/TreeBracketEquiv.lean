import Canon.Lemmas.Jacobi.TreeOfWord
import Canon.Lemmas.Jacobi.TreeKernel
import Canon.Lemmas.Jacobi.Forest.Rooted
import Canon.Lemmas.Algebra.Lie.RootTensorDegree

/-!
# Trees and the kernel of the bracket

Over a field of characteristic zero the map from tree diagrams to the free Lie algebra carries
the span of the trees with `n + 1` legs isomorphically onto the kernel `D_n(H)` of the bracket
`H ⊗ L_n(H) → L_{n+1}(H)`. Gluing the roots back is, up to the factor `n + 1`, the inverse: the
tree tensor of the rooted tree of `a ⊗ w` is `a ⊗ w + Ψ(w, a)`, and on the kernel of the bracket
`Ψ(w, a)` adds up to `n` times the tensor.
-/

noncomputable section

open TensorProduct

namespace Jacobi

open TangleDiagram TangleSpace

variable (k : Type*) [Field k] [CharZero k] (m n : ℕ)

/-- The span of the classes of the trees with `n + 1` legs. -/
def treeSpan : Submodule k (TangleSpace k (fun _ : Fin m => SiteKind.asterisk)) :=
  Submodule.span k
    {x | ∃ D : TangleDiagram (Fin m), D.IsTree ∧ Fintype.card D.L = n + 1 ∧ x = of k _ D}

variable {k m n}

omit [CharZero k] in
/-- The map of trees sends the span of the trees with `n + 1` legs into `D_n(H)`. -/
theorem treeMap_mem_bracketKernel {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ treeSpan k m n) :
    treeMap k m x ∈ FreeLieAlgebra.bracketKernelB k (Fin m) n := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, hc, rfl⟩ := hy
    have h := treeTensor_mem_bracketKernel k hD
    rw [hc, Nat.add_sub_cancel] at h
    rwa [treeMap_of_isTree k m hD]
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The rooted tree of a word of degree `n` is in the span of the trees with `n + 1` legs, and
its value is the tensor of the root and the word plus the rerooted tensor. -/
theorem rootedLift_spec (j : Fin m) {w : FreeLieAlgebra k (Fin m)}
    (hw : w ∈ FreeLieAlgebra.gradedPart k (Fin m) n) :
    Forest.rootedLift k (Fin m) j w ∈ treeSpan k m n ∧
      treeMap k m (Forest.rootedLift k (Fin m) j w) =
        Finsupp.single j (1 : k) ⊗ₜ[k] w +
          FreeLieAlgebra.reroot k (Fin m) (Finsupp.single j (1 : k) ⊗ₜ[k] w) := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨D, l, hD, hj, hc, hword⟩ := exists_isTree_word_eq_monomial k t j
    have e : Forest.rootedLift k (Fin m) j (FreeLieAlgebra.monomial k (Fin m) t) = of k _ D := by
      rw [← hword, ← hj, Forest.rootedLift_word hD l]
    rw [e]
    refine ⟨Submodule.subset_span ⟨D, hD, by rw [hc, ht], rfl⟩, ?_⟩
    rw [treeMap_of_isTree k m hD, FreeLieAlgebra.reroot_single_tmul, ← hword, ← hj]
    have e2 : D.treeTensor k = ∑ v : D.L, Finsupp.single (D.site v) (1 : k) ⊗ₜ[k]
        D.graph.word k D.site (Sum.inr v) := rfl
    rw [e2, Diagram.sum_single_tmul_word hD.1 hD.2 D.site (Sum.inr l),
      Diagram.word_of_pair_eq_inr D.graph D.site (D.graph.pair_pair (Sum.inr l)),
      FreeLieAlgebra.rootTensor_of, add_comm]
  | zero =>
    rw [map_zero]
    refine ⟨zero_mem _, ?_⟩
    simp
  | add a b _ _ ha hb =>
    refine ⟨by rw [map_add]; exact add_mem ha.1 hb.1, ?_⟩
    rw [map_add, map_add, ha.2, hb.2, TensorProduct.tmul_add, map_add, add_add_add_comm]
  | smul c a _ ha =>
    refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ c ha.1, ?_⟩
    rw [map_smul, map_smul, ha.2, TensorProduct.tmul_smul, map_smul, smul_add]

/-- Gluing the roots back on `H ⊗ L_n(H)` gives combinations of trees with `n + 1` legs, of
value the tensor plus the rerooted tensor. -/
theorem rootedGlue_spec {t : (Fin m →₀ k) ⊗[k] FreeLieAlgebra k (Fin m)}
    (ht : t ∈ LinearMap.range (LinearMap.lTensor (Fin m →₀ k)
      (FreeLieAlgebra.gradedPart k (Fin m) n).subtype)) :
    Forest.rootedGlue k (Fin m) t ∈ treeSpan k m n ∧
      treeMap k m (Forest.rootedGlue k (Fin m) t) =
        t + FreeLieAlgebra.reroot k (Fin m) t := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    refine ⟨zero_mem _, ?_⟩
    simp
  | tmul a w =>
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
    induction a using Finsupp.induction_linear with
    | zero =>
      rw [TensorProduct.zero_tmul, map_zero]
      refine ⟨zero_mem _, ?_⟩
      simp
    | add a b ha hb =>
      refine ⟨by rw [TensorProduct.add_tmul, map_add]; exact add_mem ha.1 hb.1, ?_⟩
      rw [TensorProduct.add_tmul, map_add, map_add, ha.2, hb.2, map_add, add_add_add_comm]
    | single j c =>
      obtain ⟨h1, h2⟩ := rootedLift_spec (k := k) j w.2
      have hc : Finsupp.single j c = c • Finsupp.single j (1 : k) := by simp
      refine ⟨by rw [Forest.rootedGlue_single_tmul]; exact Submodule.smul_mem _ c h1, ?_⟩
      rw [Forest.rootedGlue_single_tmul, map_smul, h2, hc, ← TensorProduct.smul_tmul',
        map_smul, smul_add]
  | add a b ha hb =>
    refine ⟨by rw [map_add, map_add]; exact add_mem ha.1 hb.1, ?_⟩
    rw [map_add, map_add, map_add, ha.2, hb.2, map_add, add_add_add_comm]

/-- Every element of `D_n(H)` is the value of a combination of trees with `n + 1` legs. -/
theorem exists_mem_treeSpan_treeMap_eq {t : (Fin m →₀ k) ⊗[k] FreeLieAlgebra k (Fin m)}
    (ht : t ∈ FreeLieAlgebra.bracketKernelB k (Fin m) n) :
    ∃ x ∈ treeSpan k m n, treeMap k m x = t := by
  have hr := (FreeLieAlgebra.mem_bracketKernel_iff_tensorBracket.mp ht).1
  obtain ⟨h1, h2⟩ := rootedGlue_spec hr
  refine ⟨((n + 1 : ℕ) : k)⁻¹ • Forest.rootedGlue k (Fin m) t, Submodule.smul_mem _ _ h1, ?_⟩
  have h3 : t + (n : k) • t = ((n + 1 : ℕ) : k) • t := by
    rw [Nat.cast_succ, add_smul, one_smul, add_comm]
  rw [map_smul, h2, FreeLieAlgebra.reroot_eq_smul_of_mem ht, h3, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero), one_smul]

/-- The map of trees carries the span of the trees with `n + 1` legs onto `D_n(H)`. -/
theorem map_treeMap_treeSpan :
    (treeSpan k m n).map (treeMap k m) = FreeLieAlgebra.bracketKernelB k (Fin m) n :=
  le_antisymm (Submodule.map_le_iff_le_comap.mpr fun _ hx => treeMap_mem_bracketKernel hx)
    fun _ ht =>
      let ⟨x, hx, e⟩ := exists_mem_treeSpan_treeMap_eq ht
      ⟨x, hx, e⟩

/-- The map of trees is injective on the span of the trees with `n + 1` legs. -/
theorem injOn_treeMap_treeSpan : Set.InjOn (treeMap k m) (treeSpan k m n) := by
  intro x hx y hy h
  have hle : treeSpan k m n ≤ Submodule.span k
      {z | ∃ D : TangleDiagram (Fin m), D.IsTree ∧ z = of k _ D} :=
    Submodule.span_mono fun _ ⟨D, hD, _, e⟩ => ⟨D, hD, e⟩
  exact sub_eq_zero.mp (Forest.eq_zero_of_treeMap_eq_zero (hle (Submodule.sub_mem _ hx hy))
    (by rw [map_sub, h, sub_self]))

omit [CharZero k] in
/-- A tree has `d` trivalent vertices exactly when it has `d + 2` legs, so the span of the trees
with `d` trivalent vertices is that of the trees with `d + 2` legs. -/
theorem treeSpan_succ_eq_span_card_vertices (d : ℕ) :
    treeSpan k m (d + 1) = Submodule.span k
      {x | ∃ D : TangleDiagram (Fin m), D.IsTree ∧ Fintype.card D.V = d ∧ x = of k _ D} := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro x ⟨D, hD, hc, e⟩
    have := hD.card_add_two_eq_card
    exact ⟨D, hD, by omega, e⟩
  · rintro x ⟨D, hD, hc, e⟩
    have := hD.card_add_two_eq_card
    exact ⟨D, hD, by omega, e⟩

/-- The map of trees, times a scalar other than zero, is a bijection from the span of the trees
with `d` trivalent vertices to `D_{d+1}(H)`. -/
theorem bijOn_smul_treeMap {c : k} (hc : c ≠ 0) (d : ℕ) :
    Set.BijOn (fun x => c • treeMap k m x)
      (Submodule.span k {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk) |
        ∃ D : TangleDiagram (Fin m), D.IsTree ∧ Fintype.card D.V = d ∧ x = of k _ D} :
          Set (TangleSpace k (fun _ : Fin m => SiteKind.asterisk))) (FreeLieAlgebra.bracketKernelB k (Fin m) (d + 1)) := by
  rw [← treeSpan_succ_eq_span_card_vertices]
  refine ⟨fun x hx => Submodule.smul_mem _ c (treeMap_mem_bracketKernel hx),
    fun x hx y hy h => injOn_treeMap_treeSpan hx hy (smul_right_injective _ hc h), fun t ht => ?_⟩
  obtain ⟨x, hx, e⟩ := exists_mem_treeSpan_treeMap_eq ht
  exact ⟨c⁻¹ • x, Submodule.smul_mem _ _ hx, by simp [map_smul, e, smul_smul, hc]⟩

end Jacobi

end
