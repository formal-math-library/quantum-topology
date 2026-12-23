import Canon.Jacobi.CompletedDiffOp
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.Jacobi.FullOpenAlgebra

/-!
# The diagrammatic differential operators on open Jacobi diagrams

The operator `Jacobi.FullOpenSpace.diffOp` is computed on the classes of two graphs as the sum
over all gluings. A gluing of a graph `C` with `k` legs keeps the trivalent vertices and uses up
`k` legs of the other graph, so it changes the degree by the degree of `C` less `k`; when `C` is
strutless, the degrees of `C` and of the other graph are at most four times the degree of the
result. Hence the sum that defines the operator `Jacobi.FullOpenSpace.completedDiffOp` on the
completed algebra is finite, and its terms are computed.

The strutless elements are closed under the product, and contain the unit.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open GradedCompletion

variable {R : Type*} [CommRing R]

/-! ### The gluing operator on classes of graphs -/

/-- The operator on the classes of two graphs on standard sets: the sum over all ways of gluing
the legs of the first to legs of the second. -/
theorem diffOp_of_of (n a n' b : ℕ) (C : Diagram (Fin n) (Fin a))
    (D : Diagram (Fin n') (Fin b)) :
    diffOp R (of R n a C) (of R n' b D) =
      ∑ φ : Fin a ↪ Fin b, cls R ((C.sum D).glue (Diagram.matching φ)
        ((C.sum D).glueValid_of_involutive (Diagram.matching_matching φ))) := by
  rw [diffOp, liftSpace_of, LinearMap.flip_apply, liftSpace_of, LinearMap.flip_apply,
    glueNamed_of_of]

/-- The operator on the classes of two graphs: `∂_C D` is the sum, over the injective maps `φ`
from the legs of `C` to the legs of `D`, of the class of the graph in which every leg `l` of `C`
is glued to the leg `φ l` of `D`. -/
theorem diffOp_cls_cls {V W L M : Type*} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M] (C : Diagram V L)
    (D : Diagram W M) :
    diffOp R (cls R C) (cls R D) =
      ∑ φ : L ↪ M, cls R ((C.sum D).glue (Diagram.matching φ)
        ((C.sum D).glueValid_of_involutive (Diagram.matching_matching φ))) := by
  rw [cls, cls, diffOp_of_of]
  refine (Fintype.sum_equiv
    (Equiv.embeddingCongr (Fintype.equivFin L) (Fintype.equivFin M)) _ _ fun φ => ?_).symm
  exact (cls_glue_sum_rename C D (Fintype.equivFin V) (Fintype.equivFin L) (Fintype.equivFin W)
    (Fintype.equivFin M) φ _ (fun l => by simp)).symm

/-- The operator of a graph with more legs than the graph it is applied to is zero. -/
theorem diffOp_cls_cls_of_card_lt {V W L M : Type*} [Fintype V] [Fintype W] [Fintype L]
    [Fintype M] [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M] (C : Diagram V L)
    (D : Diagram W M) (h : Fintype.card M < Fintype.card L) :
    diffOp R (cls R C) (cls R D) = 0 := by
  rw [diffOp_cls_cls]
  have := Function.Embedding.isEmpty_of_card_lt h
  exact Finset.sum_of_isEmpty _

/-! ### The terms of a given degree -/

@[simp]
theorem degreeTerm_of (n a b : ℕ) (D : Diagram (Fin a) (Fin b)) :
    degreeTerm R n (of R a b D) = if a + b = 2 * n then of R a b D else 0 :=
  lift_of _ _ _ _ a b D

/-- The term of degree `n` of the class of a graph is the class when the graph has `2 * n`
vertices, and zero otherwise. -/
theorem degreeTerm_cls {V L : Type*} [Fintype V] [Fintype L] (n : ℕ) (D : Diagram V L) :
    degreeTerm R n (cls R D) =
      if Fintype.card V + Fintype.card L = 2 * n then cls R D else 0 :=
  degreeTerm_of n _ _ _

/-- The term of degree `n` of an element of the part of degree `j` is the element itself when
`j = n` and zero otherwise. -/
theorem degreeTerm_of_mem {j : ℕ} {x : FullOpenSpace R} (hx : x ∈ degreePart R j) (n : ℕ) :
    degreeTerm R n x = if j = n then x else 0 := by
  refine Submodule.span_induction (p := fun x _ => degreeTerm R n x = if j = n then x else 0)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, b, D, hD, rfl⟩
    rw [degreeTerm_of]
    by_cases h : j = n
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [map_zero, ite_self]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
    split_ifs
    · rfl
    · rw [add_zero]
  · intro r x _ hx
    rw [map_smul, hx]
    split_ifs
    · rfl
    · rw [smul_zero]

/-- The gluings of a graph with `t` trivalent vertices and `k` legs into a graph with `s`
trivalent vertices and `l` legs have `t + s` trivalent vertices and `l - k` legs. -/
theorem degreeTerm_diffOp_of_of (n t k s l : ℕ) (C : Diagram (Fin t) (Fin k))
    (D : Diagram (Fin s) (Fin l)) :
    degreeTerm R n (diffOp R (of R t k C) (of R s l D)) =
      if t + s + l = 2 * n + k then diffOp R (of R t k C) (of R s l D) else 0 := by
  rw [diffOp_of_of, map_sum]
  by_cases h : t + s + l = 2 * n + k
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [degreeTerm_cls, if_pos]
    have := Diagram.card_matching_fixed φ
    simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
    omega
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun φ _ => ?_
    rw [degreeTerm_cls, if_neg]
    have := Diagram.card_matching_fixed φ
    simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
    omega

/-- The operator of a graph `C` with `t` trivalent vertices and `k` legs changes the degree by
the degree of `C` less `k`: on an element of degree `j`, the term of degree `n` of the value is
the whole value when `t + 2 j = 2 n + k`, and zero otherwise. -/
theorem degreeTerm_diffOp_of {t k j : ℕ} (C : Diagram (Fin t) (Fin k)) {x : FullOpenSpace R}
    (hx : x ∈ degreePart R j) (n : ℕ) :
    degreeTerm R n (diffOp R (of R t k C) x) =
      if t + 2 * j = 2 * n + k then diffOp R (of R t k C) x else 0 := by
  refine Submodule.span_induction
    (p := fun x _ => degreeTerm R n (diffOp R (of R t k C) x) =
      if t + 2 * j = 2 * n + k then diffOp R (of R t k C) x else 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, l, D, hD, rfl⟩
    rw [degreeTerm_diffOp_of_of]
    by_cases h : t + 2 * j = 2 * n + k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [map_zero, map_zero, ite_self]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
    split_ifs
    · rfl
    · rw [add_zero]
  · intro r x _ hx
    rw [map_smul, map_smul, hx]
    split_ifs
    · rfl
    · rw [smul_zero]

/-- A strutless graph cannot be glued into a graph so as to give a result of degree `n` when its
degree, or the degree of the other graph, is greater than `4 n`. -/
theorem diffOp_of_eq_zero_of_lt {t k m j n : ℕ} (C : Diagram (Fin t) (Fin k))
    (hC : C.LegsOnVertices) (hm : t + k = 2 * m) {x : FullOpenSpace R} (hx : x ∈ degreePart R j)
    (hn : t + 2 * j = 2 * n + k) (hlt : 4 * n < m ∨ 4 * n < j) :
    diffOp R (of R t k C) x = 0 := by
  refine Submodule.span_induction (p := fun x _ => diffOp R (of R t k C) x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, l, D, hD, rfl⟩
    rw [diffOp_of_of]
    have hk := hC.card_le
    rw [Fintype.card_fin, Fintype.card_fin] at hk
    have : IsEmpty (Fin k ↪ Fin l) :=
      Function.Embedding.isEmpty_of_card_lt (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    exact Finset.sum_of_isEmpty _
  · rw [map_zero]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro r x _ hx
    rw [map_smul, hx, smul_zero]

/-- The term of degree `m` of a combination of strutless diagrams, applied to a term of degree
`j`, has no part of degree `n` when `m` or `j` is greater than `4 n`. -/
theorem degreeTerm_diffOp_degreeTerm_eq_zero {m j n : ℕ} {c x : FullOpenSpace R}
    (hc : c ∈ strutlessSpan R) (hx : x ∈ degreePart R j) (hlt : 4 * n < m ∨ 4 * n < j) :
    degreeTerm R n (diffOp R (degreeTerm R m c) x) = 0 := by
  refine Submodule.span_induction
    (p := fun c _ => degreeTerm R n (diffOp R (degreeTerm R m c) x) = 0) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨t, k, C, hC, rfl⟩
    rw [degreeTerm_of]
    split_ifs with hm
    · rw [degreeTerm_diffOp_of C hx]
      split_ifs with hn
      · exact diffOp_of_eq_zero_of_lt C hC hm hx hn hlt
      · rfl
    · rw [map_zero, LinearMap.zero_apply, map_zero]
  · rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
  · intro c c' _ _ hc hc'
    rw [map_add, map_add, LinearMap.add_apply, map_add, hc, hc', add_zero]
  · intro r c _ hc
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, hc, smul_zero]

/-- A strutless term of degree `m`, applied to a term of degree `j`, has no part of degree `n`
when `m` or `j` is greater than `4 n`. -/
theorem degreeTerm_diffOp_eq_zero {m j n : ℕ} {c x : FullOpenSpace R}
    (hc : c ∈ strutlessSpan R) (hcm : c ∈ degreePart R m) (hx : x ∈ degreePart R j)
    (hlt : 4 * n < m ∨ 4 * n < j) : degreeTerm R n (diffOp R c x) = 0 := by
  have h := degreeTerm_diffOp_degreeTerm_eq_zero hc hx hlt (m := m)
  rwa [degreeTerm_of_mem hcm, if_pos rfl] at h

/-! ### The terms of the operator on the completed algebra -/

/-- The terms of degree `m` of `C` and of degree `j` of `D` contribute nothing to the term of
degree `n` of `∂_C D` when `m` or `j` is greater than `4 n`. -/
theorem diffOpTerm_eq_zero {n m j : ℕ} (hlt : 4 * n < m ∨ 4 * n < j) :
    diffOpTerm R n m j = 0 :=
  LinearMap.ext fun C => LinearMap.ext fun D =>
    degreeTerm_diffOp_eq_zero (C.2 m) (component_mem m C.1) (component_mem j D) hlt

/-- Only finitely many pairs of degrees contribute to the term of degree `n` of `∂_C D`. -/
theorem support_diffOpTerm_subset (n : ℕ) :
    Function.support (fun p : ℕ × ℕ => diffOpTerm R n p.1 p.2) ⊆
      ↑(Finset.range (4 * n + 1) ×ˢ Finset.range (4 * n + 1)) := by
  intro p hp
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe, Finset.mem_range,
    Finset.mem_range]
  by_contra h
  exact hp (diffOpTerm_eq_zero (by omega))

theorem component_completedDiffOp_eq_sum_apply (C : strutlessSeries R) (D : Completed R)
    (n : ℕ) :
    component (degreePart R) n (completedDiffOp R C D) =
      (∑ p ∈ termDegrees n, diffOpTerm R n p.1 p.2) C D := by
  rw [component_apply, completedDiffOp, LinearMap.mk₂_apply, PowerSeries.coeff_mk]

/-- The term of degree `n` of `∂_C D`: the sum of the parts of degree `n` of the gluings of the
terms of `C` into the terms of `D`, of the degrees up to `4 n`. -/
theorem component_completedDiffOp (C : strutlessSeries R) (D : Completed R) (n : ℕ) :
    component (degreePart R) n (completedDiffOp R C D) =
      ∑ m ∈ Finset.range (4 * n + 1), ∑ j ∈ Finset.range (4 * n + 1),
        degreeTerm R n (diffOp R (component (degreePart R) m C.1)
          (component (degreePart R) j D)) := by
  rw [component_completedDiffOp_eq_sum_apply, termDegrees, LinearMap.sum_apply,
    LinearMap.sum_apply, Finset.sum_product]
  rfl

/-- The sum that gives the term of degree `n` of `∂_C D` may be taken over the terms of `C` and
of `D` of all degrees up to any bound `N ≥ 4 n`: the further terms contribute nothing. -/
theorem component_completedDiffOp_of_le (C : strutlessSeries R) (D : Completed R) {n N : ℕ}
    (hN : 4 * n ≤ N) :
    component (degreePart R) n (completedDiffOp R C D) =
      ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        degreeTerm R n (diffOp R (component (degreePart R) m C.1)
          (component (degreePart R) j D)) := by
  rw [component_completedDiffOp]
  have hsub : Finset.range (4 * n + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_subset_range.mpr (by omega)
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (Finset.sum_subset hsub fun m _ hm => ?_)
  · refine Finset.sum_subset hsub fun j _ hj => ?_
    rw [Finset.mem_range] at hj
    exact degreeTerm_diffOp_eq_zero (C.2 m) (component_mem m C.1) (component_mem j D)
      (Or.inr (by omega))
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.mem_range] at hm
    exact degreeTerm_diffOp_eq_zero (C.2 m) (component_mem m C.1) (component_mem j D)
      (Or.inl (by omega))

/-- The term of degree `n` of `∂_C D` is the sum, over all pairs of degrees `m` and `j`, of the
part of degree `n` of the gluings of the term of degree `m` of `C` into the term of degree `j`
of `D`; only finitely many pairs contribute. -/
theorem component_completedDiffOp_eq_finsum (C : strutlessSeries R) (D : Completed R) (n : ℕ) :
    component (degreePart R) n (completedDiffOp R C D) =
      ∑ᶠ p : ℕ × ℕ, degreeTerm R n (diffOp R (component (degreePart R) p.1 C.1)
        (component (degreePart R) p.2 D)) := by
  have hsupp : Function.support (fun p : ℕ × ℕ => degreeTerm R n
      (diffOp R (component (degreePart R) p.1 C.1) (component (degreePart R) p.2 D))) ⊆
      ↑(Finset.range (4 * n + 1) ×ˢ Finset.range (4 * n + 1)) := by
    intro p hp
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe, Finset.mem_range,
      Finset.mem_range]
    by_contra h
    exact hp (degreeTerm_diffOp_eq_zero (C.2 p.1) (component_mem p.1 C.1) (component_mem p.2 D)
      (by omega))
  rw [component_completedDiffOp, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_product]

/-! ### Strutless diagrams and strutless series -/

theorem of_mem_strutlessSpan {n m : ℕ} {D : Diagram (Fin n) (Fin m)} (hD : D.LegsOnVertices) :
    of R n m D ∈ strutlessSpan R :=
  Submodule.subset_span ⟨n, m, D, hD, rfl⟩

/-- The class of a strutless graph is a combination of strutless diagrams. -/
theorem cls_mem_strutlessSpan {V L : Type*} [Fintype V] [Fintype L] {D : Diagram V L}
    (hD : D.LegsOnVertices) : cls R D ∈ strutlessSpan R :=
  of_mem_strutlessSpan (hD.rename _ _)

/-- The empty diagram is strutless. -/
theorem one_mem_strutlessSpan : (1 : FullOpenSpace R) ∈ strutlessSpan R :=
  of_mem_strutlessSpan fun l => l.elim0

/-- The disjoint union of strutless diagrams is strutless. -/
theorem mul_mem_strutlessSpan {x y : FullOpenSpace R} (hx : x ∈ strutlessSpan R)
    (hy : y ∈ strutlessSpan R) : x * y ∈ strutlessSpan R := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, a, D, hDs, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n', b, E, hEs, rfl⟩ := hy
      rw [of_mul_of]
      exact cls_mem_strutlessSpan (hDs.sum hEs)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- The term of degree `d` of a combination of strutless diagrams is a combination of strutless
diagrams of degree `d`. -/
theorem degreeTerm_mem_span_of_mem_strutlessSpan {x : FullOpenSpace R} (hx : x ∈ strutlessSpan R)
    (d : ℕ) :
    degreeTerm R d x ∈ Submodule.span R {y | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
      n + m = 2 * d ∧ D.LegsOnVertices ∧ y = of R n m D} := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, D, hD, rfl⟩ := hx
    rw [degreeTerm_of]
    split_ifs with h
    · exact Submodule.subset_span ⟨n, m, D, h, hD, rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The unit of the completed algebra, the empty diagram, is a strutless element. -/
theorem one_mem_strutlessSeries : (1 : Completed R) ∈ strutlessSeries R := by
  intro d
  rw [component_one]
  split_ifs with h
  · exact one_mem_strutlessSpan
  · exact Submodule.zero_mem _

/-- The product of two strutless elements of the completed algebra is strutless. -/
theorem mul_mem_strutlessSeries {C C' : Completed R} (hC : C ∈ strutlessSeries R)
    (hC' : C' ∈ strutlessSeries R) : C * C' ∈ strutlessSeries R := by
  intro d
  rw [component_mul]
  exact Submodule.sum_mem _ fun p _ => mul_mem_strutlessSpan (hC p.1) (hC' p.2)

theorem component_diagram {V L : Type*} [Fintype V] [Fintype L] (D : Diagram V L) (d : ℕ)
    (h : Fintype.card V + Fintype.card L = 2 * d) (e : ℕ) :
    component (degreePart R) e (Completed.diagram R D d h) = if e = d then cls R D else 0 :=
  component_ofHomogeneous d e _

/-- A strutless graph is a strutless element of the completed algebra. -/
theorem diagram_mem_strutlessSeries {V L : Type*} [Fintype V] [Fintype L] {D : Diagram V L}
    (hD : D.LegsOnVertices) (d : ℕ) (h : Fintype.card V + Fintype.card L = 2 * d) :
    Completed.diagram R D d h ∈ strutlessSeries R := by
  intro e
  rw [component_diagram]
  split_ifs with he
  · exact cls_mem_strutlessSpan hD
  · exact Submodule.zero_mem _

/-! ### The operator of the empty diagram and of a single diagram -/

/-- The class of a graph without vertices and legs is the unit. -/
theorem of_zero_zero (D : Diagram (Fin 0) (Fin 0)) : of R 0 0 D = 1 := by
  rw [one_def, Diagram.eq_of_isEmpty D (Diagram.nil (Fin 0) (Fin 0))]

/-- The operator of the empty diagram is the identity. -/
theorem diffOp_one (x : FullOpenSpace R) : diffOp R 1 x = x := by
  induction x using induction_on with
  | h0 => rw [map_zero]
  | hadd x y hx hy => rw [map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, hx]
  | hof s l D =>
    have φ₀ : Fin 0 ↪ Fin l := ⟨fun c => c.elim0, fun c => c.elim0⟩
    rw [one_def, diffOp_of_of, Fintype.sum_eq_single φ₀
      (fun φ hφ => absurd (DFunLike.ext _ _ fun c => c.elim0) hφ),
      Diagram.glue_sum_of_isEmpty, cls_map, cls_fin]

/-- A combination of diagrams of degree zero is a multiple of the empty diagram, and acts by
multiplication. -/
theorem diffOp_of_mem_degreePart_zero {c : FullOpenSpace R} (hc : c ∈ degreePart R 0)
    (x : FullOpenSpace R) : diffOp R c x = c * x := by
  refine Submodule.span_induction (p := fun c _ => diffOp R c x = c * x) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨a, b, D, hD, rfl⟩
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [of_zero_zero, diffOp_one, one_mul]
  · rw [map_zero, LinearMap.zero_apply, zero_mul]
  · intro c c' _ _ hc hc'
    rw [map_add, LinearMap.add_apply, hc, hc', add_mul]
  · intro r c _ hc
    rw [map_smul, LinearMap.smul_apply, hc, smul_mul_assoc]

/-- The operator of a strutless graph `C` with `|L|` legs and degree `m` has degree `m - |L|`:
the term of degree `n` of `∂_C D` is `∂_C` of the term of `D` of the degree `j` with
`n + |L| = m + j`. -/
theorem component_completedDiffOp_diagram {V L : Type*} [Fintype V] [Fintype L] (C : Diagram V L)
    {m : ℕ} (hm : Fintype.card V + Fintype.card L = 2 * m)
    (hC : Completed.diagram R C m hm ∈ strutlessSeries R) (D : Completed R) {n j : ℕ}
    (hn : n + Fintype.card L = m + j) :
    component (degreePart R) n (completedDiffOp R ⟨Completed.diagram R C m hm, hC⟩ D) =
      diffOp R (cls R C) (component (degreePart R) j D) := by
  rw [component_completedDiffOp_of_le _ D (N := 4 * n + m + j) (by omega),
    Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single j]
    · rw [component_diagram, if_pos rfl, cls, degreeTerm_diffOp_of _ (component_mem j D),
        if_pos (by omega)]
    · intro j' _ hj'
      rw [component_diagram, if_pos rfl, cls, degreeTerm_diffOp_of _ (component_mem j' D),
        if_neg (by omega)]
    · intro hj
      exact absurd (Finset.mem_range.mpr (by omega)) hj
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [component_diagram, if_neg hm', map_zero, LinearMap.zero_apply, map_zero]
  · intro hm'
    exact absurd (Finset.mem_range.mpr (by omega)) hm'

/-- The operator of a strutless graph `C` with `|L|` legs and degree `m` has no term of degree
`n` when `n + |L| < m`. -/
theorem component_completedDiffOp_diagram_eq_zero {V L : Type*} [Fintype V] [Fintype L]
    (C : Diagram V L) {m : ℕ} (hm : Fintype.card V + Fintype.card L = 2 * m)
    (hC : Completed.diagram R C m hm ∈ strutlessSeries R) (D : Completed R) {n : ℕ}
    (hn : n + Fintype.card L < m) :
    component (degreePart R) n (completedDiffOp R ⟨Completed.diagram R C m hm, hC⟩ D) = 0 := by
  rw [component_completedDiffOp]
  refine Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun j' _ => ?_
  rw [component_diagram]
  split_ifs with h
  · rw [cls, degreeTerm_diffOp_of _ (component_mem j' D), if_neg (by omega)]
  · rw [map_zero, LinearMap.zero_apply, map_zero]

/-- The operator of the unit is the identity. -/
theorem completedDiffOp_one (h : (1 : Completed R) ∈ strutlessSeries R) (D : Completed R) :
    completedDiffOp R ⟨1, h⟩ D = D := by
  have h' : Completed.diagram R (Diagram.nil (Fin 0) (Fin 0)) 0 (by simp) ∈ strutlessSeries R := by
    rw [← Completed.one_eq_diagram]
    exact h
  have e : (⟨1, h⟩ : strutlessSeries R) =
      ⟨Completed.diagram R (Diagram.nil (Fin 0) (Fin 0)) 0 (by simp), h'⟩ :=
    Subtype.ext Completed.one_eq_diagram
  rw [e]
  refine GradedCompletion.ext fun n => ?_
  rw [component_completedDiffOp_diagram _ _ h' D (j := n) (by simp), cls_fin, ← one_def,
    diffOp_one]

/-- The term of degree zero of `∂_C D` is the product of the terms of degree zero of `C` and of
`D`: a strutless diagram with a leg has a trivalent vertex, and no gluing removes it. -/
theorem component_zero_completedDiffOp (C : strutlessSeries R) (D : Completed R) :
    component (degreePart R) 0 (completedDiffOp R C D) =
      component (degreePart R) 0 C.1 * component (degreePart R) 0 D := by
  have h := SetLike.mul_mem_graded (component_mem 0 C.1) (component_mem 0 D)
  rw [component_completedDiffOp, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
    Finset.sum_singleton, diffOp_of_mem_degreePart_zero (component_mem 0 C.1),
    degreeTerm_of_mem h 0, if_pos rfl]

/-- On two diagrams the operator is the sum of all ways of gluing: for a strutless graph `C` of
degree `m` and a graph `D` of degree `j`, `∂_C D` is the sum, over the injective maps `φ` from
the legs of `C` to the legs of `D`, of the graph in which every leg `l` of `C` is glued to the
leg `φ l` of `D`; its degree `n` is `m + j` less the number of legs of `C`. -/
theorem completedDiffOp_diagram_diagram {V W L M : Type*} [Fintype V] [Fintype W] [Fintype L]
    [Fintype M] [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M] (C : Diagram V L)
    (D : Diagram W M) {m j n : ℕ} (hm : Fintype.card V + Fintype.card L = 2 * m)
    (hj : Fintype.card W + Fintype.card M = 2 * j) (hn : n + Fintype.card L = m + j)
    (hC : Completed.diagram R C m hm ∈ strutlessSeries R) :
    completedDiffOp R ⟨Completed.diagram R C m hm, hC⟩ (Completed.diagram R D j hj) =
      ∑ φ : L ↪ M, Completed.diagram R ((C.sum D).glue (Diagram.matching φ)
        ((C.sum D).glueValid_of_involutive (Diagram.matching_matching φ))) n
        (Diagram.card_glue_sum hm hj hn φ) := by
  refine GradedCompletion.ext fun n' => ?_
  rw [map_sum]
  simp only [component_diagram]
  by_cases hlt : n' + Fintype.card L < m
  · rw [component_completedDiffOp_diagram_eq_zero C hm hC _ hlt]
    exact (Finset.sum_eq_zero fun φ _ => if_neg (by omega)).symm
  · rw [component_completedDiffOp_diagram C hm hC _
      (j := n' + Fintype.card L - m) (by omega), component_diagram]
    by_cases hn' : n' = n
    · rw [if_pos (by omega), diffOp_cls_cls]
      exact Finset.sum_congr rfl fun φ _ => (if_pos hn').symm
    · rw [if_neg (by omega), map_zero]
      exact (Finset.sum_eq_zero fun φ _ => if_neg hn').symm

/-- When the strutless graph `C` has more legs than the graph `D`, the value `∂_C D` is zero. -/
theorem completedDiffOp_diagram_diagram_of_card_lt {V W L M : Type*} [Fintype V] [Fintype W]
    [Fintype L] [Fintype M] [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M]
    (C : Diagram V L) (D : Diagram W M) {m j : ℕ} (hm : Fintype.card V + Fintype.card L = 2 * m)
    (hj : Fintype.card W + Fintype.card M = 2 * j)
    (hC : Completed.diagram R C m hm ∈ strutlessSeries R)
    (hlt : Fintype.card M < Fintype.card L) :
    completedDiffOp R ⟨Completed.diagram R C m hm, hC⟩ (Completed.diagram R D j hj) = 0 := by
  refine GradedCompletion.ext fun n' => ?_
  rw [map_zero]
  by_cases h : n' + Fintype.card L < m
  · exact component_completedDiffOp_diagram_eq_zero C hm hC _ h
  · rw [component_completedDiffOp_diagram C hm hC _
      (j := n' + Fintype.card L - m) (by omega), component_diagram]
    split_ifs
    · exact diffOp_cls_cls_of_card_lt C D hlt
    · rw [map_zero]

end FullOpenSpace

end Jacobi

end
