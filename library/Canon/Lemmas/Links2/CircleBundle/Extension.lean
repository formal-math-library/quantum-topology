import Canon.Lemmas.SingularHomology.SimplexChain
import Mathlib.Topology.TietzeExtension

/-!
# Functions on the boundary of a triangle

## Main result

* `Published2.CircleBundle.exists_extension`: continuous functions on the sides of a triangle that
  agree at the vertices extend to the triangle, if their values lie in the line, in a disc or in
  another space with Tietze's extension property.
-/

namespace Published2.CircleBundle

open AlgebraicTopology stdSimplex

/-- A point of a segment at which a barycentric coordinate is zero is an end. -/
theorem eq_vertex_of_apply_eq_zero {s : stdSimplex ℝ (Fin 2)} {a : Fin 2} (h : s a = 0) :
    s = vertex a.rev := by
  have h1 : s 0 + s 1 = 1 := (Fin.sum_univ_two _).symm.trans s.2.2
  ext i
  fin_cases a <;> fin_cases i <;> simp_all [vertex]

/-- Functions on the sides of a triangle that agree at the vertices extend to the triangle. -/
theorem exists_extension {Y : Type*} [TopologicalSpace Y] [TietzeExtension.{0} Y]
    {f : Fin 3 → C(stdSimplex ℝ (Fin 2), Y)}
    (h : ∀ i j a b, i.succAbove a = j.succAbove b → f i (vertex a) = f j (vertex b)) :
    ∃ F : C(stdSimplex ℝ (Fin 3), Y), ∀ i t, F (stdFace i t) = f i t := by
  let q (x : Σ _ : Fin 3, stdSimplex ℝ (Fin 2)) : stdSimplex ℝ (Fin 3) := stdFace x.1 x.2
  have hq : Continuous q := continuous_sigma fun i => (stdFace i).continuous
  have key : ∀ x y, q x = q y → f x.1 x.2 = f y.1 y.2 := by
    rintro ⟨i, s⟩ ⟨j, t⟩ e
    have e : stdFace i s = stdFace j t := e
    rcases eq_or_ne i j with rfl | hij
    · rw [stdFace_injective i e]
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hij.symm
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hij
    have hs : s a = 0 := by rw [← stdFace_apply_succAbove i s a, ha, e, stdFace_apply_self]
    have ht : t b = 0 := by rw [← stdFace_apply_succAbove j t b, hb, ← e, stdFace_apply_self]
    have hv : ∀ (i j : Fin 3) (a b : Fin 2), i.succAbove a = j → j.succAbove b = i →
        i.succAbove a.rev = j.succAbove b.rev := by decide
    show f i s = f j t
    rw [eq_vertex_of_apply_eq_zero hs, eq_vertex_of_apply_eq_zero ht]
    exact h i j _ _ (hv i j a b ha hb)
  let π : C(Σ _ : Fin 3, stdSimplex ℝ (Fin 2), Set.range q) :=
    ⟨Set.rangeFactorization q, hq.subtype_mk _⟩
  let g : C(Σ _ : Fin 3, stdSimplex ℝ (Fin 2), Y) :=
    ⟨fun x => f x.1 x.2, continuous_sigma fun i => (f i).continuous⟩
  have hπ : Topology.IsQuotientMap π :=
    π.continuous.isClosedMap.isQuotientMap π.continuous Set.rangeFactorization_surjective
  have hg : Function.FactorsThrough g π := fun x y e => key x y (congrArg Subtype.val e)
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hq).isClosed (hπ.lift g hg)
  refine ⟨F, fun i t => ?_⟩
  have h1 := DFunLike.congr_fun hF (π ⟨i, t⟩)
  have h2 := DFunLike.congr_fun (hπ.lift_comp g hg) ⟨i, t⟩
  exact h1.trans h2

end Published2.CircleBundle
