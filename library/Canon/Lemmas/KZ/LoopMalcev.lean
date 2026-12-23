/-
The completed group algebra of loops of configurations is the completed chord diagram algebra.
-/
import Canon.Lemmas.GroupTheory.GroupAlgebraCompletion
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The completed group algebra of loops and completed horizontal chord diagrams

The Knizhnik–Zamolodchikov holonomy extends, in exactly one way respecting the filtrations, to an
isomorphism from the completed group algebra of loops of configurations at any base point onto
the completed algebra of horizontal chord diagrams; it identifies the completed powers of the
augmentation ideal with the filtration by degree, and the Malcev Lie algebra with the series all
of whose terms come from the Drinfeld–Kohno Lie algebra.

## Main results

* `KZ.exists_loopCompletionEquiv`.
* `KZ.mem_malcevLie_loop_iff`.
-/

open MonoidAlgebra GroupAlgebra ChordDiagram GradedCompletion Group.GroupAlgebraCompletion

noncomputable section

namespace KZ

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- An element of the completion and a series are related when the holonomy of every
representative modulo the `d`-th power agrees with the series below degree `d`. -/
theorem existsUnique_value (z : Group.GroupAlgebraCompletion ℂ (LoopGroup x)) :
    ∃! y : GradedCompletion (HorizontalAlgebra.gradedPart ℂ n), ∀ (d : ℕ)
      (a : MonoidAlgebra ℂ (LoopGroup x)), proj ℂ _ d z = Ideal.Quotient.mk _ a →
        lin ℂ (loopHolonomy x) a - y ∈ degreeGE (HorizontalAlgebra.gradedPart ℂ n) d := by
  obtain ⟨a, ha, hc⟩ := exists_sequence z
  obtain ⟨y, hy, huniq⟩ := existsUnique_limit_loopHolonomy a hc
  refine ⟨y, fun d b hb => ?_, fun y' hy' => huniq y' fun d => hy' d (a d) (ha d)⟩
  have h : b - a d ∈ augPow ℂ (LoopGroup x) d := mk_eq_mk_iff.1 (hb.symm.trans (ha d))
  have h' := (lin_loopHolonomy_mem_degreeGE_iff (x := x) _ d).2 h
  rw [map_sub] at h'
  convert add_mem h' (hy d) using 1
  abel

/-- The linear extension of the holonomy is multiplicative and unital. -/
theorem lin_loopHolonomy_algebraMap (r : ℂ) :
    lin ℂ (loopHolonomy x) (algebraMap ℂ (MonoidAlgebra ℂ (LoopGroup x)) r) =
      algebraMap ℂ _ r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, one_def, lin_single, one_smul, map_one,
    Algebra.algebraMap_eq_smul_one]

/-- The holonomy on the completed group algebra of loops. -/
def completionHolonomy (x : TopCat.configurationSpace (Fin n) ℂ) :
    Group.GroupAlgebraCompletion ℂ (LoopGroup x) →ₐ[ℂ]
      GradedCompletion (HorizontalAlgebra.gradedPart ℂ n) where
  toFun z := (existsUnique_value z).choose
  map_one' := ((existsUnique_value (x := x) 1).choose_spec.2 1 fun d a ha => by
    rw [map_one, ← map_one (Ideal.Quotient.mk _), eq_comm, mk_eq_mk_iff,
      ← lin_loopHolonomy_mem_degreeGE_iff, map_sub, one_def, lin_single, one_smul, map_one] at ha
    exact ha).symm
  map_zero' := ((existsUnique_value (x := x) 0).choose_spec.2 0 fun d a ha => by
    rw [map_zero, ← map_zero (Ideal.Quotient.mk _), eq_comm, mk_eq_mk_iff,
      ← lin_loopHolonomy_mem_degreeGE_iff, map_sub, map_zero] at ha
    exact ha).symm
  commutes' r := ((existsUnique_value (x := x) (algebraMap ℂ _ r)).choose_spec.2
    (algebraMap ℂ _ r) fun d a ha => by
      rw [AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap, eq_comm, mk_eq_mk_iff,
        ← lin_loopHolonomy_mem_degreeGE_iff, map_sub, lin_loopHolonomy_algebraMap] at ha
      exact ha).symm
  map_mul' z w := ((existsUnique_value (x := x) (z * w)).choose_spec.2
    ((existsUnique_value z).choose * (existsUnique_value w).choose) fun d c hc => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj ℂ _ d z)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (proj ℂ _ d w)
      have hA := (existsUnique_value z).choose_spec.1 d a ha.symm
      have hB := (existsUnique_value w).choose_spec.1 d b hb.symm
      rw [map_mul, ← ha, ← hb, ← map_mul, eq_comm, mk_eq_mk_iff,
        ← lin_loopHolonomy_mem_degreeGE_iff, map_sub, lin_mul] at hc
      set Y := (existsUnique_value z).choose
      set Z := (existsUnique_value w).choose
      have h1 : (lin ℂ (loopHolonomy x) a - Y) * lin ℂ (loopHolonomy x) b ∈
          degreeGE (HorizontalAlgebra.gradedPart ℂ n) (d + 0) :=
        mul_mem_degreeGE hA (by rw [degreeGE_zero]; exact Submodule.mem_top)
      have h2 : Y * (lin ℂ (loopHolonomy x) b - Z) ∈
          degreeGE (HorizontalAlgebra.gradedPart ℂ n) (0 + d) :=
        mul_mem_degreeGE (by rw [degreeGE_zero]; exact Submodule.mem_top) hB
      rw [zero_add] at h2
      convert add_mem hc (add_mem h1 h2) using 1
      rw [sub_mul, mul_sub]
      abel).symm
  map_add' z w := ((existsUnique_value (x := x) (z + w)).choose_spec.2
    ((existsUnique_value z).choose + (existsUnique_value w).choose) fun d c hc => by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj ℂ _ d z)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (proj ℂ _ d w)
      have hA := (existsUnique_value z).choose_spec.1 d a ha.symm
      have hB := (existsUnique_value w).choose_spec.1 d b hb.symm
      rw [map_add, ← ha, ← hb, ← map_add, eq_comm, mk_eq_mk_iff,
        ← lin_loopHolonomy_mem_degreeGE_iff, map_sub, map_add] at hc
      convert add_mem hc (add_mem hA hB) using 1
      abel).symm

/-- The value of the completed holonomy agrees with the holonomy of representatives. -/
theorem lin_sub_completionHolonomy_mem {z : Group.GroupAlgebraCompletion ℂ (LoopGroup x)} {d : ℕ}
    {a : MonoidAlgebra ℂ (LoopGroup x)} (ha : proj ℂ _ d z = Ideal.Quotient.mk _ a) :
    lin ℂ (loopHolonomy x) a - completionHolonomy x z ∈
      degreeGE (HorizontalAlgebra.gradedPart ℂ n) d :=
  (existsUnique_value z).choose_spec.1 d a ha

/-- On the group algebra the completed holonomy is the linear extension of the holonomy. -/
theorem completionHolonomy_of (a : MonoidAlgebra ℂ (LoopGroup x)) :
    completionHolonomy x (Group.GroupAlgebraCompletion.of ℂ _ a) = lin ℂ (loopHolonomy x) a :=
  ((existsUnique_value _).choose_spec.2 _ fun d b hb => by
    have hb' : Ideal.Quotient.mk (augIdeal ℂ (LoopGroup x) ^ d) a = Ideal.Quotient.mk _ b := hb
    rw [eq_comm, mk_eq_mk_iff, ← lin_loopHolonomy_mem_degreeGE_iff, map_sub] at hb'
    exact hb').symm

/-- The completed holonomy takes the completed powers of the augmentation ideal, and nothing
else, into the series without terms of lower degree. -/
theorem completionHolonomy_mem_degreeGE_iff (z : Group.GroupAlgebraCompletion ℂ (LoopGroup x))
    (d : ℕ) : completionHolonomy x z ∈ degreeGE (HorizontalAlgebra.gradedPart ℂ n) d ↔
      z ∈ filtration ℂ (LoopGroup x) d := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj ℂ _ d z)
  rw [mem_filtration_iff_sequence ha.symm, ← lin_loopHolonomy_mem_degreeGE_iff]
  have h := lin_sub_completionHolonomy_mem ha.symm
  exact ⟨fun hz => by simpa using add_mem h hz, fun hz => by simpa using sub_mem hz h⟩

/-- The completed holonomy is bijective. -/
theorem bijective_completionHolonomy : Function.Bijective (completionHolonomy x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ext ℂ _ fun d => ?_, fun y => ?_⟩
  · rw [map_zero]
    exact (completionHolonomy_mem_degreeGE_iff z d).1 (by rw [hz]; exact zero_mem _)
  · obtain ⟨a, hc, hy⟩ := exists_coherent_loopHolonomy (x := x) y
    obtain ⟨z, hz⟩ := exists_of_sequence hc
    exact ⟨z, (existsUnique_limit_loopHolonomy a hc).unique
      (fun d => lin_sub_completionHolonomy_mem (hz d)) hy⟩

/-- **The holonomy on the completed group algebra**: it is an isomorphism matching the
filtrations, and the only map of algebras respecting them that extends the holonomy. -/
theorem exists_loopCompletionEquiv (x : TopCat.configurationSpace (Fin n) ℂ) :
    ∃ e : Group.GroupAlgebraCompletion ℂ (LoopGroup x) ≃ₐ[ℂ]
        GradedCompletion (HorizontalAlgebra.gradedPart ℂ n),
      (∀ g, e (Group.GroupAlgebraCompletion.of ℂ _ (single g 1)) = loopHolonomy x g) ∧
      (∀ z d, e z ∈ degreeGE (HorizontalAlgebra.gradedPart ℂ n) d ↔
        z ∈ filtration ℂ (LoopGroup x) d) ∧
      (∀ z d a, proj ℂ _ d z = Ideal.Quotient.mk _ a →
        lin ℂ (loopHolonomy x) a - e z ∈ degreeGE (HorizontalAlgebra.gradedPart ℂ n) d) ∧
      ∀ Φ : Group.GroupAlgebraCompletion ℂ (LoopGroup x) →ₐ[ℂ]
          GradedCompletion (HorizontalAlgebra.gradedPart ℂ n),
        (∀ g, Φ (Group.GroupAlgebraCompletion.of ℂ _ (single g 1)) = loopHolonomy x g) →
        (∀ d, ∀ z ∈ filtration ℂ (LoopGroup x) d,
          Φ z ∈ degreeGE (HorizontalAlgebra.gradedPart ℂ n) d) →
        Φ = e.toAlgHom := by
  refine ⟨AlgEquiv.ofBijective _ bijective_completionHolonomy, fun g => ?_,
    completionHolonomy_mem_degreeGE_iff, fun z d a => lin_sub_completionHolonomy_mem,
    fun Φ h1 h2 => AlgHom.ext fun z => ?_⟩
  · refine (completionHolonomy_of (single g 1)).trans ?_
    rw [lin_single, one_smul]
  · refine ((existsUnique_value z).choose_spec.2 (Φ z) fun d a ha => ?_)
    have e : Φ (Group.GroupAlgebraCompletion.of ℂ _ a) = lin ℂ (loopHolonomy x) a := by
      induction a using MonoidAlgebra.induction_linear generalizing z with
      | zero => simp
      | add b c hb hc =>
        rw [map_add, map_add, map_add,
          hb (Group.GroupAlgebraCompletion.of ℂ _ b) rfl,
          hc (Group.GroupAlgebraCompletion.of ℂ _ c) rfl]
      | single g r =>
        rw [show single g r = r • single g (1 : ℂ) by simp, map_smul, map_smul, h1, map_smul,
          lin_single, one_smul]
    rw [← e, ← map_sub]
    refine h2 d _ ?_
    change proj ℂ _ d (_ - z) = 0
    rw [map_sub, ha]
    exact sub_self _

/-- The Malcev Lie algebra consists of the elements whose completed holonomy has every term in
the Drinfeld–Kohno Lie algebra. -/
theorem mem_malcevLie_loop_iff {z : Group.GroupAlgebraCompletion ℂ (LoopGroup x)}
    {y : GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)}
    (hy : ∀ d a, proj ℂ _ d z = Ideal.Quotient.mk _ a →
      lin ℂ (loopHolonomy x) a - y ∈ degreeGE (HorizontalAlgebra.gradedPart ℂ n) d) :
    z ∈ malcevLie ℂ (LoopGroup x) ↔
      ∀ d, ∃ t ∈ DrinfeldKohnoLieAlgebra.gradedPart ℂ n d,
        DrinfeldKohnoLieAlgebra.toChords ℂ n t =
          component (HorizontalAlgebra.gradedPart ℂ n) d y := by
  obtain ⟨a, ha, -⟩ := exists_sequence z
  rw [mem_malcevLie_iff_sequence ha]
  exact primitive_loop_sequence_iff a fun d => hy d (a d) (ha d)

end KZ

end
