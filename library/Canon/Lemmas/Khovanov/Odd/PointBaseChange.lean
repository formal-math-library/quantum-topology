/-
Point spaces over the integers and over other rings.
-/
import Canon.Lemmas.Khovanov.Odd.CircleCube

/-!
# Change of coefficients in the point model

The ring map `ℤ → R` gives a map of the exterior algebras on the points under which point spaces,
images of `1` and edges correspond, and the point space over `R` is spanned by the image of the one
over `ℤ`.  So signs that make the cube over `ℤ` anticommute make it anticommute over every ring.

* `KhovanovOdd.pointBaseChange`: the map of exterior algebras.
* `KhovanovOdd.pointSpace_le_span_pointBaseChange`: the image spans.
* `KhovanovOdd.IsOddSign.baseChange`: anticommutation over every ring.
-/

namespace KhovanovOdd

open ExteriorAlgebra KhovanovB Function

variable {X A : Type*} [Fintype X] [DecidableEq X]

variable (R : Type*) [CommRing R] (X) in
/-- The map of exterior algebras on the points that the ring map `ℤ → R` induces. -/
noncomputable def pointBaseChange :
    ExteriorAlgebra ℤ (X → ℤ) →ₐ[ℤ] ExteriorAlgebra R (X → R) :=
  lift ℤ ⟨((ι R).toAddMonoidHom.comp ((Int.castAddHom R).compLeft X)).toIntLinearMap,
    fun _ => ι_sq_zero _⟩

variable {R : Type*} [CommRing R]

omit [Fintype X] [DecidableEq X] in
/-- The change of coefficients on a vector. -/
theorem pointBaseChange_ι (v : X → ℤ) :
    pointBaseChange X R (ι ℤ v) = ι R fun x => (v x : R) :=
  (CliffordAlgebra.lift_ι_apply _ _ _).trans rfl

omit [Fintype X] in
/-- The change of coefficients on a difference of points. -/
@[simp]
theorem pointBaseChange_ι_pointDiff (x y : X) :
    pointBaseChange X R (ι ℤ (pointDiff ℤ x y)) = ι R (pointDiff R x y) := by
  rw [pointBaseChange_ι]
  congr 1
  ext z
  simp [pointDiff, Pi.single_apply]

omit [Fintype X] in
/-- The change of coefficients on a basis vector. -/
theorem pointBaseChange_ι_single (x : X) :
    pointBaseChange X R (ι ℤ (Pi.single x 1)) = ι R (Pi.single x 1) := by
  rw [pointBaseChange_ι]
  congr 1
  ext z
  simp [Pi.single_apply]

/-- The change of coefficients keeps the image of `1`. -/
theorem pointBaseChange_pointCollapse_one [Fintype A] [DecidableEq A] (r : A → X) (f : X → A) :
    pointBaseChange X R (pointCollapse ℤ r f 1) = pointCollapse R r f 1 := by
  simp only [pointCollapse, collapse_apply, map_one, one_mul, extraDiffs, List.map_map]
  induction (Finset.univ.filter fun x => ∀ a, r a ≠ x).toList with
  | nil => simp
  | cons x l ih => simp [wedgeList_cons, ih]

omit [Fintype X] in
/-- The change of coefficients keeps point spaces. -/
theorem pointBaseChange_mem_pointSpace {f : X → A} {ω : ExteriorAlgebra ℤ (X → ℤ)}
    (hω : ω ∈ pointSpace ℤ f) : pointBaseChange X R ω ∈ pointSpace R f :=
  mem_pointSpace.2 fun x y hxy => by
    rw [← pointBaseChange_ι_pointDiff, ← map_mul, mem_pointSpace.1 hω x y hxy, map_zero]

/-- **The point space over `R` is spanned by that over `ℤ`.** -/
theorem pointSpace_le_span_pointBaseChange [Fintype A] [DecidableEq A] {f : X → A} {r : A → X}
    (hr : ∀ a, f (r a) = a) :
    pointSpace R f ≤ Submodule.span R (pointBaseChange X R '' pointSpace ℤ f) := by
  set S := Submodule.span R (pointBaseChange X R '' (pointSpace ℤ f : Set _))
  have hvec : ∀ (v : X → R) {y}, y ∈ S → ι R v * y ∈ S := by
    intro v y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ω, hω, rfl⟩ := hy
      rw [pi_eq_sum_univ' v, map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [map_smul, smul_mul_assoc, ← pointBaseChange_ι_single, ← map_mul]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, ι_mul_mem_pointSpace _ hω, rfl⟩)
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  have h1 : pointCollapse R r f 1 ∈ S := by
    rw [← pointBaseChange_pointCollapse_one]
    exact Submodule.subset_span ⟨_, (map_pointCollapse_top hr).le ⟨1, trivial, rfl⟩, rfl⟩
  rintro ω hω
  obtain ⟨ξ, -, rfl⟩ := (map_pointCollapse_top hr).ge hω
  induction ξ using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    exact Submodule.smul_mem _ _ h1
  | add a b ha hb =>
    rw [map_add]
    exact add_mem (ha ((map_pointCollapse_top hr).le ⟨a, trivial, rfl⟩))
      (hb ((map_pointCollapse_top hr).le ⟨b, trivial, rfl⟩))
  | ι_mul x v hx =>
    have hmem := hx ((map_pointCollapse_top hr).le ⟨x, trivial, rfl⟩)
    rw [pointCollapse, collapse_apply] at hmem ⊢
    rw [map_mul, map_apply_ι, mul_assoc]
    exact hvec _ hmem

section Cube

variable {ι' : Type*} [DecidableEq ι'] {Circ : (ι' → Bool) → Type*} [∀ s, DecidableEq (Circ s)]
  {circ : ∀ s, X → Circ s} {p q : ι' → X} {ε : (ι' → Bool) → ι' → ℤˣ}

omit [Fintype X] [DecidableEq ι'] in
/-- The change of coefficients passes an edge. -/
theorem pointBaseChange_pointEdge (s : ι' → Bool) (c : ι') (ω : ExteriorAlgebra ℤ (X → ℤ)) :
    pointBaseChange X R (pointEdge ℤ circ p q s c ω) =
      pointEdge R circ p q s c (pointBaseChange X R ω) := by
  by_cases h : circ s (p c) = circ s (q c)
  · rw [pointEdge_of_eq h, pointEdge_of_eq h]
  · rw [pointEdge_of_ne h, pointEdge_of_ne h, map_mul, pointBaseChange_ι_pointDiff]

/-- **Odd signs over `ℤ` are odd signs over every ring.** -/
theorem IsOddSign.baseChange [∀ s, Fintype (Circ s)] (hsurj : ∀ s, Surjective (circ s))
    (h : IsOddSign ℤ circ p q ε) : IsOddSign R circ p q ε := by
  intro v a b hab ha hb ω hω
  choose r hr using hsurj v
  have hspan : Submodule.span R (pointBaseChange X R '' (pointSpace ℤ (circ v) : Set _)) ≤
      pointSpace R (circ v) := Submodule.span_le.2 (by
    rintro _ ⟨z, hz, rfl⟩
    exact pointBaseChange_mem_pointSpace hz)
  have hmem := pointSpace_le_span_pointBaseChange hr hω
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    simpa only [map_add, map_zsmul, map_zero, pointBaseChange_pointEdge] using
      congrArg (pointBaseChange X R) (h v a b hab ha hb z hz)
  | zero => simp
  | add x y hx hy ihx ihy =>
    simp only [map_add, smul_add]
    rw [add_add_add_comm, ihx (hspan hx), ihy (hspan hy), add_zero]
  | smul c x hx ihx =>
    simp only [map_smul, smul_comm _ c, ← smul_add, ihx (hspan hx), smul_zero]

end Cube

end KhovanovOdd
