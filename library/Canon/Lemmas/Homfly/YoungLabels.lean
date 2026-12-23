/-
The labels of Blanchet's completed Hecke categories and rows of labelled points.
-/
import Canon.Lemmas.Homfly.SUNSkein.YoungLink
import Canon.Lemmas.TensorCat.FullSubcategory
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Young labels and rows of labelled points

* `CategoryTheory.signedRows V`: the objects isomorphic to a row of signed points labelled by the
  members of a family `V`.
* `Homfly.completionLabels s`: the diagrams `μ` with `[j] ≠ 0` for `0 < j < μ₁ + μ₁^∨`; for a
  primitive `2(N+K)`-th root `s` these are the diagrams with `μ₁ + μ₁^∨ ≤ N + K`, the set
  `C_{N,K}` of Blanchet.  For such a diagram the Young morphism is idempotent.
-/

universe w v u t

open CategoryTheory MonoidalCategory

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type t}
  (V : ι → C)

/-- A signed labelled point: the member `V i` for the sign `false`, its dual for `true`. -/
def signedPoint (p : ι × Bool) : C :=
  if p.2 then (V p.1)ᘁ else V p.1

/-- A row of signed labelled points: their tensor product. -/
def signedRow : List (ι × Bool) → C
  | [] => 𝟙_ C
  | p :: l => signedPoint V p ⊗ signedRow l

/-- The objects isomorphic to a row of signed labelled points. -/
def signedRows : ObjectProperty C :=
  fun X => ∃ l : List (ι × Bool), Nonempty (X ≅ signedRow V l)

/-- A single upward labelled point is a row. -/
theorem signedRows_self (i : ι) : signedRows V (V i) :=
  ⟨[(i, false)], ⟨(ρ_ _).symm⟩⟩

/-- A row followed by a row is their tensor product. -/
theorem nonempty_signedRow_append_iso : ∀ l m : List (ι × Bool),
    Nonempty (signedRow V (l ++ m) ≅ signedRow V l ⊗ signedRow V m)
  | [], m => ⟨(λ_ _).symm⟩
  | p :: l, m => by
    obtain ⟨e⟩ := nonempty_signedRow_append_iso l m
    exact ⟨whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm⟩

instance isMonoidal_signedRows : (signedRows V).IsMonoidal where
  prop_unit := ⟨[], ⟨Iso.refl _⟩⟩
  prop_tensor := fun _ _ ⟨l, ⟨e⟩⟩ ⟨m, ⟨e'⟩⟩ =>
    ⟨l ++ m, ⟨(e ⊗ᵢ e') ≪≫ (nonempty_signedRow_append_iso V l m).some.symm⟩⟩

variable [BraidedCategory C]

/-- The dual of a row is the reversed row of opposite signs. -/
theorem nonempty_signedRow_dual_iso : ∀ l : List (ι × Bool),
    Nonempty ((signedRow V l)ᘁ ≅ signedRow V (l.reverse.map fun p => (p.1, !p.2)))
  | [] => ⟨rightDualIso (RightRigidCategory.rightDual (C := C) (𝟙_ C)).exact exactPairingUnit⟩
  | (i, b) :: l => by
    obtain ⟨e⟩ := nonempty_signedRow_dual_iso l
    obtain ⟨e'⟩ := nonempty_signedRow_append_iso V
      (l.reverse.map fun p => (p.1, !p.2)) [(i, !b)]
    obtain ⟨d⟩ : Nonempty ((signedPoint V (i, b))ᘁ ≅ signedPoint V (i, !b)) := by
      cases b
      · exact ⟨Iso.refl _⟩
      · exact ⟨rightDualIso (HasRightDual.exact (X := ((V i)ᘁ : C)))
          (BraidedCategory.exactPairing_swap (V i) ((V i)ᘁ : C))⟩
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    exact ⟨rightDualTensorIso _ _ ≪≫ (e ⊗ᵢ (d ≪≫ (ρ_ _).symm)) ≪≫ e'.symm⟩

/-- The objects isomorphic to rows are closed under duals. -/
theorem signedRows_rightDual {X : C} (h : signedRows V X) : signedRows V (Xᘁ) := by
  obtain ⟨l, ⟨e⟩⟩ := h
  obtain ⟨f⟩ := nonempty_signedRow_dual_iso V l
  exact ⟨_, ⟨rightDualIso (HasRightDual.exact (X := X)) (exactPairingCongrLeft e) ≪≫ f⟩⟩

end CategoryTheory

namespace Homfly

variable {k : Type w} [Field k]

/-- The diagrams `μ` such that no quantum integer `[j]` with `0 < j < μ₁ + μ₁^∨` is zero, `μ₁` the
length of the first row and `μ₁^∨` that of the first column.  When `s` is a primitive
`2(N+K)`-th root of unity this is `μ₁ + μ₁^∨ ≤ N + K`, Blanchet's set `C_{N,K}`. -/
def completionLabels (s : kˣ) : Set YoungDiagram :=
  {μ | ∀ j : ℕ, 0 < j → j < μ.rowLen 0 + μ.colLen 0 → QuantumGroup.qInt s j ≠ 0}

/-- The quantum hook lengths of a label do not vanish. -/
theorem hookProduct_ne_zero_of_mem {s : kˣ} {μ : YoungDiagram} (h : μ ∈ completionLabels s) :
    hookProduct s μ ≠ 0 := by
  rw [hookProduct]
  refine Finset.prod_ne_zero_iff.2 fun c hc => ?_
  obtain ⟨i, j⟩ := c
  have hi := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells (i, j)).1 hc)
  have hj := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells (i, j)).1 hc)
  have h₃ := μ.rowLen_anti 0 i (Nat.zero_le i)
  have h₄ := μ.colLen_anti 0 j (Nat.zero_le j)
  refine h _ ?_ ?_ <;> simp only [YoungDiagram.hookLength] <;> omega

/-- A label has an idempotent Young morphism on an object with the crossing relation. -/
theorem youngMorphism_comp_self_of_mem {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - ((s⁻¹ : kˣ) : k)) • 𝟙 (Y ⊗ Y))
    {μ : YoungDiagram} (h : μ ∈ completionLabels s) :
    youngMorphism x s Y μ ≫ youngMorphism x s Y μ = youngMorphism x s Y μ :=
  youngMorphism_comp_self x s _ Y hY rfl μ (hookProduct_ne_zero_of_mem h)

/-- A quantum integer `[j]` is not zero when `s ^ (2 j) ≠ 1`. -/
theorem qInt_ne_zero_of_sq_pow_ne_one {s : kˣ} {j : ℕ} (hs : ((s : k) ^ 2) ^ j ≠ 1) :
    QuantumGroup.qInt s j ≠ 0 := by
  intro h0
  have h := qnum_sq_eq s j
  rw [h0, mul_zero, HeckeAlgebraB.ContentRep.qnum_natCast] at h
  have h1 := geom_sum_mul ((s * s : kˣ) : k) j
  rw [h, zero_mul, Units.val_mul, ← pow_two] at h1
  exact hs (sub_eq_zero.1 h1.symm)

/-- A diagram with `μ₁ + μ₁^∨` at most the order of `s ^ 2` is a label. -/
theorem mem_completionLabels_of_le_orderOf {s : kˣ} {μ : YoungDiagram}
    (h : μ.rowLen 0 + μ.colLen 0 ≤ orderOf (s ^ 2)) : μ ∈ completionLabels s := fun j h₁ h₂ =>
  qInt_ne_zero_of_sq_pow_ne_one fun e => by
    have := orderOf_le_of_pow_eq_one h₁ (x := s ^ 2) (Units.ext (by push_cast; exact e))
    omega

/-- The diagrams of `Γ_{N,K}` are labels, `l = N + K` being the order of `s ^ 2`. -/
theorem mem_completionLabels_of_reduced {s : kˣ} {μ : YoungDiagram} {n l : ℕ}
    (hl : orderOf (s ^ 2) = l) (h₁ : μ.colLen 0 < n) (h₂ : μ.rowLen 0 ≤ l - n) :
    μ ∈ completionLabels s := by
  rcases Nat.eq_zero_or_pos (μ.rowLen 0) with h0 | h0
  · intro j hj hj'
    have hc : μ.colLen 0 = 0 := Nat.eq_zero_of_not_pos fun hp => by
      have := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 hp)
      omega
    omega
  · exact mem_completionLabels_of_le_orderOf (by omega)

/-- A single column of at most `l - 1` cells is a label. -/
theorem mem_completionLabels_of_column {s : kˣ} {μ : YoungDiagram} {l : ℕ}
    (hl : orderOf (s ^ 2) = l) (h₁ : μ.colLen 1 = 0) (h₂ : μ.colLen 0 < l) :
    μ ∈ completionLabels s := by
  refine mem_completionLabels_of_le_orderOf ?_
  have : μ.rowLen 0 ≤ 1 := le_of_not_gt fun h => by
    have := YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 h)
    omega
  omega

/-- The first row and the first column share one cell. -/
theorem rowLen_add_colLen_le (μ : YoungDiagram) :
    μ.rowLen 0 + μ.colLen 0 ≤ μ.cells.card + 1 := by
  have h : ((Finset.range (μ.rowLen 0)).image fun j => ((0 : ℕ), j)) ∪
      ((Finset.range (μ.colLen 0 - 1)).image fun i => (i + 1, (0 : ℕ))) ⊆ μ.cells := by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hc
    rw [YoungDiagram.mem_cells]
    rcases hc with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact YoungDiagram.mem_iff_lt_rowLen.2 hj
    · exact YoungDiagram.mem_iff_lt_colLen.2 (by omega)
  have hc := Finset.card_le_card h
  rw [Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ fun a b e => (Prod.ext_iff.1 e).2,
    Finset.card_image_of_injective _ fun a b e => by simpa using (Prod.ext_iff.1 e).1,
    Finset.card_range, Finset.card_range] at hc
  · omega
  · simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_range, Prod.ext_iff,
      forall_exists_index, and_imp, not_exists, not_and, Prod.forall]
    intros; omega

/-- A diagram with at most one cell is a label. -/
theorem mem_completionLabels_of_card_le_one {s : kˣ} {μ : YoungDiagram}
    (h : μ.cells.card ≤ 1) : μ ∈ completionLabels s := fun j h₁ h₂ => by
  obtain rfl : j = 1 := by have := rowLen_add_colLen_le μ; omega
  simp [QuantumGroup.qInt]

/-- A diagram with at most two cells is a label when `s + s⁻¹ ≠ 0`. -/
theorem mem_completionLabels_of_card_le_two {s : kˣ} {μ : YoungDiagram}
    (h2 : (s : k) + ((s⁻¹ : kˣ) : k) ≠ 0) (h : μ.cells.card ≤ 2) :
    μ ∈ completionLabels s := fun j h₁ h₂ => by
  obtain rfl | rfl : j = 1 ∨ j = 2 := by have := rowLen_add_colLen_le μ; omega
  · simp [QuantumGroup.qInt]
  · simpa [QuantumGroup.qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl] using h2

end Homfly

end
