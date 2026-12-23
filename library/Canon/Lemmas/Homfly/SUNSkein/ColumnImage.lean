/-
The object of the column with `N` cells in Blanchet's category.
-/
import Canon.Lemmas.Homfly.RowStabilizer
import Canon.Lemmas.Homfly.SymmetricColoured.ColumnReading
import Canon.Lemmas.Homfly.SUNSkein.YoungImage

/-!
# The column with `N` cells

* `Homfly.aistonMortonSum_of_column`: the combination of braids of a column.
* `Homfly.youngMorphism_of_column`: the Young morphism of a column is the antisymmetriser.
* `VerlindeSL.Ver.exists_split_antisymmetriser`: in the Verlinde category the antisymmetriser on
  `N` strands splits through the unit object.
* `Homfly.CouponSkeinCategory.exists_retract_map_column`: in the Verlinde category the Young
  idempotent of the column with `N` cells cuts out the unit object.
-/

open CategoryTheory MonoidalCategory BraidRep YoungDiagram QuantumGroup

noncomputable section

universe w v u

namespace Homfly

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The cells of a column. -/
theorem cells_of_column {μ : YoungDiagram} (hμ : μ.colLen 1 = 0) :
    μ.cells = (Finset.range (μ.colLen 0)).image fun i => (i, 0) := by
  ext ⟨i, j⟩
  rw [Finset.mem_image, mem_cells, mem_iff_lt_colLen]
  constructor
  · intro h
    have : j = 0 := by
      by_contra hne
      have := μ.colLen_anti 1 j (Nat.pos_of_ne_zero hne)
      omega
    subst this
    exact ⟨i, Finset.mem_range.2 h, rfl⟩
  · rintro ⟨a, ha, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Finset.mem_range.1 ha

/-- The hook lengths of a column. -/
theorem hookLength_of_column {μ : YoungDiagram} (hμ : μ.colLen 1 = 0) {i : ℕ}
    (hi : i < μ.colLen 0) : μ.hookLength (i, 0) = μ.colLen 0 - i := by
  have h1 : μ.rowLen i = 1 := by
    have h0 : (i, 0) ∈ μ := mem_iff_lt_colLen.2 hi
    have h1 : (i, 1) ∉ μ := fun h => by
      rw [mem_iff_lt_colLen, hμ] at h
      omega
    rw [mem_iff_lt_rowLen] at h0 h1
    omega
  simp only [hookLength, h1]
  omega

/-- The combination of braids of Aiston and Morton of a column antisymmetrises all strands. -/
theorem aistonMortonSum_of_column {R : Type*} [CommRing R] (x s : Rˣ) {μ : YoungDiagram}
    (hμ : μ.colLen 1 = 0) :
    aistonMortonSum x s μ = ∑ π : Equiv.Perm (Fin μ.cells.card),
      MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((-(↑(x * s)⁻¹ : R)) ^ Garside.Perm.invCount π) := by
  classical
  have h2 : ∀ c ∈ μ, c.2 = 0 := fun c hc => by
    rw [← mem_cells, cells_of_column hμ, Finset.mem_image] at hc
    obtain ⟨i, -, rfl⟩ := hc
    rfl
  obtain ⟨ν, rfl⟩ : ∃ ν : YoungDiagram, μ = ν.transpose := ⟨_, (transpose_transpose μ).symm⟩
  have h1 : ∀ c ∈ ν, c.1 = 0 := fun c hc => h2 c.swap (by simpa [mem_transpose] using hc)
  rw [aistonMortonSum, SymColour.transposeReading_column h1, rowSum, rowSum,
    filter_rowStabilizer_of_column _ h2, Finset.sum_singleton,
    filter_rowStabilizer_of_row _ (fun c hc => h1 c (by simpa [mem_transpose] using hc)),
    Garside.Perm.invCount_one, pow_zero, SymColour.positivePermBraid_one']
  simp [← MonoidAlgebra.one_def]

/-- The Young morphism of a column is the antisymmetriser. -/
theorem youngMorphism_of_column (x s : kˣ) (Y : C) {μ : YoungDiagram} (hμ : μ.colLen 1 = 0) :
    youngMorphism x s Y μ = antisymmetriser x s Y μ.cells.card := by
  have hcard : μ.cells.card = μ.colLen 0 := by
    rw [cells_of_column hμ, Finset.card_image_of_injective _ fun a b h => by simpa using h,
      Finset.card_range]
  have hhook : hookProduct s μ = qFactorial s μ.cells.card := by
    rw [hookProduct, hcard, cells_of_column hμ,
      Finset.prod_image fun a _ b _ h => by simpa using h, qFactorial,
      ← Finset.prod_range_reflect (fun i => qInt s ((i : ℤ) + 1))]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hookLength_of_column hμ hi]
    congr 1
    omega
  have hcont : (-∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) = (μ.cells.card.choose 2 : ℕ) := by
    rw [hcard, cells_of_column hμ, Finset.sum_image fun a _ b _ h => by simpa using h,
      Nat.choose_two_right, ← Finset.sum_range_id, Nat.cast_sum, ← Finset.sum_neg_distrib]
    simp
  rw [youngMorphism_eq_braidSum, antisymmetriser, hhook, hcont,
    aistonMortonSum_of_column x s hμ, zpow_natCast, Units.val_pow_eq_pow_val]

end Homfly

namespace VerlindeSL

open KazhdanWenzl

variable {x s : ℂˣ} {N : ℕ}

/-- The antisymmetriser of the `N`-th power of the vector object splits through the unit object of
the Verlinde category. -/
theorem Ver.exists_split_antisymmetriser (hc : (x : ℂ) ^ N * (s : ℂ) = 1) (hN : 2 ≤ N)
    (hNl : N < orderOf (s ^ 2)) :
    let _ := Ver.braided hc
    ∃ (i : 𝟙_ (Ver s N).1 ⟶ tensorPow (Ver.vectorObj s N) N)
      (r : tensorPow (Ver.vectorObj s N) N ⟶ 𝟙_ (Ver s N).1),
      i ≫ r = 𝟙 _ ∧ r ≫ i = Homfly.antisymmetriser x s (Ver.vectorObj s N) N := by
  intro _
  have h1 := one_add_sq_ne_zero hN hNl
  obtain ⟨ν, ν', hνν', hν, -⟩ := Ver.exists_det_morphisms hc hNl h1
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  refine ⟨ν ≫ (rightPowIso (Ver.vectorObj s (m + 1)) (m + 1)).hom,
    (rightPowIso (Ver.vectorObj s (m + 1)) (m + 1)).inv ≫ ν', ?_, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc, hνν']
  · rw [Ver.antisymmetriser_eq hc h1 hNl, Category.assoc]
    refine congrArg ((rightPowIso (Ver.vectorObj s (m + 1)) (m + 1)).inv ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (rightPowIso (Ver.vectorObj s (m + 1)) (m + 1)).hom) hν)

end VerlindeSL

namespace Homfly.CouponSkeinCategory

open VerlindeSL KazhdanWenzl

variable {x s : ℂˣ} {N l : ℕ}

/-- The Young morphism of the column with `N` cells is an idempotent whose image in the Verlinde
category is the unit object. -/
theorem exists_retract_map_column (hc : (x : ℂ) ^ N * (s : ℂ) = 1) (hN : 2 ≤ N)
    (hNl : N < orderOf (s ^ 2)) {μ : YoungDiagram} (h₁ : μ.colLen 1 = 0) (h₂ : μ.colLen 0 = N) :
    let _ := Ver.braided hc
    ∀ (G : CouponSkeinCategory ℂ N x s ⥤ (Ver s N).1) [G.Braided] [G.Additive] [G.Linear ℂ]
      (_ : G.obj (obj x s [false]) ≅ Ver.vectorObj s N),
      youngMorphism x s (obj (k := ℂ) (N := N) x s [false]) μ ≫
          youngMorphism x s (obj (k := ℂ) (N := N) x s [false]) μ =
        youngMorphism x s (obj (k := ℂ) (N := N) x s [false]) μ ∧
      ∃ (i : 𝟙_ (Ver s N).1 ⟶ G.obj (tensorPow (obj x s [false]) μ.cells.card))
        (r : G.obj (tensorPow (obj x s [false]) μ.cells.card) ⟶ 𝟙_ (Ver s N).1),
        i ≫ r = 𝟙 _ ∧ r ≫ i = G.map (youngMorphism x s (obj x s [false]) μ) := by
  intro _ G _ _ _ e
  refine ⟨Homfly.youngMorphism_comp_self x s _ _ (crossing_point x s) rfl μ
    (hookProduct_ne_zero s μ fun c hc' h => ?_), ?_⟩
  · rw [cells_of_column h₁, Finset.mem_image] at hc'
    obtain ⟨a, ha, rfl⟩ := hc'
    rw [Finset.mem_range] at ha
    rw [hookLength_of_column h₁ ha] at h
    have := orderOf_le_of_pow_eq_one (n := μ.colLen 0 - a) (by omega) (x := s ^ 2)
      (Units.ext (by push_cast; exact h))
    omega
  have hcard : μ.cells.card = N := by
    rw [cells_of_column h₁, Finset.card_image_of_injective _ fun a b h => by simpa using h,
      Finset.card_range, h₂]
  suffices key : ∀ (j : ℕ), j = N → ∃ (i : 𝟙_ (Ver s N).1 ⟶ tensorPow (Ver.vectorObj s N) j)
      (r : tensorPow (Ver.vectorObj s N) j ⟶ 𝟙_ (Ver s N).1),
      i ≫ r = 𝟙 _ ∧ r ≫ i = antisymmetriser x s (Ver.vectorObj s N) j by
    obtain ⟨i, r, hir, hri⟩ := key _ hcard
    let F := powImageIso G e μ.cells.card
    refine ⟨i ≫ F.inv, F.hom ≫ r, ?_, ?_⟩
    · rw [Category.assoc, Iso.inv_hom_id_assoc, hir]
    · rw [Category.assoc, ← Category.assoc r, hri, ← youngMorphism_of_column x s _ h₁,
        ← Category.assoc, ← map_youngMorphism G e x s μ, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
  rintro j rfl
  exact Ver.exists_split_antisymmetriser hc hN hNl

end Homfly.CouponSkeinCategory

end
