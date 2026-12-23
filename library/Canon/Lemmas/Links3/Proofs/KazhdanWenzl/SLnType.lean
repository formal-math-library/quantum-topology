import Canon.AlgebraicGroup.RepresentationRingSL
import Canon.Lemmas.KazhdanWenzl.Reconstruction
import Canon.Lemmas.KazhdanWenzl.WordGrothendieck
import Canon.Lemmas.TensorCat.GrothendieckEquivalence
import Canon.Lemmas.TensorCat.TwistRigid
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Categories of the type of `SL_n`

A semisimple tensor category over an algebraically closed field of characteristic zero has a Pieri
system of the type of `SL_n` (`KazhdanWenzl.IsSLnType`) exactly when it is a semisimple
categorification of the representation ring of `SL_n`
(`TensorCat.IsSemisimpleCategorification`).

## Main results

* `Published3.Links.SLnType.eq_column`: the determinant label is the column with `n` cells.
* `Published3.Links.SLnType.exists_isSLnType_iff`: the equivalence.
* `Published3.Links.SLnType.exists_isSLnType_iff_complex`: over the complex numbers, in terms of
  `AlgebraicGroup.SLn.RepresentationRing`.
-/

namespace Published3.Links.SLnType

open CategoryTheory MonoidalCategory TensorCat QuantumGroup groupCohomology HeckeAlgebraB
open HeckeAlgebraB.Seminormal KazhdanWenzl

universe w v u

/-- A diagram with `n` cells and at most `n` rows that is not a column has two successors with at
most `n` rows. -/
private theorem exists_two_edges {n : ℕ} (hn : 2 ≤ n) {c : YDn n n}
    (hc : c ≠ (YDn.colChain n hn).c n) :
    ∃ i j : YDn n (n + 1), i ≠ j ∧ YDn.edge n n c i ∧ YDn.edge n n c j := by
  have hlen : c.1.colLen 0 < n := by
    refine lt_of_le_of_ne c.2.2 fun h => hc (Subtype.ext ?_)
    have hcol : ((YDn.colChain n hn).c n).1 = colDiagram n := by
      change (YDn.colChainC n hn n).1 = _
      rw [YDn.colChainC, dif_pos le_rfl]
      rfl
    rw [hcol]
    refine (YoungDiagram.eq_of_le_of_card_le (fun x hx => ?_)
      (by rw [c.2.1, card_colDiagram])).symm
    obtain ⟨hx₂, hx₁⟩ := mem_colDiagram.1 hx
    obtain ⟨a, b⟩ := x
    obtain rfl : b = 0 := hx₂
    rw [YoungDiagram.mem_iff_lt_colLen, h]
    exact hx₁
  have hzero : (0, 0) ∈ c.1 := by
    have hne : c.1.cells.Nonempty := Finset.card_pos.1 (by
      rw [show c.1.cells.card = n from c.2.1]
      omega)
    obtain ⟨x, hx⟩ := hne
    exact c.1.up_left_mem (Nat.zero_le x.1) (Nat.zero_le x.2) ((YoungDiagram.mem_cells _).1 hx)
  have hcol := YoungDiagram.mem_iff_lt_colLen.1 hzero
  have hrow := YoungDiagram.mem_iff_lt_rowLen.1 hzero
  -- a diagram with one more cell
  have hcell : ∀ x : ℕ × ℕ, (x.1 = 0 ∨ (x.1 - 1, x.2) ∈ c.1) → (x.2 = 0 ∨ (x.1, x.2 - 1) ∈ c.1) →
      x ∉ c.1 → x ≠ (n, 0) → ∃ i : YDn n (n + 1), i.1.cells = insert x c.1.cells := by
    intro x h₁ h₂ hx hxn
    refine ⟨⟨c.1.insertCell x h₁ h₂, ?_, YDn.colLen_zero_le n fun h => ?_⟩, rfl⟩
    · exact (Finset.card_insert_of_notMem (by rwa [YoungDiagram.mem_cells])).trans
        (congrArg (· + 1) c.2.1)
    · rcases Finset.mem_insert.1 ((YoungDiagram.mem_cells _).2 h) with h | h
      · exact hxn h.symm
      · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at h
        omega
  obtain ⟨i, hi⟩ := hcell (0, c.1.rowLen 0) (Or.inl rfl)
    (Or.inr (YoungDiagram.mem_iff_lt_rowLen.2 (by simp only; omega)))
    (by rw [YoungDiagram.mem_iff_lt_rowLen]; exact lt_irrefl _)
    fun h => hrow.ne' (congrArg Prod.snd h)
  obtain ⟨j, hj⟩ := hcell (c.1.colLen 0, 0)
    (Or.inr (YoungDiagram.mem_iff_lt_colLen.2 (by simp only; omega))) (Or.inl rfl)
    (by rw [YoungDiagram.mem_iff_lt_colLen]; exact lt_irrefl _)
    fun h => hlen.ne (congrArg Prod.fst h)
  refine ⟨i, j, fun hij => ?_, ?_, ?_⟩
  · have hmem : (0, c.1.rowLen 0) ∈ j.1.cells := by
      rw [← hij, hi]
      exact Finset.mem_insert_self _ _
    rw [hj, Finset.mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hmem
    rcases hmem with h | h
    exacts [hrow.ne' (congrArg Prod.snd h), lt_irrefl _ h]
  · exact YoungDiagram.cells_subset_iff.1 (hi ▸ Finset.subset_insert _ _)
  · exact YoungDiagram.cells_subset_iff.1 (hj ▸ Finset.subset_insert _ _)

section Column

variable {k : Type w} [Field k] {n : ℕ} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The object of the determinant label of a Pieri system of the type of `SL_n` is that of the
column with `n` cells. -/
theorem eq_column (hn : 2 ≤ n) {X : C} {P : PieriSystem k X (YDn n) (YDn.edge n)} {c : YDn n n}
    (hP : IsSLnType n c P) : c = (YDn.colChain n hn).c n := by
  by_contra hc
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_edges hn hc
  obtain ⟨e⟩ := hP.det
  -- the product with `X` has only scalar endomorphisms
  let f : P.T n c ⊗ X ≅ P.T 1 ((YDn.colChain n hn).c 1) :=
    whiskerRightIso e X ≪≫ λ_ X ≪≫ P.isoOfLabelChain (YDn.colChain n hn) (by exact_mod_cast
      (by omega : 1 ≤ n))
  obtain ⟨a, ha⟩ := P.scalar 1 _ (f.inv ≫ (P.projR c j ≫ P.inclR c j) ≫ f.hom)
  have ha' : P.projR c j ≫ P.inclR c j = a • 𝟙 (P.T n c ⊗ X) := by
    have := congrArg (fun g => f.hom ≫ g ≫ f.inv) ha
    simpa using this
  have h₁ : a • P.inclR c i = 0 := by
    have h := congrArg (fun g => P.inclR c i ≫ g) ha'
    simp only [Linear.comp_smul, Category.comp_id] at h
    rw [← h, ← Category.assoc, (P.orth (n + 1)).eq_zero hij (P.inclR c i ≫ P.projR c j),
      Limits.zero_comp]
  have hi₀ : P.inclR c i ≠ 0 := fun h => P.ne_zero (n + 1) i (by
    rw [← P.inclR_projR c i hi, h, Limits.zero_comp])
  obtain rfl : a = 0 := (smul_eq_zero.1 h₁).resolve_right hi₀
  refine P.ne_zero (n + 1) j ?_
  have h := congrArg (fun g => P.inclR c j ≫ g ≫ P.projR c j) ha'
  simpa [P.inclR_projR c j hj, reassoc_of% (P.inclR_projR c j hj)] using h

end Column

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} [NeZero n]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A category with a Pieri system of the type of `SL_n` is a twist of the category of comodules
over a quantised coordinate ring of `SL_n`. -/
private theorem exists_isTensorEquivalent [IsTensor k C] [IsSemisimple C] (hn : 2 ≤ n) {X : C}
    {P : PieriSystem k X (YDn n) (YDn.edge n)} (hP : IsSLnType n ((YDn.colChain n hn).c n) P) :
    ∃ (q : kˣ) (_ : ContentRep.Admissible (q ^ 2)) (ζ : kˣ) (hζ : ζ ^ n = 1),
      IsTensorEquivalent k C ((OqSL.centerGrading q n).Twist (carryCocycle₃ n ζ)
        (isMulCocycle₃_carryCocycle₃ hζ)).1 := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  obtain ⟨τ, hτ0, hτ, hτgen⟩ := hP.exists_braidRel hn
  -- a parameter `t` of the Hecke algebras with `τ (1 + t) ^ 2 = t`, and a square root of it
  obtain ⟨t, ht⟩ : ∃ t : k, τ * (1 + t) ^ 2 = t := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((1 - 2 * τ) ^ 2 - 4 * τ ^ 2)
    refine ⟨(1 - 2 * τ + s) / (2 * τ), ?_⟩
    field_simp
    linear_combination (-1 : k) * hs
  have hgen := hτgen t ht
  obtain ⟨q, rfl⟩ : ∃ q : kˣ, (q : k) ^ 2 = t := by
    obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by norm_num)
    exact ⟨Units.mk0 q fun h => hgen.ne_zero (by rw [← hq, h]; norm_num), hq⟩
  have hadm : ContentRep.Admissible (q ^ 2) :=
    (isGeneric_iff_admissible _).1 (by rwa [Units.val_pow_eq_pow_val])
  have : IsTensor k (FDComod k (OqSL k q n).1) := OqSL.isTensor q n
  have : IsSemisimple (FDComod k (OqSL k q n).1) := OqSL.isSemisimple_fdComod q n hadm
  obtain ⟨θ, hθ, hd⟩ := hP.exists_heckeDatum_of_braidRel hn hτ ht hgen
  obtain ⟨θ', -, hd'⟩ := OqSL.exists_heckeDatum q n hn hgen
  have hunit : 𝟙 (𝟙_ (FDComod k (OqSL k q n).1)) ≠ 0 := fun h0 =>
    one_ne_zero (α := k) ((IsTensor.unit_end (k := k) (C := FDComod k (OqSL k q n).1)).1
      (by rw [map_one, map_zero]; exact h0))
  obtain ⟨ζ, hζ, hequiv⟩ := HeckeDatum.exists_isTensorEquivalent_carryTwist hθ
    (hd.pow_eq hd' hunit).symm hd hd' (OqSL.centerGrading q n)
    (OqSL.centerGrading_component_vectorComodule q n)
  exact ⟨q, hadm, ζ, hζ, hequiv⟩

/-- **Categories of the type of `SL_n`.** A semisimple tensor category over an algebraically closed
field of characteristic zero has a Pieri system of the type of `SL_n`, `n ≥ 2`, exactly when it is a
semisimple categorification of the representation ring of `SL_n` with the classes of the simple
representations. -/
theorem exists_isSLnType_iff [IsTensor k C] [IsSemisimple C] (hn : 2 ≤ n) :
    (∃ (X : C) (P : PieriSystem k X (YDn n) (YDn.edge n)) (c : YDn n n), IsSLnType n c P) ↔
      ∃ i : GrothendieckRing (FDComod k (OqSL k 1 n).1) ≃+* GrothendieckRing C,
        IsSemisimpleCategorification k C
          (GrothendieckRing.simpleClasses (FDComod k (OqSL k 1 n).1)) i := by
  have h1 : ContentRep.Admissible ((1 : kˣ) ^ 2) :=
    ContentRep.admissible_sq_of_sq_eq_one 1 (one_pow 2)
  have : IsTensor k (FDComod k (OqSL k 1 n).1) := OqSL.isTensor 1 n
  have : IsSemisimple (FDComod k (OqSL k 1 n).1) := OqSL.isSemisimple_fdComod 1 n h1
  constructor
  · rintro ⟨X, P, c, hP⟩
    obtain ⟨q, hq, ζ, hζ, he⟩ := exists_isTensorEquivalent hn (eq_column hn hP ▸ hP)
    obtain ⟨i, hi⟩ := OqSL.exists_ringEquiv_grothendieckRing n q hq
    obtain ⟨j, -, -, hj⟩ := Grading.Twist.exists_isSemisimpleCategorification
      (OqSL.centerGrading q n) (carryCocycle₃ n ζ) (isMulCocycle₃_carryCocycle₃ hζ)
      ⟨i, OqSL.isTensor q n, OqSL.isSemisimple_fdComod q n hq, hi⟩
    obtain ⟨i, hi⟩ := GrothendieckRing.exists_ringEquiv_trans ⟨j, hj⟩
      (GrothendieckRing.exists_ringEquiv_symm he.exists_ringEquiv)
    exact ⟨i, inferInstance, inferInstance, hi⟩
  · rintro ⟨i, -, -, hi⟩
    obtain ⟨X, P, hP, -, -⟩ := (OqSL.isSLnType_wordPieri 1 n hn h1).exists_of_ringEquiv i hi
    exact ⟨X, P, _, hP⟩

/-- Over the complex numbers: a semisimple tensor category has a Pieri system of the type of `SL_n`,
`n ≥ 2`, exactly when it is a semisimple categorification of the representation ring of `SL_n`. -/
theorem exists_isSLnType_iff_complex {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsTensor ℂ C] [IsSemisimple C] (hn : 2 ≤ n) :
    (∃ (X : C) (P : PieriSystem ℂ X (YDn n) (YDn.edge n)) (c : YDn n n), IsSLnType n c P) ↔
      ∃ i : AlgebraicGroup.SLn.RepresentationRing n ≃+* GrothendieckRing C,
        IsSemisimpleCategorification ℂ C (AlgebraicGroup.SLn.irreducibleClasses n) i :=
  exists_isSLnType_iff hn

end Published3.Links.SLnType
