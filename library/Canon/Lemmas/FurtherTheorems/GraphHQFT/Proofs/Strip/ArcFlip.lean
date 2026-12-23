/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.SixJ
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StrandFlip
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Weight

/-!
# The weight of a strip with other diagonals

The weight of a strip whose diagonal on one side rises is a combination of the weights with a
falling diagonal.

## Main definitions

* `FurtherTheory.GraphHQFT.StripEdge`: the edges of the triangles beside a strip.

## Main results

* `FurtherTheory.GraphHQFT.halfArc_left`, `halfArc_right`
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork DefectTQFT HQFT.StateSum

universe w w' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- **The edges of the triangles beside a strip**: in front of it, behind it, at the middle of the
coupon, at the middle of the arc, and the diagonal. -/
inductive StripEdge
  | front
  | back
  | coupon
  | middle
  | diagonal

namespace StripEdge

/-- The edge opposite to a vertex of a triangle. -/
def opposite (rises near : Bool) : Fin 3 → StripEdge :=
  match rises, near with
  | true, true => ![front, coupon, diagonal]
  | true, false => ![middle, diagonal, back]
  | false, true => ![diagonal, coupon, back]
  | false, false => ![front, diagonal, middle]

end StripEdge

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {A B L R L' R' U V : C}
  {k : Type w} [Field k] [Linear k C]

theorem strand_smul_left (a : k) (l : L' ⟶ A ⊗ L ⊗ B) (y : L ⟶ V ⊗ R) (κ : A ⊗ V ⟶ U ⊗ A)
    (r : A ⊗ R ⊗ B ⟶ R') : strand (a • l) y κ r = a • strand l y κ r := by
  simp only [strand, Linear.smul_comp]

theorem strand_sum_left {ι : Type*} (s : Finset ι) (l : ι → (L' ⟶ A ⊗ L ⊗ B)) (y : L ⟶ V ⊗ R)
    (κ : A ⊗ V ⟶ U ⊗ A) (r : A ⊗ R ⊗ B ⟶ R') :
    strand (∑ i ∈ s, l i) y κ r = ∑ i ∈ s, strand (l i) y κ r := by
  simp only [strand, Preadditive.sum_comp]

variable [MonoidalPreadditive C]

theorem strand_smul_right [MonoidalLinear k C] (a : k) (l : L' ⟶ A ⊗ L ⊗ B) (y : L ⟶ V ⊗ R)
    (κ : A ⊗ V ⟶ U ⊗ A) (r : A ⊗ R ⊗ B ⟶ R') :
    strand l y κ (a • r) = a • strand l y κ r := by
  simp only [strand, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]

theorem strand_sum_right {ι : Type*} (s : Finset ι) (l : L' ⟶ A ⊗ L ⊗ B) (y : L ⟶ V ⊗ R)
    (κ : A ⊗ V ⟶ U ⊗ A) (r : ι → (A ⊗ R ⊗ B ⟶ R')) :
    strand l y κ (∑ i ∈ s, r i) = ∑ i ∈ s, strand l y κ (r i) := by
  simp only [strand, Preadditive.comp_sum, whiskerLeft_sum]

end

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]

/-- The objects on the edges of the triangles for labels on both sides of a strip. -/
def edgeObj (ρ : Bool → Bool) (q : Bool → StripEdge → R.Label) (near o : Bool) (i : Fin 3) : C :=
  R.obj (q o (.opposite (ρ o) near i))

variable (ρ : Bool → Bool) (e : Bool) {V U : D}
  (κ : ∀ A : C, A ⊗ F.obj (signed (e != false) V) ⟶ F.obj (signed (e != false) U) ⊗ A)
  (q : Bool → StripEdge → R.Label) (s : Bool → Bool → ℕ) (m n : ℕ)

open StripEdge

theorem halfArc_edgeObj : halfArc F ρ e κ (edgeObj ρ q) s m n =
    StateSum.sphericalTrace k (R.obj (q true coupon)) (strand
      (sideVec k (ρ true) (R.obj (q true coupon)) (R.obj (q true diagonal)) (R.obj (q true front))
        (R.obj (q true middle)) (R.obj (q true back)) fun near => s near true)
      (fromMiddle k F V m (R.obj (q true middle)) (R.obj (q false middle)) e) (κ _)
      (sideCovec k (ρ false) (R.obj (q false coupon)) (R.obj (q false diagonal))
        (R.obj (q true front)) (R.obj (q false middle)) (R.obj (q true back))
        fun near => s near false) ≫ covec k _ _ n) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, ρ = fun o => bif o then a else b :=
    ⟨ρ true, ρ false, funext (by rintro (_ | _) <;> rfl)⟩
  cases a <;> cases b <;> rfl

/-- The labels with another one on the diagonal on the side `o`. -/
def flipLabel (o : Bool) (j : R.Label) (o' : Bool) : StripEdge → R.Label
  | diagonal => bif o' == o then j else q o' diagonal
  | E => q o' E

/-- The states with other ones of the triangles on the side `o`. -/
def flipState (o : Bool) (i i' : ℕ) (near o' : Bool) : ℕ :=
  bif o' == o then bif near then i' else i else s near o'

variable {q ρ} (hR : IsStandardReps R) {g : G}

include hR

/-- **The weight of a strip with the other diagonal on the left.** -/
theorem halfArc_left (hρ : ρ true = true) (hg : g = (q true front).1 * (q true middle).1) :
    halfArc F ρ e κ (edgeObj ρ q) s m n =
      ∑ j ∈ R.labelsOfDegree g, R.weight j *
        ∑ i ∈ Finset.range (R.rank (q true front) j (q true middle)),
          ∑ i' ∈ Finset.range (R.rank j (q true coupon) (q true back)),
            R.gp (q true back) (q true diagonal) (q true middle) (q true front) j (q true coupon)
                i (s true true) i' (s false true) *
              halfArc F (Function.update ρ true false) e κ
                (edgeObj (Function.update ρ true false) (flipLabel q true j))
                (flipState s true i i') m n := by
  simp only [halfArc_edgeObj]
  rw [hρ, sideVec_true_eq_sum hR _ _ _ _ _ hg]
  simp only [strand_sum_left, strand_smul_left, Preadditive.sum_comp, Linear.smul_comp, map_sum,
    map_smul, smul_eq_mul]
  rfl

/-- **The weight of a strip with the other diagonal on the right.** -/
theorem halfArc_right (hρ : ρ false = true) (hg : g = (q false front).1 * (q false middle).1)
    (h : q true front = q false front) (h' : q true back = q false back) :
    halfArc F ρ e κ (edgeObj ρ q) s m n =
      ∑ j ∈ R.labelsOfDegree g, R.weight j *
        ∑ i ∈ Finset.range (R.rank (q false front) j (q false middle)),
          ∑ i' ∈ Finset.range (R.rank j (q false coupon) (q false back)),
            R.gn (q false back) (q false diagonal) (q false middle) (q false front) j
                (q false coupon) i (s true false) i' (s false false) *
              halfArc F (Function.update ρ false false) e κ
                (edgeObj (Function.update ρ false false) (flipLabel q false j))
                (flipState s false i i') m n := by
  rw [← h] at hg
  simp only [halfArc_edgeObj, ← h, ← h']
  rw [hρ, sideCovec_true_eq_sum hR _ _ _ _ _ hg]
  simp only [strand_sum_right, strand_smul_right, Preadditive.sum_comp, Linear.smul_comp, map_sum,
    map_smul, smul_eq_mul]
  rfl

omit hR

/-- There are finitely many states of an arc. -/
theorem exists_halfArc_eq_zero (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C) :
    ∃ N, ∀ m n, N ≤ m ∨ N ≤ n → halfArc F ρ e κ ob s m n = (0 : k) := by
  obtain ⟨L, hL⟩ : ∃ L, L = ob false true (bif ρ true then 0 else 2) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L', L' = ob false false (bif ρ false then 0 else 2) := ⟨_, rfl⟩
  refine ⟨max (max (Module.finrank k (L ⟶ F.obj V ⊗ L')) (Module.finrank k (L' ⟶ F.obj V ⊗ L)))
    (Module.finrank k (ob true true 1 ⟶ F.obj (signed (e != false) U) ⊗ ob true false 1)),
    fun m n h => ?_⟩
  rcases h with h | h
  · have hy : fromMiddle k F V m L L' e = 0 := by
      cases e
      · have h' : F.obj (Vᘁ : D) ◁ covec k L' (F.obj V ⊗ L) m = 0 := by
          rw [covec_eq_zero ((le_max_right _ _).trans ((le_max_left _ _).trans h)),
            MonoidalPreadditive.whiskerLeft_zero]
        exact (congrArg (fun z => _ ≫ _ ≫ _ ≫ z) h').trans (by simp only [Limits.comp_zero]; rfl)
      · exact vec_eq_zero ((le_max_left _ _).trans ((le_max_left _ _).trans h))
    rw [hL, hL'] at hy
    simp only [halfArc, halfStrand, strand, hy]
    simp
  · rw [halfArc, covec_eq_zero ((le_max_right _ _).trans h), Limits.comp_zero, map_zero]

end FurtherTheory.GraphHQFT

end
