/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Strand

/-!
# The other diagonal of two triangles of a row

Two neighbouring triangles of a row, one with a side in front of the strip and one with a side
behind it, make a quadrilateral.  The weight of a graph is a combination of the weights with the
other diagonal.

## Main results

* `FurtherTheory.GraphHQFT.rowStrand_swap`: the vectors of a strand.
* `FurtherTheory.GraphHQFT.labelWeight_swap`: the weights of a graph.
-/

open Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum

universe w w' v v'' u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

section Strand

variable {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) (ts : List (Step C))
  (A L R B : C) (X X' : Bool → Fin 3 → C) (s s' : Bool → ℕ)

/-- A triangle in front of the strand and then one behind it. -/
theorem rowStrand_true_false :
    rowStrand k y κ (⟨true, X, s⟩ :: ⟨false, X', s'⟩ :: ts) A L R B =
      A ◁ sideVec k true L (X true 2) (X true 0) (X' true 0) (X' true 2)
          (fun near => bif near then s true else s' true) ▷ B ⊗≫
        rowStrand k y κ ts (A ⊗ X true 0) (X' true 0) (X' false 0) (X' true 2 ⊗ B) ⊗≫
          U ◁ A ◁ sideCovec k true R (X false 2) (X true 0) (X' false 0) (X' true 2)
            (fun near => bif near then s false else s' false) ▷ B := by
  rw [rowStrand_cons_true, rowStrand_cons_false]
  generalize rowStrand k y κ ts (A ⊗ X true 0) (X' true 0) (X' false 0) (X' true 2 ⊗ B) = f
  simp only [sideVec, sideCovec, cond_true, cond_false]
  monoidal

/-- A triangle behind the strand and then one in front of it. -/
theorem rowStrand_false_true :
    rowStrand k y κ (⟨false, X, s⟩ :: ⟨true, X', s'⟩ :: ts) A L R B =
      A ◁ sideVec k false L (X true 0) (X' true 0) (X' true 2) (X true 2)
          (fun near => bif near then s true else s' true) ▷ B ⊗≫
        rowStrand k y κ ts (A ⊗ X' true 0) (X' true 2) (X' false 2) (X true 2 ⊗ B) ⊗≫
          U ◁ A ◁ sideCovec k false R (X false 0) (X' true 0) (X' false 2) (X true 2)
            (fun near => bif near then s false else s' false) ▷ B := by
  rw [rowStrand_cons_false, rowStrand_cons_true]
  generalize rowStrand k y κ ts (A ⊗ X' true 0) (X' true 2) (X' false 2) (X true 2 ⊗ B) = f
  simp only [sideVec, sideCovec, cond_true, cond_false]
  monoidal

end Strand

variable {G : Type w'} [Group G] {γ : Grading G C} {R : Reps k γ}

/-- The label of the other diagonal and the states of its triangles. -/
def swapSet (R : Reps k γ) (a b l c : R.Label) : Finset (Σ _ : R.Label, ℕ × ℕ) :=
  (R.labelsOfDegree (a.1 * l.1)).sigma fun z =>
    Finset.range (R.rank z c b) ×ˢ Finset.range (R.rank a z l)

section Sides

variable (hR : IsStandardReps R) (a b l c d : R.Label) (s : Bool → ℕ)

include hR

theorem sideVec_eq_sum_swapSet :
    sideVec k true (R.obj c) (R.obj d) (R.obj a) (R.obj l) (R.obj b) s =
      ∑ i ∈ swapSet R a b l c,
        (R.weight i.1 * R.gp b d l a i.1 c i.2.2 (s true) i.2.1 (s false)) •
          sideVec k false (R.obj c) (R.obj i.1) (R.obj a) (R.obj l) (R.obj b)
            fun near => bif near then i.2.1 else i.2.2 := by
  rw [sideVec_true_eq_sum hR _ _ _ _ _ rfl, swapSet, Finset.sum_sigma]
  simp only [Finset.sum_product_right, mul_smul, Finset.smul_sum]

theorem sideCovec_eq_sum_swapSet :
    sideCovec k true (R.obj c) (R.obj d) (R.obj a) (R.obj l) (R.obj b) s =
      ∑ i ∈ swapSet R a b l c,
        (R.weight i.1 * R.gn b d l a i.1 c i.2.2 (s true) i.2.1 (s false)) •
          sideCovec k false (R.obj c) (R.obj i.1) (R.obj a) (R.obj l) (R.obj b)
            fun near => bif near then i.2.1 else i.2.2 := by
  rw [sideCovec_true_eq_sum hR _ _ _ _ _ rfl, swapSet, Finset.sum_sigma]
  simp only [Finset.sum_product_right, mul_smul, Finset.smul_sum]

end Sides

/-- **The vector of a strand with the other diagonal** in two triangles of a row. -/
theorem rowStrand_swap (hR : IsStandardReps R) {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R)
    (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) (Y : List (Step R.Label)) (a b : R.Label)
    (l c d : Bool → R.Label) (s s' : Bool → ℕ) (A B : C) :
    rowStrand k y κ (List.map (Step.map R.obj) (⟨true, fun o => ![a, c o, d o], s⟩ ::
        ⟨false, fun o => ![l o, d o, b], s'⟩ :: Y)) A (R.obj (c true)) (R.obj (c false)) B =
      ∑ i ∈ swapSet R a b (l true) (c true) ×ˢ swapSet R a b (l false) (c false),
        (R.weight i.1.1 *
            R.gp b (d true) (l true) a i.1.1 (c true) i.1.2.2 (s true) i.1.2.1 (s' true) *
          (R.weight i.2.1 *
            R.gn b (d false) (l false) a i.2.1 (c false) i.2.2.2 (s false) i.2.2.1 (s' false))) •
        rowStrand k y κ (List.map (Step.map R.obj)
          (⟨false, fun o => ![bif o then i.1.1 else i.2.1, c o, b],
              fun o => bif o then i.1.2.1 else i.2.2.1⟩ ::
            ⟨true, fun o => ![a, bif o then i.1.1 else i.2.1, l o],
              fun o => bif o then i.1.2.2 else i.2.2.2⟩ :: Y))
          A (R.obj (c true)) (R.obj (c false)) B := by
  simp only [List.map_cons, Step.map, rowStrand_false_true]
  rw [rowStrand_true_false]
  have e := sideVec_eq_sum_swapSet hR a b (l true) (c true) (d true)
    fun near => bif near then s true else s' true
  have e' := sideCovec_eq_sum_swapSet hR a b (l false) (c false) (d false)
    fun near => bif near then s false else s' false
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [e, e']
  simp only [monoidalComp, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul, whiskerLeft_sum, sum_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Finset.smul_sum, Finset.sum_product_right,
    mul_comm (R.weight _ * R.gp ..), mul_smul]
  rfl

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal] {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
  (U : Γ.Leg → D) (V : Fin Γ.arcs → D)
  (κ : ∀ (l : Γ.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)
  (f : ∀ c : Fin Γ.coupons,
    tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩))

open scoped Classical in
/-- **The weight of a graph with the other diagonal** in two triangles of a row. -/
theorem labelWeight_swap (hR : IsStandardReps R) (hE : Surjective fun l : Γ.Leg => l.tip.1)
    (r : Γ.Leg → List (Step R.Label)) (h : Γ.Leg) (X Y : List (Step R.Label)) (a b : R.Label)
    (l c d : Bool → R.Label) (s s' : Bool → ℕ) (hX : ∀ t ∈ X.getLast?, ∀ o, t.exit o = c o) :
    labelWeight R F U V κ f (update r h (X ++ ⟨true, fun o => ![a, c o, d o], s⟩ ::
        ⟨false, fun o => ![l o, d o, b], s'⟩ :: Y)) =
      ∑ z ∈ R.labelsOfDegree (a.1 * (l true).1), R.weight z *
        ∑ n ∈ Finset.range (R.rank z (c true) b), ∑ n' ∈ Finset.range (R.rank a z (l true)),
          R.gp b (d true) (l true) a z (c true) n' (s true) n (s' true) *
      ∑ z' ∈ R.labelsOfDegree (a.1 * (l false).1), R.weight z' *
        ∑ m ∈ Finset.range (R.rank z' (c false) b), ∑ m' ∈ Finset.range (R.rank a z' (l false)),
          R.gn b (d false) (l false) a z' (c false) m' (s false) m (s' false) *
      labelWeight R F U V κ f (update r h (X ++
        ⟨false, fun o => ![bif o then z else z', c o, b], fun o => bif o then n else m⟩ ::
          ⟨true, fun o => ![a, bif o then z else z', l o], fun o => bif o then n' else m'⟩ ::
            Y)) := by
  refine (labelWeight_append F U V κ f hE hX rfl (fun _ _ => rfl) fun m _ A B _ =>
    rowStrand_swap hR _ _ Y a b l c d s s' A B).trans ?_
  simp only [swapSet, Finset.sum_product, Finset.sum_sigma, Finset.mul_sum, mul_assoc]

end FurtherTheory.GraphHQFT

end
