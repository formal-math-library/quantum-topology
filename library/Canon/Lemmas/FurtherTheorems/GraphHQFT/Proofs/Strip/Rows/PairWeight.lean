/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Diagonals
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.IsRowWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Reaches

/-!
# The weight of rows of two triangles

A strip that is cut into two triangles is a row of triangles.  The weight of this row is the weight
of the strip in a plexus.

## Main results

* `FurtherTheory.GraphHQFT.rowStrand_pair`: the vectors of the strands.
* `FurtherTheory.GraphHQFT.rowWeight_pair`: the weight of a graph.
* `FurtherTheory.GraphHQFT.RibbonGraph.rowWeight_pairRow`: the weight for labels on the sheets.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Strand

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R)
  (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A)

/-- **A strand that passes a row of two triangles** with rising diagonals. -/
theorem rowStrand_pair (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ)
    (h : ∀ o, ob true o 2 = ob false o 1)
    (hκ : (λ_ (ob true true 0)).hom ▷ V ≫ κ (ob true true 0) =
      κ (𝟙_ C ⊗ ob true true 0) ≫ U ◁ (λ_ (ob true true 0)).hom) :
    𝟙 _ ⊗≫ rowStrand k y κ [⟨true, ob true, s true⟩, ⟨false, ob false, s false⟩] (𝟙_ C)
      (ob true true 1) (ob true false 1) (𝟙_ C) ⊗≫ 𝟙 _ =
        halfStrand k y κ (fun _ => true) ob s := by
  have h₁ := h true
  have h₂ := h false
  replace hκ : κ (𝟙_ C ⊗ ob true true 0) = 𝟙 _ ⊗≫ κ (ob true true 0) ⊗≫ 𝟙 _ := by
    rw [← cancel_mono (U ◁ (λ_ (ob true true 0)).hom), ← hκ]
    monoidal
  rw [rowStrand_cons_true, rowStrand_cons_false, rowStrand_nil, hκ]
  unfold halfStrand
  dsimp only [cond_true, Bool.not_true]
  unfold strand sideVec sideCovec
  generalize ob true true 2 = d at *
  generalize ob true false 2 = d' at *
  subst h₁ h₂
  monoidal

end Strand

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]

/-- The weight of a row of two triangles. -/
theorem rowArc_pair (e : Bool) {V U : D}
    (κ : ∀ A : C, A ⊗ F.obj (signed (e != false) V) ⟶ F.obj (signed (e != false) U) ⊗ A)
    (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) (m n : ℕ)
    (h : ∀ o, ob true o 2 = ob false o 1)
    (hκ : (λ_ (ob true true 0)).hom ▷ _ ≫ κ (ob true true 0) =
      κ (𝟙_ C ⊗ ob true true 0) ≫ _ ◁ (λ_ (ob true true 0)).hom) :
    rowArc F e κ [⟨true, ob true, s true⟩, ⟨false, ob false, s false⟩] m n =
      (halfArc F (fun _ => true) e κ ob s m n : k) := by
  unfold halfArc
  rw [← rowStrand_pair k _ κ ob s h hκ]
  refine congrArg (StateSum.sphericalTrace k _) ?_
  change 𝟙 (ob true true 1) ⊗≫ rowStrand k _ κ _ (𝟙_ C) (ob true true 1) (ob true false 1) (𝟙_ C) ⊗≫
    covec k (ob true true 1) (_ ⊗ ob true false 1) n = _
  generalize rowStrand k _ κ _ (𝟙_ C) (ob true true 1) (ob true false 1) (𝟙_ C) = x
  monoidal

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (U : Γ.Leg → D) (V : Fin Γ.arcs → D)
  (κ : ∀ (l : Γ.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)
  (f : ∀ c : Fin Γ.coupons,
    tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩))

/-- **The weight of a graph whose rows have two triangles.** -/
theorem rowWeight_pair (ob : Γ.Leg → Bool → Bool → Fin 3 → C) (s : Γ.Leg → Bool → Bool → ℕ)
    (h : ∀ l o, ob l true o 2 = ob l false o 1)
    (hκ : ∀ l, (λ_ (ob l true true 0)).hom ▷ _ ≫ κ l (ob l true true 0) =
      κ l (𝟙_ C ⊗ ob l true true 0) ≫ _ ◁ (λ_ (ob l true true 0)).hom) :
    rowWeight F U V κ f (fun l => [⟨true, ob l true, s l true⟩, ⟨false, ob l false, s l false⟩]) =
      (graphWeight F U V κ f (fun _ => true) ob s : k) :=
  finsum_congr fun _ => finsum_congr fun _ => congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun l _ => rowArc_pair F _ (κ l) (ob l) (s l) _ _ (h l) (hκ l)) rfl

namespace RibbonGraph

variable {U V κ f} {G : Type w'} [Group G] {γ : Grading G C} {R : Reps k γ} {X : Type v'}
  [TopologicalSpace X] {x : X} {g : C(↥Γ.supportᶜ, X)} {η : ∀ q, Path (g q) x}

/-- **The weight of the rows of two triangles** for labels and states on the sheets. -/
theorem rowWeight_pairRow (hκ : ∀ l (g : G) (A B : C) (a : A ⟶ B), γ.component g A →
      γ.component g B → a ▷ _ ≫ κ l B = κ l A ≫ _ ◁ a) (χ : W.W → R.Label) (s : W.W → ℕ) :
    (Γ.pairRegion η).rowWeight (labelWeight R F U V κ f) pairRow χ s =
      sheetWeight F U V κ f (fun _ => true) R (fun a => sheetFace a.1 true a.2) χ s := by
  refine rowWeight_pair F U V κ f
    (fun l near o i => R.obj (χ (sheetFace (l.tip, !o) true near (sideMiddlePoint i))))
    (fun l near o => s (sheetFace (l.tip, !o) true near stdSimplex.barycenter)) (fun l o => ?_)
    fun l => ?_
  · rw [sheetFace_sideMiddlePoint, sheetFace_sideMiddlePoint]
    rfl
  · let j := χ (sheetFace (l.tip, false) true true (sideMiddlePoint 0))
    have hj := (R.isRepresentative j.1).mem j.2
    have := γ.isClosedUnderIsomorphisms j.1
    exact hκ l _ _ _ _ (ObjectProperty.prop_of_iso _ (λ_ _).symm hj) hj

end RibbonGraph

end FurtherTheory.GraphHQFT

end
