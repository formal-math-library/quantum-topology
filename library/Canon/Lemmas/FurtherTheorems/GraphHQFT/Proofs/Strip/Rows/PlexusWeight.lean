/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.StripWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Lines
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.RowWeight

/-!
# The weight of the switches of a plexus as a weight of rows

The switches and coupons of a plexus contribute to its state sum the weight of the graph with rows
of triangles on its strips.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.stripWeight_eq`
* `FurtherTheory.GraphHQFT.PlexusPresentation.around_eq`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.PlexusPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : PlexusPresentation P}

section Steps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (c : Q.Face → C) (s : Q.Side → ℕ)

/-- A triangle of a strip with the objects on its sides and its states. -/
def step (t : Q.T.Simplex 2 × Bool) : Step C where
  mark := t.2
  ob o i := c (Quot.mk _ ((t.1, o), i))
  state o := s (t.1, o)

/-- The triangles of a strip with their objects and states. -/
def steps (l : P.graph.Leg) : List (Step C) :=
  List.ofFn fun i => step c s (Q.strip l i)

theorem firstObject_steps (l : P.graph.Leg) (o : Bool) :
    firstObject (steps c s l) o = c (Q.beside l o) := by
  have h : (steps c s l).head? = some (step c s (Q.strip l ⟨0, Q.number_pos l⟩)) := by
    rw [steps, List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [Q.number_pos l]
  rw [firstObject, h]
  rfl

/-- The objects at a coupon. -/
theorem around_eq (d : Fin P.graph.coupons) (top : Bool) :
    around c d top = rowsBeside (steps c s) d top := by
  unfold around rowsBeside
  simp only [firstObject_steps]

end Steps

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] {k : Type w} [Field k]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] (c : Q.Face → C)

theorem strand_eq (s : Q.Side → ℕ) {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A)
    (ts : List (Q.T.Simplex 2 × Bool)) :
    strand k c s y κ ts = rowStrand k y κ (ts.map (step c s)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold strand at ih ⊢
    rw [List.foldr_cons, ih]
    rfl

variable {γ : Grading G C} [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} (hS : IsGCentreConstruction γ S)
  {U : P.graph.Leg → γ.GCentre} {V : Fin P.graph.arcs → γ.GCentre} (g : P.graph.Leg → G)
  (ψ : ∀ l, signed (l.tip.2 != false) (V l.tip.1) ⟶
    (S.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) (U l)))

open scoped Classical in
/-- The crossing of an arc with an object. -/
def crossing (l : P.graph.Leg) (A : C) :
    A ⊗ (Grading.GCentre.forget γ).obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
      (Grading.GCentre.forget γ).obj (signed (l.tip.2 != false) (U l)) ⊗ A :=
  if h : γ.component (g l) A then A ◁ (ψ l).f ≫ (hS.enhancedBraiding h _).inv else 0

/-- **The weight of the switches** of a strip. -/
theorem stripWeight_eq (s : Q.Side → ℕ) (m : Fin P.graph.arcs → ℕ) (o : P.graph.Leg → ℕ)
    (l : P.graph.Leg) : stripWeight c hS g ψ s m o l =
      rowArc (Grading.GCentre.forget γ) l.tip.2 (crossing hS g ψ l) (steps c s l) (m l.tip.1)
        (o l) := by
  refine (rowArc_eq _ _ _ (firstObject_steps c s l true) (firstObject_steps c s l false)
    (f := strand k c s _ (crossing hS g ψ l) (List.ofFn (Q.strip l))) ?_ _).symm
  rw [strand_eq, List.map_ofFn]
  rfl

/-- **The scalar of a colouring** with the weight of the graph. -/
theorem scalar_eq_rowWeight {φ : FundamentalGroup.Concat X x ≃* G} (f : ∀ d : Fin P.graph.coupons,
    tensorObj (fun i => signed (((P.graph.legs d false).get i).2 != false) (U ⟨d, false, i⟩)) ⟶
      tensorObj fun i => signed (((P.graph.legs d true).get i).2 != true) (U ⟨d, true, i⟩))
    {n : G → ℕ} {I : ∀ a, Fin (n a) → C} (c : Q.FaceColouring φ I) : scalar hS g ψ f c =
      ∑ᶠ s : {s : Q.Side → ℕ // ∀ t ∉ Q.switches, s (t, false) = s (t, true)},
        (∏ t : Q.T.Simplex 3,
          let ob i j := c.1 (Quot.mk _ (Q.side t i, j))
          sixJ k (Q.sign t = -1) (ob 3 2) (ob 3 1) (ob 3 0) (ob 0 0) (ob 0 1) (ob 1 1)
            fun i => s.1 (Q.side t i)) *
        rowWeight (Grading.GCentre.forget γ) U V (crossing hS g ψ) f (steps c.1 s.1) := by
  refine (scalar_eq hS g ψ f c).trans (finsum_congr fun s => ?_)
  unfold rowWeight
  simp only [← smul_eq_mul, smul_finsum]
  refine finsum_congr fun m => finsum_congr fun o => ?_
  simp only [stripWeight_eq]
  refine (smul_assoc _ _ _).trans (congrArg (_ • _ • ·) (Finset.prod_congr rfl fun d _ => ?_))
  have key : ∀ {L L' : Fin ((P.graph.legs d false).length + 1) → C}
      {R R' : Fin ((P.graph.legs d true).length + 1) → C}, L = L' → R = R' →
      couponWeight k (Grading.GCentre.forget γ) (f d) L R (fun i => vec k _ _ (o ⟨d, false, i⟩))
          (fun i => asOutput _ _ _ (vec k _ _ (o ⟨d, true, i⟩))) =
        couponWeight k (Grading.GCentre.forget γ) (f d) L' R' (fun i => vec k _ _ (o ⟨d, false, i⟩))
          fun i => asOutput _ _ _ (vec k _ _ (o ⟨d, true, i⟩)) := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact key (around_eq c.1 s.1 d false) (around_eq c.1 s.1 d true)

end FurtherTheory.GraphHQFT.PlexusPresentation

end
