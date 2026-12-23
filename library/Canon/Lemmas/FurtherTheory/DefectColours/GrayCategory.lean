/-
The Gray category of the theory of colourings.
-/
import Canon.Lemmas.FurtherTheory.DefectColours.Products
import Canon.Lemmas.FurtherTheory.Gray.IdentificationUniqueness

/-!
# The Gray category of the theory of colourings

In the Gray category of the theory of colourings the 3-morphisms between two sequences of lines are
the matrices indexed by the colours of the lines. They are multiplied by vertical composition, and
the two other compositions put the colours of two groups of lines next to each other.

## Main definitions

* `FurtherTheory.DefectColours.lineMorphism`: the matrix units.

## Main results

* `FurtherTheory.DefectColours.finrank_hom`: the dimension of the space of 3-morphisms.
* `FurtherTheory.DefectColours.lineMorphism_comp`, `lineMorphism_hcomp`, `lineMorphism_box`: the
  compositions of matrix units.
* `FurtherTheory.DefectColours.coeff_id`, `exists_tensorator`: the matrices of identities and of the
  tensorator.
-/

open CategoryTheory Bicategory DefectTQFT DefectTQFT.ColourModel DefectTQFT.TensorValue
  FurtherTheory.SphereValues

noncomputable section

universe u

namespace FurtherTheory.DefectColours

variable {D : DefectTQFT.DefectData.{u} 3} {Γ : Type} [Inhabited Γ] [Finite Γ] {k : Type} [Field k]
  {A : AdjacencyReading D} {a b c : D.Label 3} {f g h : SurfaceWord A.data a b}

section Sphere

variable (P : Presentation (LineLabel.glyph (A := A))) (X X' : StepSequence LineLabel f g)

omit [Finite Γ] in
/-- A state of the sphere of two sequences is a colour for each of their lines. -/
theorem bijective_valueAt : Function.Bijective fun (σ : State (P.sphere X X') Γ)
    (i : Fin X.gens.length ⊕ Fin X'.gens.length) => σ.valueAt (linePoint P X X' i) := by
  refine ⟨fun σ σ' h => ?_, fun F => ?_⟩
  · obtain ⟨s, t, rfl⟩ := exists_lineState P X X' σ'
    exact (state_eq_lineState_iff P X X' σ s t).2
      ⟨fun j => (congrFun h (.inl j)).trans (valueAt_lineState P X X' s t _),
        fun j => (congrFun h (.inr j)).trans (valueAt_lineState P X X' s t _)⟩
  · refine ⟨lineState P X X' (fun j => if h : j < X.gens.length then F (.inl ⟨j, h⟩) else default)
      (fun j => if h : j < X'.gens.length then F (.inr ⟨j, h⟩) else default),
      funext fun i => (valueAt_lineState P X X' _ _ i).trans ?_⟩
    rcases i with j | j <;> simp

/-- The dimension of the space of a sphere counts the colours of the lines. -/
theorem finrank_sphere : Module.finrank k ((colours D Γ k).obj (P.sphere X X')) =
    Nat.card Γ ^ (X.gens.length + X'.gens.length) := by
  have e := Equiv.ofBijective _ (bijective_valueAt (Γ := Γ) P X X')
  have : Finite (State (P.sphere X X') Γ) := .of_equiv _ e.symm
  have := Fintype.ofFinite (State (P.sphere X X') Γ)
  have h : Module.finrank k (State (P.sphere X X') Γ →₀ k) = _ := Module.finrank_finsupp_self k
  refine h.trans ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_fun]
  simp

end Sphere

variable {T : GrayCategory.{0, u, u, u}} [∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g)]
  [∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)]
  (R : GrayRealisation (LineLabel.glyph (A := A)) (colours D Γ k) T)

/-- In the Gray category of the theory of colourings with `n` colours the space of 3-morphisms
between sequences of `p` and `q` lines has dimension `n ^ (p + q)`. -/
theorem finrank_hom (X X' : StepSequence LineLabel f g) :
    Module.finrank k (R.hom₂ X ⟶ R.hom₂ X') =
      Nat.card Γ ^ (X.gens.length + X'.gens.length) := by
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  exact (R.hom₃ (P.sphereDiagram X X')).finrank_eq.symm.trans (finrank_sphere P X X')

variable (P : Presentation (LineLabel.glyph (A := A)))

/-- The 3-morphism with the colours `s` at the lines of `X` and `t` at those of `X'`. -/
def lineMorphism (X X' : StepSequence LineLabel f g) (s t : ℕ → Γ) : R.hom₂ X ⟶ R.hom₂ X' :=
  R.hom₃ (P.sphereDiagram X X') (lineVector P X X' s t)

/-- Vertical composition multiplies matrices. -/
theorem lineMorphism_comp (X Y W : StepSequence LineLabel f g) (s t t' w : ℕ → Γ)
    [Decidable (∀ j < Y.gens.length, t j = t' j)] :
    lineMorphism R P X Y s t ≫ lineMorphism R P Y W t' w =
      if ∀ j < Y.gens.length, t j = t' j then lineMorphism R P X W s w else 0 := by
  refine ((toOperations LineLabel.isLineOrFold_glyph R P).map_comp₃ (lineVector P X Y s t)
    (lineVector P Y W t' w)).symm.trans ?_
  refine (congrArg (R.hom₃ (P.sphereDiagram X W)) (bilin_vcomp P X Y W s t t' w)).trans ?_
  split_ifs
  exacts [rfl, map_zero _]

/-- Horizontal composition puts the colours of the first factor first. -/
theorem lineMorphism_hcomp (X X' : StepSequence LineLabel f g) (Y Y' : StepSequence LineLabel g h)
    (s s' t t' : ℕ → Γ) :
    HEq (lineMorphism R P X X' s s' ▷ R.hom₂ Y ≫ R.hom₂ X' ◁ lineMorphism R P Y Y' t t')
      (lineMorphism R P (X.comp Y) (X'.comp Y') (joined X.gens.length s t)
        (joined X'.gens.length s' t')) :=
  (map_hcomp LineLabel.isLineOrFold_glyph R P _ _).symm.trans
    (heq_of_eq (congrArg (R.hom₃ (P.sphereDiagram _ _)) (bilin_hcomp P X X' Y Y' s s' t t')))

/-- The Gray product puts the colours of the front factor first. -/
theorem lineMorphism_box {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X X' : StepSequence LineLabel f f') (Y Y' : StepSequence LineLabel g g') (s s' t t' : ℕ → Γ) :
    HEq (T.grayProduct₂ (lineMorphism R P X X' s s') (lineMorphism R P Y Y' t t'))
      (lineMorphism R P (X.box Y) (X'.box Y') (joined X.gens.length s t)
        (joined X'.gens.length s' t')) :=
  (map_box LineLabel.isLineOrFold_glyph R P _ _).symm.trans
    (heq_of_eq (congrArg (R.hom₃ (P.sphereDiagram _ _)) (bilin_box P X X' Y Y' s s' t t')))

open Classical in
/-- The identity is the identity matrix. -/
theorem coeff_id (X : StepSequence LineLabel f g) (s t : ℕ → Γ) :
    coeff ((R.hom₃ (P.sphereDiagram X X)).symm (𝟙 (R.hom₂ X))) (lineState P X X s t) =
      if ∀ j < X.gens.length, s j = t j then 1 else 0 := by
  have h : R.hom₃ (P.sphereDiagram X X) (vec (colours D Γ k) (P.idBall X).toHom) = 𝟙 (R.hom₂ X) :=
    (toOperations LineLabel.isLineOrFold_glyph R P).map_id₃ X
  rw [← h, LinearEquiv.symm_apply_apply]
  exact vec_idBall P X s t

open Classical in
/-- The tensorator takes the colours of `X`, then `Y` to those of `Y`, then `X`. -/
theorem exists_tensorator {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X : StepSequence LineLabel f f') (Y : StepSequence LineLabel g g') :
    ∃ v, HEq (R.hom₃ (P.sphereDiagram ((X.box .nil).comp (StepSequence.box .nil Y))
        ((StepSequence.box .nil Y).comp (X.box .nil))) v) (T.tensorator (R.hom₂ X) (R.hom₂ Y)).hom ∧
      ∀ s t t' s' : ℕ → Γ, coeff v (lineState P _ _ (joined X.gens.length s t)
        (joined Y.gens.length t' s')) =
          if (∀ j < X.gens.length, s j = s' j) ∧ ∀ j < Y.gens.length, t j = t' j then 1 else 0 :=
  ⟨_, map_crossing LineLabel.isLineOrFold_glyph R P X Y,
    fun s t t' s' => vec_crossing P X Y s t t' s'⟩

end FurtherTheory.DefectColours

end
