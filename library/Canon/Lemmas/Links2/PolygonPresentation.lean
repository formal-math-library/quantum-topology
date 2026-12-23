/-
The fibres of a polygonal presentation, and spaces made of one polygon.
-/
import Canon.Published2.PolygonPresentation

/-!
# Polygonal presentations: first lemmas

Two points of the polygons have the same image only if they are equal, or correspond to each other
on glued sides, or are both corners.  A quotient of one polygon by the gluing of its sides in pairs
has a polygonal presentation.
-/

open Set unitInterval

namespace Published2.PolygonPresentation

section Fibres

variable {X : Type*} [TopologicalSpace X] (P : PolygonPresentation X)

/-- Corresponding points of glued sides have the same image. -/
theorem map_pair (s : Σ f, Fin (P.numSides f)) (t : I) :
    P.map (sidePoint (P.pair s) (cond (P.isParallel s) t (σ t))) = P.map (sidePoint s t) :=
  ((P.map_eq_map_iff _ _).2 (.rel _ _ ⟨s, t, rfl, rfl⟩)).symm

/-- Points with the same image are equal, or correspond to each other on glued sides, or are both
corners. -/
theorem eq_or_of_map_eq (a b : Σ _ : P.Face, Metric.closedBall (0 : ℂ) 1) (h : P.map a = P.map b) :
    a = b ∨ Glued P.pair P.isParallel a b ∨
      ∃ s s' : Σ f, Fin (P.numSides f), a = sidePoint s 0 ∧ b = sidePoint s' 0 :=
  (equivalence_glued P.pair_pair P.isParallel_pair).eqvGen_iff.1
    (((P.map_eq_map_iff a b).1 h).mono fun _ _ h => Or.inr (Or.inl h))

end Fibres

section OnePolygon

variable {m : ℕ} {pair : Fin m → Fin m} {b : Fin m → Bool}

/-- Two points of one polygon correspond to each other on glued sides. -/
def GluedEdge (pair : Fin m → Fin m) (b : Fin m → Bool)
    (z w : Metric.closedBall (0 : ℂ) 1) : Prop :=
  ∃ k t, z = edge k t ∧ w = edge (pair k) (cond (b k) t (σ t))

/-- The gluing of the sides of one polygon, seen as a family of polygons. -/
theorem eqvGen_glued_unit_iff {x y : Σ _ : Unit, Metric.closedBall (0 : ℂ) 1} :
    Relation.EqvGen (Glued (n := fun _ : Unit => m) (fun s => ⟨(), pair s.2⟩) fun s => b s.2) x y ↔
      Relation.EqvGen (GluedEdge pair b) x.2 y.2 := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨⟨_, k⟩, t, rfl, rfl⟩ := h
      exact .rel _ _ ⟨k, t, rfl, rfl⟩
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h₁ h₂ => exact h₁.trans _ _ _ h₂
  · obtain ⟨_, z⟩ := x
    obtain ⟨_, w⟩ := y
    intro h
    change Relation.EqvGen (GluedEdge pair b) z w at h
    induction h with
    | rel x y h =>
      obtain ⟨k, t, rfl, rfl⟩ := h
      exact .rel _ _ ⟨⟨(), k⟩, t, rfl, rfl⟩
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h₁ h₂ => exact h₁.trans _ _ _ h₂

variable {X : Type*} [TopologicalSpace X] (hm : 2 ≤ m) (hpair : ∀ k, pair (pair k) = k)
  (hne : ∀ k, pair k ≠ k) (hb : ∀ k, b (pair k) = b k) {f : Metric.closedBall (0 : ℂ) 1 → X}
  (hf : Topology.IsQuotientMap f)
  (h : ∀ z w, f z = f w ↔ Relation.EqvGen (GluedEdge pair b) z w)

/-- A quotient of one polygon with at least two sides, glued in pairs, has a polygonal
presentation. -/
noncomputable def onePolygon : PolygonPresentation X where
  Face := Unit
  finite_face := inferInstance
  numSides _ := m
  two_le_numSides _ := hm
  pair s := ⟨(), pair s.2⟩
  pair_pair s := Sigma.ext rfl (heq_of_eq (hpair s.2))
  pair_ne s h := hne s.2 (eq_of_heq (Sigma.mk.inj h).2)
  isParallel s := b s.2
  isParallel_pair s := hb s.2
  map a := f a.2
  isQuotientMap_map := hf.comp (Homeomorph.isQuotientMap
    { toFun := fun a : Σ _ : Unit, Metric.closedBall (0 : ℂ) 1 => a.2
      invFun := fun z => ⟨(), z⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_sigma fun _ => continuous_id
      continuous_invFun :=
        (continuous_sigmaMk : Continuous
          (Sigma.mk (β := fun _ : Unit => Metric.closedBall (0 : ℂ) 1) ())) })
  map_eq_map_iff x y := (h x.2 y.2).trans eqvGen_glued_unit_iff.symm

/-- The Euler number of a space made of one polygon. -/
theorem eulerNumber_onePolygon :
    (onePolygon hm hpair hne hb hf h).eulerNumber =
      (range fun k : Fin m => f (edge k 0)).ncard - (m / 2 : ℕ) + 1 := by
  have h3 : (range fun s : Σ _ : Unit, Fin m => f (edge s.2 0)) =
      range fun k : Fin m => f (edge k 0) :=
    Function.Surjective.range_comp (f := fun s : Σ _ : Unit, Fin m => s.2) (fun k => ⟨⟨(), k⟩, rfl⟩)
      fun k : Fin m => f (edge k 0)
  have h4 : Nat.card (Σ _ : Unit, Fin m) = m := by simp
  have h5 : Nat.card Unit = 1 := Nat.card_unique
  show ((range fun s : Σ _ : Unit, Fin m => f (edge s.2 0)).ncard : ℤ) -
    (Nat.card (Σ _ : Unit, Fin m) / 2 : ℕ) + Nat.card Unit = _
  rw [h3, h4, h5, Nat.cast_one]

end OnePolygon

end Published2.PolygonPresentation
