/-
A closed curve through the seam of two stacked smoothings.
-/
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.FoamCategories.Kirby.Planar.DotStack
import Canon.Lemmas.FoamCategories.Kirby.Planar.TopMap

/-!
# Dots at a closed seam curve

Dots at two boundary points of a smoothing agree up to a factor only if an arc joins the points.
If a set of points of the seam of a stack is closed under the arcs of both smoothings, the curve
through one of them is a circle of the stack, and a dot at that point is the dot on this circle.

## Main results

* `FoamCat.pair_eq_of_homMk_dotAt_eq`: equal dots of one smoothing lie on one arc.
* `FoamCat.exists_loop_stackDot`: a seam point on a circle.
-/

open CategoryTheory BarNatan ArcDiagram Finset

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n : ℕ}

/-- On smoothings with one pairing a circle of the boundary curve is one arc. -/
theorem sameCircle_of_pair_eq {O O' : Smoothing n} (h : ∀ i, O'.pair i = O.pair i) {i j : Fin n}
    (hc : O.SameCircle O' i j) : j = i ∨ j = O.pair i := by
  rw [Smoothing.sameCircle_congr (O₂ := O) (O₂' := O) (fun _ => rfl) h,
    O.sameCircle_self_iff] at hc
  exact hc

/-- **A dot slides in one smoothing only along an arc.** -/
theorem pair_eq_of_homMk_dotAt_eq [Nontrivial k] {O : Smoothing n} {x y : Fin n} {s : ℤ}
    (hd : Cob3Dotl.homMk k (dotAt O (.inl x)) = s • Cob3Dotl.homMk k (dotAt O (.inl y)))
    (hne : x ≠ y) : O.pair x = y := by
  by_contra hp
  let O₀ : Smoothing n := ⟨O.pair, O.pair_pair, O.pair_ne, O.noncrossing, Fin 0⟩
  let A := bareDisks O₀ O
  let := A.decRel
  have hzero : Cob3Dotl.homMk k ((A.addDots (.inl x) 1).addDots (.inl y) 1) = 0 := by
    have e := congrArg (fun u => (Cob3Dotl.homMk k A ≫ u) ≫
      Cob3Dotl.homMk k (dotAt O (.inl y))) hd
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Cob3Dotl.homMk_comp, comp_dotAt, topPort] at e
    rw [e, Cob3Dotl.homMk_eq_zero_of_two_le_dots k _ (.inl y)
      (show 2 ≤ _ from ?_), smul_zero]
    change 2 ≤ (0 + if A.rel.r (.inl y) (.inl y) then 1 else 0) +
      if A.rel.r (.inl y) (.inl y) then 1 else 0
    rw [if_pos (A.rel.refl _)]
  have hδ : ∀ u v, O₀.OnCircle O u v →
      ((A.addDots (.inl x) 1).addDots (.inl y) 1).dots u =
        ((A.addDots (.inl x) 1).addDots (.inl y) 1).dots v := fun u v huv =>
    ((A.addDots (.inl x) 1).addDots (.inl y) 1).dots_congr u v huv
  refine one_ne_zero (α := k) (smul_homMk_disks_eq_zero _ hδ k (fun u => ?_) (r := (1 : k)) ?_)
  · change (0 + if A.rel.r (.inl x) u then 1 else 0) + (if A.rel.r (.inl y) u then 1 else 0) ≤ 1
    by_cases hx : A.rel.r (.inl x) u <;> by_cases hy : A.rel.r (.inl y) u <;>
      simp only [hx, hy, if_true, if_false] <;> try omega
    have hxy : O₀.OnCircle O (.inl x) (.inl y) :=
      (A.rel.trans hx (A.rel.symm hy) : A.rel.r (.inl x) (.inl y))
    rcases sameCircle_of_pair_eq (O := O₀) (fun _ => rfl) hxy with e | e
    · exact absurd e.symm hne
    · exact absurd e.symm hp
  · rw [one_smul]
    exact (congrArg (Cob3Dotl.homMk k) (DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl)
      (fun _ => rfl) rfl)).trans hzero

variable {a b c : ℕ}

/-- **A closed set of seam points lies on circles of the stack**: at such a point the dot of the
lower smoothing, and that of the upper one, is the dot on a circle. -/
theorem exists_loop_stackDot (X : ShiftedDotted k (b + c)) (Y : ShiftedDotted k (a + b))
    (S : Set (Fin b))
    (hY : ∀ i ∈ S, ∃ j ∈ S, Y.smoothing.pair (boundaryEquiv a b (.inr i)) =
      boundaryEquiv a b (.inr j))
    (hX : ∀ i ∈ S, ∃ j ∈ S, X.smoothing.pair (boundaryEquiv b c (.inl i)) =
      boundaryEquiv b c (.inl j))
    {i : Fin b} (hi : i ∈ S) :
    (∃ l, stackDot (DottedCobordism.id X.smoothing)
        (dotAt Y.smoothing (.inl (boundaryEquiv a b (.inr i)))) =
      dotAt (stackObj X Y).smoothing (.inr (.inl l))) ∧
    ∃ l, stackDot (dotAt X.smoothing (.inl (boundaryEquiv b c (.inl i))))
        (DottedCobordism.id Y.smoothing) =
      dotAt (stackObj X Y).smoothing (.inr (.inl l)) := by
  let O : ∀ l, Smoothing (stackSizes a b c l) := fun l => (stackSlots X Y l).smoothing
  let up : Fin b → ArcEnd (Fin 2) (stackSizes a b c) (a + c) := fun j =>
    Sum.inr ⟨0, boundaryEquiv b c (.inl j)⟩
  let lo : Fin b → ArcEnd (Fin 2) (stackSizes a b c) (a + c) := fun j =>
    Sum.inr ⟨1, boundaryEquiv a b (.inr j)⟩
  let hu : Fin b → SubstEnd (Fin 2) (stackSizes a b c) (a + c) (fun _ => Fin 0)
      (fun _ i => i.elim0) := fun j => Sum.inr ⟨0, Sum.inl (boundaryEquiv b c (.inl j))⟩
  let hl : Fin b → SubstEnd (Fin 2) (stackSizes a b c) (a + c) (fun _ => Fin 0)
      (fun _ i => i.elim0) := fun j => Sum.inr ⟨1, Sum.inl (boundaryEquiv a b (.inr j))⟩
  let Good := fun z : SubstEnd (Fin 2) (stackSizes a b c) (a + c) (fun _ => Fin 0)
      (fun _ i => i.elim0) =>
    ∃ j ∈ S, z = Sum.inl (up j) ∨ z = Sum.inl (lo j) ∨ z = hu j ∨ z = hl j
  have hE := ArcDiagram.substArc_involutive (stackArcs a b c) fun l => (O l).toArcDiagram
  have ga : ∀ z, Good z → Good (ArcDiagram.substArc (stackArcs a b c)
      (fun l => (O l).toArcDiagram) z) := by
    rintro _ ⟨j, hj, rfl | rfl | rfl | rfl⟩
    · exact ⟨j, hj, Or.inr (Or.inl (congrArg Sum.inl (stackArcs_pair_upper_bottom a b c j)))⟩
    · exact ⟨j, hj, Or.inl (congrArg Sum.inl (stackArcs_pair_lower_top a b c j))⟩
    · obtain ⟨j', hj', e⟩ := hX j hj
      exact ⟨j', hj', Or.inr (Or.inr (Or.inl (congrArg (fun p : Fin (stackSizes a b c 0) =>
        (Sum.inr ⟨0, Sum.inl p⟩ : SubstEnd (Fin 2) (stackSizes a b c) (a + c) (fun _ => Fin 0)
          fun _ i => i.elim0)) e)))⟩
    · obtain ⟨j', hj', e⟩ := hY j hj
      exact ⟨j', hj', Or.inr (Or.inr (Or.inr (congrArg (fun p : Fin (stackSizes a b c 1) =>
        (Sum.inr ⟨1, Sum.inl p⟩ : SubstEnd (Fin 2) (stackSizes a b c) (a + c) (fun _ => Fin 0)
          fun _ i => i.elim0)) e)))⟩
  have gb : ∀ z, Good z → Good (ArcDiagram.substSeam z) ∧ ArcDiagram.substSeam z ≠ z := by
    rintro _ ⟨j, hj, rfl | rfl | rfl | rfl⟩
    · exact ⟨⟨j, hj, Or.inr (Or.inr (Or.inl rfl))⟩, fun e => Sum.inr_ne_inl e⟩
    · exact ⟨⟨j, hj, Or.inr (Or.inr (Or.inr rfl))⟩, fun e => Sum.inr_ne_inl e⟩
    · exact ⟨⟨j, hj, Or.inl rfl⟩, fun e => Sum.inl_ne_inr e⟩
    · exact ⟨⟨j, hj, Or.inr (Or.inl rfl)⟩, fun e => Sum.inl_ne_inr e⟩
  have hγ : ∀ z₀, Good z₀ → ∀ z, Quotient.mk _ z =
      Quotient.mk (curveSetoid hE ArcDiagram.substSeam_involutive) z₀ →
      ArcDiagram.substSeam z ≠ z := fun z₀ good₀ z hz => by
    refine (gb z ?_).2
    refine (apply_eq_of_curveSetoid hE ArcDiagram.substSeam_involutive Good (fun w => propext
      ⟨fun h => hE w ▸ ga _ h, ga w⟩) (fun w => propext
      ⟨fun h => ArcDiagram.substSeam_involutive w ▸ (gb _ h).1, fun h => (gb w h).1⟩)
      (Quotient.exact hz)).symm ▸ good₀
  have hl' := hγ (hl i) ⟨i, hi, Or.inr (Or.inr (Or.inr rfl))⟩
  have hu' := hγ (hu i) ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩
  refine ⟨⟨.inr (.inr ⟨_, hl'⟩), Eq.trans (congrArg (stackArcs a b c).dotMap (funext fun l => ?_))
    (dotMap_dotInHole (stackArcs a b c) (isDrawable_stackArcs a b c) O (i := (1 : Fin 2))
      (p := Sum.inl (boundaryEquiv a b (.inr i))) (Relation.EqvGen.rel _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨_, hl'⟩, hl i, rfl, rfl, rfl⟩))))))))⟩,
    .inr (.inr ⟨_, hu'⟩), Eq.trans (congrArg (stackArcs a b c).dotMap (funext fun l => ?_))
    (dotMap_dotInHole (stackArcs a b c) (isDrawable_stackArcs a b c) O (i := (0 : Fin 2))
      (p := Sum.inl (boundaryEquiv b c (.inl i))) (Relation.EqvGen.rel _ _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨_, hu'⟩, hu i, rfl, rfl, rfl⟩))))))))⟩
  · match l with
    | ⟨0, _⟩ => exact (dotInHole_of_ne O (show (0 : Fin 2) ≠ 1 by decide) _).symm
    | ⟨1, _⟩ => exact (dotInHole_self O (1 : Fin 2) _).symm
  · match l with
    | ⟨0, _⟩ => exact (dotInHole_self O (0 : Fin 2) _).symm
    | ⟨1, _⟩ => exact (dotInHole_of_ne O (show (1 : Fin 2) ≠ 0 by decide) _).symm

end FoamCat

end
