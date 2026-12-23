/-
A frame with another frame beside it.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Knot.LinkUnion

/-!
# Frames side by side

Two frames whose diagrams do not meet form a frame of any code that is the union of their codes:
its link is the union of the two links and its diagram the union of the two diagrams.

## Main definitions

* `Diagram.PlaneDiagram.beside`: the union of two plane diagrams that do not meet.
* `Knot.CodeUnion`: a code is the union of two codes.
* `Knot.Frame.beside`: the union of two frames.
-/

open scoped Manifold ContDiff
open Diagram

noncomputable section

namespace Diagram

variable {m n : ℕ}

theorem sameParam_castAdd_iff {i i' : Fin m} {s t : ℝ} :
    SameParam (Fin.castAdd n i) (Fin.castAdd n i') s t ↔ SameParam i i' s t := by
  simp [SameParam]

theorem sameParam_natAdd_iff {j j' : Fin n} {s t : ℝ} :
    SameParam (Fin.natAdd m j) (Fin.natAdd m j') s t ↔ SameParam j j' s t := by
  simp [SameParam, Fin.ext_iff]

namespace PlaneDiagram

variable (D : PlaneDiagram m) (D' : PlaneDiagram n)

/-- The two diagrams do not meet. -/
def Apart : Prop := ∀ i j s t, D i s ≠ D' j t

variable {D D'}

/-- The union of two diagrams that do not meet. -/
def beside (D : PlaneDiagram m) (D' : PlaneDiagram n) (h : D.Apart D') :
    PlaneDiagram (m + n) where
  toFun := Fin.addCases (fun i => D i) (fun j => D' j)
  contDiff' := Fin.addCases (fun i => by simpa using D.contDiff i)
    (fun j => by simpa using D'.contDiff j)
  periodic' := Fin.addCases (fun i => by simpa using D.periodic i)
    (fun j => by simpa using D'.periodic j)
  deriv_ne_zero' := Fin.addCases (fun i => by simpa using D.deriv_ne_zero i)
    (fun j => by simpa using D'.deriv_ne_zero j)
  transversal' k l s t := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l <;> intro e hne
    · simp only [Fin.addCases_left] at e ⊢
      exact D.transversal e (mt sameParam_castAdd_iff.2 hne)
    · simp only [Fin.addCases_left, Fin.addCases_right] at e
      exact absurd e (h _ _ _ _)
    · simp only [Fin.addCases_left, Fin.addCases_right] at e
      exact absurd e.symm (h _ _ _ _)
    · simp only [Fin.addCases_right] at e ⊢
      exact D'.transversal e (mt sameParam_natAdd_iff.2 hne)
  no_triple' k l o s t u := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l <;>
        refine Fin.addCases (fun i'' => ?_) (fun j'' => ?_) o <;> intro e e' <;>
          simp only [Fin.addCases_left, Fin.addCases_right] at e e'
    all_goals first
      | exact absurd e (h _ _ _ _)
      | exact absurd e.symm (h _ _ _ _)
      | exact absurd e' (h _ _ _ _)
      | exact absurd e'.symm (h _ _ _ _)
      | simpa only [sameParam_castAdd_iff] using D.no_triple e e'
      | simpa only [sameParam_natAdd_iff] using D'.no_triple e e'
  IsOver := Fin.addCases (fun i => D.IsOver i) (fun j => D'.IsOver j)
  isOver_periodic' := Fin.addCases (fun i => by simpa using D.isOver_periodic i)
    (fun j => by simpa using D'.isOver_periodic j)
  isOver_crossing' k s := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> intro ho
    · simp only [Fin.addCases_left] at ho
      obtain ⟨i', t, e, hne⟩ := D.isOver_crossing ho
      exact ⟨Fin.castAdd n i', t, by simpa using e, mt sameParam_castAdd_iff.1 hne⟩
    · simp only [Fin.addCases_right] at ho
      obtain ⟨j', t, e, hne⟩ := D'.isOver_crossing ho
      exact ⟨Fin.natAdd m j', t, by simpa using e, mt sameParam_natAdd_iff.1 hne⟩
  isOver_xor' k l s t := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l <;> intro e hne <;>
        simp only [Fin.addCases_left, Fin.addCases_right] at e ⊢
    · exact D.isOver_xor e (mt sameParam_castAdd_iff.2 hne)
    · exact absurd e (h _ _ _ _)
    · exact absurd e.symm (h _ _ _ _)
    · exact D'.isOver_xor e (mt sameParam_natAdd_iff.2 hne)

variable {h : D.Apart D'}

@[simp] theorem beside_castAdd (i : Fin m) : D.beside D' h (Fin.castAdd n i) = D i := by
  simp [beside]

@[simp] theorem beside_natAdd (j : Fin n) : D.beside D' h (Fin.natAdd m j) = D' j := by
  simp [beside]

@[simp] theorem isOver_beside_castAdd (i : Fin m) :
    (D.beside D' h).IsOver (Fin.castAdd n i) = D.IsOver i := by
  simp [beside]

@[simp] theorem isOver_beside_natAdd (j : Fin n) :
    (D.beside D' h).IsOver (Fin.natAdd m j) = D'.IsOver j := by
  simp [beside]

/-- The crossings of a union are those of either diagram. -/
theorem crossings_beside : (D.beside D' h).crossings = D.crossings ∪ D'.crossings := by
  ext p
  constructor
  · rintro ⟨k, l, s, t, e, e', hne⟩
    revert e e' hne
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l <;> intro e e' hne <;>
        simp only [beside_castAdd, beside_natAdd] at e e'
    · exact .inl ⟨i, i', s, t, e, e', mt sameParam_castAdd_iff.2 hne⟩
    · exact absurd (e.trans e'.symm) (h _ _ _ _)
    · exact absurd (e'.trans e.symm) (h _ _ _ _)
    · exact .inr ⟨j, j', s, t, e, e', mt sameParam_natAdd_iff.2 hne⟩
  · rintro (⟨i, i', s, t, e, e', hne⟩ | ⟨j, j', s, t, e, e', hne⟩)
    · exact ⟨Fin.castAdd n i, Fin.castAdd n i', s, t, by simpa using e, by simpa using e',
        mt sameParam_castAdd_iff.1 hne⟩
    · exact ⟨Fin.natAdd m j, Fin.natAdd m j', s, t, by simpa using e, by simpa using e',
        mt sameParam_natAdd_iff.1 hne⟩

/-- A point of the first diagram is no crossing of the second one. -/
theorem Apart.notMem_crossings_right (h : D.Apart D') (i : Fin m) (t : ℝ) :
    D i t ∉ D'.crossings := fun ⟨_, _, _, _, e, _, _⟩ => h _ _ _ _ e.symm

/-- A point of the second diagram is no crossing of the first one. -/
theorem Apart.notMem_crossings_left (h : D.Apart D') (j : Fin n) (t : ℝ) :
    D' j t ∉ D.crossings := fun ⟨_, _, _, _, e, _, _⟩ => h _ _ _ _ e

theorem mem_crossings_beside_castAdd (i : Fin m) (t : ℝ) :
    D.beside D' h (Fin.castAdd n i) t ∈ (D.beside D' h).crossings ↔ D i t ∈ D.crossings := by
  simp [crossings_beside, h.notMem_crossings_right]

theorem mem_crossings_beside_natAdd (j : Fin n) (t : ℝ) :
    D.beside D' h (Fin.natAdd m j) t ∈ (D.beside D' h).crossings ↔ D' j t ∈ D'.crossings := by
  simp [crossings_beside, h.notMem_crossings_left]

/-- The union of two projections is the projection of the union of the links. -/
theorem isProjectionOf_beside {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    (hL : ∀ i j s t, L i s ≠ L' j t) :
    (D.beside D' h).IsProjectionOf (L.append L' hL) := by
  refine ⟨Fin.addCases (fun i t => by simpa using hD.1 i t) (fun j t => by simpa using hD'.1 j t),
    fun k l s t => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
    refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l <;> intro e hne <;>
      simp only [beside_castAdd, beside_natAdd] at e <;>
      simp only [isOver_beside_castAdd, isOver_beside_natAdd, Knot.Link.append_castAdd,
        Knot.Link.append_natAdd]
  · exact hD.2 _ _ _ _ e (mt sameParam_castAdd_iff.2 hne)
  · exact absurd e (h _ _ _ _)
  · exact absurd e.symm (h _ _ _ _)
  · exact hD'.2 _ _ _ _ e (mt sameParam_natAdd_iff.2 hne)

end PlaneDiagram

end Diagram

namespace Knot

/-- The code `W` is the union of the codes `X` and `Y`. -/
structure CodeUnion (X Y W : Σ P : PD, P.Orientation) where
  /-- The crossings of the union. -/
  crossing : X.1.Crossing ⊕ Y.1.Crossing ≃ W.1.Crossing
  /-- The loops of the union. -/
  loop : Fin X.1.loops ⊕ Fin Y.1.loops ≃ Fin W.1.loops
  edge_inl : ∀ c i, W.1.edge (crossing (.inl c), i) =
    (crossing (.inl (X.1.edge (c, i)).1), (X.1.edge (c, i)).2)
  edge_inr : ∀ c i, W.1.edge (crossing (.inr c), i) =
    (crossing (.inr (Y.1.edge (c, i)).1), (Y.1.edge (c, i)).2)
  isOver_inl : ∀ c i, W.1.isOver (crossing (.inl c), i) = X.1.isOver (c, i)
  isOver_inr : ∀ c i, W.1.isOver (crossing (.inr c), i) = Y.1.isOver (c, i)
  out_inl : ∀ c i, W.2.out (crossing (.inl c), i) = X.2.out (c, i)
  out_inr : ∀ c i, W.2.out (crossing (.inr c), i) = Y.2.out (c, i)

namespace CodeUnion

variable {X Y W : Σ P : PD, P.Orientation} (u : CodeUnion X Y W)

/-- A dart of either code as a dart of the union. -/
def dart : X.1.Dart ⊕ Y.1.Dart ≃ W.1.Dart :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (u.crossing.prodCongr (Equiv.refl _))

@[simp] theorem dart_inl (c : X.1.Crossing) (i : ZMod 4) :
    u.dart (.inl (c, i)) = (u.crossing (.inl c), i) := rfl

@[simp] theorem dart_inr (c : Y.1.Crossing) (i : ZMod 4) :
    u.dart (.inr (c, i)) = (u.crossing (.inr c), i) := rfl

end CodeUnion

namespace Frame

variable {X Y W : Σ P : PD, P.Orientation}

/-- The diagrams of two frames that do not meet belong to links that do not meet. -/
theorem disjoint_of_apart {F : Frame X} {Z : Frame Y} (h : F.diagram.Apart Z.diagram) :
    ∀ i j s t, F.link i s ≠ Z.link j t := fun i j s t e =>
  h i j s t (by rw [F.isProjectionOf.1, Z.isProjectionOf.1, e])

variable (u : CodeUnion X Y W) (F : Frame X) (Z : Frame Y)

/-- The component on which the union puts a dart. -/
def besideComp (d : W.1.Dart) : Fin (F.n + Z.n) :=
  (u.dart.symm d).elim (fun d => Fin.castAdd Z.n (F.comp d)) (fun d => Fin.natAdd F.n (Z.comp d))

/-- The parameter at which the union puts a dart. -/
def besidePar (d : W.1.Dart) : ℝ := (u.dart.symm d).elim F.par Z.par

@[simp] theorem besideComp_inl (c : X.1.Crossing) (i : ZMod 4) :
    besideComp u F Z (u.crossing (.inl c), i) = Fin.castAdd Z.n (F.comp (c, i)) := by
  rw [besideComp, ← u.dart_inl, Equiv.symm_apply_apply]; rfl

@[simp] theorem besideComp_inr (c : Y.1.Crossing) (i : ZMod 4) :
    besideComp u F Z (u.crossing (.inr c), i) = Fin.natAdd F.n (Z.comp (c, i)) := by
  rw [besideComp, ← u.dart_inr, Equiv.symm_apply_apply]; rfl

@[simp] theorem besidePar_inl (c : X.1.Crossing) (i : ZMod 4) :
    besidePar u F Z (u.crossing (.inl c), i) = F.par (c, i) := by
  rw [besidePar, ← u.dart_inl, Equiv.symm_apply_apply]; rfl

@[simp] theorem besidePar_inr (c : Y.1.Crossing) (i : ZMod 4) :
    besidePar u F Z (u.crossing (.inr c), i) = Z.par (c, i) := by
  rw [besidePar, ← u.dart_inr, Equiv.symm_apply_apply]; rfl

variable (h : F.diagram.Apart Z.diagram)

/-- The components without crossings of a union. -/
def besideLoopEquiv :
    {i : Fin F.n // ∀ θ, F.diagram i θ ∉ F.diagram.crossings} ⊕
        {i : Fin Z.n // ∀ θ, Z.diagram i θ ∉ Z.diagram.crossings} ≃
      {i : Fin (F.n + Z.n) //
        ∀ θ, F.diagram.beside Z.diagram h i θ ∉ (F.diagram.beside Z.diagram h).crossings} :=
  Equiv.ofBijective
    (Sum.elim
      (fun i => ⟨Fin.castAdd Z.n i.1, fun θ => mt (PlaneDiagram.mem_crossings_beside_castAdd _ θ).1
        (i.2 θ)⟩)
      (fun j => ⟨Fin.natAdd F.n j.1, fun θ => mt (PlaneDiagram.mem_crossings_beside_natAdd _ θ).1
        (j.2 θ)⟩))
    ⟨by
      rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) e <;> simp [Fin.ext_iff] at e ⊢ <;> omega,
    by
      rintro ⟨k, hk⟩
      revert hk
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> intro hk
      · exact ⟨.inl ⟨i, fun θ => mt (PlaneDiagram.mem_crossings_beside_castAdd i θ).2 (hk θ)⟩, rfl⟩
      · exact ⟨.inr ⟨j, fun θ => mt (PlaneDiagram.mem_crossings_beside_natAdd j θ).2 (hk θ)⟩, rfl⟩⟩

/-- The code of a union is read off the union of the diagrams. -/
theorem isMarking_beside :
    W.1.IsMarking W.2 (F.diagram.beside Z.diagram h) (besideComp u F Z) (besidePar u F Z) := by
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6, -⟩ := F.isMarking
  obtain ⟨hZ1, hZ2, hZ3, hZ4, hZ5, hZ6, -⟩ := Z.isMarking
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨w, i⟩
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective w
    · simpa [PD.opp] using hF1 (c, i)
    · simpa [PD.opp] using hZ1 (c, i)
  · intro w
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective w
    · simpa [sameParam_castAdd_iff] using hF2 c
    · simpa [sameParam_natAdd_iff] using hZ2 c
  · intro w
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective w
    · simpa [PD.oddOver, u.isOver_inl] using hF3 c
    · simpa [PD.oddOver, u.isOver_inr] using hZ3 c
  · intro w
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective w
    · simpa [u.out_inl] using hF4 c
    · simpa [u.out_inr] using hZ4 c
  · rintro w -
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective w
    · simpa [PlaneDiagram.crossings_beside] using Or.inl (hF5.mapsTo (Set.mem_univ c))
    · simpa [PlaneDiagram.crossings_beside] using Or.inr (hZ5.mapsTo (Set.mem_univ c))
  · rintro w - w' -
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective w <;>
      obtain ⟨c' | c', rfl⟩ := u.crossing.surjective w' <;> intro e <;>
        simp only [besideComp_inl, besideComp_inr, besidePar_inl, besidePar_inr,
          PlaneDiagram.beside_castAdd, PlaneDiagram.beside_natAdd] at e
    · rw [hF5.injOn (Set.mem_univ c) (Set.mem_univ c') e]
    · exact absurd e (h _ _ _ _)
    · exact absurd e.symm (h _ _ _ _)
    · rw [hZ5.injOn (Set.mem_univ c) (Set.mem_univ c') e]
  · intro p hp
    rw [PlaneDiagram.crossings_beside] at hp
    rcases hp with hp | hp
    · obtain ⟨c, -, rfl⟩ := hF5.surjOn hp
      exact ⟨u.crossing (.inl c), Set.mem_univ _, by simp⟩
    · obtain ⟨c, -, rfl⟩ := hZ5.surjOn hp
      exact ⟨u.crossing (.inr c), Set.mem_univ _, by simp⟩
  · rintro ⟨w, i⟩
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective w <;> intro ho
    · rw [u.out_inl] at ho
      obtain ⟨δ, hδ, hs, hfree⟩ := hF6 (c, i) ho
      refine ⟨δ, hδ, ?_, fun θ hθ => ?_⟩
      · simpa [u.edge_inl, sameParam_castAdd_iff] using hs
      · rw [besideComp_inl, besidePar_inl]
        exact mt (PlaneDiagram.mem_crossings_beside_castAdd _ _).1 (hfree θ hθ)
    · rw [u.out_inr] at ho
      obtain ⟨δ, hδ, hs, hfree⟩ := hZ6 (c, i) ho
      refine ⟨δ, hδ, ?_, fun θ hθ => ?_⟩
      · simpa [u.edge_inr, sameParam_natAdd_iff] using hs
      · rw [besideComp_inr, besidePar_inr]
        exact mt (PlaneDiagram.mem_crossings_beside_natAdd _ _).1 (hfree θ hθ)
  · simpa using Nat.card_congr
      ((u.loop.symm.trans (F.loop.sumCongr Z.loop)).trans (besideLoopEquiv F Z h))

/-- The frame of a union of codes on the union of two frames whose diagrams do not meet. -/
@[simps n link diagram comp par]
def beside : Frame W where
  n := F.n + Z.n
  link := F.link.append Z.link (disjoint_of_apart h)
  diagram := F.diagram.beside Z.diagram h
  isProjectionOf := PlaneDiagram.isProjectionOf_beside F.isProjectionOf Z.isProjectionOf _
  comp := besideComp u F Z
  par := besidePar u F Z
  isMarking := isMarking_beside u F Z h
  loop := (u.loop.symm.trans (F.loop.sumCongr Z.loop)).trans (besideLoopEquiv F Z h)

theorem beside_loop_inl (j : Fin X.1.loops) :
    ((F.beside u Z h).loop (u.loop (.inl j))).1 = Fin.castAdd Z.n (F.loop j).1 := by
  change (besideLoopEquiv F Z h (Sum.map F.loop Z.loop (u.loop.symm (u.loop _)))).1 = _
  rw [Equiv.symm_apply_apply]; rfl

theorem beside_loop_inr (j : Fin Y.1.loops) :
    ((F.beside u Z h).loop (u.loop (.inr j))).1 = Fin.natAdd F.n (Z.loop j).1 := by
  change (besideLoopEquiv F Z h (Sum.map F.loop Z.loop (u.loop.symm (u.loop _)))).1 = _
  rw [Equiv.symm_apply_apply]; rfl

end Frame

end Knot

end
