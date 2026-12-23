/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarTransfer
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Collar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Weight

/-!
# The collar of the disc of the triangles at a vertex makes a sum over a cone

## Main results

* `FurtherTheorems.GraphHQFT.Region.Star.collarKernel_collar`: what the collar makes of a functional.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT FieldTheoryResults.DeltaSurface
  FieldTheoryResults.RimSystem
open FieldTheoryResults.Orbifold (freshPosition oldPosition)
open _root_.StateSum (assignSum)

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Reading

open Region.Star (sidePosition)

theorem sidePosition_eq : ∀ l j, sidePosition l j = ![![2, 3], ![0, 3], ![0, 1]] l j := by
  decide

theorem oldPosition_eq : ∀ after l,
    oldPosition after l = bif after then ![0, 1, 2] l else ![1, 2, 3] l := by
  decide

theorem freshPosition_eq : ∀ after l,
    freshPosition after l = bif after then ![1, 2, 3] l else ![0, 1, 2] l := by
  decide

variable (l : Fin 3) (after : Bool)

/-- Whether the vertex is the lower end of the edges opposite a corner. -/
def isLowerEnd (j : Fin 2) : Bool :=
  ![(isLower l).1, (isLower l).2] j

/-- The weight of the tetrahedron over a triangle, by its edges and faces. -/
theorem tetWeight_eq {J k : Type*} {E : Fin 4 → Fin 4 → J} (hE : ∀ a b, E a b = E b a)
    (g : _root_.StateSum.TetWeights k J ℕ) (S : Fin 4 → ℕ) :
    g (E 0 1) (E 0 2) (E 1 2) (E 2 3) (E 1 3) (E 0 3) (S 0) (S 1) (S 2) (S 3) =
      coneWeight g l after (E (oldPosition after l) (freshPosition after l))
        (E (sidePosition l 0) (sidePosition l 1)) (E (oldPosition after l) (sidePosition l 1))
        (E (oldPosition after l) (sidePosition l 0)) (E (freshPosition after l) (sidePosition l 1))
        (E (freshPosition after l) (sidePosition l 0)) (S (sidePosition l 0))
        (S (sidePosition l 1)) (S (freshPosition after l)) (S (oldPosition after l)) := by
  simp only [sidePosition_eq, oldPosition_eq, freshPosition_eq]
  have h₁ := hE 1 0
  have h₂ := hE 2 0
  have h₃ := hE 2 1
  have h₄ := hE 3 0
  have h₅ := hE 3 1
  have h₆ := hE 3 2
  fin_cases l <;> cases after <;> simp [coneWeight, h₁, h₂, h₃, h₄, h₅, h₆]

/-- The degree of the new copy of an edge at the vertex. -/
theorem spokeDegree_eq {G : Type*} [Group G] {D : Fin 4 → Fin 4 → G} (hD : ∀ a b, D a b = D b a)
    (hD' : ∀ a b c, a < b → b < c → D a c = D b c * D a b) (j : Fin 2) :
    D (freshPosition after l) (sidePosition l j.rev) = spokeDegree (isLowerEnd l j) after
      (D (oldPosition after l) (freshPosition after l))
      (D (oldPosition after l) (sidePosition l j.rev)) := by
  simp only [sidePosition_eq, oldPosition_eq, freshPosition_eq]
  have h₁ := hD 1 0
  have h₂ := hD 2 0
  have h₃ := hD 2 1
  have h₄ := hD 3 0
  have h₅ := hD 3 1
  have h₆ := hD 3 2
  have k₁ := hD' 0 1 2 (by decide) (by decide)
  have k₂ := hD' 0 1 3 (by decide) (by decide)
  have k₄ := hD' 1 2 3 (by decide) (by decide)
  fin_cases l <;> cases after <;> fin_cases j <;>
    simp [spokeDegree, isLowerEnd, isLower, h₁, h₂, h₃, h₄, h₅, h₆, k₁, k₂, k₄,
      mul_assoc]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {E : Fin 4 → Fin 4 → R.Label} (hE : ∀ a b, E a b = E b a)

include hE

/-- The rank of a face over an edge at the vertex. -/
theorem spokeRank_eq (j : Fin 2) :
    R.rank (E ((sidePosition l j).succAbove 1) ((sidePosition l j).succAbove 2))
        (E ((sidePosition l j).succAbove 0) ((sidePosition l j).succAbove 2))
        (E ((sidePosition l j).succAbove 0) ((sidePosition l j).succAbove 1)) =
      spokeRank R (isLowerEnd l j) after (E (oldPosition after l) (freshPosition after l))
        (E (oldPosition after l) (sidePosition l j.rev))
        (E (freshPosition after l) (sidePosition l j.rev)) := by
  simp only [sidePosition_eq, oldPosition_eq, freshPosition_eq]
  have h₁ := hE 1 0
  have h₂ := hE 2 0
  have h₃ := hE 2 1
  have h₄ := hE 3 0
  have h₅ := hE 3 1
  have h₆ := hE 3 2
  fin_cases l <;> cases after <;> fin_cases j <;>
    simp [spokeRank, isLowerEnd, isLower, Fin.succAbove, h₁, h₂, h₃, h₄, h₅, h₆]

/-- The rank of the new copy of a triangle. -/
theorem cornerRank_eq :
    R.rank (E ((oldPosition after l).succAbove 1) ((oldPosition after l).succAbove 2))
        (E ((oldPosition after l).succAbove 0) ((oldPosition after l).succAbove 2))
        (E ((oldPosition after l).succAbove 0) ((oldPosition after l).succAbove 1)) =
      cornerRank R l (E (sidePosition l 0) (sidePosition l 1))
        (E (freshPosition after l) (sidePosition l 1))
        (E (freshPosition after l) (sidePosition l 0)) := by
  simp only [sidePosition_eq, oldPosition_eq, freshPosition_eq]
  have h₁ := hE 1 0
  have h₂ := hE 2 0
  have h₃ := hE 2 1
  have h₄ := hE 3 0
  have h₅ := hE 3 1
  fin_cases l <;> cases after <;> simp [cornerRank, Fin.succAbove, h₁, h₂, h₃, h₄, h₅]

end Reading

section Split

variable {A B J M : Type*} [AddCommMonoid M] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A sum over the values at an extra point and the others. -/
theorem sum_piFinset_option [DecidableEq (Option A)] (S : Option A → Finset J)
    (F : (Option A → J) → M) :
    ∑ f ∈ Fintype.piFinset S, F f = ∑ e ∈ S none, ∑ m ∈ Fintype.piFinset fun a => S (some a),
      F fun o => o.elim e m := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun f _ => (f none, fun a => f (some a))) (fun p _ o => o.elim p.1 p.2)
    (fun f hf => ?_) (fun p hp => ?_) (fun f _ => funext fun o => ?_) (fun _ _ => rfl) fun f _ => ?_
  · exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.1 hf none,
      Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.1 hf (some a)⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    exact Fintype.mem_piFinset.2 fun o => o.casesOn h₁ (Fintype.mem_piFinset.1 h₂)
  · cases o <;> rfl
  · exact congrArg F (funext fun o => by cases o <;> rfl)

/-- A sum over the values at points of two kinds. -/
theorem sum_piFinset_sum [DecidableEq (A ⊕ B)] (S : A ⊕ B → Finset J) (F : (A ⊕ B → J) → M) :
    ∑ f ∈ Fintype.piFinset S, F f = ∑ m ∈ Fintype.piFinset fun a => S (.inl a),
      ∑ n ∈ Fintype.piFinset fun b => S (.inr b), F (Sum.elim m n) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun f _ => (fun a => f (.inl a), fun b => f (.inr b)))
    (fun p _ => Sum.elim p.1 p.2) (fun f hf => ?_) (fun p hp => ?_) (fun f _ => funext fun o => ?_)
    (fun _ _ => rfl) fun f _ => ?_
  · exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.1 hf _,
      Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.1 hf _⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    exact Fintype.mem_piFinset.2 fun o =>
      o.casesOn (Fintype.mem_piFinset.1 h₁) (Fintype.mem_piFinset.1 h₂)
  · cases o <;> rfl
  · exact congrArg F (funext fun o => by cases o <;> rfl)

end Split

namespace Region.Star

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {w : P.around.W} {l : Fin 3}
  {ι α β : Type} (K : P.Star w l ι α β) [Fintype ι] {n : ℕ} {e : Fin n ≃ P.Index}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern (fun i => P.rimFace (e i)) positive mate)
  {sgn : ι → Bool} (hs : ∀ i j, sgn (K.across h i j) = !sgn i) (after : Bool)

theorem predAbove_position : ∀ (after : Bool) (l : Fin 3) (j : Fin 2),
    l.predAbove (oldPosition after l) = l ∧ l.predAbove (sidePosition l j) = l.succAbove j ∧
      ∀ r, (r = l ∨ r = l.succAbove j.rev ↔ r ≠ l.succAbove j) ∧
        (r = l.succAbove 0 ∨ r = l.succAbove 1 ↔ r ≠ l) := by
  decide

theorem map_edgeMiddle_old_side (l : Fin 3) (after : Bool) (j : Fin 2) :
    stdSimplex.map l.predAbove (edgeMiddle (oldPosition after l) (sidePosition l j.rev)) =
      sideMiddlePoint (l.succAbove j) := by
  obtain ⟨h₁, -, h₃⟩ := predAbove_position after l j
  rw [map_edgeMiddle, h₁, (predAbove_position after l j.rev).2.1]
  refine stdSimplex.ext (funext fun r => (edgeMiddle_apply (Fin.succAbove_ne l _).symm r).trans ?_)
  rw [sideMiddlePoint_apply, one_div, ite_congr (propext (h₃ r).1) (fun _ => rfl) fun _ => rfl,
    ite_not]

theorem map_edgeMiddle_side_side (l : Fin 3) :
    stdSimplex.map l.predAbove (edgeMiddle (sidePosition l 0) (sidePosition l 1)) =
      sideMiddlePoint l := by
  obtain ⟨-, h₂, h₃⟩ := predAbove_position false l 0
  rw [map_edgeMiddle, h₂, (predAbove_position false l 1).2.1]
  refine stdSimplex.ext (funext fun r => (edgeMiddle_apply
    ((Fin.succAbove_right_injective (p := l)).ne zero_ne_one) r).trans ?_)
  rw [sideMiddlePoint_apply, one_div, ite_congr (propext (h₃ r).2) (fun _ => rfl) fun _ => rfl,
    ite_not]

theorem map_faceMiddle_fresh (l : Fin 3) (after : Bool) :
    stdSimplex.map l.predAbove (faceMiddle (freshPosition after l)) = stdSimplex.barycenter := by
  rw [faceMiddle, stdSimplex.map_comp_apply, show l.predAbove ∘ (freshPosition after l).succAbove =
    id from funext (FieldTheoryResults.Orbifold.position_spec after l).2.2.2.1, stdSimplex.map_id_apply]

section Values

variable [Nonempty ι] {J : Type*} (c : Option (α ⊕ β) → J) (χ : K.disc → J)

/-- The labels of the collar: new ones, and those of the disc on the inner end. -/
def labels : (K.pattern h hs).Space → J :=
  extend (K.newEdge h hs after) c fun z => χ z.1.1

theorem labels_of_height {p : (K.pattern h hs).Space} (hp : p.1.2 = 0) :
    K.labels h hs after c χ p = χ p.1.1 :=
  extend_apply' _ _ _ fun ha => ((K.mem_edgeCentres_and_iff h hs after p).2 ha).2 hp

theorem labels_old_side (i : ι) (j : Fin 2) : K.labels h hs after c χ
    ((K.collar h hs after).edgeCentre (K.tet h hs after i) (oldPosition after l)
      (sidePosition l j.rev)) = χ (K.discTri i (sideMiddlePoint (l.succAbove j))) := by
  obtain ⟨-, hne, hside, -⟩ := sidePosition_spec after l
  rw [labels_of_height, edgeCentre, cell_tet, map_edgeMiddle_old_side]
  rw [edgeCentre, cell_tet]
  exact (edgeMiddle_apply (hside _).2.symm _).trans
    (if_neg (not_or.2 ⟨hne.symm, (hside _).1.symm⟩))

theorem labels_comm (i : ι) (a b : Fin 4) :
    K.labels h hs after c χ ((K.collar h hs after).edgeCentre (K.tet h hs after i) a b) =
      K.labels h hs after c χ ((K.collar h hs after).edgeCentre (K.tet h hs after i) b a) := by
  by_cases hab : a = b
  · rw [hab]
  · rw [edgeCentre_comm _ _ hab]

theorem labels_side_side (i : ι) : K.labels h hs after c χ
    ((K.collar h hs after).edgeCentre (K.tet h hs after i) (sidePosition l 0) (sidePosition l 1)) =
      χ (K.discTri i (sideMiddlePoint l)) := by
  obtain ⟨hlt, -, hside, -⟩ := sidePosition_spec after l
  rw [labels_of_height, edgeCentre, cell_tet, map_edgeMiddle_side_side]
  rw [edgeCentre, cell_tet]
  exact (edgeMiddle_apply hlt.ne _).trans
    (if_neg (not_or.2 ⟨(hside _).1.symm, (hside _).1.symm⟩))

theorem labels_old_fresh (i : ι) : K.labels h hs after c χ
    ((K.collar h hs after).edgeCentre (K.tet h hs after i) (oldPosition after l)
      (freshPosition after l)) = c none := by
  rw [edgeCentre_old_fresh]
  exact (K.injective_newEdge h hs after).extend_apply _ _ _

theorem labels_fresh_side (i : ι) (j : Fin 2) : K.labels h hs after c χ
    ((K.collar h hs after).edgeCentre (K.tet h hs after i) (freshPosition after l)
      (sidePosition l j.rev)) = c (some (K.edge i j)) := by
  rw [edgeCentre_fresh_side]
  exact (K.injective_newEdge h hs after).extend_apply _ _ _

end Values

section States

variable (t : (α ⊕ β) ⊕ ι → ℕ) (s : K.disc → ℕ)

/-- The states of the collar: new ones, and those of the disc on the inner end. -/
def states : (K.pattern h hs).Space → ℕ :=
  extend (K.newFace h hs after) t fun z => s z.1.1

theorem states_side (i : ι) (j : Fin 2) : K.states h hs after t s
    ((K.collar h hs after).faceCentre (K.tet h hs after i) (sidePosition l j)) =
      t (.inl (K.edge i j)) := by
  rw [faceCentre_side]
  exact (K.injective_newFace h hs after).extend_apply _ _ _

theorem states_old (i : ι) : K.states h hs after t s
    ((K.collar h hs after).faceCentre (K.tet h hs after i) (oldPosition after l)) = t (.inr i) :=
  (K.injective_newFace h hs after).extend_apply _ _ (.inr i)

theorem states_fresh (i : ι) : K.states h hs after t s
    ((K.collar h hs after).faceCentre (K.tet h hs after i) (freshPosition after l)) =
      s (K.discTri i stdSimplex.barycenter) := by
  refine (extend_apply' _ _ _ fun ha =>
    ((K.mem_faceCentres_and_iff h hs after _).2 ha).2 ?_).trans ?_
  · rw [faceCentre, cell_tet]
    exact (faceMiddle_eq_zero_iff _ _).2 rfl
  · rw [faceCentre, cell_tet, map_faceMiddle_fresh]

end States

theorem positive_tet (i : ι) : (K.collar h hs after).positive (K.tet h hs after i) =
    (sgn i == (after == (l == 1))) := by
  change (K.pattern h hs).cornerSign _ ((K.pattern h hs).cornerIndex.symm
    ((K.pattern h hs).cornerIndex _)) = _
  rw [Equiv.symm_apply_apply, FieldTheoryResults.PinchCollar.Pattern.cornerSign]
  simp only [pattern, Equiv.symm_apply_apply, FieldTheoryResults.PinchCollar.Pattern.fresh]
  exact (by decide : ∀ (s after : Bool) (l : Fin 3),
    (!(s == decide ((freshPosition after l : ℕ) % 2 = 1))) = (s == (after == (l == 1)))) _ _ _

section Sum

variable [Nonempty ι] {J k : Type*} (c : Option (α ⊕ β) → J) (χ : K.disc → J)
  (t : (α ⊕ β) ⊕ ι → ℕ) (s : K.disc → ℕ)

/-- **The weight of a tetrahedron of the collar.** -/
theorem cellWeight_tet (gp gn : _root_.StateSum.TetWeights k J ℕ) (i : ι) :
    cellWeight (K.collar h hs after) gp gn (K.tet h hs after i) (K.labels h hs after c χ)
        (K.states h hs after t s) =
      coneWeight (if sgn i == (after == (l == 1)) then gp else gn) l after (c none)
        (χ (K.discTri i (sideMiddlePoint l))) (χ (K.discTri i (sideMiddlePoint (l.succAbove 0))))
        (χ (K.discTri i (sideMiddlePoint (l.succAbove 1)))) (c (some (.inl (K.fst i))))
        (c (some (.inr (K.snd i)))) (t (.inl (.inl (K.fst i)))) (t (.inl (.inr (K.snd i))))
        (s (K.discTri i stdSimplex.barycenter)) (t (.inr i)) := by
  rw [cellWeight, positive_tet]
  refine (tetWeight_eq l after (K.labels_comm h hs after c χ i) _ fun a => K.states h hs after t s
    ((K.collar h hs after).faceCentre (K.tet h hs after i) a)).trans ?_
  rw [labels_old_fresh, labels_side_side, states_side, states_side, states_fresh, states_old,
    show K.labels h hs after c χ ((K.collar h hs after).edgeCentre (K.tet h hs after i)
      (oldPosition after l) (sidePosition l 1)) = _ from K.labels_old_side h hs after c χ i 0,
    show K.labels h hs after c χ ((K.collar h hs after).edgeCentre (K.tet h hs after i)
      (oldPosition after l) (sidePosition l 0)) = _ from K.labels_old_side h hs after c χ i 1,
    show K.labels h hs after c χ ((K.collar h hs after).edgeCentre (K.tet h hs after i)
      (freshPosition after l) (sidePosition l 1)) = _ from K.labels_fresh_side h hs after c χ i 0,
    show K.labels h hs after c χ ((K.collar h hs after).edgeCentre (K.tet h hs after i)
      (freshPosition after l) (sidePosition l 0)) = _ from K.labels_fresh_side h hs after c χ i 1]
  rfl

end Sum

section Kernel

variable [Nonempty ι] {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (R : Reps k γ)
  (ρ : PathDegree (K.pattern h hs).Space G)

/-- The degree of the new copy of an edge at the vertex. -/
theorem colourDeg_newEdge (i : ι) (j : Fin 2) :
    colourDeg ρ (K.collar h hs after) (K.newEdge h hs after (some (K.edge i j))) =
      spokeDegree (isLowerEnd l j) after
        (colourDeg ρ (K.collar h hs after) (K.newEdge h hs after none))
        (colourDeg ρ (K.collar h hs after) ((K.collar h hs after).edgeCentre (K.tet h hs after i)
          (oldPosition after l) (sidePosition l j.rev))) := by
  have hT := (K.pattern h hs).isGlued_collarSystem fun _ => after
  rw [← K.edgeCentre_fresh_side, ← K.edgeCentre_old_fresh h hs after i]
  refine spokeDegree_eq l after (D := fun a b => colourDeg ρ (K.collar h hs after)
    ((K.collar h hs after).edgeCentre (K.tet h hs after i) a b)) (fun a b => ?_)
    (fun a b c hab hbc => ?_) j
  · by_cases hab : a = b
    · rw [hab]
    · exact congrArg _ (edgeCentre_comm _ _ hab)
  · simp only [colourDeg_edgeCentre ρ _ hT hab, colourDeg_edgeCentre ρ _ hT hbc,
      colourDeg_edgeCentre ρ _ hT (hab.trans hbc)]
    exact ρ.deg_edge_trans _ _ _ _ _

variable (c : Option (α ⊕ β) → R.Label) (χ : K.disc → R.Label) {ξ : α ⊕ β → R.Label}
  (hξ : ∀ i j, χ (K.discTri i (sideMiddlePoint (l.succAbove j))) = ξ (K.edge i j))

include hξ in
/-- The states of a face over an edge at the vertex. -/
theorem stateSet_side (i : ι) (j : Fin 2) :
    stateSet (K.collar h hs after) (fun a b e => Finset.range (R.rank a b e))
        (K.labels h hs after c χ) (K.newFace h hs after (.inl (K.edge i j))) =
      Finset.range (spokeRank R (isLowerEnd l j) after (c none) (ξ (K.edge i j))
        (c (some (K.edge i j)))) := by
  rw [← faceCentre_side, stateSet_faceCentre]
  refine congrArg Finset.range
    ((spokeRank_eq l after R (K.labels_comm h hs after c χ i) j).trans ?_)
  rw [labels_old_fresh, labels_old_side, labels_fresh_side, hξ]

/-- The states of the new copy of a triangle. -/
theorem stateSet_old (i : ι) :
    stateSet (K.collar h hs after) (fun a b e => Finset.range (R.rank a b e))
        (K.labels h hs after c χ) (K.newFace h hs after (.inr i)) =
      Finset.range (cornerRank R l (χ (K.discTri i (sideMiddlePoint l)))
        (c (some (.inl (K.fst i)))) (c (some (.inr (K.snd i))))) := by
  refine (stateSet_faceCentre _ _ _ (K.tet h hs after i) (oldPosition after l)).trans
    (congrArg Finset.range ((cornerRank_eq l after R (K.labels_comm h hs after c χ i)).trans ?_))
  rw [labels_side_side,
    show K.labels h hs after c χ ((K.collar h hs after).edgeCentre (K.tet h hs after i)
      (freshPosition after l) (sidePosition l 1)) = _ from K.labels_fresh_side h hs after c χ i 0,
    show K.labels h hs after c χ ((K.collar h hs after).edgeCentre (K.tet h hs after i)
      (freshPosition after l) (sidePosition l 0)) = _ from K.labels_fresh_side h hs after c χ i 1]
  rfl

variable [Fintype α] [Fintype β] (s : K.disc → ℕ)

open scoped Classical in
/-- The weights of the new edges. -/
theorem prod_newEdge {M : Type*} [CommMonoid M] (d : R.Label → M) :
    ∏ p ∈ (K.collar h hs after).edgeCentres with p ∉ {z | z.1.2 = 0},
        d (K.labels h hs after c χ p) =
      d (c none) * ((∏ a, d (c (some (.inl a)))) * ∏ b, d (c (some (.inr b)))) := by
  have hE : ((K.collar h hs after).edgeCentres.filter fun p => p ∉ {z | z.1.2 = 0}) =
      Finset.univ.image (K.newEdge h hs after) := by
    ext p
    rw [Finset.mem_filter, mem_ofPred_eq, K.mem_edgeCentres_and_iff h hs after]
    simp
  rw [hE, Finset.prod_image (K.injective_newEdge h hs after).injOn, Fintype.prod_option,
    Fintype.prod_sum_type]
  simp only [labels, (K.injective_newEdge h hs after).extend_apply]

open scoped Classical in
include hξ in
/-- The sum over the states of the new faces. -/
theorem assignSum_newFace {M : Type*} [AddCommMonoid M]
    (H : ((K.pattern h hs).Space → ℕ) → M) :
    assignSum (stateSet (K.collar h hs after) (fun a b e => Finset.range (R.rank a b e))
          (K.labels h hs after c χ))
        ((K.collar h hs after).faceCentres.filter fun p => p ∉ {z | z.1.2 = 0})
        (fun z => s z.1.1) H =
      ∑ t ∈ Fintype.piFinset fun a => Finset.range
          (spokeRank R (isLower l).1 after (c none) (ξ (.inl a)) (c (some (.inl a)))),
        ∑ u ∈ Fintype.piFinset fun b => Finset.range
          (spokeRank R (isLower l).2 after (c none) (ξ (.inr b)) (c (some (.inr b)))),
          ∑ r ∈ Fintype.piFinset fun i => Finset.range (cornerRank R l
            (χ (K.discTri i (sideMiddlePoint l))) (c (some (.inl (K.fst i))))
              (c (some (.inr (K.snd i))))),
            H (K.states h hs after (Sum.elim (Sum.elim t u) r) s) := by
  rw [FieldTheoryResults.CouponWeights.assignSum_eq_sum_extend (K.injective_newFace h hs after) (fun p => by
    rw [← K.mem_faceCentres_and_iff h hs after, Finset.mem_filter, mem_ofPred_eq]),
    sum_piFinset_sum, sum_piFinset_sum]
  refine Finset.sum_congr (congrArg Fintype.piFinset (funext fun a => ?_)) fun t _ =>
    Finset.sum_congr (congrArg Fintype.piFinset (funext fun b => ?_)) fun u _ =>
      Finset.sum_congr (congrArg Fintype.piFinset (funext fun i => ?_)) fun r _ => rfl
  · obtain ⟨i, rfl⟩ := K.surjective_fst a
    exact K.stateSet_side h hs after R c χ hξ i 0
  · obtain ⟨i, rfl⟩ := K.surjective_snd b
    exact K.stateSet_side h hs after R c χ hξ i 1
  · exact K.stateSet_old h hs after R c χ i

variable {g : G} (hg : colourDeg ρ (K.collar h hs after) (K.newEdge h hs after none) = g)
  (hdeg : ∀ i j, (ξ (K.edge i j)).1 = colourDeg ρ (K.collar h hs after)
    ((K.collar h hs after).edgeCentre (K.tet h hs after i) (oldPosition after l)
      (sidePosition l j.rev)))
  (F : (α ⊕ β → R.Label) → (ι → ℕ) → k)

open scoped Classical in
include hg hξ hdeg in
/-- **What the collar of the disc makes of a functional** of the labels and states of the new
triangles: the sum over the cone. -/
theorem collarKernel_collar :
    collarKernel (K.collar h hs after) {z | z.1.2 = 0} ρ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
        (fun μ r => F (fun a => μ (K.newEdge h hs after (some a)))
          fun i => r (K.newFace h hs after (.inr i))) (fun z => χ z.1.1) (fun z => s z.1.1) =
      coneSum R l after (fun i => sgn i == (after == (l == 1))) K.fst K.snd g
        (fun i => χ (K.discTri i (sideMiddlePoint l))) (fun a => ξ (.inl a)) (fun b => ξ (.inr b))
        (fun i => s (K.discTri i stdSimplex.barycenter)) fun μ ν r => F (Sum.elim μ ν) r := by
  rw [collarKernel, card_vertexPoints_filter, pow_one, coneSum]
  refine congrArg _ ?_
  rw [FieldTheoryResults.CouponWeights.assignSum_eq_sum_extend (K.injective_newEdge h hs after) (fun p => by
    rw [← K.mem_edgeCentres_and_iff h hs after, Finset.mem_filter, mem_ofPred_eq]),
    sum_piFinset_option, hg]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [sum_piFinset_sum, Finset.mul_sum]
  have he' : e.1 = g := R.mem_labelsOfDegree.1 he
  have hcol : ∀ i j, R.labelsOfDegree (colourDeg ρ (K.collar h hs after)
      (K.newEdge h hs after (some (K.edge i j)))) =
        R.labelsOfDegree (spokeDegree (isLowerEnd l j) after e.1 (ξ (K.edge i j)).1) :=
      fun i j => by
    rw [colourDeg_newEdge, hg, he', hdeg]
  refine Finset.sum_congr (congrArg Fintype.piFinset (funext fun a => ?_)) fun μ _ => ?_
  · obtain ⟨i, rfl⟩ := K.surjective_fst a
    exact hcol i 0
  rw [Finset.mul_sum]
  refine Finset.sum_congr (congrArg Fintype.piFinset (funext fun a => ?_)) fun ν _ => ?_
  · obtain ⟨i, rfl⟩ := K.surjective_snd a
    exact hcol i 1
  let c : Option (α ⊕ β) → R.Label := fun o => o.elim e (Sum.elim μ ν)
  refine (congrArg₂ (· * ·) (K.prod_newEdge h hs after R c χ R.weight)
    (K.assignSum_newFace h hs after R c χ hξ s _)).trans ((mul_assoc _ _ _).trans
      (congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl
        fun u _ => Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·) (congrArg₂ F ?_ ?_) ?_))))
  · exact funext fun a => (K.injective_newEdge h hs after).extend_apply _ _ (some a)
  · exact funext fun i => (K.injective_newFace h hs after).extend_apply _ _ (.inr i)
  · rw [← (K.bijective_tet h hs after).prod_comp]
    refine Finset.prod_congr rfl fun i _ => (K.cellWeight_tet h hs after c χ _ s _ _ i).trans ?_
    rw [hξ, hξ]
    rfl

end Kernel

end Region.Star

end FurtherTheorems.GraphHQFT

end
