/-
The weighted cube of a weighted signed Gauss code.
-/
import Canon.Lemmas.Khovanov.WeightedMoveEquiv
import Canon.Lemmas.Khovanov.PlanarWeightedCube
import Canon.Lemmas.Khovanov.WeightTransport
import Canon.Lemmas.Reidemeister.Weighted.Moves

/-!
# The weighted cube of a weighted code

The weights of a weighted code give weights to the arcs of its diagram code, up to the numbering
of the components without crossings.  The code is bounded when every circle of every state has
weight `-1`, `0` or `1`; then the cube of the diagram is a weighted Lee cube, and two bounded
codes are related by `Reidemeister.WeightedCode.HomologyEquiv` when their annular homologies are
equivalent compatibly with the gradings and the operators.  This is symmetric and transitive
among bounded codes, and it is reflexive by the relabelling of the components without crossings.

## Main definitions and results

* `Reidemeister.WeightedCode.IsEdgeWeight`, `Reidemeister.WeightedCode.IsBounded`.
* `Reidemeister.WeightedCode.HomologyEquiv` with `refl`, `symm`, `trans`.
* `Reidemeister.WeightedCode.IsRenaming`: renamings of arcs and crossings.
-/

namespace Reidemeister

namespace WeightedCode

open KhovanovB KhovanovB.CircleWeight KhovanovB.WeightedCube Cancellation Diagram

/-- The code of a weighted code is planar. -/
instance {A : Type*} (W : WeightedCode A) : W.code.Planar := W.planar

/-- The weights `w` on the arcs of the diagram are those of the weighted code: the arc that
leaves a passage has its weight, and the components without crossings have the weights recorded
for them, in some numbering. -/
def IsEdgeWeight (W : WeightedCode ℤ) (w : W.code.toPD.Edge → ℤ) : Prop :=
  (∀ q, w (W.code.toPD.edgeOf (W.code.outDart q)) = W.weight q) ∧
    (Finset.univ.val.map fun l : Fin W.code.loops => w (Sum.inr l)) = W.loopWeight

/-- Every circle of every state has weight `-1`, `0` or `1`. -/
def IsBounded (W : WeightedCode ℤ) : Prop :=
  ∀ w, W.IsEdgeWeight w → ∀ s C, |circleWeight (W.code.toPD.circleOf s) w C| ≤ 1

/-- The number of negative crossings. -/
def negCount (W : WeightedCode ℤ) : ℤ :=
  (Finset.univ.filter fun c => W.code.sgn c = false).card

/-- The number of positive crossings. -/
def posCount (W : WeightedCode ℤ) : ℤ :=
  (Finset.univ.filter fun c => W.code.sgn c = true).card

/-- Two weighted codes have equivalent annular homologies over `R`, compatibly with the
homological, quantum and annular gradings and with the operators `f`, `e` and `v₋₂`. -/
def HomologyEquiv (R : Type*) [CommRing R] (W W' : WeightedCode ℤ) : Prop :=
  ∀ w w', W.IsEdgeWeight w → W'.IsEdgeWeight w' →
    PlanarEquiv R W.code.toPD w (-W.negCount) (W.posCount - 2 * W.negCount)
      W'.code.toPD w' (-W'.negCount) (W'.posCount - 2 * W'.negCount)

variable {R : Type*} [CommRing R] {W W' W'' : WeightedCode ℤ}

/-- With weights that bound the circles the cube is a weighted Lee cube. -/
theorem IsBounded.isLeeCube (hW : W.IsBounded) {w : W.code.toPD.Edge → ℤ}
    (hw : W.IsEdgeWeight w) :
    IsLeeCube W.code.toPD.circleOf w (fun c => W.code.toPD.edgeOf (c, 0))
      (fun c => W.code.toPD.edgeOf (c, 2)) LeeCube.leeMul LeeCube.leeComul
      (planarLeeCube W.code.toPD) :=
  isLeeCube_planar _ w (hW w hw)

/-- Weights on the arcs exist. -/
theorem exists_isEdgeWeight (W : WeightedCode ℤ) : ∃ w, W.IsEdgeWeight w := by
  let G := W.code
  let v : Fin W.n × ZMod 4 → ℤ := fun d =>
    if G.dartOut d then W.weight (GaussCode.dartPassage d)
    else W.weight (G.nxt.symm (GaussCode.dartPassage d))
  have hv : ∀ d, v (G.edge d) = v d := by
    intro d
    cases hd : G.dartOut d
    · rw [← G.inDart_dartPassage d hd, GaussCode.edge_inDart]
      simp [v]
    · rw [← G.outDart_dartPassage d hd, GaussCode.edge_outDart]
      simp [v]
  have hlen : W.loopWeight.toList.length = G.loops := by
    rw [Multiset.length_toList, W.card_loopWeight]
  refine ⟨Sum.elim (Quotient.lift v fun a b hab => ?_)
    fun l => W.loopWeight.toList[l.1]'(hlen ▸ l.2), fun q => ?_, ?_⟩
  · rcases (G.toPD.edgeSetoid_iff a b).1 hab with rfl | rfl
    · rfl
    · exact (hv a).symm
  · show v (G.outDart q) = _
    simp [v]
  · show (Finset.univ.val.map fun l : Fin G.loops => W.loopWeight.toList[l.1]) = _
    conv_rhs => rw [← Multiset.coe_toList W.loopWeight]
    rw [Fin.univ_val_map]
    congr 1
    exact List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simp

/-- Functions on the arcs that agree on the arcs out of the passages agree on every arc between
crossings. -/
theorem eq_of_eq_outDart {f g : W.code.toPD.Edge → ℤ}
    (h : ∀ q, f (W.code.toPD.edgeOf (W.code.outDart q)) =
      g (W.code.toPD.edgeOf (W.code.outDart q))) (d : W.code.toPD.Dart) :
    f (W.code.toPD.edgeOf d) = g (W.code.toPD.edgeOf d) := by
  cases hd : W.code.dartOut d
  · have e : W.code.toPD.edgeOf (W.code.edge d) = W.code.toPD.edgeOf d :=
      congrArg Sum.inl (Quotient.sound (Or.inr (W.code.edge_edge d).symm))
    rw [← e, ← W.code.outDart_dartPassage (W.code.edge d)
      (by rw [GaussCode.dartOut_edge, hd]; rfl), h]
  · rw [← W.code.outDart_dartPassage d hd, h]

/-- The weights on the arcs between crossings are determined. -/
theorem IsEdgeWeight.apply_inl {w w' : W.code.toPD.Edge → ℤ} (hw : W.IsEdgeWeight w)
    (hw' : W.IsEdgeWeight w') (d : W.code.toPD.Dart) :
    w (W.code.toPD.edgeOf d) = w' (W.code.toPD.edgeOf d) :=
  eq_of_eq_outDart (fun q => (hw.1 q).trans (hw'.1 q).symm) d

/-- Two numberings of the same multiset of weights differ by a permutation. -/
theorem exists_perm_of_map_eq {α : Type*} [Fintype α] [DecidableEq α] {f g : α → ℤ}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm α, ∀ a, g (σ a) = f a := by
  classical
  have hc : ∀ (k : α → ℤ) c, Fintype.card {a // k a = c} = (Finset.univ.val.map k).count c := by
    intro k c
    rw [Multiset.count_map, Fintype.card_subtype]
    simp only [Finset.card_def, Finset.filter_val, eq_comm]
  have he : ∀ c, Fintype.card {a // f a = c} = Fintype.card {a // g a = c} := fun c => by
    rw [hc, hc, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (he c),
    fun a => Equiv.ofFiberEquiv_map _ a⟩

/-- `W` is `W'` with crossings and arcs renamed: a bijection `π` of the crossings keeps the
numbers of signs, and for any weights on the arcs of the two codes a map of the arcs respects
circles and marked points and keeps the weights of circles. -/
structure IsRenaming (W W' : WeightedCode ℤ) (π : Fin W'.n ≃ Fin W.n) : Prop where
  negCount_eq : W.negCount = W'.negCount
  posCount_eq : W.posCount = W'.posCount
  exists_edgeMap : ∀ w w', W.IsEdgeWeight w → W'.IsEdgeWeight w' →
    ∃ ξ : W'.code.toPD.Edge → W.code.toPD.Edge, Function.Surjective ξ ∧
      (∀ s z₁ z₂, W'.code.toPD.circleOf s z₁ = W'.code.toPD.circleOf s z₂ ↔
        W.code.toPD.circleOf (CubeRelabel.relabelState π s) (ξ z₁) =
          W.code.toPD.circleOf (CubeRelabel.relabelState π s) (ξ z₂)) ∧
      (∀ s c, let C := W.code.toPD.circleOf (CubeRelabel.relabelState π s)
        (C (W.code.toPD.edgeOf (π c, 0)) = C (ξ (W'.code.toPD.edgeOf (c, 0))) ∧
          C (W.code.toPD.edgeOf (π c, 2)) = C (ξ (W'.code.toPD.edgeOf (c, 2)))) ∨
        (C (W.code.toPD.edgeOf (π c, 0)) = C (ξ (W'.code.toPD.edgeOf (c, 2))) ∧
          C (W.code.toPD.edgeOf (π c, 2)) = C (ξ (W'.code.toPD.edgeOf (c, 0))))) ∧
      ∀ s z, circleWeight (W.code.toPD.circleOf (CubeRelabel.relabelState π s)) w
          (W.code.toPD.circleOf (CubeRelabel.relabelState π s) (ξ z)) =
        circleWeight (W'.code.toPD.circleOf s) w' (W'.code.toPD.circleOf s z)

/-- A renamed code is bounded exactly when the code is. -/
theorem IsRenaming.isBounded_iff {π : Fin W'.n ≃ Fin W.n} (h : IsRenaming W W' π) :
    W.IsBounded ↔ W'.IsBounded := by
  constructor
  · intro hW w' hw' s C
    obtain ⟨w, hw⟩ := exists_isEdgeWeight W
    obtain ⟨ξ, -, -, -, hcw⟩ := h.exists_edgeMap w w' hw hw'
    obtain ⟨z, rfl⟩ := W'.code.toPD.circleOf_surjective s C
    rw [← hcw]
    exact hW w hw _ _
  · intro hW' w hw s C
    obtain ⟨w', hw'⟩ := exists_isEdgeWeight W'
    obtain ⟨ξ, hξ, -, -, hcw⟩ := h.exists_edgeMap w w' hw hw'
    obtain ⟨s, rfl⟩ := (CubeRelabel.relabelState π).surjective s
    obtain ⟨z, rfl⟩ := W.code.toPD.circleOf_surjective _ C
    obtain ⟨z, rfl⟩ := hξ z
    rw [hcw]
    exact hW' w' hw' _ _

/-- **Renaming crossings and arcs** gives equivalent homologies. -/
theorem IsRenaming.homologyEquiv {π : Fin W'.n ≃ Fin W.n} (h : IsRenaming W W' π)
    (hW : W.IsBounded) (hW' : W'.IsBounded) : HomologyEquiv R W W' := by
  intro w w' hw hw'
  obtain ⟨ξ, hξ, hker, hpq, hcw⟩ := h.exists_edgeMap w w' hw hw'
  rw [h.negCount_eq, h.posCount_eq]
  exact planarEquiv_of_relabel (hW' w' hw') (hW w hw) π ξ hξ hker hpq hcw _ _

/-- Renumbering the components without crossings respects circles. -/
theorem circleOf_permLoops (D : PD) (σ : Equiv.Perm (Fin D.loops)) (s : D.State)
    (z₁ z₂ : D.Edge) :
    D.circleOf s z₁ = D.circleOf s z₂ ↔
      D.circleOf s (Sum.map id σ z₁) = D.circleOf s (Sum.map id σ z₂) := by
  rcases z₁ with a | i <;> rcases z₂ with b | j
  · rfl
  · induction a using Quotient.inductionOn with | h d => ?_
    exact iff_of_false (D.dartCircle_ne_loopCircle s d j) (D.dartCircle_ne_loopCircle s d (σ j))
  · induction b using Quotient.inductionOn with | h d => ?_
    exact iff_of_false (D.dartCircle_ne_loopCircle s d i).symm
      (D.dartCircle_ne_loopCircle s d (σ i)).symm
  · exact ((D.loopCircle_injective s).eq_iff.trans σ.injective.eq_iff.symm).trans
      (D.loopCircle_injective s).eq_iff.symm

/-- The weight of a circle after a renaming of the points. -/
theorem circleWeight_equiv {X X' A B : Type*} [Fintype X] [Fintype X'] [DecidableEq A]
    [DecidableEq B] (ξ : X ≃ X') (f : X → A) (f' : X' → B) (w' : X' → ℤ)
    (h : ∀ x y, f x = f y ↔ f' (ξ x) = f' (ξ y)) (z : X) :
    circleWeight f' w' (f' (ξ z)) = circleWeight f (w' ∘ ξ) (f z) := by
  unfold circleWeight
  rw [← ξ.sum_comp]
  exact Finset.sum_congr rfl fun x _ => if_congr (h x z).symm rfl rfl

/-- Weights that differ on arcs between crossings by weights that vanish on every circle give
circles the same weights, after renumbering the components without crossings. -/
theorem exists_loops_renumbering (D : PD) {w w' δ : D.Edge → ℤ}
    (hδ : ∀ s C, circleWeight (D.circleOf s) δ C = 0) (hδl : ∀ l, δ (Sum.inr l) = 0)
    (hd : ∀ d, w (D.edgeOf d) = w' (D.edgeOf d) + δ (D.edgeOf d))
    (hl : (Finset.univ.val.map fun l : Fin D.loops => w' (Sum.inr l)) =
      Finset.univ.val.map fun l : Fin D.loops => w (Sum.inr l)) :
    ∃ ξ : D.Edge ≃ D.Edge, (∀ d, ξ (D.edgeOf d) = D.edgeOf d) ∧
      (∀ s z₁ z₂, D.circleOf s z₁ = D.circleOf s z₂ ↔
        D.circleOf s (ξ z₁) = D.circleOf s (ξ z₂)) ∧
      ∀ s z, circleWeight (D.circleOf s) w (D.circleOf s (ξ z)) =
        circleWeight (D.circleOf s) w' (D.circleOf s z) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq hl
  let ξ : D.Edge ≃ D.Edge := Equiv.sumCongr (Equiv.refl _) σ
  have hker : ∀ s z₁ z₂, D.circleOf s z₁ = D.circleOf s z₂ ↔
      D.circleOf s (ξ z₁) = D.circleOf s (ξ z₂) := fun s z₁ z₂ =>
    circleOf_permLoops D σ s z₁ z₂
  refine ⟨ξ, fun d => rfl, hker, fun s z => ?_⟩
  rw [circleWeight_equiv ξ _ _ w (hker s) z]
  have h0 := hδ s (D.circleOf s z)
  have hsum : w ∘ ξ = fun x => w' x + δ x := by
    funext x
    rcases x with a | l
    · induction a using Quotient.inductionOn with | h d => ?_
      exact hd d
    · show w (Sum.inr (σ l)) = _
      rw [hσ l, hδl, add_zero]
  rw [hsum]
  unfold circleWeight at h0 ⊢
  simp only [ite_add_zero, Finset.sum_add_distrib, h0, add_zero]

/-- A bounded code is equivalent to itself, whatever the numberings. -/
theorem HomologyEquiv.refl (hW : W.IsBounded) : HomologyEquiv R W W := by
  refine IsRenaming.homologyEquiv (π := Equiv.refl _) ⟨rfl, rfl, fun w w' hw hw' => ?_⟩ hW hW
  obtain ⟨ξ, hξd, hker, hcw⟩ := exists_loops_renumbering W.code.toPD (δ := fun _ => 0)
    (fun s C => by simp [circleWeight]) (fun _ => rfl)
    (fun d => (hw.apply_inl hw' d).trans (add_zero _).symm) (hw'.2.trans hw.2.symm)
  refine ⟨ξ, ξ.surjective, hker, fun s c => Or.inl ?_, hcw⟩
  simp only [hξd]
  exact ⟨rfl, rfl⟩

/-- The relation is symmetric among bounded codes. -/
theorem HomologyEquiv.symm (hW : W.IsBounded) (hW' : W'.IsBounded)
    (h : HomologyEquiv R W W') : HomologyEquiv R W' W := fun w' w hw' hw =>
  (h w w' hw hw').symm (respectsHomology_weightOps R (hW.isLeeCube hw))
    (respectsHomology_weightOps R (hW'.isLeeCube hw'))

/-- The relation is transitive. -/
theorem HomologyEquiv.trans (h : HomologyEquiv R W W') (h' : HomologyEquiv R W' W'') :
    HomologyEquiv R W W'' := fun w w'' hw hw'' => by
  obtain ⟨w', hw'⟩ := exists_isEdgeWeight W'
  exact (h w w' hw hw').trans (h' w' w'' hw' hw'')

end WeightedCode

end Reidemeister
