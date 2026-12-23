import Canon.Lemmas.Jacobi.FullWheelingLink
import Canon.Lemmas.Jacobi.GaussianParts.OpenClass
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.Jacobi.WheelsPairing.PairSums
import Canon.Lemmas.Jacobi.WheelsPairing.Series
import Canon.Lemmas.Jacobi.WheelsPairing.Values
import Canon.Lemmas.LMO.UnionGraft

/-!
# Eliminating one colour from a pairing

Let a graph consist of a part with legs of the colour `u`, a part with legs of the colour `w` and
a rest with legs at colours that are not joined to `u` by a strut. Its pairing glues the legs of
the first part to each other and to legs of the second part: the first part acts on the second
one by the operator of its gluings to itself.

## Main results

* `Jacobi.GaussianParts.glueThroughStruts_eliminate`: the identity for graphs.
* `Jacobi.GaussianParts.glueWith_ofSpace_mul`: a part without legs is a factor.
* `Jacobi.OpenSpace.component_wheelsElement_mem_wheelsSpan`: the terms of the wheels element.
-/

noncomputable section

namespace Jacobi

open Diagram TangleDiagram

namespace OpenSpace

variable (k : Type*) [CommRing k]

/-- The combinations of the strutless open diagrams with a leg on every component and with `d`
trivalent vertices. -/
def wheelsSpan (d : ℕ) : Submodule k (OpenSpace k) :=
  Submodule.span k {x | ∃ C : TangleDiagram Unit, C.graph.LegsOnVertices ∧
    Fintype.card C.V = d ∧ x = TangleSpace.of k _ C}

variable [Invertible (2 : k)]

/-- The numbers of vertices of strutless diagrams add up in their disjoint union. -/
instance wheelsSpan.gradedMonoid : SetLike.GradedMonoid (wheelsSpan k) where
  one_mem := by
    rw [OpenSpace.one_def]
    exact Submodule.subset_span
      ⟨TangleDiagram.empty Unit, fun l => l.elim, Fintype.card_empty, rfl⟩
  mul_mem := fun i j x y hx hy => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C, hC, hi, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨D, hD, hj, rfl⟩ := hy
        rw [OpenSpace.of_mul_of]
        exact Submodule.subset_span ⟨_, hC.sum hD, Fintype.card_sum.trans (hi ▸ hj ▸ rfl), rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y y' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
      | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x x' _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
    | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

/-- The term of degree `d` of the wheels element is strutless with `d` trivalent vertices. -/
theorem component_wheelsElement_mem_wheelsSpan (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    GradedCompletion.component _ d (wheelsElement k) ∈ wheelsSpan k d := by
  obtain ⟨P, hΩ, -, -, hP⟩ := exists_wheelsElement_eq_exp k
  rw [hΩ]
  refine GradedCompletion.component_exp_mem (𝒮 := wheelsSpan k) P (fun m => ?_) d
  rw [hP]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨wheelDiagram m, fun l => ⟨(l, 0), rfl⟩, Fintype.card_fin m, rfl⟩)

end OpenSpace

namespace GaussianParts

variable {k : Type*} [Field k] [CharZero k] {q : ℕ}

/-- An open diagram placed at a colour is the image of its graph with all legs at that colour. -/
theorem union_of_one (c : Colour q) (C : TangleDiagram Unit) :
    TangleSpace.union k (colourKinds q) c (Or.inl rfl) (TangleSpace.of k _ C) 1 =
      openClass k (fun _ : C.L => c) (C.graph.cls k) := by
  rw [colouredOpenAlgebra.one_def, TangleSpace.union_of_of, of_eq_openClass]
  have hsite : (unionAt c C (TangleDiagram.empty (Colour q))).site =
      Sum.elim (fun _ : C.L => c) (TangleDiagram.empty (Colour q)).site := funext fun l => by
    rcases l with l | l
    · exact (unionAt c C (TangleDiagram.empty (Colour q))).site_eq_of_mem
        (TangleDiagram.mem_unionAt_empty_legs c C (Sum.inl l))
    · exact l.elim
  rw [hsite]
  refine Eq.trans ?_ (mul_one _)
  have h := openClass_union (fun _ : C.L => c) (TangleDiagram.empty (Colour q)).site
    (C.graph.cls k) ((TangleDiagram.empty (Colour q)).graph.cls k)
  rw [Space.union_cls_cls, ← of_eq_openClass] at h
  exact h

variable {LG : Type} [Fintype LG] [DecidableEq LG]

/-- A graph placed beside a fixed graph, with the colour `w` at its legs, and glued through
struts, as a map on the space of all open diagrams. -/
def glueWith (A : Matrix (Colour q) (Colour q) k) (w : Colour q) (col : LG → Colour q)
    (x : Space k LG) : FullOpenSpace k →ₗ[k] Space k Empty :=
  FullOpenSpace.liftSpace
    (fun n => (glueThroughStruts A (Sum.elim (fun _ : Fin n => w) col)).comp
      ((Space.union k).flip x))
    fun n σ y => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      rw [Space.union_relabelLegs_left]
      exact glueThroughStruts_relabelLegs A _ _ _ (by rintro (l | l) <;> rfl) _

omit [CharZero k] in
/-- The value on graphs with named legs. -/
theorem glueWith_ofSpace (A : Matrix (Colour q) (Colour q) k) (w : Colour q)
    (col : LG → Colour q) (x : Space k LG) {L : Type} [Fintype L] [DecidableEq L]
    (y : Space k L) :
    glueWith A w col x (FullOpenSpace.ofSpace k L y) =
      glueThroughStruts A (Sum.elim (fun _ : L => w) col) (Space.union k y x) := by
  rw [FullOpenSpace.ofSpace_eq_ofNamed (Fintype.equivFin L), glueWith,
    FullOpenSpace.liftSpace_ofNamed, LinearMap.comp_apply, LinearMap.flip_apply,
    Space.union_relabelLegs_left]
  exact glueThroughStruts_relabelLegs A _ _ _ (by rintro (l | l) <;> rfl) _

variable {VG : Type} [Fintype VG] [DecidableEq VG] {G : Diagram VG LG}

/-- A part without legs is a factor. -/
theorem glueWith_ofSpace_mul (hG : G.LegsOnVertices) (A : Matrix (Colour q) (Colour q) k)
    (w : Colour q) (col : LG → Colour q) (b : Space k Empty) {V L : Type} [Fintype V]
    [DecidableEq V] [Fintype L] [DecidableEq L] {Y : Diagram V L} (hY : Y.LegsOnVertices) :
    glueWith A w col (G.cls k) (FullOpenSpace.ofSpace k Empty b * FullOpenSpace.cls k Y) =
      b * glueWith A w col (G.cls k) (FullOpenSpace.cls k Y) := by
  induction b using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, add_mul, ha, hb]
  | hsmul r a ha => simp only [map_smul, smul_mul_assoc, ha]
  | hof n K =>
    rw [← Diagram.cls_fin, FullOpenSpace.ofSpace_cls, FullOpenSpace.cls_mul_cls,
      ← FullOpenSpace.ofSpace_cls, ← FullOpenSpace.ofSpace_cls, glueWith_ofSpace,
      glueWith_ofSpace, ← Space.union_cls_cls (R := k) (D := K) (E := Y),
      ← glueThroughStruts_relabelLegs A (Equiv.sumAssoc Empty L LG) _
        (Sum.elim (fun _ : Empty => w) (Sum.elim (fun _ : L => w) col))
        (by rintro ((l | l) | l) <;> rfl), Space.union_assoc,
      Space.union_cls_cls (R := k) (D := Y) (E := G), Space.union_cls_cls,
      glueThroughStruts_sum_of_isEmpty (hY.sum hG),
      Subsingleton.elim (Equiv.equivOfIsEmpty Empty Empty) (Equiv.refl Empty),
      Space.relabelLegs_refl]

variable {LU LW VU VW : Type} [Fintype LU] [DecidableEq LU] [Fintype LW] [DecidableEq LW]
  [Fintype VU] [DecidableEq VU] [Fintype VW] [DecidableEq VW]

/-- **Elimination of the colour `u`** from the pairing of a graph: if the rest has no leg of a
colour joined to `u` by a strut, the part at `u` acts on the part at `w` by the operator of its
gluings to itself. -/
theorem glueThroughStruts_eliminate {A : Matrix (Colour q) (Colour q) k} (hA : A.IsSymm)
    {u w : Colour q} {col : LG → Colour q} (hu : ∀ l, A u (col l) = 0) {D : Diagram VU LU}
    {E : Diagram VW LW} (hD : D.LegsOnVertices) (hE : E.LegsOnVertices) (hG : G.LegsOnVertices) :
    glueThroughStruts A (Sum.elim (fun _ : LU => u) (Sum.elim (fun _ : LW => w) col))
        ((D.sum (E.sum G)).cls k) =
      glueWith A w col (G.cls k)
        (FullOpenSpace.diffOp k (selfGlue (-A u u) (-A u w) (FullOpenSpace.cls k D))
          (FullOpenSpace.cls k E)) := by
  classical
  set cl : LU ⊕ (LW ⊕ LG) → Colour q :=
    Sum.elim (fun _ : LU => u) (Sum.elim (fun _ : LW => w) col) with hcl
  set W := symEntry (-A) cl
  let w₁ : Sym2 (LU ⊕ (LW ⊕ LG)) → k := fun z => if ∀ x ∈ z, x.isLeft then W z else 0
  let w₂ : Sym2 (LU ⊕ (LW ⊕ LG)) → k := fun z => if ∀ x ∈ z, x.isLeft then 0 else W z
  have hW : W = fun z => w₁ z + w₂ z := funext fun z => by
    by_cases h : ∀ x ∈ z, x.isLeft
    · exact ((congrArg₂ (· + ·) (if_pos h) (if_pos h)).trans (add_zero _)).symm
    · exact ((congrArg₂ (· + ·) (if_neg h) (if_neg h)).trans (zero_add _)).symm
  have hA' : (-A).IsSymm := hA.neg
  rw [← pairSum_symEntry, show symEntry (-A) cl = fun z => w₁ z + w₂ z from hW,
    pairSum_two_stage (hD.sum (hE.sum hG)) w₁ w₂, ← FullOpenSpace.ofSpace_cls D,
    selfGlue_ofSpace, selfGlueAt_cls hD]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine (Fintype.sum_of_injective (fun m => sumPairs m (noPairs (LW ⊕ LG))) (fun a b h =>
    Subtype.ext (funext fun l => Sum.inl_injective
      (congrFun (congrArg Subtype.val h) (Sum.inl l)))) _ _ (fun m hm => ?_) fun m => ?_).symm
  · suffices h : pairWeight w₁ m.1 = 0 by rw [h, zero_smul]
    by_contra hne
    apply hm
    have hleft : ∀ x, m.1 x ≠ x → x.isLeft ∧ (m.1 x).isLeft := fun x hx => by_contra fun h =>
      hne (pairWeight_eq_zero w₁ m hx (if_neg fun h' =>
        h ⟨h' x (Sym2.mem_mk_left _ _), h' _ (Sym2.mem_mk_right _ _)⟩))
    have hl : ∀ l, ∃ l', m.1 (Sum.inl l) = Sum.inl l' := fun l => by
      by_cases hx : m.1 (Sum.inl l) = Sum.inl l
      · exact ⟨l, hx⟩
      · exact Sum.isLeft_iff.mp (hleft _ hx).2
    choose f hf using hl
    refine ⟨⟨f, fun l => Sum.inl_injective (by rw [← hf, ← hf, m.2])⟩,
      Subtype.ext (funext fun x => ?_)⟩
    rcases x with l | y
    · exact (hf l).symm
    · exact (by_contra fun h => Bool.false_ne_true (hleft _ (Ne.symm h)).1 : Sum.inr y = _)
  · have hpw : pairWeight w₁ (sumPairs m (noPairs (LW ⊕ LG))).1 =
        (-A u u) ^ (movedPairs m.1).card := by
      rw [pairWeight_sumPairs]
      have h0 : movedPairs (noPairs (LW ⊕ LG)).1 = ∅ := by simp [movedPairs, noPairs]
      simp only [pairWeight, h0, Finset.prod_empty, mul_one]
      refine (Finset.prod_congr rfl fun z _ => ?_).trans (Finset.prod_const _)
      induction z using Sym2.ind with
      | _ a b => exact (if_pos (by simp)).trans (symEntry_mk hA' _ _ _)
    rw [hpw, mul_smul]
    congr 1
    have hg : ((D.sum (E.sum G)).glue (sumPairs m (noPairs (LW ⊕ LG))).1
        ((D.sum (E.sum G)).glueValid_of_involutive (sumPairs m (noPairs (LW ⊕ LG))).2)).cls k =
        Space.relabelLegs k (sumPairsFixed m (noPairs (LW ⊕ LG)))
          (Space.relabelLegs k (Equiv.sumCongr (Equiv.refl _) (noPairsFree (LW ⊕ LG)))
            (((D.glue m.1 (D.glueValid_of_involutive m.2)).sum (E.sum G)).cls k)) := by
      rw [glue_sumPairs, glue_noPairs, Space.relabelLegs_cls, Space.relabelLegs_cls,
        ← Diagram.map_refl (D.glue m.1 _), Diagram.sum_map]
      simp only [Diagram.relabelLegs, Diagram.map_map]
      congr 2
      ext (⟨v | v, i⟩ | (l | l)) <;> rfl
    rw [hg]
    rw [pairSum_relabelLegs _ (fun z => w₂ (Sym2.map Subtype.val (Sym2.map
        (sumPairsFixed m (noPairs (LW ⊕ LG))) z))) _ (fun z => rfl)]
    rw [pairSum_relabelLegs _ (fun z => w₂ (Sym2.map (Sum.map Subtype.val id) z)) _ (fun z => by
        induction z using Sym2.ind with
        | _ a b => rcases a with a | a <;> rcases b with b | b <;> rfl)]
    have hleft : ∀ f f' : {l // m.1 l = l},
        w₂ (Sym2.map (Sum.map Subtype.val id) s(Sum.inl f, Sum.inl f')) = 0 := fun f f' =>
      if_pos (by simp)
    have hright : ∀ (x : LU ⊕ (LW ⊕ LG)) (y : LW ⊕ LG),
        w₂ s(x, Sum.inr y) = (-A) (cl x) (cl (Sum.inr y)) := fun x y =>
      (if_neg fun h => Bool.false_ne_true (h _ (Sym2.mem_mk_right x (Sum.inr y)))).trans
        (symEntry_mk hA' cl _ _)
    have hcross : ∀ (f : {l // m.1 l = l}) (e : LW),
        w₂ (Sym2.map (Sum.map Subtype.val id) s(Sum.inl f, Sum.inr (Sum.inl e))) = -A u w :=
      fun f e => by
        rw [Sym2.map_mk]
        exact hright _ _
    have hrest : ∀ (f : {l // m.1 l = l}) (n : LG),
        w₂ (Sym2.map (Sum.map Subtype.val id) s(Sum.inl f, Sum.inr (Sum.inr n))) = 0 :=
      fun f n => by
      rw [Sym2.map_mk]
      exact (hright _ _).trans (by simp [cl, hu])
    rw [pairSum_cross (fun z => w₂ (Sym2.map (Sum.map Subtype.val id) z)) (-A u w) hleft hcross
        hrest
        (hD.glue m.2 _) hE hG]
    rw [FullOpenSpace.diffOp_cls_cls]
    rw [map_sum]
    refine congrArg _ ?_
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [← FullOpenSpace.ofSpace_cls, glueWith_ofSpace, Space.union_cls_cls, ← pairSum_symEntry]
    refine congrArg (fun v => pairSum v _) (funext fun z => ?_)
    induction z using Sym2.ind with
    | _ a b =>
      refine (symEntry_mk hA' _ _ _).trans (Eq.trans ?_ (hright _ _).symm)
      rcases a with a | a <;> rcases b with b | b <;> rfl

end GaussianParts

end Jacobi

end
