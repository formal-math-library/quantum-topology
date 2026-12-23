/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.CouponStates
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.HalfStrandVector
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Weight

/-!
# The weight of a graph, by the vectors of its strands

The labels on the triangles of the strips are given by the labels between the strands and by the
cells of the strands. Then the weight of the graph is a sum, over the states in the middles of the
arcs, of products of the weights of the coupons.

## Main definitions

* `FurtherTheory.GraphHQFT.foldLabel`, `FurtherTheory.GraphHQFT.foldState`: the labels and states.
* `FurtherTheory.GraphHQFT.stripStrand`: the vector of a strand.
* `FurtherTheory.GraphHQFT.strandWeight`: the weight of a coupon.

## Main results

* `FurtherTheory.GraphHQFT.graphWeight_eq_finsum_prod`: the weight of a graph.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.CouponRows (Cell)
open FurtherTheorems.GraphHQFT (cellNumber slotLabel ringSide)
open _root_.StateSum (sphericalTrace)

universe w v v' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

section Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {W : HQFT.Cobordism.{0} 2}
  {Γ : RibbonGraph W} {J : Type*} (T : J → C)
  (v : ∀ c top, Fin ((Γ.legs c top).length + 1) → J) (z : Γ.Leg → Cell J ℕ) (hi lo : Γ.Leg → J)

/-- The labels on the triangles of the strips. -/
def foldLabel (l : Γ.Leg) (near o : Bool) (i : Fin 3) : J :=
  slotLabel (v l.1 l.2.1 l.2.2.castSucc) (v l.1 l.2.1 l.2.2.succ) (hi l) (lo l) (z l)
    (ringSide (cellNumber near (bif l.2.1 then !o else o)) i.rev)

/-- The states of the triangles of the strips. -/
def foldState (l : Γ.Leg) (near o : Bool) : ℕ :=
  (z l).state (cellNumber near (bif l.2.1 then !o else o))

theorem besideCoupon_foldLabel (hv : ∀ c, v c true 0 = v c false 0)
    (hΓ : ∀ c, 0 < (Γ.legs c false).length) :
    besideCoupon (fun l near o i => T (foldLabel v z hi lo l near o i)) =
      fun c top l => T (v c top l) := by
  funext c top l
  refine Fin.cases ?_ (fun i => ?_) l
  · refine (dif_pos (hΓ c)).trans (congrArg T ?_)
    cases top
    exacts [rfl, (hv c).symm]
  · cases top <;> rfl

end Labels

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  {D : Type u'} [Category.{v'} D] (F : D ⥤ C)

/-- A strand without a vector in its middle. -/
theorem halfStrand_eq_zero_of_middle {A B : D} {y : ∀ L R : C, L ⟶ F.obj A ⊗ R}
    {κ : ∀ X : C, X ⊗ F.obj A ⟶ F.obj B ⊗ X} {ρ : Bool → Bool} (hρ : ∀ o, ρ o = o)
    {ob : Bool → Bool → Fin 3 → C} {s : Bool → Bool → ℕ}
    (h : y (ob false true 0) (ob false false 2) = 0) : halfStrand k y κ ρ ob s = 0 := by
  obtain rfl : ρ = id := funext hρ
  change strand _ (y (ob false true 0) (ob false false 2)) _ _ = 0
  rw [h]
  simp [strand]

variable [MonoidalCategory D] [F.Monoidal] (hC : IsNonDegenerate C) [RightRigidCategory D]
  [PivotalCategoryB D] {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {J : Type*} (T : J → C)
  (v : ∀ c top, Fin ((Γ.legs c top).length + 1) → J) (z : Γ.Leg → Cell J ℕ) (hi lo : Γ.Leg → J)
  (U : Γ.Leg → D) (V : Fin Γ.arcs → D)
  (κ : ∀ (l : Γ.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)
  (f : ∀ c : Fin Γ.coupons,
    tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩))
  (ρ : Γ.Flank → Bool)

variable (k) in
/-- The vector of a strand in its state in the middle. -/
def stripStrand (m : Fin Γ.arcs → ℕ) (l : Γ.Leg) :
    T (foldLabel v z hi lo l true true 1) ⟶
      F.obj (signed (l.tip.2 != false) (U l)) ⊗ T (foldLabel v z hi lo l true false 1) :=
  halfStrand k (fun L R => fromMiddle k F (V l.tip.1) (m l.tip.1) L R l.tip.2) (κ l)
    (fun o => ρ (l.tip, !o)) (fun near o i => T (foldLabel v z hi lo l near o i))
    (foldState z l)

variable (k) in
/-- The weight of a coupon, for states in the middles of the arcs. -/
def strandWeight (m : Fin Γ.arcs → ℕ) (c : Fin Γ.coupons) : k :=
  couponWeight k F (f c) (fun l => T (v c false l)) (fun l => T (v c true l))
    (fun j => stripStrand k F T v z hi lo U V κ ρ m ⟨c, false, j⟩)
    fun j => asOutput F _ _ (stripStrand k F T v z hi lo U V κ ρ m ⟨c, true, j⟩)

include hC

/-- **The weight of a graph** as a sum over the states in the middles of the arcs. -/
theorem graphWeight_eq_finsum_prod (hv : ∀ c, v c true 0 = v c false 0)
    (hΓ : ∀ c, 0 < (Γ.legs c false).length) :
    graphWeight F U V κ f ρ (fun l near o i => T (foldLabel v z hi lo l near o i))
        (foldState z) =
      ∑ᶠ m : Fin Γ.arcs → ℕ, ∏ c, strandWeight k F T v z hi lo U V κ f ρ m c := by
  unfold graphWeight
  rw [besideCoupon_foldLabel T v z hi lo hv hΓ]
  exact finsum_congr fun m => finsum_prod_couponWeight F hC U f (fun c top l => T (v c top l))
    (fun c j => stripStrand k F T v z hi lo U V κ ρ m ⟨c, false, j⟩)
    (fun c j => stripStrand k F T v z hi lo U V κ ρ m ⟨c, true, j⟩)
    (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- If the vector of a strand is zero, then the weights of the coupons have the product zero. -/
theorem prod_strandWeight_eq_zero {m : Fin Γ.arcs → ℕ} {c₀ : Fin Γ.coupons}
    {j₀ : Fin (Γ.legs c₀ false).length}
    (h : stripStrand k F T v z hi lo U V κ ρ m ⟨c₀, false, j₀⟩ = 0) :
    ∏ c, strandWeight k F T v z hi lo U V κ f ρ m c = 0 := by
  refine (finsum_prod_couponWeight F hC U f (fun c top l => T (v c top l))
    (fun c j => stripStrand k F T v z hi lo U V κ ρ m ⟨c, false, j⟩)
    (fun c j => stripStrand k F T v z hi lo U V κ ρ m ⟨c, true, j⟩)
    (w := fun l n => sphericalTrace k _ (stripStrand k F T v z hi lo U V κ ρ m l ≫ covec k _ _ n))
    (fun _ _ _ => rfl) fun _ _ _ => rfl).symm.trans ?_
  refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨c₀, false, j₀⟩), zero_mul]
  rw [h, zero_comp, map_zero]

end FurtherTheory.GraphHQFT

end
