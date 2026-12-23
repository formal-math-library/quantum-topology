import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Jacobi.GaussianParts.PairWeights

/-!
# Pairings of the legs of a disjoint union

A pairing that does not join the two sides of a disjoint union glues each side by itself, and a
side without legs is a factor of the gluing through struts.

## Main results

* `Jacobi.GaussianParts.glue_sumPairs`: the glued disjoint union.
* `Jacobi.GaussianParts.closeUp_sumPairs`, `pairWeight_sumPairs`: the values are products.
* `Jacobi.GaussianParts.glueThroughStruts_sum_of_isEmpty`: a side without legs is a factor.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleDiagram

variable {L₀ L₁ : Type} [Fintype L₀] [DecidableEq L₀] [Fintype L₁] [DecidableEq L₁]
  {V₀ V₁ : Type} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]

/-- A pairing on each side of a disjoint union. -/
def sumPairs (m₀ : LegPairs L₀) (m₁ : LegPairs L₁) : LegPairs (L₀ ⊕ L₁) :=
  ⟨Sum.map m₀.1 m₁.1, fun l => by rcases l with l | l <;> simp [m₀.2, m₁.2]⟩

/-- The free legs of a pairing on each side are those of the two sides. -/
def sumPairsFixed (m₀ : LegPairs L₀) (m₁ : LegPairs L₁) :
    {x // m₀.1 x = x} ⊕ {y // m₁.1 y = y} ≃ {z // (sumPairs m₀ m₁).1 z = z} where
  toFun := Sum.elim (fun x => ⟨Sum.inl x.1, congrArg Sum.inl x.2⟩)
    fun y => ⟨Sum.inr y.1, congrArg Sum.inr y.2⟩
  invFun
    | ⟨Sum.inl x, h⟩ => Sum.inl ⟨x, Sum.inl_injective h⟩
    | ⟨Sum.inr y, h⟩ => Sum.inr ⟨y, Sum.inr_injective h⟩
  left_inv := by rintro (x | y) <;> rfl
  right_inv := by rintro ⟨x | y, h⟩ <;> rfl

variable {G₀ : Diagram V₀ L₀} {G₁ : Diagram V₁ L₁}

/-- Gluing each side of a disjoint union by itself. -/
theorem glue_sumPairs (m₀ : LegPairs L₀) (m₁ : LegPairs L₁) :
    (G₀.sum G₁).glue (sumPairs m₀ m₁).1 ((G₀.sum G₁).glueValid_of_involutive (sumPairs m₀ m₁).2) =
      ((G₀.glue m₀.1 (G₀.glueValid_of_involutive m₀.2)).sum
        (G₁.glue m₁.1 (G₁.glueValid_of_involutive m₁.2))).map
          (halfEdgeEquiv (Equiv.refl _) (sumPairsFixed m₀ m₁)) := by
  refine (G₀.sum G₁).glue_eq_map_of_reach (sumPairs m₀ m₁).2 _ _ _ fun a => ?_
  obtain ⟨x | y, rfl⟩ := (sumEquiv V₀ V₁ _ _).surjective a
  · have hincl : ∀ z : HalfEdge V₀ {x // m₀.1 x = x},
        glueIncl (sumPairs m₀ m₁).1 (halfEdgeEquiv (Equiv.refl _) (sumPairsFixed m₀ m₁)
          (sumEquiv V₀ V₁ _ _ (Sum.inl z))) =
        sumEquiv V₀ V₁ L₀ L₁ (Sum.inl (glueIncl m₀.1 z)) := by
      rintro (z | z) <;> rfl
    rw [sum_pair_inl, hincl, hincl, glueIncl_glue_pair]
    have key : ∀ {u v : HalfEdge V₀ L₀}, G₀.Reach m₀.1 u v →
        (G₀.sum G₁).Reach (sumPairs m₀ m₁).1 (sumEquiv V₀ V₁ L₀ L₁ (Sum.inl u))
          (sumEquiv V₀ V₁ L₀ L₁ (Sum.inl v)) := by
      intro u v h
      induction h with
      | refl => exact Reach.refl _ _ _
      | @tail b c _ hbc ih =>
        refine ih.trans ?_
        rcases hbc with rfl | rfl
        · rw [← sum_pair_inl G₀ G₁]
          exact reach_pair _ _ _
        · have e : legMap (sumPairs m₀ m₁).1 (sumEquiv V₀ V₁ L₀ L₁ (Sum.inl b)) =
              sumEquiv V₀ V₁ L₀ L₁ (Sum.inl (legMap m₀.1 b)) := by
            rcases b with b | b <;> rfl
          rw [← e]
          exact reach_legMap _ _ _
    exact key (reach_glueEnd G₀ m₀.1 _)
  · have hincl : ∀ z : HalfEdge V₁ {x // m₁.1 x = x},
        glueIncl (sumPairs m₀ m₁).1 (halfEdgeEquiv (Equiv.refl _) (sumPairsFixed m₀ m₁)
          (sumEquiv V₀ V₁ _ _ (Sum.inr z))) =
        sumEquiv V₀ V₁ L₀ L₁ (Sum.inr (glueIncl m₁.1 z)) := by
      rintro (z | z) <;> rfl
    rw [sum_pair_inr, hincl, hincl, glueIncl_glue_pair]
    have key : ∀ {u v : HalfEdge V₁ L₁}, G₁.Reach m₁.1 u v →
        (G₀.sum G₁).Reach (sumPairs m₀ m₁).1 (sumEquiv V₀ V₁ L₀ L₁ (Sum.inr u))
          (sumEquiv V₀ V₁ L₀ L₁ (Sum.inr v)) := by
      intro u v h
      induction h with
      | refl => exact Reach.refl _ _ _
      | @tail b c _ hbc ih =>
        refine ih.trans ?_
        rcases hbc with rfl | rfl
        · rw [← sum_pair_inr G₀ G₁]
          exact reach_pair _ _ _
        · have e : legMap (sumPairs m₀ m₁).1 (sumEquiv V₀ V₁ L₀ L₁ (Sum.inr b)) =
              sumEquiv V₀ V₁ L₀ L₁ (Sum.inr (legMap m₁.1 b)) := by
            rcases b with b | b <;> rfl
          rw [← e]
          exact reach_legMap _ _ _
    exact key (reach_glueEnd G₁ m₁.1 _)

omit [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁] in
/-- The weight of a pairing on each side is the product. -/
theorem pairWeight_sumPairs {k : Type*} [CommMonoid k] (w : Sym2 (L₀ ⊕ L₁) → k)
    (m₀ : LegPairs L₀) (m₁ : LegPairs L₁) :
    pairWeight w (sumPairs m₀ m₁).1 =
      pairWeight (fun z => w (Sym2.map Sum.inl z)) m₀.1 *
        pairWeight (fun z => w (Sym2.map Sum.inr z)) m₁.1 := by
  have h : movedPairs (sumPairs m₀ m₁).1 =
      (movedPairs m₀.1).image (Sym2.map Sum.inl) ∪ (movedPairs m₁.1).image (Sym2.map Sum.inr) := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      rw [mk_mem_movedPairs_iff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨hxy, hne⟩
        subst hxy
        rcases x with a | a
        · exact Or.inl ⟨_, mk_mem_movedPairs fun e => hne (congrArg Sum.inl e).symm, rfl⟩
        · exact Or.inr ⟨_, mk_mem_movedPairs fun e => hne (congrArg Sum.inr e).symm, rfl⟩
      · rintro (⟨z, hz, hzxy⟩ | ⟨z, hz, hzxy⟩) <;>
          induction z using Sym2.ind with
          | _ a b =>
            obtain ⟨hab, hne⟩ := (mk_mem_movedPairs_iff _ a b).mp hz
            rw [Sym2.map_mk] at hzxy
            subst hab
            rcases Sym2.eq_iff.mp hzxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [sumPairs, m₀.2, m₁.2, hne, hne.symm]
  have hd : Disjoint ((movedPairs m₀.1).image (Sym2.map (Sum.inl : L₀ → L₀ ⊕ L₁)))
      ((movedPairs m₁.1).image (Sym2.map Sum.inr)) := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hz'
    induction a using Sym2.ind with
    | _ x y =>
      induction b using Sym2.ind with
      | _ x' y' => simp at hb
  rw [pairWeight, h, Finset.prod_union hd,
    Finset.prod_image fun a _ b _ e => Sym2.map.injective Sum.inl_injective e,
    Finset.prod_image fun a _ b _ e => Sym2.map.injective Sum.inr_injective e]
  rfl

variable {k : Type*} [CommRing k]

/-- Gluing along a pairing on each side, without free legs, gives the product. -/
theorem closeUp_sumPairs (h₀ : G₀.LegsOnVertices) (h₁ : G₁.LegsOnVertices) (m₀ : LegPairs L₀)
    (m₁ : LegPairs L₁) :
    closeUp (sumPairs m₀ m₁) ((G₀.sum G₁).cls k) =
      closeUp m₀ (G₀.cls k) * closeUp m₁ (G₁.cls k) := by
  by_cases hne₀ : ∀ x, m₀.1 x ≠ x
  swap
  · obtain ⟨x, hx⟩ := not_forall_not.mp hne₀
    simp [closeUp_of_fixed m₀ hx,
      closeUp_of_fixed (sumPairs m₀ m₁) (l := Sum.inl x) (congrArg Sum.inl hx)]
  by_cases hne₁ : ∀ x, m₁.1 x ≠ x
  swap
  · obtain ⟨x, hx⟩ := not_forall_not.mp hne₁
    simp [closeUp_of_fixed m₁ hx,
      closeUp_of_fixed (sumPairs m₀ m₁) (l := Sum.inr x) (congrArg Sum.inr hx)]
  have : IsEmpty {x // m₀.1 x = x} := ⟨fun x => hne₀ x.1 x.2⟩
  have : IsEmpty {x // m₁.1 x = x} := ⟨fun x => hne₁ x.1 x.2⟩
  have : IsEmpty {z // (sumPairs m₀ m₁).1 z = z} := (sumPairsFixed m₀ m₁).symm.isEmpty
  rw [closeUp_of_ne, closeUp_of_ne, closeUp_of_ne,
    Space.contract_cls_of_legsOnVertices (h₀.sum h₁) (sumPairs m₀ m₁).2,
    Space.contract_cls_of_legsOnVertices h₀ m₀.2, Space.contract_cls_of_legsOnVertices h₁ m₁.2,
    glue_sumPairs, Space.relabelLegs_cls, Space.relabelLegs_cls, Space.relabelLegs_cls,
    Space.cls_mul_cls]
  refine congrArg (fun D : Diagram (V₀ ⊕ V₁) Empty => D.cls k) ?_
  rw [closedSum]
  simp only [Diagram.relabelLegs, sum_map, Diagram.map_map]
  refine congrArg (fun f => Diagram.map f _) ?_
  ext x
  rcases x with ⟨v | v, i⟩ | (l | l)
  · rfl
  · rfl
  · exact isEmptyElim l
  · exact isEmptyElim l

/-- The pairing of no legs closes up a graph as the same graph. -/
theorem closeUp_of_isEmpty [IsEmpty L₀] (m₀ : LegPairs L₀) :
    closeUp m₀ (G₀.cls k) =
      Space.relabelLegs k (Equiv.equivOfIsEmpty L₀ Empty) (G₀.cls k) := by
  have h : G₀.LegsOnVertices := fun l => isEmptyElim l
  rw [closeUp_of_ne, Space.contract_cls_of_legsOnVertices h m₀.2]
  have e : G₀.glue m₀.1 (G₀.glueValid_of_involutive m₀.2) =
      G₀.map (halfEdgeEquiv (Equiv.refl V₀) (Equiv.equivOfIsEmpty L₀ {x // m₀.1 x = x})) := by
    refine G₀.glue_eq_map_of_reach m₀.2 _ _ _ fun a => ?_
    have hincl : ∀ b : HalfEdge V₀ L₀, glueIncl m₀.1
        (halfEdgeEquiv (Equiv.refl V₀) (Equiv.equivOfIsEmpty L₀ {x // m₀.1 x = x}) b) = b := by
      rintro (b | l)
      · rfl
      · exact isEmptyElim l
    rw [hincl, hincl]
    exact reach_pair _ _ _
  rw [e, Space.relabelLegs_cls, Space.relabelLegs_cls, Diagram.relabelLegs, Diagram.relabelLegs,
    Diagram.map_map]
  refine congrArg (fun f => (G₀.map f).cls k) ?_
  ext x
  rcases x with x | l
  · rfl
  · exact isEmptyElim l

variable {K : Type*} [Field K] [CharZero K] {p : ℕ}

omit [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁] [CharZero K] in
/-- Gluing through struts does not depend on the names of the legs. -/
theorem glueThroughStruts_relabelLegs (A : Matrix (Colour p) (Colour p) K) (g : L₀ ≃ L₁)
    (c : L₀ → Colour p) (d : L₁ → Colour p) (h : ∀ l, d (g l) = c l) (x : Space K L₀) :
    glueThroughStruts A d (Space.relabelLegs K g x) = glueThroughStruts A c x := by
  simp only [glueThroughStruts, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [← Fintype.card_congr g]
  congr 1
  refine (Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) g) _ _ fun e => ?_).symm
  rw [Space.relabelLegs_relabelLegs]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by simp [h]
  · exact congrArg _ (LinearMap.congr_fun (congrArg (Space.relabelLegs K)
      (Equiv.ext fun l => by simp)) x)

/-- **A side without legs is a factor** of gluing through struts. -/
theorem glueThroughStruts_sum_of_isEmpty [IsEmpty L₀] (h₁ : G₁.LegsOnVertices)
    (A : Matrix (Colour p) (Colour p) K) (c : L₀ → Colour p) (d : L₁ → Colour p) :
    glueThroughStruts A (Sum.elim c d) ((G₀.sum G₁).cls K) =
      Space.relabelLegs K (Equiv.equivOfIsEmpty L₀ Empty) (G₀.cls K) *
        glueThroughStruts A d (G₁.cls K) := by
  have h₀ : G₀.LegsOnVertices := fun l => isEmptyElim l
  let m₀ : LegPairs L₀ := ⟨id, fun _ => rfl⟩
  rw [glueThroughStruts_eq_sum, glueThroughStruts_eq_sum, Finset.mul_sum]
  refine (Fintype.sum_bijective (sumPairs m₀) ⟨fun m m' h => ?_, fun u => ?_⟩ _ _ fun m => ?_).symm
  · exact Subtype.ext (funext fun l => Sum.inr_injective
      (congrFun (congrArg Subtype.val h) (Sum.inr l)))
  · have hu : ∀ l, ∃ l', u.1 (Sum.inr l) = Sum.inr l' := fun l => by
      rcases hl : u.1 (Sum.inr l) with a | a
      · exact isEmptyElim a
      · exact ⟨a, rfl⟩
    choose f hf using hu
    refine ⟨⟨f, fun l => Sum.inr_injective (β := L₁) (α := L₀) ?_⟩, ?_⟩
    · rw [← hf, ← hf, u.2]
    · refine Subtype.ext (funext fun l => ?_)
      rcases l with l | l
      · exact isEmptyElim l
      · exact (hf l).symm
  · rw [closeUp_sumPairs h₀ h₁, closeUp_of_isEmpty (G₀ := G₀) m₀, pairWeight_sumPairs, mul_smul_comm]
    have h1 : movedPairs m₀.1 = ∅ := by simp [movedPairs, m₀]
    have h2 : ∀ z : Sym2 L₁,
        symEntry (-A) (Sum.elim c d) (Sym2.map Sum.inr z) = symEntry (-A) d z :=
      fun z => Sym2.ind (fun _ _ => rfl) z
    simp only [pairWeight, h1, h2, Finset.prod_empty, one_mul]

end GaussianParts

end Jacobi

end
