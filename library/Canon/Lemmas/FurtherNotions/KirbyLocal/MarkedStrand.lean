/-
The parallels of a marked strand form a free family.
-/
import Canon.Lemmas.FurtherNotions.KirbyLocal.Filled

/-!
# Parallels of marked strands

A marked strand of a Kirby diagram passes its neighbours, is twisted and runs through dotted
unknots.  A bundle which fills a dotted unknot leaves this route, by the local moves.

## Main results

* `FurtherNotions.KirbyLocal.Local.isFree_realize`: the parallels of a marked strand are a free family.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyLocal.Local

open Kirby PROB PROB.Presented KirbyDiagram

/-- The crossings of bundles with a strand on their right. -/
theorem signedBraiding_tensor_left (b : Bool) (P A Y : Local) :
    letI := signedBraiding b
    (β_ (P ⊗ A) Y).hom = (α_ P A Y).hom ≫ P ◁ (β_ A Y).hom ≫ (α_ P Y A).inv ≫
      (β_ P Y).hom ▷ A ≫ (α_ Y P A).hom := by
  let := signedBraiding b
  exact BraidedCategory.braiding_tensor_left_hom P A Y

/-- A crossing with two bundles side by side on the right consists of the crossings with each of
them. -/
theorem signedBraiding_tensor_right (b : Bool) (Y P A : Local) :
    letI := signedBraiding b
    (β_ Y (P ⊗ A)).hom = (α_ Y P A).inv ≫ (β_ Y P).hom ▷ A ≫ (α_ P Y A).hom ≫
      P ◁ (β_ Y A).hom ≫ (α_ P A Y).inv := by
  let := signedBraiding b
  exact BraidedCategory.braiding_tensor_right_hom Y P A

/-- After a dotted unknot around the left bundle, a crossing of either sign may be taken
positive. -/
theorem ringAt_comp_signedBraiding (b : Bool) (A Y : Local) :
    ringAt A ▷ Y ≫ (@BraidedCategory.braiding _ _ _ (signedBraiding b) A Y).hom =
      ringAt A ▷ Y ≫ (β_ A Y).hom := by
  cases b
  · change ringAt A ▷ Y ≫ (β_ Y A).inv = ringAt A ▷ Y ≫ (β_ A Y).hom
    have h := ringAt_comp_monodromy Y A
    rw [BraidedCategory.braiding_inv_naturality_left, ← h,
      BraidedCategory.braiding_naturality_right_assoc, Iso.inv_hom_id_assoc]
  · rfl

/-- After a dotted unknot around the right bundle, a crossing of either sign may be taken
negative. -/
theorem whiskerLeft_ringAt_comp_signedBraiding (b : Bool) (Y A : Local) :
    Y ◁ ringAt A ≫ (@BraidedCategory.braiding _ _ _ (signedBraiding b) Y A).hom =
      Y ◁ ringAt A ≫ (β_ A Y).inv := by
  cases b
  · rfl
  · change Y ◁ ringAt A ≫ (β_ Y A).hom = Y ◁ ringAt A ≫ (β_ A Y).inv
    rw [← cancel_mono (β_ A Y).hom, Category.assoc, Category.assoc, ringAt_comp_monodromy,
      Iso.inv_hom_id, Category.comp_id]

/-- The class of a diagram with straight strands on both sides is its class whiskered by these
strands. -/
theorem classOf_whisker {a b : ℕ} (l r : ℕ) (f : KirbyDiagram a b) :
    classOf (((KirbyDiagram.id l).tensor f).tensor (KirbyDiagram.id r)) =
      ((mk l : Local) ◁ classOf f) ▷ mk r :=
  rfl

/-- The parallels of a strand that passes its right neighbour form a free family. -/
theorem isFree_realize_passRight (b : Bool) (l r : ℕ) :
    IsFree (L := (mk l : Local)) (R := mk (r + 1)) (L' := mk (l + 1)) (R' := mk r)
      ringAt capBeside fun A => classOf ((MarkedStrand.passRight l r b).realize A.rank) := by
  refine ((isFree_side ringAt capBeside (𝟙 (mk l))
    (eqToHom (congrArg mk (Nat.add_comm r 1)) : mk (r + 1) ⟶ strand ⊗ mk r)).comp
    (isFree_passRight ringAt capBeside (mk l) (mk r)
      (fun A => (@BraidedCategory.braiding _ _ _ (signedBraiding b) A strand).hom)
      (fun P A => signedBraiding_tensor_left b P A strand)
      (fun A => @BraidedCategory.braiding_naturality_left _ _ _ (signedBraiding b) _ _ _ _)
      (fun A => ringAt_comp_signedBraiding b A strand))).congr fun A => ?_
  rw [MarkedStrand.realize, classOf_comp, classOf_comp, classOf_strands, classOf_strands,
    classOf_whisker, classOf_bundleCrossing, whisker_assoc]
  simp only [monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, tensorHom_def]

/-- The parallels of a strand that passes its left neighbour form a free family. -/
theorem isFree_realize_passLeft (b : Bool) (l r : ℕ) :
    IsFree (L := (mk (l + 1) : Local)) (R := mk r) (L' := mk l) (R' := mk (r + 1))
      ringAt capBeside fun A => classOf ((MarkedStrand.passLeft l r b).realize A.rank) := by
  refine ((isFree_passLeft ringAt capBeside (mk l) (mk r)
      (fun A => (@BraidedCategory.braiding _ _ _ (signedBraiding (!b)) strand A).hom)
      (fun P A => signedBraiding_tensor_right (!b) strand P A)
      (fun A => @BraidedCategory.braiding_naturality_right _ _ _ (signedBraiding (!b)) _ _ _ _)
      (fun A => whiskerLeft_ringAt_comp_signedBraiding (!b) strand A)).comp
    (isFree_side ringAt capBeside (𝟙 (mk l))
      (eqToHom (congrArg mk (Nat.add_comm 1 r)) : strand ⊗ mk r ⟶ mk (r + 1)))).congr fun A => ?_
  rw [MarkedStrand.realize, classOf_comp, classOf_comp, classOf_strands, classOf_strands,
    classOf_whisker, classOf_bundleCrossing, whisker_assoc]
  simp only [monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, tensorHom_def]

/-- The parallels of a strand that runs through a dotted unknot form a free family. -/
theorem isFree_realize_ring (l i j r : ℕ) :
    IsFree (L := (mk (l + i) : Local)) (R := mk (j + r)) (L' := mk (l + i)) (R' := mk (j + r))
      ringAt capBeside fun A => classOf ((MarkedStrand.ring l i j r).realize A.rank) := by
  refine (isFree_ring ringAt capBeside (mk l) (mk i) (mk j) (mk r) (fun A => ?_) (fun P A => ?_)
    fun P A => ringAt_comp_ringAt P A).congr fun A => ?_
  · exact (isRingNatural_capBeside A) (mk i) (mk j)
  · exact (((isRingNatural_associator_inv _ _ _).whiskerRight _).comp
      (isRingNatural_exit _ _ _)).ringAt_comp
  · rw [MarkedStrand.realize, classOf_comp, classOf_comp, classOf_strands, classOf_strands,
      classOf_whisker, whisker_assoc]
    simp only [monoidalComp, MonoidalCoherence.iso]
    simp [associator_eq]
    rfl

/-- The parallels of a marked strand form a free family. -/
theorem isFree_realize {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    IsFree (L := (mk l : Local)) (R := mk r) (L' := mk l') (R' := mk r') ringAt capBeside
      fun A => classOf (T.realize A.rank) := by
  induction T with
  | side f g => exact (isFree_side ringAt capBeside (classOf f) (classOf g)).congr fun _ => rfl
  | comp S T hS hT => exact (hS.comp hT).congr fun _ => rfl
  | passRight l r b => exact isFree_realize_passRight b l r
  | passLeft l r b => exact isFree_realize_passLeft b l r
  | kink l r b =>
    exact (isFree_twist ringAt capBeside (mk l) (mk r) (bundleTwist b) (capBeside_bundleTwist b)
      (ringAt_comp_bundleTwist_tensor b)).congr fun _ => rfl
  | ring l i j r => exact isFree_realize_ring l i j r

end FurtherNotions.KirbyLocal.Local
