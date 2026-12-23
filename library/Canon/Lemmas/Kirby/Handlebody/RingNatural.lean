import Canon.Lemmas.Kirby.Handlebody.Bundle
import Canon.Lemmas.CategoryTheory.Monoidal.LoopTurn

/-!
# Tangle morphisms passing through dotted unknots

Minima, maxima and crossings pass through a dotted unknot around the strands, with any further
strands to either side, so the action of a pair of strands on a bundle is natural in them.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

/-- A morphism passes every dotted unknot around it and further strands. -/
def IsRingNatural {A B : KirbyTangleCat} (f : A ⟶ B) : Prop :=
  ∀ L M : KirbyTangleCat, ringAt ((L ⊗ A) ⊗ M) ≫ (L ◁ f) ▷ M = (L ◁ f) ▷ M ≫ ringAt ((L ⊗ B) ⊗ M)

theorem isRingNatural_eqToHom {A B : KirbyTangleCat} (h : A = B) : IsRingNatural (eqToHom h) := by
  subst h
  intro L M
  simp

theorem IsRingNatural.comp {A B D : KirbyTangleCat} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsRingNatural f) (hg : IsRingNatural g) : IsRingNatural (f ≫ g) := by
  intro L M
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, ← Category.assoc, hf L M,
    Category.assoc, hg L M, Category.assoc]

theorem ringAt_comm_conj {V W V' W' : KirbyTangleCat} {g : V ⟶ W} {g' : V' ⟶ W'} (hV : V = V')
    (hW : W = W') (hg : HEq g g') (h : ringAt V ≫ g = g ≫ ringAt W) :
    ringAt V' ≫ g' = g' ≫ ringAt W' := by
  subst hV hW hg
  exact h

theorem IsRingNatural.whiskerLeft {A B : KirbyTangleCat} {f : A ⟶ B} (hf : IsRingNatural f)
    (P : KirbyTangleCat) : IsRingNatural (P ◁ f) := fun L M =>
  ringAt_comm_conj (congrArg (fun X => X ⊗ M) (congrArg mk (Nat.add_assoc _ _ _)))
    (congrArg (fun X => X ⊗ M) (congrArg mk (Nat.add_assoc _ _ _)))
    (whiskerRight_heq rfl (congrArg mk (Nat.add_assoc _ _ _))
      (congrArg mk (Nat.add_assoc _ _ _)) (tensor_whiskerLeft_heq L P f))
    (hf (L ⊗ P) M)

theorem IsRingNatural.whiskerRight {A B : KirbyTangleCat} {f : A ⟶ B} (hf : IsRingNatural f)
    (P : KirbyTangleCat) : IsRingNatural (f ▷ P) := fun L M =>
  ringAt_comm_conj (congrArg mk (show L.ends + A.ends + (P.ends + M.ends) =
      L.ends + (A.ends + P.ends) + M.ends by omega))
    (congrArg mk (show L.ends + B.ends + (P.ends + M.ends) =
      L.ends + (B.ends + P.ends) + M.ends by omega))
    ((whiskerRight_tensor_heq P M _).trans (whiskerRight_heq rfl
      (congrArg mk (Nat.add_assoc _ _ _)) (congrArg mk (Nat.add_assoc _ _ _))
      (whisker_assoc_heq L P f)))
    (hf L (P ⊗ M))

theorem isRingNatural_capOne : IsRingNatural capOne := fun L M =>
  homMk_sound (KirbyDiagram.TwoDeformation.ring_push_cap L.ends M.ends)

theorem isRingNatural_cupOne : IsRingNatural cupOne := fun L M =>
  (homMk_sound (KirbyDiagram.TwoDeformation.ring_push_cup L.ends M.ends)).symm

theorem isRingNatural_braiding_strand : IsRingNatural (β_ strand strand).hom := fun L M =>
  homMk_sound (KirbyDiagram.TwoDeformation.ring_crossing L.ends M.ends)

theorem IsRingNatural.inv {A B : KirbyTangleCat} (e : A ≅ B) (h : IsRingNatural e.hom) :
    IsRingNatural e.inv := by
  intro L M
  rw [← cancel_mono ((L ◁ e.hom) ▷ M), Category.assoc, Category.assoc, h L M, ← Category.assoc,
    ← Category.assoc]
  simp [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp_assoc]

theorem isRingNatural_associator (A B D : KirbyTangleCat) :
    IsRingNatural (α_ A B D).hom := by
  rw [associator_eq, eqToIso.hom]
  exact isRingNatural_eqToHom _

theorem isRingNatural_associator_inv (A B D : KirbyTangleCat) :
    IsRingNatural (α_ A B D).inv := by
  rw [associator_eq, eqToIso.inv]
  exact isRingNatural_eqToHom _

/-- Crossings of bundles with one strand pass dotted unknots. -/
theorem isRingNatural_braiding_bundle_strand : ∀ n : ℕ,
    IsRingNatural (β_ (KirbyTangleCat.mk n) strand).hom := by
  intro n
  induction n with
  | zero =>
    change IsRingNatural (β_ (𝟙_ KirbyTangleCat) strand).hom
    rw [braiding_tensorUnit_left, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv,
      eqToHom_trans]
    exact isRingNatural_eqToHom _
  | succ n ih =>
    change IsRingNatural (β_ ((KirbyTangleCat.mk n) ⊗ strand) strand).hom
    rw [BraidedCategory.braiding_tensor_left_hom]
    exact (isRingNatural_associator _ _ _).comp ((isRingNatural_braiding_strand.whiskerLeft _).comp
      ((isRingNatural_associator_inv _ _ _).comp ((ih.whiskerRight _).comp
        (isRingNatural_associator _ _ _))))

/-- Crossings of bundles pass dotted unknots. -/
theorem isRingNatural_braiding (A B : KirbyTangleCat) : IsRingNatural (β_ A B).hom := by
  obtain ⟨n⟩ := B
  induction n with
  | zero =>
    change IsRingNatural (β_ A (𝟙_ KirbyTangleCat)).hom
    rw [braiding_tensorUnit_right, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv,
      eqToHom_trans]
    exact isRingNatural_eqToHom _
  | succ n ih =>
    change IsRingNatural (β_ A ((KirbyTangleCat.mk n) ⊗ strand)).hom
    rw [BraidedCategory.braiding_tensor_right_hom]
    exact (isRingNatural_associator_inv _ _ _).comp ((ih.whiskerRight _).comp
      ((isRingNatural_associator _ _ _).comp
        (((isRingNatural_braiding_bundle_strand _).whiskerLeft _).comp
          (isRingNatural_associator_inv _ _ _))))

/-- The dotted unknot around a bundle and strands to its left passes a morphism of the bundle. -/
theorem IsRingNatural.ringAt_comp {A B : KirbyTangleCat} {f : A ⟶ B} (hf : IsRingNatural f)
    (L : KirbyTangleCat) : ringAt (L ⊗ A) ≫ L ◁ f = L ◁ f ≫ ringAt (L ⊗ B) := by
  have h := hf L (𝟙_ KirbyTangleCat)
  exact ringAt_comm_conj rfl rfl (whiskerRight_unit_heq _) h

/-- The pair of strands acting on a bundle through a dotted unknot. -/
def action (A : KirbyTangleCat) : (strand ⊗ strand) ⊗ A ⟶ A :=
  letI := strandPairing
  LoopTurn.act (ringAt (strand ⊗ A))

/-- The action is natural in the bundle for morphisms passing dotted unknots. -/
theorem IsRingNatural.action_naturality {A B : KirbyTangleCat} {f : A ⟶ B}
    (hf : IsRingNatural f) : (strand ⊗ strand) ◁ f ≫ action B = action A ≫ f := by
  simp only [action, LoopTurn.act]
  let := strandPairing
  have h := hf.ringAt_comp strand
  calc _ = (α_ strand strand A).hom ≫ strand ◁ (strand ◁ f ≫ ringAt (strand ⊗ B)) ≫
        (α_ strand strand B).inv ≫ ε_ strand strand ▷ B ≫ (λ_ B).hom := by
        rw [associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (α_ strand strand A).hom ≫ strand ◁ ringAt (strand ⊗ A) ≫ (α_ strand strand A).inv ≫
        ((strand ⊗ strand) ◁ f ≫ ε_ strand strand ▷ B) ≫ (λ_ B).hom := by
        rw [← h, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [associator_inv_naturality_right_assoc]
    _ = _ := by
        rw [whisker_exchange]
        simp

end Kirby.KirbyTangleCat
