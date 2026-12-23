import Canon.Lemmas.StringNet.CylinderCells
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.LoopAdditive
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.StringNet.UnitLabel
import Canon.Lemmas.StringNet.ThreadCorner

/-!
# A vertex of a graph away from the loops

Loops are added around the vertices of a cell decomposition. A face at whose vertices all the
loops are coloured by the unit object only has its legs identified with the legs next to unit
objects.

## Main results

* `FurtherTheory.StringNet.cornerVertex_eq_of_unit_walk`: the vertex of such a face.
-/

universe v u t

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous _root_.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coevaluation of an object equal to the unit object is the unitor. -/
theorem coevaluation_cast_unit {A : C} (h : A = 𝟙_ C) (h' : (Aᘁ : C) = unitDual C) :
    η_ A (Aᘁ : C) ≫ (eqToHom h ⊗ₘ (eqToHom h' ≫ (unitDualIso C).hom)) = (λ_ (𝟙_ C)).inv := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, id_tensorHom]
  exact coevaluation_comp_unitDualIso_hom.trans unitors_inv_equal.symm

/-- Casts to the unit objects on both sides of a leg, undone, are the identity. -/
theorem unitCast_comp {T H : C} (A : C) (hT : T = 𝟙_ C) (hH : H = 𝟙_ C)
    (hT' : (Tᘁ : C) = unitDual C) (e : (unitDual C ⊗ A) ⊗ 𝟙_ C = ((Tᘁ : C) ⊗ A) ⊗ H) :
    ((eqToHom hT' ≫ (unitDualIso C).hom) ▷ A ⊗ₘ eqToHom hH) ≫
      ((unitDualIso C).inv ▷ A ⊗ₘ 𝟙 (𝟙_ C)) ≫ eqToHom e = 𝟙 _ := by
  subst hT hH
  simp

variable [PivotalCategoryB C]

/-- The pivotal coevaluation of an object equal to the unit object is the unitor. -/
theorem pivotalCoevaluation_cast_unit {A : C} (h : A = 𝟙_ C) (h' : (Aᘁ : C) = unitDual C) :
    pivotalCoevaluation A ≫ ((eqToHom h' ≫ (unitDualIso C).hom) ⊗ₘ eqToHom h) =
      (λ_ (𝟙_ C)).inv := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, tensorHom_id, pivotalCoevaluation_unit,
    unitors_inv_equal]

omit [PivotalCategoryB C] in
/-- The evaluation of an object equal to the unit object is the unitor. -/
theorem evaluation_cast_unit {A A' : C} (hA : A' = A) (h : A = 𝟙_ C)
    (h' : (A'ᘁ : C) = unitDual C) (e : (A'ᘁ : C) ⊗ A = (Aᘁ : C) ⊗ A) :
    ((eqToHom h' ≫ (unitDualIso C).hom) ⊗ₘ eqToHom h) ≫ (λ_ (𝟙_ C)).hom =
      eqToHom e ≫ ε_ A (Aᘁ : C) := by
  subst hA h
  simp only [eqToHom_refl, Category.id_comp]
  rw [tensorHom_id, unitors_equal, unitDualIso_hom_whiskerRight_comp]

/-- The identification of a leg between two unit objects with the dual of the other leg. -/
theorem unitLeg_negConv {T H : C} (Z : C) (hT : T = 𝟙_ C) (hH : H = 𝟙_ C)
    {W : C} (hW : (((Hᘁ : C) ⊗ Z) ⊗ T) = W)
    (e : (unitDual C ⊗ (Zᘁ : C)) ⊗ 𝟙_ C = ((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H)
    (e' : ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) = (Wᘁ : C)) (hc : W = (unitDual C ⊗ Z) ⊗ 𝟙_ C) :
    (unitLegIso C (Zᘁ : C)).hom ≫ eqToHom e ≫ negConv T Z H ≫ eqToHom e' =
      (eqToHom hc ≫ (unitLegIso C Z).inv)ᘁ := by
  subst hT hH hW
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact unitLegIso_hom_comp_negConv Z

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- At a dart between loops coloured by the unit object the identification of the leg is that of
the strand with the strand between unit objects. -/
theorem unitLeg_loopConvAux (a : V → C) (X : E → C) (d : D) :
    ∀ (b : Bool) (h : o.1 d = b) (_ : a (M.vert d) = 𝟙_ C)
      (_ : a (M.vert ((M.rot⁻¹ * M.flip) d)) = 𝟙_ C)
      (e : (unitDual C ⊗ signed b (X (M.edge d))) ⊗ 𝟙_ C =
        (((a (M.vert d))ᘁ : C) ⊗ signed b (X (M.edge d))) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))
      (hc : loopColour o a X (M.edge d) = (unitDual C ⊗ X (M.edge d)) ⊗ 𝟙_ C),
      (unitLegIso C (signed b (X (M.edge d)))).hom ≫ eqToHom e ≫ loopConvAux o a X d b h =
        signedMap b ((unitLegIso C (X (M.edge d))).hom ≫ eqToHom hc.symm)
          (eqToHom hc ≫ (unitLegIso C (X (M.edge d))).inv)
  | true, h, _, _, e, hc => by
    dsimp only [loopConvAux, signedMap]
    rw [eqToHom_trans]
    rfl
  | false, h, hT, hH, e, hc => by
    exact unitLeg_negConv (X (M.edge d)) hT hH
      (by rw [loopColour, posDart_edge_of_neg M o h, vert_next_flip, vert_flip_eq_vert_next])
      e _ hc

variable [Preadditive C]

/-- **A vertex away from the loops.** If the loops around all vertices of the face `f` are
coloured by the unit object, the vertex of the graph with loops is the vertex of the graph with
the strands identified with the strands between unit objects. -/
theorem cornerVertex_eq_of_unit_walk (a : V → C) (X : E → C) (f : F)
    (hwalk : ∀ d ∈ walk M (base f), a (M.vert d) = 𝟙_ C ∧
      a (M.vert ((M.rot⁻¹ * M.flip) d)) = 𝟙_ C)
    (hX : ∀ d ∈ walk M (base f), loopColour o a X (M.edge d) = (unitDual C ⊗ X (M.edge d)) ⊗ 𝟙_ C)
    (g : ∀ e, X e ⟶ loopColour o a X e) (g' : ∀ e, loopColour o a X e ⟶ X e)
    (hg : ∀ d (hd : d ∈ walk M (base f)),
      g (M.edge d) = (unitLegIso C (X (M.edge d))).hom ≫ eqToHom (hX d hd).symm ∧
      g' (M.edge d) = eqToHom (hX d hd) ≫ (unitLegIso C (X (M.edge d))).inv)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base a (fun _ => η_ _ _) X f ψ =
      ψ ≫ listMap (fun d => signedMap (o.1 d) (g (M.edge d)) (g' (M.edge d))) (walk M (base f)) :=
          by
  classical
  let s : D → D := ⇑(M.rot⁻¹ * M.flip)
  let q : ∀ w, a w ⟶ 𝟙_ C := fun w => if h : a w = 𝟙_ C then eqToHom h else 0
  let p : ∀ w, ((a w)ᘁ : C) ⟶ 𝟙_ C := fun w =>
    if h : a w = 𝟙_ C then eqToHom (congrArg (fun A : C => (Aᘁ : C)) h) ≫ (unitDualIso C).hom
    else 0
  have hq : ∀ {w} (h : a w = 𝟙_ C), q w = eqToHom h := fun h => dif_pos h
  have hp : ∀ {w} (h : a w = 𝟙_ C),
      p w = eqToHom (congrArg (fun A : C => (Aᘁ : C)) h) ≫ (unitDualIso C).hom := fun h => dif_pos h
  obtain ⟨hb, -⟩ := hwalk (base f) ((mem_walk_iff M _ _).2 rfl)
  have key := dressWord_natural_strand (A := leg M o X) (s := s)
    (P := fun d => ((a (M.vert d))ᘁ : C)) (S := fun d => a (M.vert (s d)))
    (P₂ := fun _ => 𝟙_ C) (S₂ := fun _ => 𝟙_ C)
    (fun d => η_ (a (M.vert (s d))) _) (fun d => p (M.vert d)) (fun d => q (M.vert (s d)))
    (Function.minimalPeriod s (base f)) (base f) (q (M.vert (base f)))
    (pivotalCoevaluation (a (M.vert (base f))))
    (eqToHom (congrArg (fun x => ((a (M.vert x))ᘁ : C) ⊗ a (M.vert (base f)))
      (Function.iterate_minimalPeriod (f := s) (x := base f))) ≫
        ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ))
    (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom
    (by rw [hp hb, hq hb]; exact pivotalCoevaluation_cast_unit hb _)
    (by
      have hx : M.vert (s^[Function.minimalPeriod s (base f)] (base f)) = M.vert (base f) :=
        congrArg M.vert Function.iterate_minimalPeriod
      rw [hp ((congrArg a hx).trans hb), hq hb]
      exact evaluation_cast_unit (congrArg a hx) hb _ _) ψ
  replace key := (key.trans (dressWord_congr s _ _ (κ' := fun _ => (λ_ (𝟙_ C)).inv)
    (fun d hd => by
      obtain ⟨-, h⟩ := hwalk d hd
      rw [hq h, hp h]
      exact coevaluation_cast_unit h _) _ _ _)).trans (dressWord_unit s _ _ ψ)
  have hid : ∀ d ∈ walk M (base f), loopConv o a X d =
      ((p (M.vert d) ▷ leg M o X d) ⊗ₘ q (M.vert (s d))) ≫
        ((unitDualIso C).inv ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) ≫
          (if h : a (M.vert d) = 𝟙_ C ∧ a (M.vert (s d)) = 𝟙_ C then
            eqToHom (show (unitDual C ⊗ leg M o X d) ⊗ 𝟙_ C =
              (((a (M.vert d))ᘁ : C) ⊗ leg M o X d) ⊗ a (M.vert (s d)) by rw [h.1, h.2]) else 0) ≫
            loopConv o a X d := by
    intro d hd
    obtain ⟨h₁, h₂⟩ := hwalk d hd
    rw [dif_pos (show a (M.vert d) = 𝟙_ C ∧ a (M.vert (s d)) = 𝟙_ C from ⟨h₁, h₂⟩), hp h₁, hq h₂]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (_ ⊗ₘ _), unitCast_comp _ h₁ h₂,
      Category.id_comp]
  dsimp only [cornerVertex, cornerDress]
  rw [listMap_congr hid, listMap_comp, ← Category.assoc, key, Category.assoc, ← listMap_comp]
  refine congrArg (ψ ≫ ·) (listMap_congr fun d hd => ?_)
  obtain ⟨h₁, h₂⟩ := hwalk d hd
  rw [dif_pos (show a (M.vert d) = 𝟙_ C ∧ a (M.vert (s d)) = 𝟙_ C from ⟨h₁, h₂⟩), (hg d hd).1,
    (hg d hd).2]
  rw [← unitLeg_loopConvAux o a X d (o.1 d) rfl h₁ h₂ (by rw [h₁, h₂]) (hX d hd)]
  dsimp only [unitLegIso, loopConv]
  rw [tensorHom_id, Category.assoc, Category.assoc, ← rightUnitor_inv_naturality_assoc,
    Category.assoc]

end FurtherTheory.StringNet
