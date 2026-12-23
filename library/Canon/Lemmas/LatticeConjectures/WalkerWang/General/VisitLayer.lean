/-
The layer of one visit at a splitting vertex.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitFirstChord
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitLastChord

/-!
# The layer of a visit at a splitting vertex

With its bundles written as the exit and the entry, combed, the open vertex of a visit at a
splitting root is the family of the string that comes in, walks and leaves, times the twists of
the steps.

## Main results

* `LatticeConjectures.Modular.visitLayer_visitFamily`.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory FusionTheory.SplittingVertex
  BraidSlide

universe u

namespace LatticeConjectures.Modular

section Family

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The family of a visit with its bundles rewritten: the entry's bundles are written at the start
and the exit's at the end. -/
theorem visitFamily_comp_tensorHom (B : T.Braiding) (s : M) {j o : Leg}
    (w : Walk (j, true) (o, true)) (A X : T.Obj) {Lf Ls Rf Rs Wf Ws : T.Obj}
    (xf : exitObj T s o .fst ⟶ Lf) (ef : entryObj T s j .fst ⟶ Rf) (f : Lf ⊗ Rf ⟶ Wf)
    (xs : exitObj T s o .snd ⟶ Ls) (es : entryObj T s j .snd ⟶ Rs) (g : Ls ⊗ Rs ⟶ Ws) :
    (visitFamily B s w).app A X ≫ ((((xf ⊗ₘ ef) ≫ f) ▷ A) ⊗ₘ (((xs ⊗ₘ es) ≫ g) ▷ X)) =
      (α_ _ _ _).hom ≫ exitObj T s o .root ◁
          ((enter s j A X ≫ insMap (simpleObj T s) (ef ▷ A) (es ▷ X) (gap (j, true))) ≫
            (walkHom B (simpleObj T s) (Rf ⊗ A) (Rs ⊗ X) w).hom) ≫
        leave s o (Rf ⊗ A) (Rs ⊗ X) ≫
        (((α_ _ _ _).inv ≫ (xf ▷ Rf ≫ f) ▷ A) ⊗ₘ ((α_ _ _ _).inv ≫ (xs ▷ Rs ≫ g) ▷ X)) := by
  have hpull : ∀ {Y Y' Z Z' W : T.Obj} (x : Y ⟶ Y') (e : Z ⟶ Z') (f : Y' ⊗ Z' ⟶ W) (C : T.Obj),
      (α_ Y Z C).inv ≫ ((x ⊗ₘ e) ≫ f) ▷ C =
        Y ◁ (e ▷ C) ≫ (α_ Y Z' C).inv ≫ (x ▷ Z' ≫ f) ▷ C := fun x e f C => by
    rw [tensorHom_def', comp_whiskerRight, comp_whiskerRight, Category.assoc,
      ← associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
  simp only [visitFamily, Category.assoc, tensorHom_comp_tensorHom, hpull]
  rw [← tensorHom_comp_tensorHom, ← Category.assoc (leave _ _ _ _), ← leave_naturality,
    Category.assoc, ← whiskerLeft_comp_assoc, Category.assoc, ← walkHom_naturality]

/-- Three scaled steps behind an object. -/
theorem whiskerLeft_comp_smul {Y Y' Z Z' C W V V' V₁ Q : T.Obj} {u κ v : ℂ} (a : Z ⊗ C ⟶ V)
    (j : V ⟶ V') (m : V' ⟶ V₁) (e : Z ⟶ Z') (c₀ : Z' ⊗ C ⟶ V') (c₁ : Z' ⊗ C ⟶ V₁)
    (g : Y ⊗ V₁ ⟶ Q) (x : Y ⟶ Y') (f : Y' ⊗ Z' ⟶ W) (G : W ⊗ C ⟶ Q)
    (h₀ : a ≫ j = u • (e ▷ C ≫ c₀)) (h₁ : c₀ ≫ m = κ • c₁)
    (h₂ : (α_ Y Z' C).hom ≫ Y ◁ c₁ ≫ g = v • ((x ▷ Z' ≫ f) ▷ C ≫ G)) :
    (α_ Y Z C).hom ≫ Y ◁ ((a ≫ j) ≫ m) ≫ g = (u * κ * v) • (((x ⊗ₘ e) ≫ f) ▷ C ≫ G) := by
  rw [h₀, Linear.smul_comp, Category.assoc, h₁, Linear.comp_smul, smul_smul,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc, h₂,
    Linear.comp_smul, smul_smul, ← comp_whiskerRight_assoc, tensorHom_def', Category.assoc]

end Family

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {b : {dir : E → D // Γ.IsBranching dir}} {p : P} {r : D}
  {i : ℕ} (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
  (hi : i < L.visitCount p) (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (lab : P → M) (B : T.Braiding)

/-- The position of a stop on a middle is at its leg, outside. -/
theorem stopOf_pos_of_mid {y : Γ.SidePoint L.mid L.corner} (h : y.2.1 = false) :
    (stopOf Γ r y).pos = (legOf Γ r y.1, true) := by
  rw [stopOf]
  simp only [h]
  cases legOf Γ r y.1 <;> rfl

include hΓ hr hin hi hv

/-- **The layer of a visit at a splitting vertex** is the family of the visit times its twists. -/
theorem visitLayer_visitFamily
    {w : Walk (legOf Γ r (L.entryPoint p i).1, true)
      (legOf Γ r (L.exitPoint (L.entryPoint p i)).1, true)}
    (hw : w.steps.map (localOf Γ r) =
      (L.visitSteps b (L.entryPoint p i)).filterMap Sum.getLeft?) (A X : T.Obj) :
    (((exitIso L T lab hΓ hr hin hv .root).hom ⊗ₘ
        (entryIso L T lab hΓ hr hin hv .root).hom) ≫
      combedVisit L b.2 hi T lab B) ▷ (A ⊗ X) ≫
        (visitLayer L T lab B p b.1 r false i).app A X =
      (turnFactor B (lab p) (L.visitSteps b (L.entryPoint p i)) * w.phase B (lab p)) •
        ((visitFamily B (lab p) w).app A X ≫
          ((((((exitIso L T lab hΓ hr hin hv .fst).hom ⊗ₘ
              (entryIso L T lab hΓ hr hin hv .fst).hom) ≫ combedVisit L b.2 hi T lab B) ≫
              eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i)
                (show dartOf Γ r .fst = Γ.firstLeg b.1 r from (if_neg hin).symm))) ▷ A) ⊗ₘ
            (((((exitIso L T lab hΓ hr hin hv .snd).hom ⊗ₘ
              (entryIso L T lab hΓ hr hin hv .snd).hom) ≫ combedVisit L b.2 hi T lab B) ≫
              eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i)
                (show dartOf Γ r .snd = Γ.secondLeg b.1 r from (if_neg hin).symm))) ▷ X))) := by
  classical
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h0 := (L.visitLength_spec (L.entryPoint_side p i)).1
  obtain ⟨w', κ, hw', hs, hm⟩ := exists_passedWalk hΓ hr hin hi lab B hv
    (L.visitLength (L.entryPoint p i) - 1) (Nat.sub_lt h0 Nat.one_pos)
  rw [Nat.sub_add_cancel h0] at hw' hs
  have hP := stopOf_pos_of_mid (r := r) (L.entryPoint_side p i)
  have hQ : (stopOf Γ r (L.chord (L.next^[L.visitLength (L.entryPoint p i) - 1]
      (L.entryPoint p i)))).pos = (legOf Γ r (L.exitPoint (L.entryPoint p i)).1, true) :=
    stopOf_pos_of_mid (L.exitPoint_side (L.entryPoint_side p i))
  revert w'
  rw [hP, hQ]
  intro w' hw' hs hm
  obtain rfl : w = w' := walk_eq_of_map_localOf hΓ w w' (hw.trans hw'.symm)
  have hgauge : ∀ l, ((exitIso L T lab hΓ hr hin hv l).hom ⊗ₘ
        (entryIso L T lab hΓ hr hin hv l).hom) ≫ combedVisit L b.2 hi T lab B =
      (exitGauge lab hΓ hr hin hv l ⊗ₘ entryGauge lab hΓ hr hin hv l) ≫
        bundleShuffle B (pointLabel L lab) (exitSheets L b.1 p (dartOf Γ r l) i)
          (entrySheets L b.1 p (dartOf Γ r l) i)
          (visitWords L p b.1 (dartOf Γ r l) i) := fun l => by
    rw [combedVisit_eq L b.2 hi T lab B]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _)
  have main : (visitFamily B (lab p) w).app A X ≫
        (((((exitIso L T lab hΓ hr hin hv .fst).hom ⊗ₘ
            (entryIso L T lab hΓ hr hin hv .fst).hom) ≫ combedVisit L b.2 hi T lab B) ▷ A) ⊗ₘ
          ((((exitIso L T lab hΓ hr hin hv .snd).hom ⊗ₘ
            (entryIso L T lab hΓ hr hin hv .snd).hom) ≫ combedVisit L b.2 hi T lab B) ▷ X)) =
      (startKink (L := L) (r := r) (p := p) (i := i) B (lab p) * κ *
          chordKink B L r (lab p)
            (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i))) •
        ((((exitIso L T lab hΓ hr hin hv .root).hom ⊗ₘ
            (entryIso L T lab hΓ hr hin hv .root).hom) ≫ combedVisit L b.2 hi T lab B) ▷ (A ⊗ X) ≫
          (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
            (legVertex L b p r i)).app A X) := by
    rw [hgauge, hgauge, hgauge]
    refine (visitFamily_comp_tensorHom B (lab p) w A X _ _ _ _ _ _).trans ?_
    exact whiskerLeft_comp_smul _ _ _ _ _ _ _ _ _ _ (enter_passedVertex hΓ hr hin hv lab B A X)
      ((Category.assoc _ _ _).trans (hm A X)) (leave_passedVertex hΓ hr hin hi hv lab B A X)
  have key : ∀ {d₁ d₂ : D} (e₁ : dartOf Γ r .fst = d₁) (e₂ : dartOf Γ r .snd = d₂),
      (((exitIso L T lab hΓ hr hin hv .root).hom ⊗ₘ
          (entryIso L T lab hΓ hr hin hv .root).hom) ≫
        combedVisit L b.2 hi T lab B) ▷ (A ⊗ X) ≫
          (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
            ⟨visitWords L p b.1 r i, visitWords L p b.1 d₁ i, visitWords L p b.1 d₂ i,
              (legVertex L b p r i).corner⟩).app A X =
        (turnFactor B (lab p) (L.visitSteps b (L.entryPoint p i)) * w.phase B (lab p)) •
          ((visitFamily B (lab p) w).app A X ≫
            ((((((exitIso L T lab hΓ hr hin hv .fst).hom ⊗ₘ
                (entryIso L T lab hΓ hr hin hv .fst).hom) ≫ combedVisit L b.2 hi T lab B) ≫
                eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i) e₁)) ▷ A) ⊗ₘ
              (((((exitIso L T lab hΓ hr hin hv .snd).hom ⊗ₘ
                (entryIso L T lab hΓ hr hin hv .snd).hom) ≫ combedVisit L b.2 hi T lab B) ≫
                eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i) e₂)) ▷ X))) := by
    intro d₁ d₂ e₁ e₂
    subst e₁ e₂
    simp only [eqToHom_refl, Category.comp_id]
    refine Eq.trans ?_ (congrArg (_ • ·) main).symm
    refine Eq.trans ?_ (smul_smul _ _ _).symm
    refine (one_smul ℂ _).symm.trans (congrArg₂ (· • ·) ?_ rfl)
    rw [PlaquetteCurves.visitSteps, PlaquetteCurves.visitPoints]
    linear_combination -hs
  exact key (if_neg hin).symm (if_neg hin).symm

end LatticeConjectures.Modular
