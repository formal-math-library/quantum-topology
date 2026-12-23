/-
The start of a visit at a splitting vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitLegs
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitGauges
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitProgress

/-!
# The start of a visit at a splitting vertex

A string brought in across the leg of the entry, its bundles written as the words of the entry, is
the end of the first chord in front of the entry alone, with the twist of a start on the root.

## Main results

* `LatticeConjectures.Modular.enter_passedVertex`.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory FusionTheory.SplittingVertex
  BraidSlide

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {b : {dir : E → D // Γ.IsBranching dir}} {p : P} {r : D}
  {i : ℕ}

/-- Before the first chord of a visit no corner is passed. -/
theorem passedVertex_zero_corner : (passedVertex L b p r i 0).corner = fun _ => [] := by
  classical
  have hside := L.entryPoint_side p i
  funext j
  refine List.filter_eq_nil_iff.2 fun w hw => ?_
  have hw' := (mem_sideWord.1 (List.mem_filter.1 (List.mem_filter.1 hw).1).1).2.1
  simp only [passedPoint, List.iterate, List.mem_singleton, List.not_mem_nil, or_false,
    decide_eq_true_eq]
  rintro rfl
  simp [hside] at hw'

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
  (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r) (lab : P → M) (B : T.Braiding)
include hΓ hr hin hv

/-- **The start of a visit**: the end of the first chord in front of the entry. -/
theorem enter_passedVertex (A X : T.Obj) :
    letI := B.braidedCategory
    enter (lab p) (legOf Γ r (L.entryPoint p i).1) A X ≫
        insMap (simpleObj T (lab p)) (entryGauge lab hΓ hr hin hv .fst ▷ A)
          (entryGauge lab hΓ hr hin hv .snd ▷ X)
          (gap (legOf Γ r (L.entryPoint p i).1, true)) =
      startKink (L := L) (r := r) (p := p) (i := i) B (lab p) •
        (entryGauge lab hΓ hr hin hv .root ▷ (A ⊗ X) ≫
          capRoot (pointLabel_joinPoint (L := L) lab) B (entrySheets L b.1 p r i)
            (endVertex (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
              (passedVertex L b p r i 0) (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab 0)
              (L.entryPoint p i).2.2.1 A X) ≫
          (place (L.entryPoint p i).2.2.1 (simpleObj T (lab p))
            [wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .fst) i) ⊗ A,
              wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .snd) i) ⊗ X]
            (gap (legOf Γ r (L.entryPoint p i).1, true))).hom) := by
  classical
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hside := L.entryPoint_side p i
  have hC := passedVertex_zero_corner (L := L) (b := b) (p := p) (r := r) (i := i)
  have hpt := pointLabel_entryPoint (L := L) (p := p) (i := i) lab
  have key : ∀ (j : Leg) (hj : legOf Γ r (L.entryPoint p i).1 = j)
      (e : ∀ l, entryObj T (lab p) j l ⟶
        wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r l) i)),
      (∀ l, e l = eqToHom (by rw [hj]) ≫ entryGauge lab hΓ hr hin hv l) →
      enter (lab p) j A X ≫
          insMap (simpleObj T (lab p)) (e .fst ▷ A) (e .snd ▷ X) (gap (j, true)) =
        startKink (L := L) (r := r) (p := p) (i := i) B (lab p) •
          (e .root ▷ (A ⊗ X) ≫
            capRoot (pointLabel_joinPoint (L := L) lab) B (entrySheets L b.1 p r i)
              (endVertex (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab false) B
                (passedVertex L b p r i 0)
                (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab 0)
                (L.entryPoint p i).2.2.1 A X) ≫
            (place (L.entryPoint p i).2.2.1 (simpleObj T (lab p))
              [wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .fst) i) ⊗ A,
                wordBundle T (pointLabel L lab) (entrySheets L b.1 p (dartOf Γ r .snd) i) ⊗ X]
              (gap (j, true))).hom) := by
    intro j hj e he
    have hnil : ∀ l, legOf Γ r (L.entryPoint p i).1 ≠ l → ∀ h,
        ∃ hs : entrySheets L b.1 p (dartOf Γ r l) i = fun _ => [],
          eqToHom h ≫ e l ≫ eqToHom (congrArg (wordBundle T (pointLabel L lab)) hs) =
            emptyBundle (pointLabel L lab) rfl := fun l hl h => by
      obtain ⟨hs, hg⟩ := entryGauge_of_ne lab hΓ hr hin hv hl
      exact ⟨hs, by rw [he, Category.assoc, eqToHom_trans_assoc]; exact hg⟩
    have hone : ∀ (a : Γ.SidePoint L.mid L.corner), edgePoint L b.1 (L.entryPoint p i) = a →
        ∀ {Y : T.Obj} (hY : Y = entryObj T (lab p) j j)
          (hp : Y = pointObj T (pointLabel L lab a)),
          ∃ hs : entrySheets L b.1 p (dartOf Γ r j) i = singleWords a.2.2.1 a,
            eqToHom hY ≫ e j ≫ eqToHom (congrArg (wordBundle T (pointLabel L lab)) hs) =
              eqToHom hp ≫ (singleBundle T (pointLabel L lab) a a.2.2.1).hom := by
      intro a ha Y hY hp
      subst ha
      obtain ⟨hs, hg⟩ := entryGauge_of_eq lab hΓ hr hin hv hj
        (hY.trans (by rw [hj])) hp
      exact ⟨hs, by rw [he, Category.assoc, eqToHom_trans_assoc]; exact hg⟩
    cases j
    · have hroot : (L.entryPoint p i).1 = r := by
        rw [← dartOf_legOf hΓ hv, hj]; rfl
      obtain ⟨hF, hef⟩ := hnil .fst (by rw [hj]; decide) rfl
      obtain ⟨hS, hes⟩ := hnil .snd (by rw [hj]; decide) rfl
      have hx' : pointLabel L lab (joinPoint (L.entryPoint p i)) = (lab p, true) := by
        rw [pointLabel_joinPoint, hpt]; rfl
      obtain ⟨hR, her⟩ := hone _ (edgePoint_eq_join hΓ hr hin hv hj)
        (Y := simpleObj T (lab p)) rfl (congrArg (pointObj T) hx').symm
      replace hef := (Category.id_comp _).symm.trans hef
      replace hes := (Category.id_comp _).symm.trans hes
      replace her := (Category.id_comp _).symm.trans her
      revert hR
      rw [(joinPoint_mid hside).2.2]
      intro hR her
      have h := enter_endVertex_root (T := T) (pointLabel_joinPoint (L := L) lab)
        (pointLabel_vertexChord lab false) B (involutive_vertexChord false)
        (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab 0) (L.entryPoint p i).2.2.1
        (L.chord_chord _) hC A X (joinPoint_joinPoint _) hx' hR hF hS her hef hes
        (cupAt_comp_crossing B (pointLabel_vertexChord lab false)
          (congrArg Prod.fst (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab 0))
          (involutive_vertexChord false _) (L.entryPoint p i).2.2.1)
      rw [startKink, if_pos hroot, ← one_smul ℂ (enter (lab p) .root A X ≫ _),
        ← turnPhase_mul_not B (L.entryPoint p i).2.2.1 (lab p), mul_smul]
      exact congrArg (turnPhase B (L.entryPoint p i).2.2.1 (lab p) • ·) h
    · have hroot : (L.entryPoint p i).1 ≠ r := fun h => by
        rw [h, show legOf Γ r r = Leg.root from legOf_dartOf hΓ r .root] at hj
        exact Leg.noConfusion hj
      obtain ⟨hR, her⟩ := hnil .root (by rw [hj]; decide) rfl
      obtain ⟨hS, hes⟩ := hnil .snd (by rw [hj]; decide) rfl
      obtain ⟨hF, hef⟩ := hone _ (edgePoint_eq_self hΓ hr hin hv (by rw [hj]; decide))
        (Y := simpleObj T (T.dual (lab p))) rfl (congrArg (pointObj T) hpt).symm
      replace her := (Category.id_comp _).symm.trans her
      replace hes := (Category.id_comp _).symm.trans hes
      replace hef := (Category.id_comp _).symm.trans hef
      rw [startKink, if_neg hroot, one_smul]
      exact enter_endVertex_fst (T := T) (pointLabel_joinPoint (L := L) lab)
        (pointLabel_vertexChord lab false) B
        (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab 0) (L.entryPoint p i).2.2.1
        (L.chord_chord _) hC A X hpt hR hF hS her hef hes
    · have hroot : (L.entryPoint p i).1 ≠ r := fun h => by
        rw [h, show legOf Γ r r = Leg.root from legOf_dartOf hΓ r .root] at hj
        exact Leg.noConfusion hj
      obtain ⟨hR, her⟩ := hnil .root (by rw [hj]; decide) rfl
      obtain ⟨hF, hef⟩ := hnil .fst (by rw [hj]; decide) rfl
      obtain ⟨hS, hes⟩ := hone _ (edgePoint_eq_self hΓ hr hin hv (by rw [hj]; decide))
        (Y := simpleObj T (T.dual (lab p))) rfl (congrArg (pointObj T) hpt).symm
      replace her := (Category.id_comp _).symm.trans her
      replace hef := (Category.id_comp _).symm.trans hef
      replace hes := (Category.id_comp _).symm.trans hes
      rw [startKink, if_neg hroot, one_smul]
      exact enter_endVertex_snd (T := T) (pointLabel_joinPoint (L := L) lab)
        (pointLabel_vertexChord lab false) B
        (pointLabel_chord_iterate (L := L) (p := p) (i := i) lab 0) (L.entryPoint p i).2.2.1
        (L.chord_chord _) hC A X hpt hR hF hS her hef hes
  exact key _ rfl (entryGauge lab hΓ hr hin hv) fun l => by simp

end LatticeConjectures.Modular
