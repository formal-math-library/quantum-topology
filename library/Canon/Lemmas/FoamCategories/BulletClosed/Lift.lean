/-
Retracts of ladders of words onto webs, and their mates.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.FromDiagram
import Canon.Lemmas.FoamCategories.Foamation.NestedBlisters
import Canon.Lemmas.FoamCategories.Invariance.FoamRetracts

/-!
# Lifts of webs to words

A lift of a web is a word of letters through bounded weights whose ladder retracts onto the web,
with an idempotent that comes from a diagram.  Lifts compose, and the mate of a lift of an upward
word lifts the adjoint web.

* `FoamCat.IsWordLift`: the notion.
* `FoamCat.IsWordLift.comp`: composites.
* `FoamCat.IsWordLift.exists_mate`: the lift of the adjoint web, with which the unit and the counit
  come from diagrams, by a homogeneous inclusion.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

variable (k n) in
/-- The word `x` from `lam` to `mu` lifts the web `w`: its ladder retracts onto `w` by `u` and `v`
and the idempotent comes from a diagram. -/
structure IsWordLift (lam mu : Fin m → ℤ) (x : List (Letter (Fin (m - 1)))) (w : List WebStep)
    (u v : FoamCell k) : Prop where
  /-- The word passes bounded weights. -/
  bounded : WordBounded n x lam
  /-- The word leads to `mu`. -/
  act : wordAct (act (glRoot m)) x lam = mu
  /-- The web leads to the labels of `mu`. -/
  web_act : wordAct (webAct n) w (weightLabels n lam) = weightLabels n mu
  /-- The inclusion of the web. -/
  u_mem : u ∈ foamCells k n (weightLabels n lam) w (rungWord n x lam)
  /-- The projection onto the web. -/
  v_mem : v ∈ foamCells k n (weightLabels n lam) (rungWord n x lam) w
  /-- The retraction. -/
  retract : FoamEq k n (weightLabels n lam) w w (u * v) 1
  /-- The idempotent comes from a diagram. -/
  idem : FromDiagram k n lam x x (v * u)

namespace IsWordLift

variable {lam mu nu : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))} {w z : List WebStep}
  {u v u' v' : FoamCell k}

/-- The empty web. -/
theorem nil (h : IsBounded n lam) : IsWordLift k n lam lam [] [] 1 1 :=
  ⟨h, rfl, rfl, one_mem_cells _ _, one_mem_cells _ _, .of_eq (one_mul 1), by
    rw [one_mul]; exact .one⟩

/-- **Lifts compose.** -/
theorem comp (h : IsWordLift k n lam mu x w u v) (h' : IsWordLift k n mu nu y z u' v') :
    IsWordLift k n lam nu (y ++ x) (z ++ w)
      (PresentedBicategory.whisk k [] w u' *
        PresentedBicategory.whisk k (rungWord n y mu) [] u)
      (PresentedBicategory.whisk k (rungWord n y mu) [] v *
        PresentedBicategory.whisk k [] w v') := by
  have hr : rungWord n (y ++ x) lam = rungWord n y mu ++ rungWord n x lam :=
    rungWord_append_of_eq n h.act
  have hxw : wordAct (webAct n) (rungWord n x lam) (weightLabels n lam) = weightLabels n mu := by
    rw [wordAct_rungWord_of_bounded h.bounded, h.act]
  set o := weightLabels n lam
  set Y := rungWord n y mu
  set X := rungWord n x lam
  have a₁ : whisk k [] w u' ∈ foamCells k n o (z ++ w) (Y ++ w) :=
    whisk_mem _ _ h'.u_mem h.web_act (by simp) (by simp [Y])
  have a₂ : whisk k Y [] u ∈ foamCells k n o (Y ++ w) (Y ++ X) :=
    whisk_mem _ _ h.u_mem rfl (by simp) (by simp [X])
  have b₁ : whisk k Y [] v ∈ foamCells k n o (Y ++ X) (Y ++ w) :=
    whisk_mem _ _ h.v_mem rfl (by simp [X]) (by simp)
  have b₂ : whisk k [] w v' ∈ foamCells k n o (Y ++ w) (z ++ w) :=
    whisk_mem _ _ h'.v_mem h.web_act (by simp [Y]) (by simp)
  have eY := h.retract.whisk (o := o) Y [] rfl (X := Y ++ w) (Y := Y ++ w) (by simp) (by simp)
  have ew := h'.retract.whisk (o := o) [] w h.web_act (X := z ++ w) (Y := z ++ w) (by simp)
    (by simp)
  rw [map_mul, map_one] at eY ew
  refine ⟨(Translation.good_append _ _).2 ⟨h.bounded, h.act ▸ h'.bounded⟩, ?_, ?_,
    hr ▸ mul_mem_cells a₁ a₂, hr ▸ mul_mem_cells b₁ b₂, ?_, ?_⟩
  · rw [wordAct_append, h.act, h'.act]
  · rw [wordAct_append, h.web_act, h'.web_act]
  · have e := (FoamEq.mul_left a₁ eY).mul_right b₂
    simp only [mul_assoc, one_mul] at e ⊢
    exact e.trans ew
  · have t₁ := h.idem.whisk y [] h.bounded.source rfl
    have t₂ := (h.act.symm ▸ h'.idem).whisk [] x h.bounded (by rw [h.act])
    simp only [List.append_nil, List.nil_append, h.act, rungWord, map_mul] at t₁ t₂
    refine (t₁.mul (t₂.mul t₁)).congr ?_
    rw [hr]
    have m₁ : whisk k [] w (v' * u') ∈ foamCells k n o (Y ++ w) (Y ++ w) :=
      whisk_mem _ _ (mul_mem_cells h'.v_mem h'.u_mem) h.web_act (by simp [Y]) (by simp [Y])
    have hex : FoamEq k n o (Y ++ X) (Y ++ w)
        (whisk k [] X (v' * u') * whisk k Y [] v) (whisk k Y [] v * whisk k [] w (v' * u')) :=
      FoamEq.exchange h.v_mem hxw (mul_mem_cells h'.v_mem h'.u_mem)
    have e₁ := FoamEq.mul_left b₁ (FoamEq.mul_left a₂ (hex.mul_right a₂))
    have e₂ := FoamEq.mul_left b₁ (eY.mul_right (mul_mem_cells m₁ a₂))
    simp only [map_mul, mul_assoc, one_mul] at e₁ e₂ ⊢
    exact (e₁.trans e₂).symm

/-- **The mate of a lift of an upward word** by a homogeneous projection lifts the adjoint web by a
homogeneous inclusion, and with it the unit and the counit come from diagrams. -/
theorem exists_mate (h : IsWordLift k n lam mu x w u v) (hx : ∀ l ∈ x, l.1 = 1) {w' : List WebStep}
    {η ε : FoamCell k} (hW : IsWebAdjoint k n (weightLabels n lam) (weightLabels n mu) w w' η ε)
    {p q : ℤ} (hv : FoamHomogeneous.IsDeg v p) (hε : FoamHomogeneous.IsDeg ε q) :
    ∃ u' v' : FoamCell k, IsWordLift k n mu lam (reverseWord x) w' u' v' ∧
      FromDiagram k n lam [] (reverseWord x ++ x) (η * (PresentedBicategory.whisk k [] w u' *
        PresentedBicategory.whisk k (rungWord n (reverseWord x) mu) [] u)) ∧
      FromDiagram k n mu (x ++ reverseWord x) []
        ((PresentedBicategory.whisk k (rungWord n x lam) [] v' *
          PresentedBicategory.whisk k [] w' v) * ε) ∧ ∃ d, FoamHomogeneous.IsDeg u' d := by
  obtain ⟨hb, ηX, εX, -, -, hX, -, dη, dε, -, -, d, hd⟩ :=
    exists_adjunctions_fromDiagram (k := k) hx h.bounded
  have hback := wordAct_reverseWord x lam
  rw [h.act] at hb hX dε hback
  set Y := rungWord n (reverseWord x) mu
  set X := rungWord n x lam
  let u' := foamMate Y w' ηX ε v
  let v' := foamMate w' Y η εX u
  have mu' : u' ∈ foamCells k n (weightLabels n mu) w' Y := foamMate_mem hX hW h.v_mem
  have mv' : v' ∈ foamCells k n (weightLabels n mu) Y w' := foamMate_mem hW hX h.u_mem
  have hxy : wordAct (KacMoody.act (glRoot m)) x
      (wordAct (KacMoody.act (glRoot m)) (reverseWord x) mu) = mu := by
    rw [hback, h.act]
  have t₁ : FromDiagram k n mu ([] ++ [] ++ reverseWord x)
      ([] ++ (reverseWord x ++ x) ++ reverseWord x)
      (PresentedBicategory.whisk k [] Y ηX) := by
    have e := FromDiagram.whisk (x := []) (y := reverseWord x ++ x) (ρ := ηX) [] (reverseWord x) hb
      (by simp [wordAct_append, hback, h.act]) (hback.symm ▸ dη)
    simpa only [rungWord] using e
  have t₂ : FromDiagram k n mu (reverseWord x ++ x ++ reverseWord x)
      (reverseWord x ++ x ++ reverseWord x) (PresentedBicategory.whisk k Y Y (v * u)) := by
    have e := FromDiagram.whisk (x := x) (y := x) (ρ := v * u) (reverseWord x) (reverseWord x) hb
      rfl (hback.symm ▸ h.idem)
    simpa only [wordAct_append, hback, h.act] using e
  have t₃ : FromDiagram k n mu (reverseWord x ++ (x ++ reverseWord x) ++ [])
      (reverseWord x ++ [] ++ []) (PresentedBicategory.whisk k Y [] εX) := by
    have e := FromDiagram.whisk (x := x ++ reverseWord x) (y := []) (ρ := εX) (reverseWord x) []
      hb.source (by simp [wordAct_append, hback, h.act]) dε
    simpa only [List.append_nil, wordAct_append, hback, h.act, rungWord] using e
  simp only [List.append_nil, List.nil_append, List.append_assoc] at t₁ t₂ t₃
  have hrY : rungWord n (reverseWord x) mu = Y := rfl
  have didem : FromDiagram k n mu (reverseWord x) (reverseWord x) (v' * u') :=
    ((t₁.mul t₂).mul t₃).congr (foamMate_mul hX hW hX h.v_mem h.u_mem)
  refine ⟨u', v', ⟨hb, hback, hW.act_right, mu', mv', ?_, didem⟩, ?_, ?_, _,
    HasRetractOfDeg.isDeg_foamMate hd hε hv⟩
  · exact (foamMate_mul hW hX hW h.u_mem h.v_mem).trans
      ((foamMate_congr hW hW h.retract).trans (foamMate_one hW))
  · -- the unit
    have e₁ := FromDiagram.whisk (x := reverseWord x) (y := reverseWord x) (ρ := v' * u') [] x
      h.bounded rfl (h.act.symm ▸ didem)
    simp only [List.nil_append] at e₁
    refine (dη.mul e₁).congr ?_
    rw [rungWord_append_of_eq n h.act, hrY]
    have m₁ : PresentedBicategory.whisk k [] w u' ∈ foamCells k n (weightLabels n lam) (w' ++ w)
        (Y ++ w) := whisk_mem _ _ mu' h.web_act (by simp) (by simp)
    have m₂ : PresentedBicategory.whisk k [] X u' ∈ foamCells k n (weightLabels n lam) (w' ++ X)
        (Y ++ X) := whisk_mem _ _ mu' (by rw [wordAct_rungWord_of_bounded h.bounded, h.act])
          (by simp [X]) (by simp [X])
    have ex : FoamEq k n (weightLabels n lam) (w' ++ w) (Y ++ X)
        (PresentedBicategory.whisk k [] w u' * PresentedBicategory.whisk k Y [] u)
        (PresentedBicategory.whisk k w' [] u * PresentedBicategory.whisk k [] X u') :=
      FoamEq.exchange h.u_mem h.web_act mu'
    have g₁ := FoamEq.mul_left hW.unit_mem ex
    have g₂ := (unit_mul_whisk_foamMate hW hX h.u_mem).symm.mul_right m₂
    simp only [map_mul, mul_assoc] at g₁ g₂ ⊢
    exact g₁.trans g₂
  · -- the counit
    have e₁ := FromDiagram.whisk (x := reverseWord x) (y := reverseWord x) (ρ := v' * u') x []
      hb.source rfl didem
    simp only [List.append_nil, rungWord, hback] at e₁
    refine (e₁.mul dε).congr ?_
    rw [rungWord_append_of_eq n hback, hrY]
    have m₁ : PresentedBicategory.whisk k X [] v' ∈ foamCells k n (weightLabels n mu) (X ++ Y)
        (X ++ w') := whisk_mem _ _ mv' rfl (by simp [Y]) (by simp)
    have g := FoamEq.mul_left m₁ (whisk_foamMate_mul_counit hX hW h.v_mem).symm
    simp only [map_mul, mul_assoc] at g ⊢
    exact g

end IsWordLift

end FoamCat
