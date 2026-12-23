/-
The square of local states at an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiSquares
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalShiftedFamily

/-!
# The family of squares at an antiparallel bigon

With the bigon local, the four local states at it are `![0, 1]`, `![0, 0]`, `![1, 1]` and
`![1, 0]`, and the differential between them consists of the maps of membranes, one with a sign.
Natural squares with these steps give the contraction to the bigon pulled straight.

* `GlFoam.DrawnDiagram.BigonStraightening.component_first`,
  `GlFoam.DrawnDiagram.BigonStraightening.component_last`: the four steps.
* `GlFoam.DrawnDiagram.BigonStraightening.component_square`: they anticommute.
* `GlFoam.DrawnDiagram.BigonStraightening.LocalSquares`: natural squares at the bigon.
* `GlFoam.DrawnDiagram.BigonStraightening.hasContraction_of_squares`: the contraction.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-- Squares whose steps are the differential of a family and whose derived maps are natural give a
contraction to another family. -/
theorem StateFamily.nonempty_bigonContraction_of_squares {k R : Type} [CommRing k] [CommRing R]
    {O Λ Λ' : Type} [DecidableEq Λ] [DecidableEq Λ'] {M : O → Λ → Type}
    [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
    {M' : O → Λ' → Type} [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)]
    [∀ o l, Module k (M' o l)] {F : StateFamily k R M} {F' : StateFamily k R M'} {a y z c : Λ}
    {x : Λ'} (S : ∀ o, BigonSquare R (M o a) (M o y) (M o z) (M o c) (M' o x))
    (hr : IsNaturalMap F F (-1) (fun o =>
        (LinearMap.single R _ a).comp ((S o).retr₁.comp (LinearMap.proj y))) ∧
      IsNaturalMap F F (-1) fun o =>
        (LinearMap.single R _ a).comp ((S o).retr₂.comp (LinearMap.proj z)))
    (hs : IsNaturalMap F F (-1) (fun o =>
        (LinearMap.single R _ y).comp ((S o).sect₁.comp (LinearMap.proj c))) ∧
      IsNaturalMap F F (-1) fun o =>
        (LinearMap.single R _ z).comp ((S o).sect₂.comp (LinearMap.proj c)))
    (hi : IsNaturalMap F' F 0 (fun o =>
        (LinearMap.single R _ y).comp ((S o).incl₁.comp (LinearMap.proj x))) ∧
      IsNaturalMap F' F 0 fun o =>
        (LinearMap.single R _ z).comp ((S o).incl₂.comp (LinearMap.proj x)))
    (hp : IsNaturalMap F F' 0 (fun o =>
        (LinearMap.single R _ x).comp ((S o).proj₁.comp (LinearMap.proj y))) ∧
      IsNaturalMap F F' 0 fun o =>
        (LinearMap.single R _ x).comp ((S o).proj₂.comp (LinearMap.proj z)))
    (h₁ : ∀ o, (S o).first₁ = F.component o a y) (h₂ : ∀ o, (S o).first₂ = F.component o a z)
    (h₃ : ∀ o, (S o).last₁ = F.component o y c) (h₄ : ∀ o, (S o).last₂ = F.component o z c) :
    Nonempty (BigonContraction F F' a y z c x) :=
  ⟨{sY := fun o => (S o).retr₁
    sZ := fun o => (S o).retr₂
    tY := fun o => (S o).sect₁
    tZ := fun o => (S o).sect₂
    iY := fun o => (S o).incl₁
    iZ := fun o => (S o).incl₂
    pY := fun o => (S o).proj₁
    pZ := fun o => (S o).proj₂
    natural_sY := hr.1
    natural_sZ := hr.2
    natural_tY := hs.1
    natural_tZ := hs.2
    natural_iY := hi.1
    natural_iZ := hi.2
    natural_pY := hp.1
    natural_pZ := hp.2
    left := fun o v => by rw [← h₁, ← h₂]; exact (S o).retr_diff v
    right := fun o v => by rw [← h₃, ← h₄]; exact (S o).diff_sect v
    project := fun o v => (S o).proj_incl v
    step_incl := fun o v => by rw [← h₃, ← h₄]; exact (S o).diff_incl v
    back_incl := fun o v => (S o).retr_incl v
    project_back := fun o v => (S o).proj_sect v
    back_back := fun o v => (S o).retr_sect v
    split_yy := fun o v => by
      rw [← h₁, ← h₃]
      simpa using (S o).fst_total v 0
    split_zy := fun o v => by
      rw [← h₁, ← h₄]
      simpa using (S o).fst_total 0 v
    split_yz := fun o v => by
      rw [← h₂, ← h₃]
      simpa using (S o).snd_total v 0
    split_zz := fun o v => by
      rw [← h₂, ← h₄]
      simpa using (S o).snd_total 0 v }⟩

namespace DrawnDiagram

section Natural

variable {p q : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings)

/-- Local choices that differ by one at one crossing differ there alone. -/
theorem splitState_raise {m m' : Fin q → Fin 2} (i : Fin q) (o : Fin p → Fin 2)
    (hoff : ∀ j, j ≠ i → m' j = m j) (hi : (m' i : ℕ) = m i + 1) :
    (∀ d, d ≠ e (.inr i) → splitState hD e (o, m') d = splitState hD e (o, m) d) ∧
      (splitState hD e (o, m') (e (.inr i)) : ℕ) =
        splitState hD e (o, m) (e (.inr i)) + 1 := by
  refine ⟨fun d hd => ?_, by rw [val_splitState, val_splitState]; exact hi⟩
  obtain ⟨a, rfl⟩ := e.surjective d
  apply Fin.ext
  rw [val_splitState, val_splitState]
  rcases a with b | j
  · rfl
  · exact congrArg Fin.val (hoff j fun hj => hd (by rw [hj]))

end Natural

namespace BigonStraightening

variable {E D : DrawnDiagram} {A B : Fin D.numCrossings} {l : Bool}
  (S : BigonStraightening E D A B l) (hD : ∀ x, D.colour x = 1) (N : ℕ)
  (o : Fin E.numCrossings → Fin 2)

/-- The first two steps: the membrane down at `B` and the one up at `A`. -/
theorem component_first :
    (localFamily hD S.split N ℤ).component o ![0, 1] ![0, 0] =
        fallMap N (splitState_raise hD S.split 1 o (m := ![0, 0]) (m' := ![0, 1]) (by decide)
          (by decide)).1
          (splitState_raise hD S.split 1 o (m := ![0, 0]) (m' := ![0, 1]) (by decide)
          (by decide)).2 ∧
      (localFamily hD S.split N ℤ).component o ![0, 1] ![1, 1] =
        riseMap N (splitState_raise hD S.split 0 o (m := ![0, 1]) (m' := ![1, 1]) (by decide)
          (by decide)).1
          (splitState_raise hD S.split 0 o (m := ![0, 1]) (m' := ![1, 1]) (by decide)
          (by decide)).2 := by
  constructor
  · obtain ⟨off, up⟩ := splitState_raise hD S.split 1 o (m := ![0, 0]) (m' := ![0, 1]) (by decide)
      (by decide)
    have hp : D.IsPositive (S.split (.inr 1)) := S.bigon.positive
    have hst : D.IsStepAt (S.split (.inr 1)) (splitState hD S.split (o, ![0, 1]))
        (splitState hD S.split (o, ![0, 0])) :=
      ⟨fun d hd => (off d hd).symm, by rw [if_pos hp]; exact up⟩
    refine LinearMap.ext fun x => (localFamily_diff_apply hD S.split N ℤ hst x).trans ?_
    rw [stepFoam, dif_pos hp, show outerSign 1 ![(0 : Fin 2), 1] = 1 from rfl, one_smul]
    rfl
  · obtain ⟨off, up⟩ := splitState_raise hD S.split 0 o (m := ![0, 1]) (m' := ![1, 1]) (by decide)
      (by decide)
    have hp : ¬ D.IsPositive (S.split (.inr 0)) := S.bigon.negative
    have hst : D.IsStepAt (S.split (.inr 0)) (splitState hD S.split (o, ![0, 1]))
        (splitState hD S.split (o, ![1, 1])) := ⟨off, by rw [if_neg hp]; exact up⟩
    refine LinearMap.ext fun x => (localFamily_diff_apply hD S.split N ℤ hst x).trans ?_
    rw [stepFoam, dif_neg hp, show outerSign 0 ![(0 : Fin 2), 1] = 1 from rfl, one_smul]
    rfl

/-- The last two steps: the membrane up at `A` and, with a sign, the one down at `B`. -/
theorem component_last :
    (localFamily hD S.split N ℤ).component o ![0, 0] ![1, 0] =
        riseMap N (splitState_raise hD S.split 0 o (m := ![0, 0]) (m' := ![1, 0]) (by decide)
          (by decide)).1
          (splitState_raise hD S.split 0 o (m := ![0, 0]) (m' := ![1, 0]) (by decide)
          (by decide)).2 ∧
      (localFamily hD S.split N ℤ).component o ![1, 1] ![1, 0] =
        -fallMap N (splitState_raise hD S.split 1 o (m := ![1, 0]) (m' := ![1, 1]) (by decide)
          (by decide)).1
          (splitState_raise hD S.split 1 o (m := ![1, 0]) (m' := ![1, 1]) (by decide)
          (by decide)).2 := by
  constructor
  · obtain ⟨off, up⟩ := splitState_raise hD S.split 0 o (m := ![0, 0]) (m' := ![1, 0]) (by decide)
      (by decide)
    have hp : ¬ D.IsPositive (S.split (.inr 0)) := S.bigon.negative
    have hst : D.IsStepAt (S.split (.inr 0)) (splitState hD S.split (o, ![0, 0]))
        (splitState hD S.split (o, ![1, 0])) := ⟨off, by rw [if_neg hp]; exact up⟩
    refine LinearMap.ext fun x => (localFamily_diff_apply hD S.split N ℤ hst x).trans ?_
    rw [stepFoam, dif_neg hp, show outerSign 0 ![(0 : Fin 2), 0] = 1 from rfl, one_smul]
    rfl
  · obtain ⟨off, up⟩ := splitState_raise hD S.split 1 o (m := ![1, 0]) (m' := ![1, 1]) (by decide)
      (by decide)
    have hp : D.IsPositive (S.split (.inr 1)) := S.bigon.positive
    have hst : D.IsStepAt (S.split (.inr 1)) (splitState hD S.split (o, ![1, 1]))
        (splitState hD S.split (o, ![1, 0])) :=
      ⟨fun d hd => (off d hd).symm, by rw [if_pos hp]; exact up⟩
    refine LinearMap.ext fun x => (localFamily_diff_apply hD S.split N ℤ hst x).trans ?_
    rw [stepFoam, dif_pos hp, show outerSign 1 ![(1 : Fin 2), 1] = -1 from rfl, neg_one_smul]
    rfl

/-- The four steps anticommute. -/
theorem component_square
    (x : StateSpace N ℤ (D.resolution (splitState hD S.split (o, ![0, 1])))) :
    (localFamily hD S.split N ℤ).component o ![0, 0] ![1, 0]
        ((localFamily hD S.split N ℤ).component o ![0, 1] ![0, 0] x) +
      (localFamily hD S.split N ℤ).component o ![1, 1] ![1, 0]
        ((localFamily hD S.split N ℤ).component o ![0, 1] ![1, 1] x) = 0 := by
  classical
  have hF := isNaturalComplex_localFamily hD S.split (D.isComplex N ℤ) (k := ℤ)
  have key := congrFun (hF.2 o (Pi.single ![0, 1] x)) ![1, 0]
  rw [StateFamily.diff_apply, Finset.sum_eq_add ![0, 0] ![1, 1] (by decide) (fun m _ hm => ?_)
    (by simp) (by simp)] at key
  · exact key
  · refine StateFamily.component_eq_zero hF ?_ _
    rw [localFamily_deg_split, localFamily_deg_split]
    revert m
    decide

/-- The powers of `q` of the choices at the bigon. -/
theorem stateShift_split (m : Fin 2 → Fin 2) :
    D.stateShift N (splitState hD S.split (o, m)) =
      E.stateShift N (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0)) +
        (((m 1 : Fin 2) : ℤ) - ((m 0 : Fin 2) : ℤ)) := by
  refine (S.stateShift_eq hD N (a := ((m 0 : Fin 2) : ℕ)) (b := ((m 1 : Fin 2) : ℕ))
    (r := splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0))
    ⟨fun d => ?_, ?_, ?_⟩).trans (by simp)
  · exact (val_splitState hD S.split (o, m) (.inl d)).trans
      (val_splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0) (.inl d)).symm
  · exact val_splitState hD S.split (o, m) (.inr 0)
  · exact val_splitState hD S.split (o, m) (.inr 1)

variable {S hD N}

/-- The squares of resolutions at the bigon. -/
abbrev LocalSquares (S : BigonStraightening E D A B l) (hD : ∀ x, D.colour x = 1) (N : ℕ) : Type :=
  BigonSquares
    (A := fun o => D.resolution (splitState hD S.split (o, ![0, 1])))
    (Y := fun o => D.resolution (splitState hD S.split (o, ![0, 0])))
    (Z := fun o => D.resolution (splitState hD S.split (o, ![1, 1])))
    (C := fun o => D.resolution (splitState hD S.split (o, ![1, 0])))
    (V := fun o => E.resolution
      (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0)))
    (fun o o' => splitTransition hD S.split N ℤ (o, ![0, 1]) (o', ![0, 1]))
    (fun o o' => splitTransition hD S.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
    (fun o o' => splitTransition hD S.split N ℤ (o, ![1, 1]) (o', ![1, 1]))
    (fun o o' => splitTransition hD S.split N ℤ (o, ![1, 0]) (o', ![1, 0]))
    (fun o o' => splitTransition (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) N ℤ
      (o, Fin.elim0) (o', Fin.elim0))

/-- A map between local choices at the bigon that commutes with the outer steps and shifts as they
do is natural. -/
theorem isNaturalMap_local {n : ℤ} {m m' : Fin 2 → Fin 2}
    {φ : ∀ o, StateSpace N ℤ (D.resolution (splitState hD S.split (o, m))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (splitState hD S.split (o, m')))}
    (hn : ((m' 0 : Fin 2) : ℤ) - ((m' 1 : Fin 2) : ℤ) =
      ((m 0 : Fin 2) : ℤ) - ((m 1 : Fin 2) : ℤ) + n)
    (h : IsShiftedFamily (fun o o' => splitTransition hD S.split N ℤ (o, m) (o', m))
      (fun o o' => splitTransition hD S.split N ℤ (o, m') (o', m')) n φ) :
    StateFamily.IsNaturalMap (localFamily hD S.split N ℤ) (localFamily hD S.split N ℤ) n fun o =>
      (LinearMap.single (SymPoly N ℤ)
        (fun l => StateSpace N ℤ (D.resolution (splitState hD S.split (o, l)))) m').comp
        ((φ o).comp (LinearMap.proj m)) :=
  isNaturalMap_of_isShiftedFamily hD S.split hD S.split
    (by rw [localFamily_deg_split, localFamily_deg_split]; exact hn)
    (fun o => by rw [S.stateShift_split hD N o m, S.stateShift_split hD N o m']; linarith) h

/-- A map from the straightened diagram to a local choice of degree zero. -/
theorem isNaturalMap_into {m : Fin 2 → Fin 2} (hm : m 0 = m 1)
    {φ : ∀ o, StateSpace N ℤ (E.resolution
        (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (splitState hD S.split (o, m)))}
    (h : IsShiftedFamily (fun o o' => splitTransition (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0))
        N ℤ (o, Fin.elim0) (o', Fin.elim0))
      (fun o o' => splitTransition hD S.split N ℤ (o, m) (o', m)) 0 φ) :
    StateFamily.IsNaturalMap (localFamily (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) N ℤ)
      (localFamily hD S.split N ℤ) 0 fun o =>
      (LinearMap.single (SymPoly N ℤ)
        (fun l => StateSpace N ℤ (D.resolution (splitState hD S.split (o, l)))) m).comp
        ((φ o).comp (LinearMap.proj Fin.elim0)) :=
  isNaturalMap_of_isShiftedFamily (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) hD S.split
    (by rw [localFamily_deg_split, hm]; simp [localFamily, StateFamily.ofMatrix])
    (fun o => by rw [S.stateShift_split hD N o m, hm]; ring) h

/-- A map from a local choice of degree zero to the straightened diagram. -/
theorem isNaturalMap_out {m : Fin 2 → Fin 2} (hm : m 0 = m 1)
    {φ : ∀ o, StateSpace N ℤ (D.resolution (splitState hD S.split (o, m))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (E.resolution
        (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, Fin.elim0)))}
    (h : IsShiftedFamily (fun o o' => splitTransition hD S.split N ℤ (o, m) (o', m))
      (fun o o' => splitTransition (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0))
        N ℤ (o, Fin.elim0) (o', Fin.elim0)) 0 φ) :
    StateFamily.IsNaturalMap (localFamily hD S.split N ℤ)
      (localFamily (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) N ℤ) 0 fun o =>
      (LinearMap.single (SymPoly N ℤ)
        (fun l => StateSpace N ℤ (E.resolution
          (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, l)))) Fin.elim0).comp
        ((φ o).comp (LinearMap.proj m)) :=
  isNaturalMap_of_isShiftedFamily hD S.split (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0))
    (by rw [localFamily_deg_split, hm]; simp [localFamily, StateFamily.ofMatrix])
    (fun o => by rw [S.stateShift_split hD N o m, hm]; ring) h

/-- **Natural squares with these steps give the contraction.** -/
theorem hasContraction_of_squares (K : S.LocalSquares hD N)
    (h₁ : ∀ o, (K.corners o).first₁ = (localFamily hD S.split N ℤ).component o ![0, 1] ![0, 0])
    (h₂ : ∀ o, (K.corners o).first₂ = (localFamily hD S.split N ℤ).component o ![0, 1] ![1, 1])
    (h₃ : ∀ o, (K.corners o).last₁ = (localFamily hD S.split N ℤ).component o ![0, 0] ![1, 0])
    (h₄ : ∀ o, (K.corners o).last₂ = (localFamily hD S.split N ℤ).component o ![1, 1] ![1, 0]) :
    S.HasContraction hD N :=
  StateFamily.nonempty_bigonContraction_of_squares
    (M := fun o m => StateSpace N ℤ (D.resolution (splitState hD S.split (o, m))))
    (M' := fun o m => StateSpace N ℤ (E.resolution
      (splitState (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) (o, m))))
    K.corners
    ⟨isNaturalMap_local (by decide) K.shift_retr.1, isNaturalMap_local (by decide) K.shift_retr.2⟩
    ⟨isNaturalMap_local (by decide) K.shift_sect.1, isNaturalMap_local (by decide) K.shift_sect.2⟩
    ⟨isNaturalMap_into (by decide) K.shift_incl.1, isNaturalMap_into (by decide) K.shift_incl.2⟩
    ⟨isNaturalMap_out (by decide) K.shift_proj.1, isNaturalMap_out (by decide) K.shift_proj.2⟩
    h₁ h₂ h₃ h₄

end BigonStraightening

end DrawnDiagram

end GlFoam
