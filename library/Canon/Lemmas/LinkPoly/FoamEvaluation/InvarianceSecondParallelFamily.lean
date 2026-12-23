/-
The local complexes of a parallel bigon contract to the one with both crossings smoothed.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelNatural

/-!
# The contraction at a parallel bigon

Over each choice at the other crossings the four local states at the bigon form a square.  The maps
through the pinch from the state with both thick webs down, and back up to it, corrected by the
involutions at the two states with one crossing smoothed, contract it to the state with both
crossings smoothed, naturally in the outer choices.

* `GlFoam.DrawnDiagram.IsParallelBigon.cornerDown`, `GlFoam.DrawnDiagram.IsParallelBigon.cornerUp`:
  the maps.
* `GlFoam.DrawnDiagram.IsParallelBigon.equivalent_only`: the equivalence of the families.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace StateFamily

variable {k R : Type} [CommRing k] [CommRing R] {O Λ : Type} {M : O → Λ → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [DecidableEq Λ] {F : StateFamily k R M}

/-- **The contraction of a square up to signs.**  Natural maps that undo the two steps up to signs
contract the square. -/
theorem equivalent_only_of_signs [Fintype Λ] (hF : F.IsNaturalComplex) {a b c e : Λ}
    (hall : ∀ l, l = a ∨ l = b ∨ l = c ∨ l = e) (hca : c ≠ a) (hbc : b ≠ c)
    (ha : F.deg a = F.deg b - 1) (hc : F.deg c = F.deg b) (he : F.deg e = F.deg b + 1)
    (hstep : ∀ o o' (v : ∀ l, M o l), F.step o o' v b = F.step o o' (Pi.single b (v b)) b)
    (hstep' : ∀ o o' x l, l ≠ b → F.step o o' (Pi.single b x) l = 0) {σ τ : ℤ} (hσ : σ * σ = 1)
    (hτ : τ * τ = 1) (h : ∀ o, M o c →ₗ[R] M o a) (s : ∀ o, M o e →ₗ[R] M o c)
    (hu : IsNaturalMap F F (-1) fun o =>
      (LinearMap.single R _ a).comp ((h o).comp (LinearMap.proj c)))
    (hv : IsNaturalMap F F (-1) fun o =>
      (LinearMap.single R _ c).comp ((s o).comp (LinearMap.proj e)))
    (hleft : ∀ o x, h o (F.component o a c x) = σ • x)
    (hright : ∀ o x, F.component o c e (s o x) = τ • x) (hs : ∀ o x, h o (s o x) = 0)
    (hinj : ∀ o x, h o x = 0 → F.component o c e x = 0 → x = 0) :
    Equivalent F (F.only b) ∧ (F.only b).IsNaturalComplex := by
  refine equivalent_only hF hall hca hbc ha hc he hstep hstep' (fun o => σ • h o)
    (fun o => τ • s o) ?_ (fun o x => ?_) (fun o x => ?_) (fun o x => ?_) fun o x h₁ h₂ => ?_
  · have sc : ∀ {z : ℤ} {f : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l}, IsNaturalMap F F (-1) f →
        IsNaturalMap F F (-1) fun o => z • f o := fun {z f} hf =>
      ⟨fun o => (hf.1 o).zsmul z, fun o o' v => by simp [hf.2 o o']⟩
    convert (sc (z := σ) hu).add (sc (z := τ) hv) using 1
    funext o
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [map_zsmul, map_zsmul]
  · rw [LinearMap.smul_apply, hleft, smul_smul, hσ, one_smul]
  · rw [LinearMap.smul_apply, map_zsmul, hright, smul_smul, hτ, one_smul]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, hs, smul_zero, smul_zero]
  · refine hinj o x ?_ h₂
    have := congrArg (σ • ·) h₁
    simpa only [LinearMap.smul_apply, smul_smul, hσ, one_smul, smul_zero] using this

end StateFamily

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {A B : Fin D.numCrossings} {p : ℕ}

/-- The sign of a step squares to one. -/
theorem outerSign_mul_self {q : ℕ} (c : Fin q) (o : Fin q → Fin 2) :
    outerSign c o * outerSign c o = 1 := by
  rw [outerSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- A local choice smoothing one crossing differs from the thick one only there. -/
theorem splitState_update {q : ℕ} (hD : ∀ x, D.colour x = 1)
    (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) (i : Fin q) (o : Fin p → Fin 2) :
    (∀ d, d ≠ e (.inr i) → splitState hD e (o, fun _ => 1) d =
        splitState hD e (o, Function.update (fun _ => 1) i 0) d) ∧
      (splitState hD e (o, fun _ => 1) (e (.inr i)) : ℕ) =
        splitState hD e (o, Function.update (fun _ => 1) i 0) (e (.inr i)) + 1 := by
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective d
    apply Fin.ext
    rw [val_splitState, val_splitState]
    rcases a with b | j
    · rfl
    · show ((1 : Fin 2) : ℕ) = (Function.update (fun _ : Fin q => (1 : Fin 2)) i 0 j : Fin 2)
      rw [Function.update_of_ne]
      rintro rfl
      exact hd rfl
  · rw [val_splitState, val_splitState]
    show ((1 : Fin 2) : ℕ) = (Function.update (fun _ : Fin q => (1 : Fin 2)) i 0 i : Fin 2) + 1
    rw [Function.update_self]
    rfl

/-- Smoothing one local crossing lowers the shift by its sign. -/
theorem stateShift_splitState_update {q : ℕ} (hD : ∀ x, D.colour x = 1)
    (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) (i : Fin q) (o : Fin p → Fin 2) :
    D.stateShift N (splitState hD e (o, fun _ => 1)) =
      D.stateShift N (splitState hD e (o, Function.update (fun _ => 1) i 0)) +
        D.crossingSign (e (.inr i)) := by
  rw [← sub_eq_iff_eq_add', stateShift, stateShift, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (e (.inr i))
      (fun d _ hd => by rw [(splitState_update hD e i o).1 d hd, sub_self]) (by simp),
    (splitState_update hD e i o).2, Nat.cast_add, Nat.cast_one]
  ring

namespace IsParallelBigon

variable (h : D.IsParallelBigon A B) (hD : ∀ x, D.colour x = 1)
  (e : Fin p ⊕ Fin 2 ≃ Fin D.numCrossings) (hA : e (.inr 0) = A) (hB : e (.inr 1) = B)

include hA hB in
/-- The local choice with both thick webs. -/
theorem splitState_thick (o : Fin p → Fin 2) :
    (splitState hD e (o, fun _ => 1) A : ℕ) = 1 ∧ (splitState hD e (o, fun _ => 1) B : ℕ) = 1 := by
  constructor
  · rw [← hA, val_splitState]; rfl
  · rw [← hB, val_splitState]; rfl

include hA hB in
/-- The local crossings are the corners. -/
theorem corner_eq (i : Fin 2) : e (.inr i) = A ∨ e (.inr i) = B := by
  rcases Fin.exists_fin_two.1 (⟨i, rfl⟩ : ∃ j, j = i) with rfl | rfl
  exacts [.inl hA, .inr hB]

variable (N) in
/-- The involution at the choice with the crossing `i` smoothed. -/
noncomputable def cornerRound (i : Fin 2) (o : Fin p → Fin 2) :
    StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0))) :=
  h.roundMap N hD (splitState_thick hD e hA hB o).1 (splitState_thick hD e hA hB o).2
    (splitState_update hD e i o).1 (splitState_update hD e i o).2

variable (N) in
/-- Through the pinch and down to the choice with the crossing `i` smoothed, then the involution. -/
noncomputable def cornerDown (i : Fin 2) (o : Fin p → Fin 2) :
    StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 1))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0))) :=
  (h.cornerRound N hD e hA hB i o).comp
    ((fallMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2).comp
      (h.bigonPinchMap N hD (splitState_thick hD e hA hB o).1 (splitState_thick hD e hA hB o).2))

variable (N) in
/-- The involution at the choice with the crossing `i` smoothed, then up and through the pinch. -/
noncomputable def cornerUp (i : Fin 2) (o : Fin p → Fin 2) :
    StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 1))) :=
  ((h.bigonPinchMap N hD (splitState_thick hD e hA hB o).1 (splitState_thick hD e hA hB o).2).comp
      (riseMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2)).comp
    (h.cornerRound N hD e hA hB i o)

/-- The involution. -/
theorem cornerRound_cornerRound (i : Fin 2) (o : Fin p → Fin 2)
    (x : StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0)))) :
    h.cornerRound N hD e hA hB i o (h.cornerRound N hD e hA hB i o x) = x :=
  LinearMap.congr_fun (h.roundMap_involutive hD (splitState_thick hD e hA hB o).1
    (splitState_thick hD e hA hB o).2 (corner_eq e hA hB i) (splitState_update hD e i o).1
    (splitState_update hD e i o).2) x

/-- The map down undoes the membrane up. -/
theorem cornerDown_riseMap (i : Fin 2) (o : Fin p → Fin 2)
    (x : StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0)))) :
    h.cornerDown N hD e hA hB i o
      (riseMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2 x) = x :=
  h.cornerRound_cornerRound hD e hA hB i o x

/-- The membrane down undoes the map up. -/
theorem fallMap_cornerUp (i : Fin 2) (o : Fin p → Fin 2)
    (x : StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0)))) :
    fallMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2
      (h.cornerUp N hD e hA hB i o x) = x :=
  h.cornerRound_cornerRound hD e hA hB i o x

/-- Up from one crossing and down at the other is zero. -/
theorem cornerDown_cornerUp (i j : Fin 2) (o : Fin p → Fin 2)
    (x : StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0)))) :
    h.cornerDown N hD e hA hB j o (h.cornerUp N hD e hA hB i o x) = 0 := by
  have cross := LinearMap.congr_fun (h.crossMap_eq_zero (N := N) hD (splitState_thick hD e hA hB o).1
    (splitState_thick hD e hA hB o).2 (corner_eq e hA hB i) (splitState_update hD e i o).1
    (splitState_update hD e i o).2 (corner_eq e hA hB j) (splitState_update hD e j o).1
    (splitState_update hD e j o).2) (h.cornerRound N hD e hA hB i o x)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at cross
  simp only [cornerDown, cornerUp, LinearMap.comp_apply]
  rw [cross, map_zero]

/-- The two membranes down tell the classes apart. -/
theorem eq_zero_of_corner (i j : Fin 2) (o : Fin p → Fin 2)
    {x : StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 1)))}
    (h₁ : fallMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2 x = 0)
    (h₂ : h.cornerDown N hD e hA hB j o x = 0) : x = 0 := by
  refine h.eq_zero_of_fallMap hD (splitState_thick hD e hA hB o).1
    (splitState_thick hD e hA hB o).2 (corner_eq e hA hB i) _ _ (corner_eq e hA hB j)
    (splitState_update hD e j o).1 (splitState_update hD e j o).2 h₁ ?_
  rw [← h.cornerRound_cornerRound hD e hA hB j o (fallMap N _ _ _)]
  simp only [cornerDown, LinearMap.comp_apply] at h₂
  rw [h₂, map_zero]

section Natural

variable {o o' : Fin p → Fin 2} {c : Fin p} {i : Fin 2}
  (u : D.IsStepAt (e (.inl c)) (splitState hD e (o, fun _ => 1)) (splitState hD e (o', fun _ => 1)))
  (u' : D.IsStepAt (e (.inl c)) (splitState hD e (o, Function.update (fun _ => 1) i 0))
    (splitState hD e (o', Function.update (fun _ => 1) i 0)))

/-- The pinch and the steps elsewhere. -/
theorem foamMap_stepFoam_pinch (x : StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 1)))) :
    StateSpace.foamMap N ℤ (D.stepFoam u) (h.bigonPinchMap N hD (splitState_thick hD e hA hB o).1
        (splitState_thick hD e hA hB o).2 x) =
      h.bigonPinchMap N hD (splitState_thick hD e hA hB o').1 (splitState_thick hD e hA hB o').2
        (StateSpace.foamMap N ℤ (D.stepFoam u) x) :=
  h.foamMap_stepFoam_bigonPinchMap hD _ _ (splitState_thick hD e hA hB o').1
    (splitState_thick hD e hA hB o').2 (fun hh => by simp [← hA] at hh)
    (fun hh => by simp [← hB] at hh) u x

include u in
/-- The involutions and the steps elsewhere. -/
theorem foamMap_stepFoam_cornerRound
    (x : StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0)))) :
    StateSpace.foamMap N ℤ (D.stepFoam u') (h.cornerRound N hD e hA hB i o x) =
      h.cornerRound N hD e hA hB i o' (StateSpace.foamMap N ℤ (D.stepFoam u') x) := by
  have hcd : e (.inr i) ≠ e (.inl c) := by simp
  simp only [cornerRound, roundMap, LinearMap.comp_apply]
  rw [foamMap_stepFoam_fallMap hcd _ _ (splitState_update hD e i o').1
      (splitState_update hD e i o').2 u u', h.foamMap_stepFoam_pinch hD e hA hB u,
    foamMap_stepFoam_riseMap hcd _ _ (splitState_update hD e i o').1
      (splitState_update hD e i o').2 u u']

/-- The maps down and the steps elsewhere. -/
theorem foamMap_stepFoam_cornerDown
    (x : StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 1)))) :
    StateSpace.foamMap N ℤ (D.stepFoam u') (h.cornerDown N hD e hA hB i o x) =
      h.cornerDown N hD e hA hB i o' (StateSpace.foamMap N ℤ (D.stepFoam u) x) := by
  have hcd : e (.inr i) ≠ e (.inl c) := by simp
  simp only [cornerDown, LinearMap.comp_apply]
  rw [h.foamMap_stepFoam_cornerRound hD e hA hB u u', foamMap_stepFoam_fallMap hcd _ _
      (splitState_update hD e i o').1 (splitState_update hD e i o').2 u u',
    h.foamMap_stepFoam_pinch hD e hA hB u]

/-- The maps up and the steps elsewhere. -/
theorem foamMap_stepFoam_cornerUp
    (x : StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0)))) :
    StateSpace.foamMap N ℤ (D.stepFoam u) (h.cornerUp N hD e hA hB i o x) =
      h.cornerUp N hD e hA hB i o' (StateSpace.foamMap N ℤ (D.stepFoam u') x) := by
  have hcd : e (.inr i) ≠ e (.inl c) := by simp
  simp only [cornerUp, LinearMap.comp_apply]
  rw [h.foamMap_stepFoam_pinch hD e hA hB u, foamMap_stepFoam_riseMap hcd _ _
      (splitState_update hD e i o').1 (splitState_update hD e i o').2 u u',
    h.foamMap_stepFoam_cornerRound hD e hA hB u u']

end Natural

/-- The degree of a local choice. -/
theorem localFamily_deg {ip iq : Fin 2} (hpq : ip ≠ iq) (hp : D.IsPositive (e (.inr ip)))
    (hq : ¬ D.IsPositive (e (.inr iq))) (l : Fin 2 → Fin 2) :
    (localFamily hD e N ℤ).deg l = ((l iq : Fin 2) : ℤ) - ((l ip : Fin 2) : ℤ) := by
  classical
  show -∑ a, D.crossingSign (e (.inr a)) * ((l a : Fin 2) : ℤ) = _
  rw [Fintype.sum_eq_add ip iq hpq (fun a ha => by omega)]
  simp only [crossingSign, if_pos hp, if_neg hq]
  ring

/-- The map down keeps the degrees. -/
theorem cornerDown_mem_part {i : Fin 2} (hi : ¬ D.IsPositive (e (.inr i))) (o : Fin p → Fin 2)
    (j : ℤ) {x : StateSpace N ℤ (D.resolution (splitState hD e (o, fun _ => 1)))}
    (hx : x ∈ StateSpace.part N ℤ _ (j - D.stateShift N (splitState hD e (o, fun _ => 1)))) :
    h.cornerDown N hD e hA hB i o x ∈ StateSpace.part N ℤ _
      (j - D.stateShift N (splitState hD e (o, Function.update (fun _ => 1) i 0))) := by
  have s := stateShift_splitState_update (N := N) hD e i o
  rw [crossingSign, if_neg hi] at s
  have hu := splitState_update hD e i o
  have k₁ := fallMap_mem_part hu.1 hu.2 (h.bigonPinchMap_mem_part hD
    (splitState_thick hD e hA hB o).1 (splitState_thick hD e hA hB o).2 hx)
  have k₂ := fallMap_mem_part hu.1 hu.2 (h.bigonPinchMap_mem_part hD
    (splitState_thick hD e hA hB o).1 (splitState_thick hD e hA hB o).2
    (riseMap_mem_part hu.1 hu.2 k₁))
  simp only [cornerDown, cornerRound, roundMap, LinearMap.comp_apply]
  rwa [show j - D.stateShift N (splitState hD e (o, Function.update (fun _ => 1) i 0)) =
    j - D.stateShift N (splitState hD e (o, fun _ => 1)) + -2 + 1 + 1 + -2 + 1 by omega]

/-- The map up keeps the degrees. -/
theorem cornerUp_mem_part {i : Fin 2} (hi : D.IsPositive (e (.inr i))) (o : Fin p → Fin 2)
    (j : ℤ)
    {x : StateSpace N ℤ (D.resolution (splitState hD e (o, Function.update (fun _ => 1) i 0)))}
    (hx : x ∈ StateSpace.part N ℤ _
      (j - D.stateShift N (splitState hD e (o, Function.update (fun _ => 1) i 0)))) :
    h.cornerUp N hD e hA hB i o x ∈ StateSpace.part N ℤ _
      (j - D.stateShift N (splitState hD e (o, fun _ => 1))) := by
  have s := stateShift_splitState_update (N := N) hD e i o
  rw [crossingSign, if_pos hi] at s
  have hu := splitState_update hD e i o
  have k₂ := fallMap_mem_part hu.1 hu.2 (h.bigonPinchMap_mem_part hD
    (splitState_thick hD e hA hB o).1 (splitState_thick hD e hA hB o).2
    (riseMap_mem_part hu.1 hu.2 hx))
  have k₁ := h.bigonPinchMap_mem_part hD (splitState_thick hD e hA hB o).1
    (splitState_thick hD e hA hB o).2 (riseMap_mem_part hu.1 hu.2 k₂)
  simp only [cornerUp, cornerRound, roundMap, LinearMap.comp_apply]
  rwa [show j - D.stateShift N (splitState hD e (o, fun _ => 1)) =
    j - D.stateShift N (splitState hD e (o, Function.update (fun _ => 1) i 0)) + 1 + -2 + 1 + 1 +
      -2 by omega]

/-- The steps at the bigon are the membranes. -/
theorem component_corner {i : Fin 2} (o : Fin p → Fin 2) :
    (¬ D.IsPositive (e (.inr i)) → ∀ x, (localFamily hD e N ℤ).component o
        (Function.update (fun _ => 1) i 0) (fun _ => 1) x =
      outerSign i (Function.update (fun _ => 1) i 0) •
        riseMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2 x) ∧
    (D.IsPositive (e (.inr i)) → ∀ x, (localFamily hD e N ℤ).component o
        (fun _ => 1) (Function.update (fun _ => 1) i 0) x =
      outerSign i (fun _ => 1) •
        fallMap N (splitState_update hD e i o).1 (splitState_update hD e i o).2 x) := by
  classical
  obtain ⟨off, up⟩ := splitState_update hD e i o
  constructor <;> intro hi x
  · have hst : D.IsStepAt (e (.inr i))
        (splitState hD e (o, Function.update (fun _ => 1) i 0))
        (splitState hD e (o, fun _ => 1)) := ⟨off, by rw [if_neg hi]; exact up⟩
    refine (localFamily_diff_apply hD e N ℤ hst x).trans ?_
    rw [stepFoam, dif_neg hi]
    rfl
  · have hst : D.IsStepAt (e (.inr i)) (splitState hD e (o, fun _ => 1))
        (splitState hD e (o, Function.update (fun _ => 1) i 0)) :=
      ⟨fun d hd => (off d hd).symm, by rw [if_pos hi]; exact up⟩
    refine (localFamily_diff_apply hD e N ℤ hst x).trans ?_
    rw [stepFoam, dif_pos hi]
    rfl

/-- The homotopy is natural. -/
theorem isNaturalMap_corner {ip iq : Fin 2} (hpq : ip ≠ iq) (hp : D.IsPositive (e (.inr ip)))
    (hq : ¬ D.IsPositive (e (.inr iq))) :
    StateFamily.IsNaturalMap (localFamily hD e N ℤ) (localFamily hD e N ℤ) (-1) (fun o =>
        (LinearMap.single (SymPoly N ℤ) _ (Function.update (fun _ => 1) iq 0)).comp
          ((h.cornerDown N hD e hA hB iq o).comp (LinearMap.proj fun _ => 1))) ∧
      StateFamily.IsNaturalMap (localFamily hD e N ℤ) (localFamily hD e N ℤ) (-1) fun o =>
        (LinearMap.single (SymPoly N ℤ) _ fun _ => 1).comp ((h.cornerUp N hD e hA hB ip o).comp
          (LinearMap.proj (Function.update (fun _ => 1) ip 0))) := by
  have hdeg := localFamily_deg (N := N) hD e hpq hp hq
  refine ⟨isNaturalMap_localFamily hD e hD e (fun _ => Iff.rfl) (fun _ => 1)
    (Function.update (fun _ => 1) iq 0) (fun o => h.cornerDown N hD e hA hB iq o) ?_
    (fun o j x hx => h.cornerDown_mem_part hD e hA hB hq o j hx)
    fun o o' c u u' x => h.foamMap_stepFoam_cornerDown hD e hA hB u u' x,
    isNaturalMap_localFamily hD e hD e (fun _ => Iff.rfl) (Function.update (fun _ => 1) ip 0)
    (fun _ => 1) (fun o => h.cornerUp N hD e hA hB ip o) ?_
    (fun o j x hx => h.cornerUp_mem_part hD e hA hB hp o j hx)
    fun o o' c u u' x => h.foamMap_stepFoam_cornerUp hD e hA hB u' u x⟩
  · rw [hdeg, hdeg, Function.update_self, Function.update_of_ne hpq]
    norm_num
  · rw [hdeg, hdeg, Function.update_self, Function.update_of_ne hpq.symm]
    norm_num

/-- The contraction, for given positive and negative corners. -/
theorem equivalent_only_of_sign {ip iq : Fin 2} (hpq : ip ≠ iq)
    (hp : D.IsPositive (e (.inr ip))) (hq : ¬ D.IsPositive (e (.inr iq)))
    (h : D.IsParallelBigon A B) (hA : e (.inr 0) = A) (hB : e (.inr 1) = B) :
    StateFamily.Equivalent (localFamily hD e N ℤ) ((localFamily hD e N ℤ).only fun _ => 0) ∧
      ((localFamily hD e N ℤ).only fun _ => 0).IsNaturalComplex := by
  classical
  have key : ∀ ip iq : Fin 2, ip ≠ iq → ∀ l : Fin 2 → Fin 2,
      l = Function.update (fun _ => 1) iq 0 ∨ l = (fun _ => 0) ∨ l = (fun _ => 1) ∨
        l = Function.update (fun _ => 1) ip 0 := by decide
  have hdeg := localFamily_deg (N := N) hD e hpq hp hq
  refine StateFamily.equivalent_only_of_signs (isNaturalComplex_localFamily hD e (D.isComplex N ℤ))
    (key ip iq hpq) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (outerSign_mul_self iq (Function.update (fun _ => 1) iq 0))
    (outerSign_mul_self ip (fun _ => 1))
    (fun o => h.cornerDown N hD e hA hB iq o) (fun o => h.cornerUp N hD e hA hB ip o)
    (h.isNaturalMap_corner hD e hA hB hpq hp hq).1 (h.isNaturalMap_corner hD e hA hB hpq hp hq).2
    (fun o x => ?_) (fun o x => ?_)
    (fun o x => h.cornerDown_cornerUp hD e hA hB ip iq o x) fun o x h₁ h₂ => ?_
  · intro hh
    simpa using congrFun hh iq
  · intro hh
    simpa using congrFun hh iq
  · rw [hdeg, hdeg, Function.update_self, Function.update_of_ne hpq]
    norm_num
  · rw [hdeg, hdeg]
    norm_num
  · rw [hdeg, hdeg, Function.update_self, Function.update_of_ne hpq.symm]
    norm_num
  · intro o o' v
    simp [localFamily, StateFamily.step_ofMatrix_apply]
  · intro o o' x l hl
    simp [localFamily, StateFamily.step_ofMatrix_apply, hl]
  · rw [(component_corner hD e o).1 hq x, map_zsmul, cornerDown_riseMap]
  · rw [(component_corner hD e o).2 hp, fallMap_cornerUp]
  · refine h.eq_zero_of_corner hD e hA hB ip iq o ?_ h₁
    have k := congrArg (outerSign ip (fun _ => 1) • ·) (((component_corner hD e o).2 hp x).symm.trans h₂)
    simpa only [smul_smul, outerSign_mul_self, one_smul, smul_zero] using k

/-- **The contraction at a parallel bigon.**  The local complexes are equivalent to their part with
both crossings smoothed. -/
theorem equivalent_only (h : D.IsParallelBigon A B) (hD : ∀ x, D.colour x = 1)
    (N : ℕ) (e : Fin p ⊕ Fin 2 ≃ Fin D.numCrossings) (hA : e (.inr 0) = A)
    (hB : e (.inr 1) = B) :
    StateFamily.Equivalent (localFamily hD e N ℤ) ((localFamily hD e N ℤ).only fun _ => 0) ∧
      ((localFamily hD e N ℤ).only fun _ => 0).IsNaturalComplex := by
  by_cases hp : D.IsPositive A
  · exact equivalent_only_of_sign hD e (ip := 0) (iq := 1) (by decide) (by rwa [hA])
      (by rw [hB, h.positive_iff]; exact fun hh => hh hp) h hA hB
  · exact equivalent_only_of_sign hD e (ip := 1) (iq := 0) (by decide)
      (by rw [hB]; exact h.positive_iff.2 hp) (by rwa [hA]) h hA hB

end IsParallelBigon

end DrawnDiagram

end GlFoam
