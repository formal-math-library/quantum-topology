/-
Moves of tangle codes as moves of the codes closed up by a crossingless pairing.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosedCode
import Canon.Lemmas.Tangle.CodeMoves
import Canon.Lemmas.KhovanovR3.Flip

/-!
# Moves of tangle codes under closing

Closing two tangle codes by the same crossingless pairing adds the same kinks to both, so pulling
strands straight through crossings of the larger code commutes with closing: if `D` is `D'` with
crossings erased, so is the closing of `D` that of `D'`, by the same relabelling, the kinks
corresponding to each other.  Hence curls, bigons and triangle moves of tangle codes are moves of
the closed link codes, with data that do not depend on the pairing.

## Main definitions and results

* `TangleB.RawPD.closedCrossing`, `TangleB.RawPD.closedRotation`: a relabelling of tangle codes on
  the closed codes; `TangleB.RawPD.relabelDart_closedDart`.
* `TangleB.RawPD.straightened_closeWith`, `TangleB.RawPD.closedStrands_closeWith`.
* `TangleB.RawPD.ErasesVia.closeWith`: erasing crossings commutes with closing.
* `TangleB.RawPD.edge_rot_closeWith`: curls and bigons of tangle codes in the closed codes.
* `TangleB.RawPD.isTriangle_closeWith`, `TangleB.RawPD.isFlipVia_closeWith`: triangle moves.
-/

open Equiv TemperleyLiebB

namespace Diagram

/-- Cutting a pair out of the first part of a pairing of two parts carried along a bijection. -/
theorem detach_congr_map_inl {α β γ : Type*} [DecidableEq α] [DecidableEq γ] (Ψ : α ⊕ β ≃ γ)
    (e : α → α) (g : β → β) (E : γ → γ) (hE : ∀ d, E (Ψ d) = Ψ (Sum.map e g d)) (x y : α)
    (d : α ⊕ β) :
    detach E (Ψ (Sum.inl x)) (Ψ (Sum.inl y)) (Ψ d) = Ψ (Sum.map (detach e x y) g d) := by
  have hs : ∀ w, Equiv.swap (Ψ (Sum.inl x)) (E (Ψ (Sum.inl y))) (Ψ w) =
      Ψ (Sum.map (Equiv.swap x (e y)) id w) := by
    intro w
    rw [hE, Sum.map_inl]
    rcases w with w | w
    · exact ((Ψ.injective.comp Sum.inl_injective).swap_apply x (e y) w).trans rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => Sum.inr_ne_inl (Ψ.injective h))
        (fun h => Sum.inr_ne_inl (Ψ.injective h))]
      rfl
  show Equiv.swap (Ψ (Sum.inl x)) (E (Ψ (Sum.inl y)))
    (E (Equiv.swap (Ψ (Sum.inl x)) (E (Ψ (Sum.inl y))) (Ψ d))) = _
  rw [hs d, hE (Sum.map _ id d), hs]
  rcases d with d | d <;> rfl

end Diagram

namespace TangleB

namespace RawPD

variable {a b : ℕ} {κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b} (hκ : IsDiagram κ) {D D' : RawPD a b}

/-- A map of crossings of tangle codes, extended to the closed codes by the identity of the
kinks. -/
def closedCrossing (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (f : D.Crossing → D'.Crossing) :
    Fin (D.numCrossings + capCount κ) → Fin (D'.numCrossings + capCount κ) :=
  Fin.addCases (fun c => Fin.castAdd _ (f c)) (Fin.natAdd _)

/-- Rotations of the labels at the crossings, extended to the closed codes by zero at the
kinks. -/
def closedRotation (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (r : D.Crossing → ZMod 4) :
    Fin (D.numCrossings + capCount κ) → ZMod 4 :=
  Fin.addCases r fun _ => 0

/-- The extended map of crossings is injective. -/
theorem closedCrossing_injective {f : D.Crossing → D'.Crossing} (hf : Function.Injective f) :
    Function.Injective (closedCrossing κ f) := by
  intro x y h
  induction x using Fin.addCases with
  | left x => induction y using Fin.addCases with
    | left y =>
      simp only [closedCrossing, Fin.addCases_left, Fin.ext_iff, Fin.val_castAdd] at h ⊢
      exact congrArg Fin.val (hf (Fin.ext h))
    | right y =>
      simp only [closedCrossing, Fin.addCases_left, Fin.addCases_right, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd] at h
      have := (f x).isLt
      omega
  | right x => induction y using Fin.addCases with
    | left y =>
      simp only [closedCrossing, Fin.addCases_left, Fin.addCases_right, Fin.ext_iff,
        Fin.val_castAdd, Fin.val_natAdd] at h
      have := (f y).isLt
      omega
    | right y =>
      simp only [closedCrossing, Fin.addCases_right, Fin.ext_iff, Fin.val_natAdd] at h ⊢
      omega

/-- The crossings left out by the extended map are the crossings left out by the map. -/
theorem mem_map_castAdd_iff {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    (h : ∀ c, c ∈ cs ↔ ∀ x, f x ≠ c) (c : Fin (D'.numCrossings + capCount κ)) :
    c ∈ cs.map (Fin.castAdd (capCount κ)) ↔ ∀ x, closedCrossing κ f x ≠ c := by
  induction c using Fin.addCases with
  | left c =>
    rw [List.mem_map_of_injective (Fin.castAdd_injective _ _), h]
    constructor
    · intro hc x
      induction x using Fin.addCases with
      | left x =>
        simp only [closedCrossing, Fin.addCases_left, ne_eq]
        exact fun e => hc x (Fin.castAdd_injective _ _ e)
      | right x =>
        simp only [closedCrossing, Fin.addCases_right, ne_eq, Fin.ext_iff, Fin.val_castAdd,
          Fin.val_natAdd]
        have := c.isLt
        omega
    · intro hc x e
      exact hc (Fin.castAdd _ x) (by simp [closedCrossing, e])
  | right c =>
    constructor
    · intro hc
      obtain ⟨y, -, hy⟩ := List.mem_map.1 hc
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hy
      have := y.isLt
      omega
    · intro hc
      exact absurd (by simp [closedCrossing]) (hc (Fin.natAdd _ c))

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- The relabelling of the closed codes carries the darts of the tangle code to their images. -/
theorem relabelDart_closedDart (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (d : D.Dart ⊕ (Fin (capCount κ) × Bool)) :
    Diagram.PD.relabelDart (D := D.closeWith hκ hD) (D' := D'.closeWith hκ hD')
        (closedCrossing κ f) (closedRotation κ r) (D.closedDart hκ d) =
      D'.closedDart hκ (Sum.map (dartMap f r) id d) := by
  rcases d with (⟨c, i⟩ | p) | y <;>
    simp [Diagram.PD.relabelDart, closedCrossing, closedRotation, closedDart_inl_inl,
      closedDart_inl_inr, closedDart_inr, dartMap]

/-- Pulling strands straight commutes with closing. -/
theorem straightened_closeWith (cs : List D'.Crossing) :
    ∀ d, (D'.closeWith hκ hD').straightened (cs.map (Fin.castAdd _)) (D'.closedDart hκ d) =
      D'.closedDart hκ (Sum.map (D'.straightened cs) (fun y => (y.1, !y.2)) d) := by
  induction cs with
  | nil => exact D'.closedEdge_closedDart hκ
  | cons c cs ih =>
    intro d
    exact Diagram.detach_congr_map_inl (D'.closedDart hκ) _ _ _
      (Diagram.detach_congr_map_inl (D'.closedDart hκ) (D'.straightened cs) _ _ ih
        (Sum.inl (c, 0)) (Sum.inl (c, 2))) (Sum.inl (c, 1)) (Sum.inl (c, 3)) d

/-- Closing does not change the number of strands that close up when they are pulled straight. -/
theorem closedStrands_closeWith (cs : List D'.Crossing) :
    (D'.closeWith hκ hD').closedStrands (cs.map (Fin.castAdd _)) = D'.closedStrands cs := by
  induction cs with
  | nil =>
    rw [closedStrands_nil]
    rfl
  | cons c cs ih =>
    have hdet := Diagram.detach_congr_map_inl (D'.closedDart hκ) (D'.straightened cs) _ _
      (straightened_closeWith hκ hD' cs) (Sum.inl (c, 0)) (Sum.inl (c, 2)) (Sum.inl (Sum.inl (c, 1)))
    have hstr := straightened_closeWith hκ hD' cs (Sum.inl (Sum.inl (c, 0)))
    simp only [List.map_cons, Diagram.PD.closedStrands, closedStrands, ih]
    congr 1
    · congr 1
      refine if_congr ?_ rfl rfl
      rw [show ((Fin.castAdd (capCount κ) c, (0 : ZMod 4)) :
          Fin (D'.numCrossings + capCount κ) × ZMod 4) =
          D'.closedDart hκ (Sum.inl (Sum.inl (c, 0))) from rfl, hstr,
        show ((Fin.castAdd (capCount κ) c, (2 : ZMod 4)) :
          Fin (D'.numCrossings + capCount κ) × ZMod 4) =
          D'.closedDart hκ (Sum.inl (Sum.inl (c, 2))) from rfl]
      simp
    · refine if_congr ?_ rfl rfl
      exact (iff_of_eq (congrArg (· = D'.closedDart hκ (Sum.inl (Sum.inl (c, 3)))) hdet)).trans
        (by simp)

/-- The strand in front at an end at a crossing of the tangle code. -/
theorem isOver_closeWith (x : D.Crossing × ZMod 4) :
    (D.closeWith hκ hD).isOver (D.closedDart hκ (Sum.inl (Sum.inl x))) = D.isOver x := by
  show Diagram.PD.overOfOdd _ (Fin.castAdd (capCount κ) x.1, x.2) = _
  unfold Diagram.PD.overOfOdd RawPD.isOver
  rw [Fin.addCases_left]

/-- **Erasing crossings commutes with closing.** -/
theorem ErasesVia.closeWith {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r) :
    (D'.closeWith hκ hD').ErasesVia (cs.map (Fin.castAdd _)) (D.closeWith hκ hD)
      (closedCrossing κ f) (closedRotation κ r) := by
  obtain ⟨hl, hf, hmem, hedge, hov⟩ := h
  refine ⟨hl.trans (congrArg (D'.loops + ·) (closedStrands_closeWith hκ hD' cs).symm),
    closedCrossing_injective hf, mem_map_castAdd_iff hmem, fun x i => ?_, fun x i => ?_⟩
  · obtain ⟨d, hd⟩ := (D.closedDart hκ).surjective (x, i)
    show (D'.closeWith hκ hD').straightened _
        (Diagram.PD.relabelDart (D := D.closeWith hκ hD) (D' := D'.closeWith hκ hD')
          (closedCrossing κ f) (closedRotation κ r) (x, i)) =
      Diagram.PD.relabelDart (D := D.closeWith hκ hD) (D' := D'.closeWith hκ hD')
          (closedCrossing κ f) (closedRotation κ r) (D.closedEdge hκ (x, i))
    rw [← hd, relabelDart_closedDart, straightened_closeWith, D.closedEdge_closedDart hκ,
      relabelDart_closedDart]
    rcases d with d | y
    · simp [hedge]
    · rfl
  · induction x using Fin.addCases with
    | left c =>
      simpa [Diagram.PD.overOfOdd, closeWith, closedCrossing, closedRotation, RawPD.isOver] using
        hov (c, i)
    | right c => simp [Diagram.PD.overOfOdd, closedCrossing, closedRotation]

/-- A relabelling of tangle codes erases no crossing. -/
theorem IsoCarrying.exists_erasesVia {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (h : IsoCarrying D D' dir dir') :
    ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4), D'.ErasesVia [] D e r ∧
      ∀ d, dir' (dartMap e r d) = dir d := by
  obtain ⟨hl, e, r, hedge, hov, hdir⟩ := h
  exact ⟨e, r, ⟨by rw [closedStrands_nil]; exact hl, e.injective,
    fun c => ⟨fun hc => absurd hc List.not_mem_nil,
      fun hc => absurd (e.apply_symm_apply c) (hc _)⟩,
    hedge, hov⟩, hdir⟩

/-- An arc of the tangle code between two crossings is an arc of the closed code; in particular
curls, bigons and triangles are kept. -/
theorem edge_rot_closeWith {x y : D.Crossing × ZMod 4}
    (h : D.edge (Sum.inl (D.rot x)) = Sum.inl y) :
    (D.closeWith hκ hD).edge
        ((D.closeWith hκ hD).rot (D.closedDart hκ (Sum.inl (Sum.inl x)))) =
      D.closedDart hκ (Sum.inl (Sum.inl y)) := by
  show D.closedEdge hκ (D.closedDart hκ (Sum.inl (Sum.inl (D.rot x)))) = _
  rw [D.closedEdge_closedDart hκ, Sum.map_inl, h]

/-- A triangle of a tangle code is a triangle of the closed code. -/
theorem isTriangle_closeWith {p q s : D.Crossing × ZMod 4} (hpq : p.1 ≠ q.1) (hqs : q.1 ≠ s.1)
    (hps : p.1 ≠ s.1) (h₁ : D.edge (Sum.inl (D.rot p)) = Sum.inl q)
    (h₂ : D.edge (Sum.inl (D.rot q)) = Sum.inl s) (h₃ : D.edge (Sum.inl (D.rot s)) = Sum.inl p) :
    KhovanovR3.IsTriangle (D.closeWith hκ hD) (D.closedDart hκ (Sum.inl (Sum.inl p)))
      (D.closedDart hκ (Sum.inl (Sum.inl q))) (D.closedDart hκ (Sum.inl (Sum.inl s))) where
  ne_ab := fun h => hpq (Fin.castAdd_injective _ _ h)
  ne_bc := fun h => hqs (Fin.castAdd_injective _ _ h)
  ne_ac := fun h => hps (Fin.castAdd_injective _ _ h)
  edge_a := edge_rot_closeWith hκ hD h₁
  edge_b := edge_rot_closeWith hκ hD h₂
  edge_c := edge_rot_closeWith hκ hD h₃

/-- The exchange of passages at a triangle commutes with closing. -/
theorem trianglePerm_closeWith (p q s : D.Crossing × ZMod 4)
    (d : D.Dart ⊕ (Fin (capCount κ) × Bool)) :
    (D.closeWith hκ hD).trianglePerm (D.closedDart hκ (Sum.inl (Sum.inl p)))
        (D.closedDart hκ (Sum.inl (Sum.inl q))) (D.closedDart hκ (Sum.inl (Sum.inl s)))
        (D.closedDart hκ d) =
      D.closedDart hκ (Sum.map (D.trianglePerm p q s) id d) := by
  have hs : ∀ (x y : D.Crossing × ZMod 4) (w : D.Dart ⊕ (Fin (capCount κ) × Bool)),
      Equiv.swap (D.closedDart hκ (Sum.inl (Sum.inl x))) (D.closedDart hκ (Sum.inl (Sum.inl y)))
          (D.closedDart hκ w) =
        D.closedDart hκ (Sum.map (Equiv.swap (Sum.inl x) (Sum.inl y)) id w) := by
    intro x y w
    rw [(D.closedDart hκ).injective.swap_apply]
    congr 1
    rcases w with w | w
    · exact Sum.inl_injective.swap_apply _ _ _
    · exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  show (Equiv.swap (D.closedDart hκ (Sum.inl (Sum.inl (D.rot p))))
        (D.closedDart hκ (Sum.inl (Sum.inl (D.opp q)))) *
      Equiv.swap (D.closedDart hκ (Sum.inl (Sum.inl (D.opp (D.rot p)))))
        (D.closedDart hκ (Sum.inl (Sum.inl q))) *
      Equiv.swap (D.closedDart hκ (Sum.inl (Sum.inl (D.rot q))))
        (D.closedDart hκ (Sum.inl (Sum.inl (D.opp s)))) *
      Equiv.swap (D.closedDart hκ (Sum.inl (Sum.inl (D.opp (D.rot q)))))
        (D.closedDart hκ (Sum.inl (Sum.inl s))) *
      Equiv.swap (D.closedDart hκ (Sum.inl (Sum.inl (D.rot s))))
        (D.closedDart hκ (Sum.inl (Sum.inl (D.opp p)))) *
      Equiv.swap (D.closedDart hκ (Sum.inl (Sum.inl (D.opp (D.rot s)))))
        (D.closedDart hκ (Sum.inl (Sum.inl p)))) (D.closedDart hκ d) = _
  simp only [Equiv.Perm.mul_apply, hs]
  rcases d with d | y <;> rfl

/-- **A triangle move of tangle codes is a triangle move of the closed codes.** -/
theorem isFlipVia_closeWith {p q s : D.Crossing × ZMod 4} (hpq : p.1 ≠ q.1) (hqs : q.1 ≠ s.1)
    (hps : p.1 ≠ s.1) (h₁ : D.edge (Sum.inl (D.rot p)) = Sum.inl q)
    (h₂ : D.edge (Sum.inl (D.rot q)) = Sum.inl s) (h₃ : D.edge (Sum.inl (D.rot s)) = Sum.inl p)
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (hedge : ∀ d : (D.flipTriangle p q s).Dart,
      D'.edge (@dartMap a b (D.flipTriangle p q s) D' e r d) =
        @dartMap a b (D.flipTriangle p q s) D' e r ((D.flipTriangle p q s).edge d))
    (hov : ∀ x : D.Crossing × ZMod 4, D'.isOver (e x.1, x.2 + r x.1) = D.isOver x) :
    ∃ (e' : (D.closeWith hκ hD).Crossing ≃ (D'.closeWith hκ hD').Crossing)
      (Φ : (D.closeWith hκ hD).Dart ≃ (D'.closeWith hκ hD').Dart),
      (∀ c, e' c = closedCrossing κ e c) ∧
      (∀ d, Φ (D.closedDart hκ d) = D'.closedDart hκ (Sum.map (dartMap e r) id d)) ∧
      KhovanovR3.IsFlipVia (D.closeWith hκ hD) (D'.closeWith hκ hD')
        (D.closedDart hκ (Sum.inl (Sum.inl p))) (D.closedDart hκ (Sum.inl (Sum.inl q)))
        (D.closedDart hκ (Sum.inl (Sum.inl s))) e' Φ := by
  have hT := isTriangle_closeWith hκ hD hpq hqs hps h₁ h₂ h₃
  have hmap : ∀ d : D.Dart, @dartMap a b (D.flipTriangle p q s) D' e r d = dartMap e r d := by
    rintro (d | d) <;> rfl
  have hn : D.numCrossings = D'.numCrossings := by simpa using Fintype.card_congr e
  have hbij : Function.Bijective (closedCrossing κ e) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨closedCrossing_injective e.injective, by simp [hn]⟩
  have hΦ : Function.Bijective (Diagram.PD.relabelDart (D := D.closeWith hκ hD)
      (D' := D'.closeWith hκ hD') (closedCrossing κ e) (closedRotation κ r)) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨Diagram.PD.relabelDart_injective (closedCrossing_injective e.injective) _, by
        simp [Fintype.card_prod, hn]⟩
  refine ⟨Equiv.ofBijective _ hbij, Equiv.ofBijective _ hΦ, fun _ => rfl,
    fun d => relabelDart_closedDart hκ hD hD' e r d, fun d => rfl,
    fun d => ?_, fun d => ?_, fun d => ?_⟩
  · exact Prod.ext rfl (add_right_comm _ _ _)
  · obtain ⟨d, rfl⟩ := (D.closedDart hκ).surjective d
    show D'.closedEdge hκ (Diagram.PD.relabelDart (D := D.closeWith hκ hD)
        (D' := D'.closeWith hκ hD') (closedCrossing κ e) (closedRotation κ r)
        (D.closedDart hκ d)) =
      Diagram.PD.relabelDart (D := D.closeWith hκ hD)
        (D' := D'.closeWith hκ hD') (closedCrossing κ e) (closedRotation κ r)
        (KhovanovR3.flipEdge (D.closeWith hκ hD) _ _ _ (D.closedDart hκ d))
    unfold KhovanovR3.flipEdge
    rw [relabelDart_closedDart, D'.closedEdge_closedDart hκ, trianglePerm_closeWith,
      show (D.closeWith hκ hD).edge = D.closedEdge hκ from rfl, D.closedEdge_closedDart hκ,
      trianglePerm_closeWith, relabelDart_closedDart]
    rcases d with d | y
    · have hd : D'.edge (dartMap e r d) = dartMap e r ((D.flipTriangle p q s).edge d) :=
        ((congrArg D'.edge (hmap d)).symm.trans (hedge d)).trans (hmap _)
      simp only [Sum.map_inl, hd]
      have hsymm : (D.trianglePerm p q s).symm d = D.trianglePerm p q s d := by
        have := KhovanovR3.trianglePerm_symm_apply hT (D.closedDart hκ (Sum.inl d))
        rw [trianglePerm_closeWith, Equiv.symm_apply_eq, trianglePerm_closeWith] at this
        rw [Equiv.symm_apply_eq]
        simpa using this
      show D'.closedDart hκ (Sum.inl (dartMap e r (D.trianglePerm p q s
        (D.edge ((D.trianglePerm p q s).symm d))))) = _
      rw [hsymm]
    · rfl
  · obtain ⟨c, i⟩ := d
    induction c using Fin.addCases with
    | left c =>
      simpa [Diagram.PD.overOfOdd, closeWith, closedCrossing, closedRotation, RawPD.isOver,
        Diagram.PD.relabelDart] using hov (c, i)
    | right c =>
      simp [Diagram.PD.overOfOdd, closeWith, closedCrossing, closedRotation,
        Diagram.PD.relabelDart]

end RawPD

end TangleB
