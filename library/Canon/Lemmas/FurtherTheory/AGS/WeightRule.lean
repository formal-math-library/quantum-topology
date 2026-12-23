import Canon.Lemmas.FurtherTheory.AGS.CurveMonodromy

/-!
# Monodromies by the weight rule

The monodromies of the elements of the free group on the loops are determined by those of the
letters and by the rule for a product without cancellation: it has the product of the two matrices
times `κ` or `κ⁻¹`, as one arrives by the last letter of the first factor before or after one leaves
by the first letter of the second.

## Main results

* `FurtherTheory.AGS.forall_isPathMonodromy_iff_weight_rule`: the monodromies are the family with
  this rule.
* `FurtherTheory.AGS.isCurveMonodromy_iff_weight_rule`: the family in powers of the twist is this
  family, times `κ` to the weight of the ends.
-/

universe v u

open CategoryTheory MonoidalCategory
open _root_.AGS
open DefectTQFT.AGS (turnSum turnWeight letterSource letterTarget endWeight)

namespace FurtherTheory.AGS

variable {n : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {F : BraidedCategory.CoendAlgebra C} {P : GluingPattern n} {κ θ : 𝟭 C ≅ 𝟭 C}

/-- A power of `κ` commutes with a product of normalised loops. -/
theorem commute_scalarUnit_lift_loopUnit (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm) (p : ℤ)
    (a : FreeGroup (Fin n)) :
    Commute (Monodromy.scalarUnit κ p) (FreeGroup.lift (loopUnit κ P F) a) := by
  let x : Fin n → (Monodromy (GluingPattern.algebra P F).X)ˣ :=
    fun i => (isUnit_generator P F i).unit
  have hu : ∀ i, loopUnit κ P F i = x i * Monodromy.scalarUnit κ (-1) := fun i => Units.ext <| by
    show loopMonodromy κ P F i = generator P F i * Monodromy.scale κ (-1) 1
    rw [Monodromy.mul_scale_one, loopMonodromy_eq_scale hκ]
  have hz : Commute (Monodromy.scalarUnit (A := (GluingPattern.algebra P F).X) κ p)
      (Monodromy.scalarUnit κ (-1)) := by
    rw [Commute, SemiconjBy, scalarUnit_mul, scalarUnit_mul, add_comm]
  have hi : ∀ i, Commute (Monodromy.scalarUnit κ p) (loopUnit κ P F i) := fun i => by
    have := commute_scalarUnit_lift κ (x := x) (fun _ => rfl) p (.of i)
    rw [FreeGroup.lift_apply_of] at this
    rw [hu]
    exact this.mul_right hz
  induction a using FreeGroup.induction_on with
  | C1 => simp
  | of i => simpa using hi i
  | inv_of i _ => simpa using (hi i).inv_right
  | mul a b ha hb => simpa using ha.mul_right hb

/-- The weights of two words without cancellation between them. -/
theorem turnSum_append_cons (P : GluingPattern n) (x y : Fin n × Bool) :
    ∀ u v : List (Fin n × Bool), turnSum P (u ++ x :: y :: v) =
      turnSum P (u ++ [x]) + turnWeight P x y + turnSum P (y :: v)
  | [], v => by simp [turnSum]
  | [a], v => by simp [turnSum, add_assoc]
  | a :: b :: u, v => by
    have h := turnSum_append_cons P x y (b :: u) v
    simp only [turnSum, List.cons_append, List.tail_cons, List.zipWith_cons_cons,
      List.sum_cons] at h ⊢
    rw [h]
    ring

/-- The family of the products of normalised loops, each times `κ` to the sum of its weights, obeys
the weight rule. -/
theorem scale_turnSum_lift_append (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm)
    {u v : List (Fin n × Bool)} {x y : Fin n × Bool} (h : FreeGroup.IsReduced (u ++ x :: y :: v)) :
    Monodromy.scale κ (turnSum P (FreeGroup.mk (u ++ x :: y :: v)).toWord)
        (FreeGroup.lift (loopUnit κ P F) (.mk (u ++ x :: y :: v))).1 =
      Monodromy.scale κ (turnWeight P x y)
        (Monodromy.scale κ (turnSum P (FreeGroup.mk (u ++ [x])).toWord)
            (FreeGroup.lift (loopUnit κ P F) (.mk (u ++ [x]))).1 *
          Monodromy.scale κ (turnSum P (FreeGroup.mk (y :: v)).toWord)
            (FreeGroup.lift (loopUnit κ P F) (.mk (y :: v))).1) := by
  have e : u ++ x :: y :: v = (u ++ [x]) ++ y :: v := by simp
  have h₁ : FreeGroup.IsReduced (u ++ [x]) := h.infix ⟨[], y :: v, by simp⟩
  have h₂ : FreeGroup.IsReduced (y :: v) := h.infix ⟨u ++ [x], [], by simp⟩
  have hs : ∀ (p : ℤ) (X : (Monodromy (GluingPattern.algebra P F).X)ˣ),
      Monodromy.scale κ p X.1 = (X * Monodromy.scalarUnit κ p).1 :=
    fun p X => (Monodromy.mul_scale_one κ p X.1).symm
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, FreeGroup.toWord_mk, h.reduce_eq, h₁.reduce_eq,
    h₂.reduce_eq, turnSum_append_cons, e, ← FreeGroup.mul_mk, map_mul]
  simp only [hs, ← Units.val_mul]
  refine congrArg Units.val ?_
  generalize FreeGroup.mk (y :: v) = b
  have hc := fun p => (commute_scalarUnit_lift_loopUnit (F := F) (P := P) hκ p b).eq
  simp only [_root_.mul_assoc]
  rw [← _root_.mul_assoc (Monodromy.scalarUnit κ _) (FreeGroup.lift _ b), hc, _root_.mul_assoc,
    scalarUnit_mul, scalarUnit_mul]
  congr 3
  ring

/-- **The monodromies by the weight rule.**  A family of matrices is that of the monodromies of all
elements if and only if the trivial element has the unit matrix, the letters have the normalised
matrices of the loops and their inverses, and a product without cancellation has the product of the
matrices times `κ ^ (±1)`, with `+` when one arrives by the last letter `x` of the first factor
before one leaves by the first letter `y` of the second. -/
theorem forall_isPathMonodromy_iff_weight_rule (hκ : TensorCat.IsRibbon (κ ≪≫ κ).symm)
    (M : FreeGroup (Fin n) → Monodromy (GluingPattern.algebra P F).X) :
    (∀ w, IsPathMonodromy κ P F w (M w)) ↔
      M 1 = 1 ∧ (∀ i, M (.of i) = loopMonodromy κ P F i ∧ M (.of i)⁻¹ * M (.of i) = 1) ∧
      ∀ u v x y, FreeGroup.IsReduced (u ++ x :: y :: v) → M (.mk (u ++ x :: y :: v)) =
        Monodromy.scale κ (if letterTarget P x < letterSource P y then 1 else -1)
          (M (.mk (u ++ [x])) * M (.mk (y :: v))) := by
  let N : FreeGroup (Fin n) → Monodromy (GluingPattern.algebra P F).X := fun w =>
    Monodromy.scale κ (turnSum P w.toWord) (FreeGroup.lift (loopUnit κ P F) w).1
  have hN : (∀ w, IsPathMonodromy κ P F w (M w)) ↔ M = N :=
    ⟨fun h => funext fun w => (h w).2, fun h w => ⟨hκ, congrFun h w⟩⟩
  have h1 : N 1 = 1 := by simp [N, turnSum, Monodromy.scale_zero]
  have hi : ∀ i, N (.of i) = loopMonodromy κ P F i := fun i => by
    simp [N, turnSum, Monodromy.scale_zero, loopUnit]
  have hi' : ∀ i, N (.of i)⁻¹ = (loopUnit κ P F i)⁻¹.1 := fun i => by
    simp [N, turnSum, Monodromy.scale_zero, FreeGroup.toWord_inv, FreeGroup.invRev]
  rw [hN]
  constructor
  · rintro rfl
    refine ⟨h1, fun i => ⟨hi i, ?_⟩, fun u v x y h => scale_turnSum_lift_append hκ h⟩
    rw [hi', hi]
    exact (loopUnit κ P F i).inv_mul
  · rintro ⟨k1, ki, kr⟩
    suffices ∀ L, FreeGroup.IsReduced L → M (.mk L) = N (.mk L) from funext fun w => by
      simpa [FreeGroup.mk_toWord] using this _ (FreeGroup.isReduced_toWord (x := w))
    intro L hL
    induction L with
    | nil => exact k1.trans h1.symm
    | cons x L ih => ?_
    have hx : M (.mk [x]) = N (.mk [x]) := by
      obtain ⟨i, b⟩ := x
      cases b
      · have e : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [e, hi']
        have := (ki i).2
        rw [(ki i).1] at this
        exact left_inv_eq_right_inv this (loopUnit κ P F i).mul_inv
      · exact (ki i).1.trans (hi i).symm
    cases L with
    | nil => exact hx
    | cons y v => ?_
    rw [show x :: y :: v = [] ++ x :: y :: v from rfl, kr _ _ _ _ hL, List.nil_append, hx,
      ih (hL.infix ⟨[x], [], by simp⟩)]
    exact (scale_turnSum_lift_append (u := []) hκ hL).symm

/-- **The family in powers of the twist by the weight rule.**  Let `κ` be a root of the inverse
twist and `M` the monodromies by the weight rule.  The family of `w` in powers of the twist is
`M w` times `κ` to the weight of the ends of `w`. -/
theorem isCurveMonodromy_iff_weight_rule (hθ : TensorCat.IsRibbon θ) (hκ : κ ≪≫ κ = θ.symm)
    {M : FreeGroup (Fin n) → Monodromy (GluingPattern.algebra P F).X} (h1 : M 1 = 1)
    (hi : ∀ i, M (.of i) = loopMonodromy κ P F i ∧ M (.of i)⁻¹ * M (.of i) = 1)
    (hM : ∀ u v x y, FreeGroup.IsReduced (u ++ x :: y :: v) → M (.mk (u ++ x :: y :: v)) =
      Monodromy.scale κ (if letterTarget P x < letterSource P y then 1 else -1)
        (M (.mk (u ++ [x])) * M (.mk (y :: v))))
    (w : FreeGroup (Fin n)) (N : Monodromy (GluingPattern.algebra P F).X) :
    DefectTQFT.AGS.IsCurveMonodromy θ P F w N ↔ N = Monodromy.scale κ (endWeight P w) (M w) := by
  have hr : TensorCat.IsRibbon (κ ≪≫ κ).symm := by rwa [hκ, Iso.symm_symm_eq]
  have h := isCurveMonodromy_scale hκ
    ((forall_isPathMonodromy_iff_weight_rule hr M).2 ⟨h1, hi, hM⟩ w)
  refine ⟨fun hN => ?_, fun hN => hN ▸ h⟩
  obtain ⟨x, hx, e⟩ := hN
  obtain ⟨y, hy, e'⟩ := h
  obtain rfl : x = y := funext fun i => Units.ext ((hx i).trans (hy i).symm)
  exact funext fun V => (e V).trans (e' V).symm

end FurtherTheory.AGS
