import Canon.AGS.ModuliAlgebra
import Canon.FurtherTheory.AGS.CurveMonodromy
import Canon.Lemmas.DefectTQFT.AGS.StandardFraming
import Canon.Lemmas.AGS.Normalisation
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Monodromies in the matrices of the coend

With the matrices of the coend in place of the normalised ones, the monodromy of an element is the
product along its word times `κ` to the sum of the weights minus the number of letters counted
with sign.  With the weight of the ends this is an even power, so the family of a closed curve is
a power of the twist times that product, and an automorphism that fixes the element around the
cilium keeps the weight of the ends.

## Main results

* `FurtherTheory.AGS.isPathMonodromy_iff_of_units`: the monodromy in any invertible elements that
  are the normalised matrices.
* `FurtherTheory.AGS.isPathMonodromy_iff`: the monodromy in the matrices of the coend.
* `FurtherTheory.AGS.exists_isPathMonodromy_characters`: the quantum characters of a circle.
* `FurtherTheory.AGS.endWeight_map`: the weight of the ends is kept.
* `FurtherTheory.AGS.endWeight_eq_one_or_neg_one`: the ends of a nontrivial element are ordered.
-/

universe v u

open CategoryTheory MonoidalCategory
open DefectTQFT (exponentSum rotation turnFraming two_mul_turnFraming handlePosition)
open DefectTQFT.AGS (turnSum endWeight framingExponent letterSource)

namespace FurtherTheory.AGS

variable {n : ℕ}

/-- The position of the end by which a letter leaves, counted from `1`. -/
def sourcePosition (P : GluingPattern n) (x : Fin n × Bool) : ℤ := (letterSource P x : ℕ) + 1

/-- Different letters leave by different half-edges. -/
theorem sourcePosition_injective (P : GluingPattern n) : Function.Injective (sourcePosition P) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : letterSource P (a, b) = letterSource P (c, d) := Fin.ext (by
    simpa [sourcePosition] using h)
  cases b <;> cases d <;> simp [letterSource] at h' <;> simp [h']

/-- The two ways to sum the weights along a reduced word agree. -/
theorem turnSum_eq (P : GluingPattern n) : ∀ l : List (Fin n × Bool), FreeGroup.IsReduced l →
    turnSum P l = DefectTQFT.turnSum (sourcePosition P) l
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, hr => by
    have ih := turnSum_eq P (y :: l) (hr.infix (List.suffix_cons x _).isInfix)
    have hne : y ≠ DefectTQFT.letterInv x :=
      (DefectTQFT.isReduced_pair_iff x y).1 (List.isChain_cons_cons.1 hr).1
    have hpos := (sourcePosition_injective P).ne hne
    simp only [turnSum, List.tail_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, DefectTQFT.turnSum]
    congr 1
    simp only [DefectTQFT.turn, DefectTQFT.AGS.turnWeight, DefectTQFT.AGS.letterTarget,
      DefectTQFT.letterInv, sourcePosition, Fin.lt_def] at hpos ⊢
    split_ifs with h
    · exact (Int.sign_eq_one_iff_pos.2 (by omega)).symm
    · exact (Int.sign_eq_neg_one_iff_neg.2 (by omega)).symm

/-- Twice the framing exponent is the weight of the ends plus the sum of the weights minus the
number of letters counted with sign. -/
theorem two_mul_framingExponent (P : GluingPattern n) (w : FreeGroup (Fin n)) :
    2 * framingExponent P w = endWeight P w + turnSum P w.toWord - exponentSum w := by
  have h := two_mul_turnFraming (sourcePosition_injective P) w
  have e : framingExponent P w = turnFraming (sourcePosition P) w := by
    rw [framingExponent, endWeight, turnFraming, DefectTQFT.sum_toWord_sign,
      turnSum_eq P _ FreeGroup.isReduced_toWord, turnSum_eq P _ FreeGroup.isReduced_toWord,
      rotation, rotation]
    congr 1
    ring
  rw [e, h, endWeight, rotation, rotation, ← turnSum_eq P _ FreeGroup.isReduced_toWord,
    ← turnSum_eq P _ FreeGroup.isReduced_toWord]
  ring

/-- **The weight of the ends is kept** by an automorphism that fixes the element around the
cilium. -/
theorem endWeight_map {g : ℕ} (ρ : MulAut (FreeGroup (Fin (2 * g))))
    (hρ : ρ (DefectTQFT.AGS.boundaryWord g) = DefectTQFT.AGS.boundaryWord g)
    (w : FreeGroup (Fin (2 * g))) :
    endWeight (GluingPattern.puncturedTorus.rep g) (ρ w) =
      endWeight (GluingPattern.puncturedTorus.rep g) w := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
    exact congrArg _ (Subsingleton.elim _ _)
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, by omega⟩⟩
  rw [DefectTQFT.boundaryWord_eq_handleBoundary] at hρ
  have h := (DefectTQFT.isBoundaryWord_handleBoundary hg).rotation_map_mul ρ hρ w w
  have key : ∀ z : FreeGroup (Fin (2 * g)),
      endWeight (GluingPattern.puncturedTorus.rep g) z =
        2 * rotation (handlePosition g) z - rotation (handlePosition g) (z * z) := fun z => by
    rw [endWeight, DefectTQFT.turnSum_standard _ FreeGroup.isReduced_toWord,
      DefectTQFT.turnSum_standard _ FreeGroup.isReduced_toWord]
    rfl
  simp only [_root_.map_mul] at h
  rw [key, key]
  linarith

/-- Reversing an element reverses the weight of its ends. -/
theorem endWeight_inv (P : GluingPattern n) (w : FreeGroup (Fin n)) :
    endWeight P w⁻¹ = -endWeight P w := by
  simp only [endWeight, ← mul_inv_rev, turnSum_eq P _ FreeGroup.isReduced_toWord]
  rw [FreeGroup.toWord_inv, FreeGroup.toWord_inv, DefectTQFT.turnSum_invRev,
    DefectTQFT.turnSum_invRev]
  ring

/-- **The ends of a nontrivial element are ordered**: one of the element and its inverse leaves
before it returns, the other after. -/
theorem endWeight_eq_one_or_neg_one (P : GluingPattern n) {w : FreeGroup (Fin n)} (hw : w ≠ 1) :
    endWeight P w = 1 ∨ endWeight P w = -1 := by
  classical
  open FreeGroup.reduceCyclically in
  obtain ⟨u, v, hu, hv, hsq⟩ : ∃ u v : List (Fin n × Bool),
      w.toWord = u ++ v ++ FreeGroup.invRev u ∧ FreeGroup.IsCyclicallyReduced v ∧
        (w * w).toWord = u ++ (v ++ v) ++ FreeGroup.invRev u :=
    ⟨conjugator w.toWord, FreeGroup.reduceCyclically w.toWord,
      (conj_conjugator_reduceCyclically _).symm, isCyclicallyReduced FreeGroup.isReduced_toWord, by
      rw [FreeGroup.toWord_mul]
      simpa using reduce_flatten_replicate_succ (L := w.toWord) FreeGroup.isReduced_toWord 1⟩
  have hv0 : v ≠ [] := by
    rintro rfl
    have hr : FreeGroup.IsReduced (u ++ FreeGroup.invRev u) := by
      simpa [hu] using (FreeGroup.isReduced_toWord (x := w))
    rcases u.eq_nil_or_concat with rfl | ⟨A, x, rfl⟩
    · exact hw (FreeGroup.toWord_eq_nil_iff.1 (by simpa using hu))
    · have h2 : FreeGroup.IsReduced [x, DefectTQFT.letterInv x] :=
        hr.infix ⟨A, FreeGroup.invRev A, by simp [FreeGroup.invRev, DefectTQFT.letterInv]⟩
      exact (DefectTQFT.isReduced_pair_iff x _).1 (List.isChain_cons_cons.1 h2).1 rfl
  obtain ⟨p, hp⟩ : ∃ p, v.head? = some p := ⟨_, List.head?_eq_some_head hv0⟩
  obtain ⟨q, hq⟩ : ∃ q, v.getLast? = some q := ⟨_, List.getLast?_eq_some_getLast hv0⟩
  obtain ⟨B, hB⟩ := List.head?_eq_some_iff.1 hp
  obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 hq
  let pos := sourcePosition P
  let T := DefectTQFT.turnSum pos
  have inj := sourcePosition_injective P
  have hqp : p ≠ DefectTQFT.letterInv q :=
    (DefectTQFT.isReduced_pair_iff q p).1 (hv.2 q hq p hp)
  have hvv : T (v ++ v) = T v + DefectTQFT.turn pos q p + T v := by
    simp only [T]
    conv_lhs => arg 2; arg 1; rw [hA]
    conv_lhs => arg 2; arg 2; rw [hB]
    rw [DefectTQFT.turnSum_append, ← hA, ← hB]
  rw [endWeight, turnSum_eq P _ FreeGroup.isReduced_toWord,
    turnSum_eq P _ FreeGroup.isReduced_toWord, hu, hsq]
  rcases u.eq_nil_or_concat with rfl | ⟨U, x, rfl⟩
  · simp only [FreeGroup.invRev, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil]
    show 2 * T v - T (v ++ v) = 1 ∨ 2 * T v - T (v ++ v) = -1
    rw [hvv]
    have h := inj.ne hqp
    rcases lt_trichotomy (pos p - pos (DefectTQFT.letterInv q)) 0 with h' | h' | h'
    · rw [DefectTQFT.turn, Int.sign_eq_neg_one_iff_neg.2 h']
      omega
    · exact absurd (sub_eq_zero.1 h') h
    · rw [DefectTQFT.turn, Int.sign_eq_one_iff_pos.2 h']
      omega
  · rw [List.concat_eq_append] at hu hsq ⊢
    have hI : FreeGroup.invRev (U ++ [x]) = DefectTQFT.letterInv x :: FreeGroup.invRev U := by
      simp [FreeGroup.invRev, DefectTQFT.letterInv]
    have key : ∀ L, L.head? = some p → L.getLast? = some q →
        T (U ++ [x] ++ L ++ FreeGroup.invRev (U ++ [x])) =
          DefectTQFT.turn pos x p + T L + DefectTQFT.turn pos q (DefectTQFT.letterInv x) := by
      intro L h₁ h₂
      obtain ⟨B, hB⟩ := List.head?_eq_some_iff.1 h₁
      obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 h₂
      have e : U ++ [x] ++ L ++ FreeGroup.invRev (U ++ [x]) =
          (U ++ [x] ++ A) ++ [q] ++ DefectTQFT.letterInv x :: FreeGroup.invRev U := by
        rw [hI, hA]
        simp
      simp only [T]
      rw [e, DefectTQFT.turnSum_append,
        show U ++ [x] ++ A ++ [q] = U ++ [x] ++ p :: B by rw [← hB, hA]; simp,
        DefectTQFT.turnSum_append, ← hB, ← hI, DefectTQFT.turnSum_invRev]
      ring
    have hvv₁ : (v ++ v).head? = some p := by simp [List.head?_append, hp]
    have hvv₂ : (v ++ v).getLast? = some q := by simp [List.getLast?_append, hq]
    show 2 * T _ - T _ = 1 ∨ 2 * T _ - T _ = -1
    rw [key v hp hq, key (v ++ v) hvv₁ hvv₂, hvv]
    have hrw : FreeGroup.IsReduced (U ++ [x] ++ v ++ FreeGroup.invRev (U ++ [x])) :=
      hu ▸ FreeGroup.isReduced_toWord
    have h₁ : FreeGroup.IsReduced [x, p] :=
      hrw.infix ⟨U, B ++ FreeGroup.invRev (U ++ [x]), by rw [hB]; simp⟩
    have h₂ : FreeGroup.IsReduced [q, DefectTQFT.letterInv x] :=
      hrw.infix ⟨U ++ [x] ++ A, FreeGroup.invRev U, by rw [hI, hA]; simp⟩
    have n₁ : pos p ≠ pos (DefectTQFT.letterInv x) :=
      inj.ne ((DefectTQFT.isReduced_pair_iff x p).1 (List.isChain_cons_cons.1 h₁).1)
    have n₂ : pos (DefectTQFT.letterInv x) ≠ pos (DefectTQFT.letterInv q) :=
      inj.ne ((DefectTQFT.isReduced_pair_iff q _).1 (List.isChain_cons_cons.1 h₂).1)
    have n₃ : pos p ≠ pos (DefectTQFT.letterInv q) := inj.ne hqp
    simp only [DefectTQFT.turn] at *
    generalize pos p = a, pos (DefectTQFT.letterInv q) = b, pos (DefectTQFT.letterInv x) = c at *
    have hs : ∀ d : ℤ, d ≠ 0 → 0 < d ∧ d.sign = 1 ∨ d < 0 ∧ d.sign = -1 := fun d hd =>
      (lt_or_gt_of_ne hd).symm.imp (fun h => ⟨h, Int.sign_eq_one_iff_pos.2 h⟩)
        fun h => ⟨h, Int.sign_eq_neg_one_iff_neg.2 h⟩
    rcases hs _ (sub_ne_zero.2 n₁) with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      rcases hs _ (sub_ne_zero.2 n₂) with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      rcases hs _ (sub_ne_zero.2 n₃) with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
      rw [hi, hj, hl] <;> omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {F : BraidedCategory.CoendAlgebra C} {P : GluingPattern n}

/-- A power of `κ` commutes with a product of loops. -/
theorem commute_scalarUnit_lift (κ : 𝟭 C ≅ 𝟭 C)
    {x : Fin n → (_root_.AGS.Monodromy (GluingPattern.algebra P F).X)ˣ}
    (hx : ∀ i, (x i).1 = _root_.AGS.generator P F i) (p : ℤ) (a : FreeGroup (Fin n)) :
    Commute (_root_.AGS.Monodromy.scalarUnit κ p) (FreeGroup.lift x a) := by
  have hxi : ∀ i, Commute (_root_.AGS.Monodromy.scalarUnit κ p) (x i) := fun i => Units.ext (by
    rw [Units.val_mul, Units.val_mul, hx]
    exact _root_.AGS.commute_scale_one_generator F κ p P i)
  induction a using FreeGroup.induction_on with
  | C1 => simp
  | of i => simpa using hxi i
  | inv_of i _ => simpa using (hxi i).inv_right
  | mul a b ha hb => simpa using ha.mul_right hb

omit [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Multiplying by powers of `κ` adds the exponents. -/
theorem scalarUnit_mul {A : C} [MonObj A] (κ : 𝟭 C ≅ 𝟭 C) (p q : ℤ) :
    _root_.AGS.Monodromy.scalarUnit (A := A) κ p * _root_.AGS.Monodromy.scalarUnit κ q =
      _root_.AGS.Monodromy.scalarUnit κ (p + q) :=
  Units.ext <| by
    show _root_.AGS.Monodromy.scale κ p 1 * _root_.AGS.Monodromy.scale κ q 1 =
      _root_.AGS.Monodromy.scale κ (p + q) 1
    rw [_root_.AGS.Monodromy.mul_scale_one, _root_.AGS.Monodromy.scale_scale, add_comm]

/-- The product of normalised loops is that of the loops of the coend times `κ` to minus the
number of letters counted with sign. -/
theorem lift_normalised (κ : 𝟭 C ≅ 𝟭 C)
    {x : Fin n → (_root_.AGS.Monodromy (GluingPattern.algebra P F).X)ˣ}
    (hx : ∀ i, (x i).1 = _root_.AGS.generator P F i) (w : FreeGroup (Fin n)) :
    (FreeGroup.lift (fun i => x i * _root_.AGS.Monodromy.scalarUnit κ (-1)) w).1 =
      _root_.AGS.Monodromy.scale κ (-exponentSum w) (FreeGroup.lift x w).1 := by
  let z : ℤ → (_root_.AGS.Monodromy (GluingPattern.algebra P F).X)ˣ :=
    _root_.AGS.Monodromy.scalarUnit κ
  have hz : ∀ p q, z p * z q = z (p + q) := scalarUnit_mul κ
  have hz0 : z 0 = 1 := Units.ext (_root_.AGS.Monodromy.scale_zero κ 1)
  have hc : ∀ a p, Commute (z p) (FreeGroup.lift x a) := fun a p =>
    commute_scalarUnit_lift κ hx p a
  suffices hl : ∀ a, FreeGroup.lift (fun i => x i * z (-1)) a =
      FreeGroup.lift x a * z (-exponentSum a) by
    rw [show (fun i => x i * _root_.AGS.Monodromy.scalarUnit κ (-1)) = fun i => x i * z (-1) from
      rfl, hl, Units.val_mul]
    exact _root_.AGS.Monodromy.mul_scale_one κ _ _
  intro a
  induction a using FreeGroup.induction_on with
  | C1 => simp [exponentSum, hz0]
  | of i => simp [exponentSum]
  | inv_of i h =>
    rw [map_inv, h, _root_.mul_inv_rev, map_inv]
    rw [show (z (-exponentSum (FreeGroup.of i)))⁻¹ = z (-exponentSum (FreeGroup.of i)⁻¹) from
      inv_eq_of_mul_eq_one_right (by simp [exponentSum, hz, hz0])]
    exact (hc _ _).inv_right.eq
  | mul a b ha hb =>
    rw [map_mul, ha, hb, map_mul, DefectTQFT.exponentSum_mul, neg_add, ← hz]
    simp only [_root_.mul_assoc]
    rw [← _root_.mul_assoc (z _) (FreeGroup.lift x b), (hc b _).eq, _root_.mul_assoc]

/-- The monodromy in any invertible elements that are the normalised matrices of the loops. -/
theorem isPathMonodromy_iff_of_units {κ : 𝟭 C ≅ 𝟭 C} {w : FreeGroup (Fin n)}
    {M : _root_.AGS.Monodromy (GluingPattern.algebra P F).X}
    {u : Fin n → (_root_.AGS.Monodromy (GluingPattern.algebra P F).X)ˣ}
    (hu : ∀ i, (u i).1 = _root_.AGS.loopMonodromy κ P F i) :
    IsPathMonodromy κ P F w M ↔ TensorCat.IsRibbon (κ ≪≫ κ).symm ∧
      M = _root_.AGS.Monodromy.scale κ (turnSum P w.toWord) (FreeGroup.lift u w).1 := by
  obtain rfl : u = loopUnit κ P F := funext fun i => Units.ext (hu i)
  rfl

/-- **The monodromy in the matrices of the coend.** -/
theorem isPathMonodromy_iff (κ : 𝟭 C ≅ 𝟭 C) (w : FreeGroup (Fin n))
    (M : _root_.AGS.Monodromy (GluingPattern.algebra P F).X) :
    IsPathMonodromy κ P F w M ↔ TensorCat.IsRibbon (κ ≪≫ κ).symm ∧
      ∃ x : Fin n → (_root_.AGS.Monodromy (GluingPattern.algebra P F).X)ˣ,
        (∀ i, (x i).1 = _root_.AGS.generator P F i) ∧
        M = _root_.AGS.Monodromy.scale κ (turnSum P w.toWord - exponentSum w)
          (FreeGroup.lift x w).1 := by
  have key : ∀ x : Fin n → (_root_.AGS.Monodromy (GluingPattern.algebra P F).X)ˣ,
      (∀ i, (x i).1 = _root_.AGS.generator P F i) →
      (IsPathMonodromy κ P F w M ↔ TensorCat.IsRibbon (κ ≪≫ κ).symm ∧
        M = _root_.AGS.Monodromy.scale κ (turnSum P w.toWord - exponentSum w)
          (FreeGroup.lift x w).1) := fun x hx => and_congr_right fun hr => by
    have hu : loopUnit κ P F = fun i => x i * _root_.AGS.Monodromy.scalarUnit κ (-1) :=
      funext fun i => Units.ext <| by
        show _root_.AGS.loopMonodromy κ P F i = (x i).1 * _root_.AGS.Monodromy.scale κ (-1) 1
        rw [_root_.AGS.Monodromy.mul_scale_one, hx, _root_.AGS.loopMonodromy_eq_scale hr]
    rw [hu, lift_normalised κ hx, _root_.AGS.Monodromy.scale_scale, ← sub_eq_add_neg]
  refine ⟨fun h => ?_, fun ⟨hr, x, hx, hM⟩ => (key x hx).2 ⟨hr, hM⟩⟩
  obtain ⟨hr, hM⟩ := (key (fun i => (isUnit_generator P F i).unit) fun _ => rfl).1 h
  exact ⟨hr, _, fun _ => rfl, hM⟩

/-- An element has only one monodromy. -/
theorem isPathMonodromy_unique {κ : 𝟭 C ≅ 𝟭 C} {w : FreeGroup (Fin n)}
    {M M' : _root_.AGS.Monodromy (GluingPattern.algebra P F).X}
    (h : IsPathMonodromy κ P F w M) (h' : IsPathMonodromy κ P F w M') : M = M' :=
  h.2.trans h'.2.symm

/-- With the weight of the ends the power of `κ` is one of the twist. -/
theorem scale_circle {κ θ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) (w : FreeGroup (Fin n))
    (X : _root_.AGS.Monodromy (GluingPattern.algebra P F).X) :
    _root_.AGS.Monodromy.scale κ (endWeight P w + (turnSum P w.toWord - exponentSum w)) X =
      fun V => (Vᘁ : C) ◁ ((show Aut V from θ.app V) ^ (-framingExponent P w)).hom ≫ X V := by
  have e : endWeight P w + (turnSum P w.toWord - exponentSum w) = 2 * framingExponent P w := by
    rw [two_mul_framingExponent]
    ring
  funext V
  have hp : (show Aut V from κ.app V) ^ (2 * framingExponent P w) =
      (show Aut V from θ.app V) ^ (-framingExponent P w) := by
    rw [zpow_mul, zpow_neg, ← inv_zpow]
    congr 1
    rw [zpow_two]
    exact Iso.ext (congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app V) hκ)
  rw [e]
  show (Vᘁ : C) ◁ ((show Aut V from κ.app V) ^ _).hom ≫ _ = _
  rw [hp]

/-- With the weight of the ends every monodromy is the family in powers of the twist. -/
theorem isCurveMonodromy_scale {κ θ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) {w : FreeGroup (Fin n)}
    {M : _root_.AGS.Monodromy (GluingPattern.algebra P F).X} (hM : IsPathMonodromy κ P F w M) :
    DefectTQFT.AGS.IsCurveMonodromy θ P F w
      (_root_.AGS.Monodromy.scale κ (endWeight P w) M) := by
  obtain ⟨-, x, hx, rfl⟩ := (isPathMonodromy_iff κ w M).1 hM
  refine ⟨x, hx, fun V => ?_⟩
  rw [_root_.AGS.Monodromy.scale_scale, scale_circle hκ]

/-- **The quantum characters of a circle.**  When the ends of `w` have weight `1`, the family in
powers of the twist has as q-traces the quantum characters of the monodromy of `w`. -/
theorem exists_isPathMonodromy_characters {κ θ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm)
    (hr : TensorCat.IsRibbon θ) {w : FreeGroup (Fin n)} (he : endWeight P w = 1)
    {N : _root_.AGS.Monodromy (GluingPattern.algebra P F).X}
    (hN : DefectTQFT.AGS.IsCurveMonodromy θ P F w N) :
    ∃ M, IsPathMonodromy κ P F w M ∧
      ∀ X, _root_.AGS.quantumTrace θ N X = _root_.AGS.quantumCharacter κ M X := by
  obtain ⟨x, hx, h⟩ := hN
  refine ⟨_, (isPathMonodromy_iff κ w _).2 ⟨by rwa [hκ, Iso.symm_symm_eq], x, hx, rfl⟩, fun X => ?_⟩
  rw [_root_.AGS.quantumCharacter, hκ, Iso.symm_symm_eq]
  congr 1
  rw [← he, _root_.AGS.Monodromy.scale_scale, scale_circle hκ]
  exact funext h

omit [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Multiplying by a power of `κ` passes a map of the target. -/
theorem scale_comp {A B : C} (κ : 𝟭 C ≅ 𝟭 C) (e : ℤ) (M : _root_.AGS.Monodromy A) (f : A ⟶ B)
    (V : C) : _root_.AGS.Monodromy.scale κ e M V ≫ f =
      _root_.AGS.Monodromy.scale κ e (show _root_.AGS.Monodromy B from fun X => M X ≫ f) V :=
  Category.assoc _ _ _

end FurtherTheory.AGS
