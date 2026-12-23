import Canon.KTheory.TwistedBundle
import Canon.Lemmas.AltlandZirnbauer.SymmetryClass
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A symmetry of order two acting on a point

The twistings of a point by the group of order two, whose generator acts like one of the elements
`1`, `T`, `C` and `S = TC` of the Klein four-group, and the action of the extended group on a
Hilbert space that one operator gives.

## Main definitions

* `AltlandZirnbauer.TwistedExtension.comap`: the pullback of a twisted extension.
* `FurtherNotions.kleinTwist`: the twisting.
* `FurtherNotions.kleinOp`: the action.
-/

noncomputable section

open AltlandZirnbauer AltlandZirnbauer.TwistedExtension KTheory
open scoped InnerProductSpace

/-- The pullback of a twisted extension along a homomorphism of groups. -/
def AltlandZirnbauer.TwistedExtension.comap {A B : Type} [Group A] [Group B] {φ : A →* ℤˣ}
    (τ : TwistedExtension φ) (f : B →* A) : TwistedExtension (φ.comp f) where
  carrier := (τ.ext.rightHom.comp (MonoidHom.fst τ.carrier B)).eqLocus (f.comp (MonoidHom.snd _ B))
  ext :=
    { inl := (τ.ext.inl.prod 1).codRestrict _ fun z => by
        show τ.ext.rightHom (τ.ext.inl z) = f 1
        rw [τ.ext.rightHom_inl, map_one]
      rightHom := (MonoidHom.snd _ B).comp (Subgroup.subtype _)
      inl_injective := fun z w h => τ.ext.inl_injective (congrArg (fun p => p.1.1) h)
      range_inl_eq_ker_rightHom := by
        ext ⟨⟨e, g⟩, h⟩
        constructor
        · rintro ⟨z, hz⟩
          exact (congrArg (fun p => p.1.2) hz).symm
        · rintro (rfl : g = 1)
          have he : e ∈ τ.ext.inl.range := by
            rw [τ.ext.range_inl_eq_ker_rightHom]
            exact (show τ.ext.rightHom e = f 1 from h).trans (map_one f)
          obtain ⟨z, rfl⟩ := he
          exact ⟨z, rfl⟩
      rightHom_surjective := fun g => by
        obtain ⟨e, he⟩ := τ.ext.rightHom_surjective (f g)
        exact ⟨⟨(e, g), he⟩, rfl⟩ }
  conj_inl := fun ⟨⟨e, g⟩, h⟩ z => Subtype.ext (Prod.ext ((τ.conj_inl e z).trans (by
    rw [show τ.ext.rightHom e = f g from h]
    rfl)) (by simp))

namespace FurtherNotions

variable (k : KleinGroup) (a b : ℤˣ)

/-- The homomorphism from the group of order two that carries its generator to an element of the
Klein group. -/
def kleinHom : ℤˣ →* (⊤ : Subgroup KleinGroup) where
  toFun s := ⟨if s = 1 then 1 else k, Subgroup.mem_top _⟩
  map_one' := rfl
  map_mul' s t := Subtype.ext (by revert k s t; decide)

@[simp]
lemma kleinHom_neg_one : (kleinHom k (-1) : KleinGroup) = k := rfl

/-- The twisting of a point by a symmetry of order two that acts like the element `k` of the Klein
group, the squares of `T` and `C` being the signs `a` and `b`. -/
abbrev kleinTwist : EquivariantTwist where
  space := PUnit
  sym := ℤˣ
  antilinearSign := (restrictedSign ⊤).comp (kleinHom k)
  paritySign := (hamiltonianSign.comp (Subgroup.subtype ⊤)).comp (kleinHom k)
  extension := (model ⊤ a b).comap (kleinHom k)
  act _ := ContinuousMap.id _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  kernel := ⊥
  act_kernel := by first | exact fun _ _ _ => rfl | exact ⟨inferInstance, fun _ _ _ => rfl⟩
  lift := 1
  rightHom_lift n := (Subgroup.mem_bot.1 n.2).symm
  scalar _ := 1
  scalar_mul _ _ _ := (mul_one 1).symm
  normal := inferInstance
  antilinearSign_kernel n hn := by rw [Subgroup.mem_bot.1 hn, map_one]
  paritySign_kernel n hn := by rw [Subgroup.mem_bot.1 hn, map_one]
  conj_lift e n := by simp
  scalar_conj g n x := by simp [signAct]

/-- The lift of the symmetry. -/
def kleinLift : (kleinTwist k a b).extension.carrier :=
  ⟨((⟨1, kleinHom k (-1)⟩ : SignPairExtension ⊤ a b), -1), rfl⟩

/-- The square of the lift. -/
lemma kleinLift_mul_self : kleinLift k a b * kleinLift k a b =
    (kleinTwist k a b).extension.ext.inl (signCircle (signPairing a b k k)) := by
  refine Subtype.ext (Prod.ext (SignPairExtension.ext' ?_ (Subtype.ext ?_)) rfl)
  · show (1 : Circle) * signAct _ 1 * signCircle (signPairing a b k k) =
      signCircle (signPairing a b k k)
    simp [signAct]
  · exact Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : E →L[ℝ] E)

/-- The action of the extended group that an operator for the symmetry gives. -/
def kleinOp (e : (kleinTwist k a b).extension.carrier) : C(PUnit.{1}, E →L[ℝ] E) :=
  ContinuousMap.const _ (((e.1.1 : SignPairExtension ⊤ a b).circle : ℂ) •
    if e.1.2 = 1 then .id ℝ E else R)

variable {k a b R}

lemma kleinOp_apply (e : (kleinTwist k a b).extension.carrier) (x : PUnit) (v : E) :
    kleinOp k a b R e x v = ((e.1.1 : SignPairExtension ⊤ a b).circle : ℂ) •
      if e.1.2 = 1 then v else R v := by
  show ((e.1.1 : SignPairExtension ⊤ a b).circle : ℂ) • (if e.1.2 = 1 then
    ContinuousLinearMap.id ℝ E else R) v = _
  split_ifs <;> rfl

lemma kleinOp_kleinLift (x : PUnit) (v : E) : kleinOp k a b R (kleinLift k a b) x v = R v :=
  (kleinOp_apply _ x v).trans (one_smul ℂ (R v))

lemma kleinOp_inl (z : Circle) (x : PUnit) (v : E) :
    kleinOp k a b R ((kleinTwist k a b).extension.ext.inl z) x v = (z : ℂ) • v :=
  kleinOp_apply _ x v

lemma kleinOp_lift (n : (kleinTwist k a b).kernel) (x : PUnit) (v : E) :
    kleinOp k a b R ((kleinTwist k a b).lift n) x v = ((kleinTwist k a b).scalar n x : ℂ) • v :=
  kleinOp_inl 1 x v

lemma coe_signAct (s : ℤˣ) (z : Circle) : ((signAct s z : Circle) : ℂ) = signConj s z := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [signAct, signConj]
  · simp [signAct, signConj, ← Circle.coe_inv_eq_conj]

/-- An operator that is linear or antilinear by `φ` and has the right square gives an action. -/
lemma kleinOp_mul (h₁ : ∀ (z : ℂ) v, R (z • v) = signConj k.1 z • R v)
    (h₂ : ∀ v, R (R v) = (signCircle (signPairing a b k k) : ℂ) • v)
    (e e' : (kleinTwist k a b).extension.carrier) (x y : PUnit) (v : E) :
    kleinOp k a b R (e * e') x v = kleinOp k a b R e y (kleinOp k a b R e' x v) := by
  have hm (z w : Circle) (s t : ℤˣ) : ((z * signAct (kleinHom k s : KleinGroup).1 w *
      signCircle (signPairing a b (kleinHom k s) (kleinHom k t)) : Circle) : ℂ) •
        (if s * t = 1 then v else R v) = (z : ℂ) •
          if s = 1 then (w : ℂ) • (if t = 1 then v else R v)
          else R ((w : ℂ) • if t = 1 then v else R v) := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · simp [signPairing_one_left, signAct, smul_smul]
    · simp [signPairing_one_left, signAct, smul_smul]
    · simp [signPairing_one_right, h₁, coe_signAct, smul_smul]
    · simp [h₁, h₂, coe_signAct, smul_smul, mul_assoc]
  refine (kleinOp_apply _ x v).trans ?_
  rw [kleinOp_apply, kleinOp_apply, ← hm]
  have h (e : (kleinTwist k a b).extension.carrier) :
      (e.1.1 : SignPairExtension ⊤ a b).base = kleinHom k e.1.2 := e.2
  rw [← h, ← h]
  rfl

/-- If the operator commutes or anticommutes with another one by `c`, so does the action. -/
lemma kleinOp_comm {G : E →L[ℂ] E} (h : ∀ v, R (G v) = ((k.2 : ℤ) : ℂ) • G (R v))
    (e : (kleinTwist k a b).extension.carrier) (x : PUnit) (v : E) : kleinOp k a b R e x (G v) =
      (((kleinTwist k a b).paritySign ((kleinTwist k a b).extension.ext.rightHom e) : ℤ) : ℂ) •
        G (kleinOp k a b R e x v) := by
  rw [kleinOp_apply, kleinOp_apply]
  show _ = (((kleinHom k e.1.2 : KleinGroup).2 : ℤ) : ℂ) • _
  rcases Int.units_eq_one_or e.1.2 with h' | h'
  · simp [h']
  · rw [h', if_neg (by decide), if_neg (by decide), h, kleinHom_neg_one, map_smul, smul_comm]

end Action

section Inner

variable {k a b} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {R : E →L[ℝ] E}

/-- Unitary operators are linear and antiunitary ones antilinear. -/
lemma map_smul_of_inner {s : ℤˣ} (h : ∀ v w, ⟪R v, R w⟫_ℂ = signConj s ⟪v, w⟫_ℂ) (z : ℂ) (v : E) :
    R (z • v) = signConj s z • R v := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signConj] <;> ring

/-- A unitary or antiunitary operator gives an action by such operators. -/
lemma inner_kleinOp (h : ∀ v w, ⟪R v, R w⟫_ℂ = signConj k.1 ⟪v, w⟫_ℂ)
    (e : (kleinTwist k a b).extension.carrier) (x : PUnit) (v w : E) :
    ⟪kleinOp k a b R e x v, kleinOp k a b R e x w⟫_ℂ =
      signConj ((kleinTwist k a b).antilinearSign ((kleinTwist k a b).extension.ext.rightHom e))
        ⟪v, w⟫_ℂ := by
  have hc (z : Circle) : starRingEnd ℂ z * z = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rw [kleinOp_apply, kleinOp_apply, inner_smul_left, inner_smul_right, ← mul_assoc, hc, one_mul]
  show _ = signConj (kleinHom k e.1.2 : KleinGroup).1 _
  rcases Int.units_eq_one_or e.1.2 with h' | h'
  · simp [h', signConj]
  · simp [h', h]

end Inner

end FurtherNotions

end
