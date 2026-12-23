/-
Values at the upward point in the skein category with coupons.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Circle
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion
import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Garside.PermBraid
import Canon.Lemmas.Homfly.SUNSkein.CouponLift
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.CutTrace

/-!
# The dimension and the Hopf pairing of the upward point

In the skein category with coupons the upward point has the dimension `[N]`, and the crossing
relation gives its Hopf pairing `x² ([N]² + (s - s⁻¹) sᴺ [N])`.

* `Homfly.CouponSkeinCategory.ribbonDim_point`, `Homfly.CouponSkeinCategory.sPairing_point`.
* `Homfly.CouponSkeinCategory.ribbonTrace_two_strands`: traces on two parallel points.
* `Homfly.CouponSkeinCategory.ribbonTrace_antisymmetriser_two`: the trace of `g_2`.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace Homfly.CouponSkeinCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The dimension of the upward point is `[N]`. -/
theorem ribbonDim_point :
    TensorCat.ribbonDim (twist x s) (obj x s [false] : CouponSkeinCategory k N x s) =
      QuantumGroup.qInt s N • 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
  have h := TensorCat.ribbonDim_map (inclusion (k := k) (N := N) x s) (θ := FT.twist)
    (θ' := twist (k := k) (N := N) x s) (fun _ => rfl) (FT.of [false])
  rw [← circle_eq_ribbonDim] at h
  refine h.trans ?_
  have hc := map_circle (k := k) (N := N) x s
  change Functor.LaxMonoidal.ε (inclusion x s) ≫
    (inclusion (k := k) (N := N) x s).map circle ≫ Functor.OplaxMonoidal.η (inclusion x s) = _
  rw [hc]
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  exact congrArg (_ • ·) (Category.id_comp _)

/-- The twist of the upward point is `x sᴺ`. -/
theorem twist_point :
    (twist x s).hom.app (obj x s [false] : CouponSkeinCategory k N x s) =
      ((x : k) * (s : k) ^ N) • 𝟙 (obj x s [false]) := by
  have h := map_kink (k := k) (N := N) x s
  rw [inv_inv, Units.val_pow_eq_pow_val] at h
  exact h

/-- The crossing relation at the upward point. -/
theorem braiding_point :
    (↑x⁻¹ : k) • ((braidedCategory x s).braiding
          (obj x s [false] : CouponSkeinCategory k N x s) (obj x s [false])).hom -
        (x : k) • ((braidedCategory x s).braiding
          (obj x s [false] : CouponSkeinCategory k N x s) (obj x s [false])).inv =
      ((s : k) - ((s⁻¹ : kˣ) : k)) •
        𝟙 ((obj x s [false] : CouponSkeinCategory k N x s) ⊗ obj x s [false]) :=
  map_crossing x s

/-- **The Hopf pairing of the upward point.** -/
theorem sPairing_point :
    TensorCat.sPairing (twist x s) (obj x s [false] : CouponSkeinCategory k N x s)
        (obj x s [false]) =
      ((x : k) ^ 2 * (QuantumGroup.qInt s N ^ 2 +
        ((s : k) - ((s⁻¹ : kˣ) : k)) * ((s : k) ^ N * QuantumGroup.qInt s N))) •
        𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
  let W : CouponSkeinCategory k N x s := obj x s [false]
  let θ := twist (k := k) (N := N) x s
  let z : k := (s : k) - ((s⁻¹ : kˣ) : k)
  have hθ : TensorCat.IsTwist θ := isTwist_twist x s
  have hsq : (β_ W W).hom ≫ (β_ W W).hom =
      ((x : k) * z) • (β_ W W).hom + ((x : k) ^ 2) • 𝟙 (W ⊗ W) := by
    have h0 : (↑x⁻¹ : k) • (β_ W W).hom - (x : k) • (β_ W W).inv = z • 𝟙 (W ⊗ W) :=
      braiding_point (N := N) x s
    have h := congrArg (fun g => (x : k) • ((β_ W W).hom ≫ g)) h0
    simp only [Preadditive.comp_sub, Linear.comp_smul, Iso.hom_inv_id, smul_sub, smul_smul,
      Units.mul_inv, one_smul, Category.comp_id] at h
    rw [← h, sq, sub_add_cancel]
  have ht : TensorCat.ribbonTrace θ (β_ W W).hom =
      ((x : k) * (s : k) ^ N * QuantumGroup.qInt s N) • 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
    rw [ReshetikhinTuraev.ribbonTrace_braiding_self θ hθ W, twist_point,
      TensorCat.ribbonTrace_smul]
    exact (congrArg (fun g => ((x : k) * (s : k) ^ N) • g) (ribbonDim_point (N := N) x s)).trans
      (smul_smul _ _ _)
  have hi : TensorCat.ribbonTrace θ (𝟙 (W ⊗ W)) =
      (QuantumGroup.qInt s N ^ 2) • 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
    refine (TensorCat.ribbonDim_tensor hθ W W).trans ?_
    rw [ribbonDim_point, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← sq]
  rw [TensorCat.sPairing]
  change TensorCat.ribbonTrace θ ((β_ W W).hom ≫ (β_ W W).hom) = _
  rw [hsq, TensorCat.ribbonTrace_add, TensorCat.ribbonTrace_smul, TensorCat.ribbonTrace_smul, ht,
    hi, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- The traces on two upward points: that of the identity is `[N]²`, that of the crossing is
`x sᴺ [N]`. -/
theorem ribbonTrace_two_strands (a b : k) :
    TensorCat.ribbonTrace (twist (k := k) (N := N) x s)
        (a • 𝟙 (obj (k := k) (N := N) x s [false] ⊗
            (obj (k := k) (N := N) x s [false] ⊗ 𝟙_ (CouponSkeinCategory k N x s))) +
          b • (BraidRep.braidFirst (obj (k := k) (N := N) x s [false]) (𝟙_ _)).hom) =
      (a * QuantumGroup.qInt s N ^ 2 + b * ((x : k) * (s : k) ^ N * QuantumGroup.qInt s N)) •
        𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
  let W : CouponSkeinCategory k N x s := obj x s [false]
  let θ := twist (k := k) (N := N) x s
  have hθ : TensorCat.IsTwist θ := isTwist_twist x s
  let e : W ⊗ (W ⊗ 𝟙_ (CouponSkeinCategory k N x s)) ≅ W ⊗ W := whiskerLeftIso W (ρ_ W)
  have hi : TensorCat.ribbonTrace θ (𝟙 (W ⊗ (W ⊗ 𝟙_ (CouponSkeinCategory k N x s)))) =
      (QuantumGroup.qInt s N ^ 2) • 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
    refine (TensorCat.ribbonDim_eq_of_iso θ e).trans ?_
    rw [TensorCat.ribbonDim_tensor hθ W W, ribbonDim_point, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul, ← sq]
  have hb : TensorCat.ribbonTrace θ (BraidRep.braidFirst W (𝟙_ _)).hom =
      ((x : k) * (s : k) ^ N * QuantumGroup.qInt s N) •
        𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
    have h : e.inv ≫ (BraidRep.braidFirst W (𝟙_ _)).hom ≫ e.hom = (β_ W W).hom := by
      rw [Iso.inv_comp_eq, BraidRep.braidFirst_hom]
      simp only [e, whiskerLeftIso_hom]
      monoidal
    rw [← TensorCat.ribbonTrace_conj θ e, h, ReshetikhinTuraev.ribbonTrace_braiding_self θ hθ W,
      twist_point, TensorCat.ribbonTrace_smul]
    exact (congrArg (fun g => ((x : k) * (s : k) ^ N) • g) (ribbonDim_point (N := N) x s)).trans
      (smul_smul _ _ _)
  change TensorCat.ribbonTrace θ (a • 𝟙 (W ⊗ (W ⊗ 𝟙_ (CouponSkeinCategory k N x s))) +
    b • (BraidRep.braidFirst W (𝟙_ _)).hom) = _
  rw [TensorCat.ribbonTrace_add, TensorCat.ribbonTrace_smul, TensorCat.ribbonTrace_smul, hi, hb,
    smul_smul, smul_smul, ← add_smul]

/-- The trace of the antisymmetriser of two upward points. -/
theorem ribbonTrace_antisymmetriser_two :
    TensorCat.ribbonTrace (twist (k := k) (N := N) x s)
        (antisymmetriser x s (obj (k := k) (N := N) x s [false]) 2) =
      ((s : k) / ((s : k) + ((s⁻¹ : kˣ) : k)) * (QuantumGroup.qInt s N ^ 2 -
        ((x * s : kˣ) : k)⁻¹ * ((x : k) * (s : k) ^ N * QuantumGroup.qInt s N))) •
        𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
  let W : CouponSkeinCategory k N x s := obj x s [false]
  have h1 : (BraidRep.rep W 2 (Hecke.positivePermBraid (1 : Equiv.Perm (Fin 2)))).hom = 𝟙 _ := by
    rw [Hecke.positivePermBraid, Garside.Perm.permBraid_one (Braid.braidRel_σ 1), map_one]
    rfl
  have h2 : (BraidRep.rep W 2 (Hecke.positivePermBraid (Equiv.swap (0 : Fin 2) 1))).hom =
      (BraidRep.braidFirst W (𝟙_ _)).hom := by
    rw [Hecke.positivePermBraid, show Equiv.swap (0 : Fin 2) 1 =
      Garside.Perm.adjSwap (0 : Fin 1) from rfl,
      Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1), BraidRep.rep_σ]
    rfl
  have hg : (antisymmetriser x s W 2 : BraidRep.tensorPow W 2 ⟶ BraidRep.tensorPow W 2) =
      (show BraidRep.tensorPow W 2 ⟶ BraidRep.tensorPow W 2 from
      ((s : k) / ((s : k) + ((s⁻¹ : kˣ) : k))) • 𝟙 (W ⊗ (W ⊗ 𝟙_ (CouponSkeinCategory k N x s))) +
        (((s : k) / ((s : k) + ((s⁻¹ : kˣ) : k))) * (-(↑(x * s)⁻¹ : k))) •
          (BraidRep.braidFirst W (𝟙_ _)).hom) := by
    unfold antisymmetriser
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} from by decide, Finset.sum_pair (by decide), map_add,
      show braidSumEnd k W 2 = MonoidAlgebra.lift k _ _ (braidEnd W 2) from rfl,
      MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, Garside.Perm.invCount_one,
      show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide, smul_add, smul_smul,
      smul_smul, pow_zero, pow_one, mul_one]
    rw [show braidEnd W 2 (Hecke.positivePermBraid 1) =
        (BraidRep.rep W 2 (Hecke.positivePermBraid 1)).hom from rfl,
      show braidEnd W 2 (Hecke.positivePermBraid (Equiv.swap 0 1)) =
        (BraidRep.rep W 2 (Hecke.positivePermBraid (Equiv.swap 0 1))).hom from rfl, h1, h2,
      show (QuantumGroup.qFactorial s 2)⁻¹ * (s : k) ^ Nat.choose 2 2 =
        (s : k) / ((s : k) + ((s⁻¹ : kˣ) : k)) by
        simp [QuantumGroup.qFactorial, Finset.prod_range_succ, QuantumGroup.qInt,
          Finset.sum_range_succ, div_eq_mul_inv, mul_comm]]
    rfl
  refine (congrArg (TensorCat.ribbonTrace _) hg).trans
    ((ribbonTrace_two_strands (N := N) x s _ _).trans ?_)
  congr 1
  rw [Units.val_inv_eq_inv_val (x * s)]
  ring


end Homfly.CouponSkeinCategory

end
