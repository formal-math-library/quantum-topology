/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ClosureBridge

/-!
# Retracts of factorizations with corrections

A map of factorizations of zero without corrections of its own, whose image is a deformation retract
for the differentials at every point, becomes an isomorphism in the derived category.  The
corrections of the target and the action of the unipotent radical on the homotopy only raise the
degree of the forms.

## Main results

* `FurtherTheory.stableQuasiIsos_map_descent`: the descent of such a map is a quasi-isomorphism.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

/-- An injective map of complexes, with a homotopy onto its image up to an operator that vanishes
after finitely many steps, is bijective on homology. -/
theorem bijective_homologyMap_of_homotopy {P Q : PeriodicComplex n} (j : P ⟶ Q)
    (hj : Function.Injective j.linear) (H E : Q.carrier → Q.carrier)
    (hH : ∀ y, H (j.linear y) = 0)
    (hE : ∀ x, ∃ y, x = Q.differential (H x) + H (Q.differential x) + j.linear y + E x)
    (hnil : ∀ x, ∃ k, E^[k] x = 0) : Function.Bijective (PeriodicComplex.homologyMap j) := by
  have key : ∀ k x, E^[k] x = 0 → (∃ a, Q.differential x = j.linear a) →
      ∃ y b, x = Q.differential y + j.linear b := by
    intro k
    induction k with
    | zero =>
      intro x hx _
      exact ⟨0, 0, by simpa using hx⟩
    | succ k ih =>
      rintro x hx ⟨a, ha⟩
      obtain ⟨b, hb⟩ := hE x
      rw [ha, hH, add_zero] at hb
      obtain ⟨y, c, hc⟩ := ih (E x) hx ⟨a - P.differential b, by
        rw [map_sub, ← ha, j.map_differential]
        conv_rhs => rw [hb]
        simp [Q.differential_differential]⟩
      exact ⟨H x + y, b + c, by
        conv_lhs => rw [hb, hc]
        simp only [map_add]
        abel⟩
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    induction a using Submodule.Quotient.induction_on with
    | H m =>
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1
        (show (Submodule.Quotient.mk (⟨j.linear m.1, _⟩ : LinearMap.ker Q.differential) :
          Q.Homology) = 0 from ha)
      obtain ⟨k, hk⟩ := hnil x
      obtain ⟨y, b, hb⟩ := key k x hk ⟨m.1, hx⟩
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨b, hj ?_⟩
      refine (j.map_differential b).trans (Eq.trans ?_ hx)
      rw [hb, map_add, Q.differential_differential, zero_add]
  · intro a
    induction a using Submodule.Quotient.induction_on with
    | H m =>
      obtain ⟨k, hk⟩ := hnil m.1
      have hm : Q.differential m.1 = 0 := m.2
      obtain ⟨y, b, hb⟩ := key k m.1 hk ⟨0, by rw [hm, map_zero]⟩
      refine ⟨Submodule.Quotient.mk ⟨b, LinearMap.mem_ker.2 (hj ?_)⟩,
        (Submodule.Quotient.eq _).2 ⟨-y, ?_⟩⟩
      · rw [j.map_differential, map_zero, ← hm]
        conv_rhs => rw [hb]
        rw [map_add, Q.differential_differential, zero_add]
      · refine (map_neg _ y).trans ?_
        show -Q.differential y = j.linear b - m.1
        conv_rhs => rw [hb]
        abel

section Cochains

open FurtherNotions.Descent

variable {S : BorelSpace Unit unitFunctions n 1} {P Q : MixedFactorization S fun _ => 0}

/-- A field without corrections acts on cochains by its values. -/
theorem operatorAct_single {d : ℤ} {f : S.Field P.carrier Q.carrier}
    {L : S.Point → P.carrier →ₗ[ℂ] Q.carrier} (hf : f = Forms.single ∅ L)
    (hL : S.IsHomogeneous P.rep P.sign Q.rep Q.sign d f)
    (m : Finset (Root n 1) → (productSpace S).Point → (productPullback P).carrier)
    (V : Finset (Root n 1)) (y : ProductPoint S) :
    operatorAct f m V y = ((-1 : ℂ) ^ d) ^ V.card • L y.2 (m V y) := by
  subst hf
  have h := hL.conjParity_pow P.sign_sign ∅ y.2 V.card
  rw [Forms.single_apply_self, Finset.card_empty, Nat.cast_zero, add_zero] at h
  have e : (productSnd S).comap (Forms.single ∅ L) = Forms.single ∅ fun y => L y.2 :=
    Forms.comap_single _ _ _
  exact (congrFun (congrFun ((congrArg (fun f => (productSpace S).act P.sign Q.sign f m) e).trans
    (Forms.single_empty_mul _ _ _ _)) V) y).trans (LinearMap.congr_fun h (m V y))

/-- In the least degree of a cochain the differential is the one without corrections. -/
theorem total_of_lower
    {m : Finset (Root n 1) → (productSpace S).Point → (productPullback P).carrier}
    (hm : m ∈ (productSpace S).cochains (productPullback P).carrier) {V : Finset (Root n 1)}
    (hV : ∀ U : Finset (Root n 1), U.card < V.card → m U = 0) (y : ProductPoint S) :
    (productPullback P).total m V y = (-1 : ℂ) ^ V.card • P.diff ∅ y.2 (m V y) := by
  have h := P.homogeneous.conjParity_pow P.sign_sign ∅ y.2 V.card
  rw [Finset.card_empty, Nat.cast_zero, add_zero, zpow_one] at h
  have hce : (productSpace S).ce (productPullback P).rep m V = 0 :=
    ce_eq_zero_of_card (productPullback P).rational hm fun U hU => hV U (by omega)
  refine (congrArg (· + _) (congrFun hce y)).trans ((zero_add _).trans ?_)
  rw [act, Forms.mul, Finset.sum_eq_single ∅]
  · rw [Finset.sdiff_empty, Forms.shuffle_empty_left, one_smul]
    exact (congrArg (fun L : P.carrier →ₗ[ℂ] P.carrier =>
      (conjParity P.sign P.sign ^ V.card) L (m V y)) (productSnd_comap_apply P.diff ∅ y)).trans
        (LinearMap.congr_fun h (m V y))
  · intro U hU hne
    have hc : (V \ U).card < V.card := Finset.card_lt_card
      (Finset.sdiff_ssubset (Finset.mem_powerset.1 hU) (Finset.nonempty_iff_ne_empty.2 hne))
    rw [hV _ hc]
    simp
  · exact fun h => absurd (Finset.empty_mem_powerset _) h

end Cochains

open FurtherNotions.Descent in
/-- **The descent of a map onto a deformation retract at every point is a quasi-isomorphism.** -/
theorem stableQuasiIsos_map_descent
    {K P : MixedFactorization (freeTripleSpace n) fun _ => 0} (i : K ⟶ P)
    {I : (freeTripleSpace n).Point → K.carrier →ₗ[ℂ] P.carrier} (hi : i.field = Forms.single ∅ I)
    {p : (freeTripleSpace n).Point → P.carrier →ₗ[ℂ] K.carrier}
    (hp : (freeTripleSpace n).IsHomogeneous P.rep P.sign K.rep K.sign 0 (Forms.single ∅ p))
    {h : (freeTripleSpace n).Point → P.carrier →ₗ[ℂ] P.carrier}
    (hh : (freeTripleSpace n).IsHomogeneous P.rep P.sign P.rep P.sign (-1) (Forms.single ∅ h))
    (hpI : ∀ z w, p z (I z w) = w) (hhI : ∀ z w, h z (I z w) = 0)
    (hId : ∀ z w, P.diff ∅ z (h z w) + h z (P.diff ∅ z w) + I z (p z w) = w) :
    stableQuasiIsos n ((descent n).map i) := by
  let J := ((descent n).map i).linear
  let D := ((descent n).obj P).differential
  let H : ((descent n).obj P).carrier →ₗ[FreeTriple.functions n] ((descent n).obj P).carrier :=
    operatorMap (identityMap n) hh
  let R : ((descent n).obj P).carrier →ₗ[FreeTriple.functions n] ((descent n).obj K).carrier :=
    operatorMap (identityMap n) hp
  have hJ : ∀ m V (y : ProductPoint (freeTripleSpace n)), (J m).1 V y = I y.2 (m.1 V y) :=
    fun m V y => (operatorAct_single hi i.homogeneous m.1 V y).trans (by
      rw [zpow_zero, one_pow, one_smul])
  have hH : ∀ m V (y : ProductPoint (freeTripleSpace n)),
      (H m).1 V y = (-1 : ℂ) ^ V.card • h y.2 (m.1 V y) :=
    fun m V y => (operatorAct_single rfl hh m.1 V y).trans (by rw [zpow_neg_one, inv_neg_one])
  have hR : ∀ m V (y : ProductPoint (freeTripleSpace n)), (R m).1 V y = p y.2 (m.1 V y) :=
    fun m V y => (operatorAct_single rfl hp m.1 V y).trans (by rw [zpow_zero, one_pow, one_smul])
  let E : ((descent n).obj P).carrier → ((descent n).obj P).carrier := fun x =>
    x - D (H x) - H (D x) - J (R x)
  have hId' : ∀ z w, w - P.diff ∅ z (h z w) - h z (P.diff ∅ z w) - I z (p z w) = 0 := fun z w => by
    rw [sub_sub, sub_sub, ← add_assoc, hId, sub_self]
  have h0 : ∀ (c : ℂ) z, c • h z (0 : P.carrier) = 0 := fun c z => by rw [map_zero, smul_zero]
  have hE : ∀ k x, (∀ V, V.card < k → x.1 V = 0) → ∀ V, V.card < k + 1 → (E x).1 V = 0 :=
    fun k x hx V hV => by
      have hD : ∀ m : ((descent n).obj P).carrier, (∀ V, V.card < k → m.1 V = 0) →
          ∀ y : ProductPoint (freeTripleSpace n),
            (D m).1 V y = (-1 : ℂ) ^ V.card • P.diff ∅ y.2 (m.1 V y) := fun m hm y =>
        total_of_lower m.2.1 (fun U hU => hm U (by omega)) y
      have hHx : ∀ V, V.card < k → (H x).1 V = 0 := fun V hV =>
        funext fun y : ProductPoint (freeTripleSpace n) => by
          rw [hH, hx V hV]
          exact h0 _ _
      funext y
      have e : (E x).1 V y = x.1 V y - (D (H x)).1 V y - (H (D x)).1 V y - (J (R x)).1 V y := rfl
      rw [e, hD _ hHx, hH, hH, hD x hx, hJ, hR, map_smul, map_smul, smul_smul, smul_smul, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_smul, one_smul]
      exact hId' _ _
  have hb := bijective_homologyMap_of_homotopy ((descent n).map i)
    (Function.LeftInverse.injective (g := R) fun m => Subtype.ext (funext fun V => funext fun y =>
      ((hR _ _ _).trans (congrArg _ (hJ _ _ _))).trans (hpI _ _))) H E
    (fun m => Subtype.ext (funext fun V => funext fun y => (hH _ _ _).trans
      ((congrArg (_ • ·) ((congrArg _ (hJ _ _ _)).trans ((hhI _ _).trans (map_zero _).symm))).trans
        (h0 _ y.2))))
    (fun x => ⟨R x, by simp only [E]; abel⟩) fun x => by
      have hk : ∀ k V, V.card < k → (E^[k] x).1 V = 0 := fun k => by
        induction k with
        | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hE k _ ih
      exact ⟨(Finset.univ : Finset (Root n 1)).card + 1, Subtype.ext (funext fun V =>
        hk _ V (Nat.lt_succ_of_le (Finset.card_le_univ V)))⟩
  exact fun _ _ => ⟨LocalizedModule.map_injective _ _ hb.1, LocalizedModule.map_surjective _ _ hb.2⟩

end FurtherTheory
