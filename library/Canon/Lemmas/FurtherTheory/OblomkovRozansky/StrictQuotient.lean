import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrictCochains
import Canon.OblomkovRozansky.ClosureInvariants

/-!
# The derived invariants of a strictly equivariant factorization

Let a space `S` lie over the triples `(X, Y, v)`, and let a factorization of zero on `S` commute
with the Borel subgroup `B` and have no corrections.  Then its regular sections are a complex of
`B`-equivariant modules over the functions of the triples, the push-forward of the factorization.
The derived invariants are quasi-isomorphic to it: a section `u` goes to the closed cochain
`(b, z) ↦ b⁻¹ u (b z)` of degree zero.

## Main results

* `FurtherTheory.nonempty_pushedComplex_iso`: the isomorphism in the derived category.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions)

namespace FurtherTheory

variable {n : ℕ} {S : BorelSpace Unit unitFunctions n 1}

/-! ### The closed cochains of degree zero -/

section Spread

variable {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup Unit n 1) W}

/-- An equivariant map comes from its values at the identity. -/
theorem eq_moveBack {f : (productSpace S).Point → W} (hf : f ∈ equivariantMaps (productSpace S) ρ) :
    f = moveBack ρ fun z => f ((1, z) : ProductPoint S) := by
  refine funext fun p : ProductPoint S => ?_
  refine Eq.trans ?_ (hf.2 p.1⁻¹ ((1, borelIncl Unit n p.1 • p.2) : ProductPoint S))
  refine congrArg f (Prod.ext ?_ (borelIncl_inv_smul S p.1 p.2).symm)
  show p.1 = 1 * (p.1⁻¹)⁻¹
  rw [inv_inv, one_mul]

end Spread

/-! ### The map of complexes -/

section Quotient

variable (π : TripleMap S) {P : MixedFactorization S fun _ => 0}
  (hP : ∀ T, T ≠ ∅ → P.diff T = 0) (hs : IsStrict P.rep P.rep 1 P.diff)

include hP in
/-- The differential of a factorization without corrections on the points `(b, z)`. -/
theorem total_productPullback (m : Finset (Root n 1) → (productSpace S).Point → P.carrier) :
    (productPullback P).total m =
      (productSpace S).ce P.rep m + Forms.signedMap (fun p => P.diff ∅ p.2) m := by
  have e : (productSnd S).comap P.diff = Forms.single ∅ fun p => P.diff ∅ p.2 := by
    have h : P.diff = Forms.single ∅ (P.diff ∅) := funext fun T => by
      by_cases hT : T = ∅
      · rw [hT, Forms.single_apply_self]
      · rw [hP T hT, Forms.single_apply_ne hT]
    conv_lhs => rw [h]
    exact Forms.comap_single _ _ _
  show (productSpace S).ce P.rep m + (productSpace S).act P.sign P.sign
    ((productSnd S).comap P.diff) m = _
  rw [e, act_single_empty P.sign_sign fun z w => by simpa using P.homogeneous.parity ∅ _ w]

/-- The cochain of degree zero of a map. -/
def zeroCochain (u : S.Point → P.carrier) :
    Finset (Root n 1) → (productSpace S).Point → P.carrier :=
  Forms.single ∅ (moveBack P.rep u)

theorem zeroCochain_empty (u : S.Point → P.carrier) (p : ProductPoint S) :
    zeroCochain u ∅ p = moveBack P.rep u p :=
  congrFun (Forms.single_apply_self _ _) p

theorem zeroCochain_of_ne (u : S.Point → P.carrier) {T : Finset (Root n 1)} (hT : T ≠ ∅)
    (p : ProductPoint S) : zeroCochain u T p = 0 :=
  congrFun (Forms.single_apply_ne hT _) p

theorem zeroCochain_mem {u : S.Point → P.carrier} (hu : u ∈ regularMaps S.ring P.carrier) :
    zeroCochain u ∈ invariantCochains (productPullback P) :=
  have h := (mem_equivariantMaps_iff P.rational).1 (moveBack_mem P.rational hu)
  ⟨single_mem_cochains ∅ h.1, h.2.1⟩

/-- A cochain without parts of positive degree. -/
theorem eq_zeroCochain {m : Finset (Root n 1) → (productSpace S).Point → P.carrier}
    {u : S.Point → P.carrier} (h : ∀ p, m ∅ p = moveBack P.rep u p)
    (h' : ∀ T, T ≠ ∅ → ∀ p, m T p = 0) : m = zeroCochain u := by
  funext T p
  by_cases hT : T = ∅
  · rw [hT, zeroCochain_empty, h]
  · rw [zeroCochain_of_ne u hT, h' T hT]

include hs in
/-- The strict differential commutes with the passage to the points `(b, z)`. -/
theorem diff_moveBack (u : S.Point → P.carrier) (p : ProductPoint S) :
    P.diff ∅ p.2 (moveBack P.rep u p) = moveBack P.rep (fun z => P.diff ∅ z (u z)) p := by
  have e := hs (borelIncl Unit n p.1⁻¹) (borelIncl Unit n p.1 • p.2)
    (u (borelIncl Unit n p.1 • p.2))
  rw [borelIncl_inv_smul] at e
  exact e.trans ((congrArg (· • _) (by simp [borelIncl])).trans (one_smul ℂ _))

include hP hs in
theorem total_zeroCochain {u : S.Point → P.carrier} (hu : u ∈ regularMaps S.ring P.carrier) :
    (productPullback P).total (zeroCochain u) = zeroCochain fun z => P.diff ∅ z (u z) := by
  have hce : (productSpace S).ce P.rep (zeroCochain u) = 0 :=
    ((mem_equivariantMaps_iff P.rational).1 (moveBack_mem P.rational hu)).2.2
  refine (total_productPullback hP _).trans ?_
  rw [hce, zero_add]
  refine eq_zeroCochain (fun p => ?_) fun T hT p => ?_
  · show (-1 : ℂ) ^ 0 • P.diff ∅ p.2 (zeroCochain u ∅ p) = _
    rw [zeroCochain_empty, pow_zero, one_smul, diff_moveBack hs]
  · show (-1 : ℂ) ^ T.card • P.diff ∅ p.2 (zeroCochain u T p) = _
    rw [zeroCochain_of_ne _ hT, map_zero, smul_zero]

/-- The action of `B × T_sc` on the points `(b, z)` is that on the sections. -/
theorem formRep_moveBack (h : EquivGroup Unit n 1) (u : S.Point → P.carrier) (p : ProductPoint S) :
    (monomialWeight Unit ∅ (scalingStrong n h) : ℂ) •
        P.rep (strongIncl Unit n 1 (scalingStrong n h)) (moveBack P.rep u
          (translatePoint (h.2.1 0)⁻¹ ((strongIncl Unit n 1 (scalingStrong n h))⁻¹ • p))) =
      moveBack P.rep (fun z => P.rep h (u (h⁻¹ • z))) p := by
  rw [monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_smul]
  exact rep_moveBack h u p

/-- The regular sections as closed cochains of degree zero. -/
def toQuotient : pushedComplex π P hs ⟶ descendedComplex π P where
  linear :=
    { toFun := fun u => ⟨zeroCochain u.1, zeroCochain_mem u.2⟩
      map_add' := fun u v => Subtype.ext (Eq.symm (eq_zeroCochain
        (fun p => by
          show zeroCochain u.1 ∅ p + zeroCochain v.1 ∅ p = _
          rw [zeroCochain_empty, zeroCochain_empty]
          exact (map_add (P.rep _) _ _).symm)
        fun T hT p => by
          show zeroCochain u.1 T p + zeroCochain v.1 T p = _
          rw [zeroCochain_of_ne _ hT, zeroCochain_of_ne _ hT, add_zero]))
      map_smul' := fun f u => Subtype.ext (Eq.symm (eq_zeroCochain
        (fun p => by
          show f.1 (movedTriple π p) • zeroCochain u.1 ∅ p = _
          rw [zeroCochain_empty]
          refine (map_smul (P.rep _) _ _).symm.trans ?_
          exact congrArg (fun q => P.rep (borelIncl Unit n p.1⁻¹)
            (f.1 q • u.1 (borelIncl Unit n p.1 • p.2))) (map_smul π.1 _ p.2).symm)
        fun T hT p => by
          show f.1 (movedTriple π p) • zeroCochain u.1 T p = _
          rw [zeroCochain_of_ne _ hT, smul_zero])) }
  map_rep h u := Subtype.ext (Eq.symm (eq_zeroCochain
    (fun p => by
      show (monomialWeight Unit ∅ (scalingStrong n h) : ℂ) •
        P.rep (strongIncl Unit n 1 (scalingStrong n h)) (zeroCochain u.1 ∅
          (translatePoint (h.2.1 0)⁻¹ ((strongIncl Unit n 1 (scalingStrong n h))⁻¹ • p))) = _
      rw [zeroCochain_empty]
      exact formRep_moveBack h u.1 p)
    fun T hT p => by
      show (monomialWeight Unit T (scalingStrong n h) : ℂ) •
        P.rep (strongIncl Unit n 1 (scalingStrong n h)) (zeroCochain u.1 T _) = _
      rw [zeroCochain_of_ne _ hT, map_zero, smul_zero]))
  map_sign u := Subtype.ext (Eq.symm (eq_zeroCochain
    (fun p => by
      show (-1 : ℂ) ^ 0 • P.sign (zeroCochain u.1 ∅ p) = _
      rw [zeroCochain_empty, pow_zero, one_smul]
      exact P.sign_rep _ _)
    fun T hT p => by
      show (-1 : ℂ) ^ T.card • P.sign (zeroCochain u.1 T p) = _
      rw [zeroCochain_of_ne _ hT, map_zero, smul_zero]))
  map_differential u := Subtype.ext (Eq.symm (total_zeroCochain hP hs u.2))

end Quotient

/-! ### Exactness -/

section Exactness

variable (π : TripleMap S) {P : MixedFactorization S fun _ => 0}
  (hP : ∀ T, T ≠ ∅ → P.diff T = 0) (hs : IsStrict P.rep P.rep 1 P.diff)

theorem degreePart_mem_invariantCochains (k : ℕ)
    {m : Finset (Root n 1) → (productSpace S).Point → P.carrier}
    (hm : m ∈ invariantCochains (productPullback P)) :
    degreePart (productSpace S).Point P.carrier k m ∈ invariantCochains (productPullback P) := by
  refine ⟨degreePart_mem_cochains hm.1 k, fun t => funext fun T => ?_⟩
  have h := congrFun (hm.2 t) T
  show (monomialWeight Unit T ((), t, 1) : ℂ) • (productSpace S).mapRep P.rep
    (strongIncl Unit n 1 ((), t, 1)) (degreePart (productSpace S).Point P.carrier k m T) = _
  rw [degreePart_apply]
  split_ifs
  exacts [h, (congrArg (_ • ·) (map_zero _)).trans (smul_zero _)]

/-- A closed cochain of degree `k + 1` that the torus fixes is the differential of one of
degree `k`. -/
theorem exists_degree_ce_eq (k : ℕ) {m : Finset (Root n 1) → (productSpace S).Point → P.carrier}
    (hm : m ∈ invariantCochains (productPullback P))
    (hdeg : degreePart (productSpace S).Point P.carrier (k + 1) m = m)
    (hce : (productSpace S).ce P.rep m = 0) :
    ∃ y ∈ invariantCochains (productPullback P),
      degreePart (productSpace S).Point P.carrier k y = y ∧ (productSpace S).ce P.rep y = m := by
  have h₀ : m ∅ = 0 := (congrFun hdeg ∅).symm.trans ((degreePart_apply _ _ _).trans
    (if_neg (Nat.succ_ne_zero k).symm))
  obtain ⟨y, hy, e⟩ := exists_ce_eq_of_morphism (productElement S) P.rational hm.1 h₀ hce
  obtain ⟨y', hy', ht', e'⟩ := exists_invariant_primitive
    (zeroFactorization (productSpace S) P.rational) hy
      (e.symm.trans (total_zeroFactorization P.rational y).symm) hm.2
  refine ⟨_, degreePart_mem_invariantCochains k ⟨hy', ht'⟩, degreePart_degreePart k y', ?_⟩
  rw [ce_degreePart P.rational hy' k]
  exact (congrArg _ ((total_zeroFactorization P.rational y').symm.trans e')).trans hdeg

include hP in
theorem total_apply_of_eq_zero {m : Finset (Root n 1) → (productSpace S).Point → P.carrier}
    {T : Finset (Root n 1)} (hT : m T = 0) :
    ((productPullback P).total m T : (productSpace S).Point → P.carrier) =
      (productSpace S).ce P.rep m T := by
  rw [total_productPullback hP]
  funext p
  refine (congrArg ((productSpace S).ce P.rep m T p + ·) ?_).trans (add_zero _)
  show (-1 : ℂ) ^ T.card • P.diff ∅ p.2 (m T p) = 0
  rw [hT, Pi.zero_apply, map_zero, smul_zero]

variable {π}

/-- An element of the derived invariants as a cochain. -/
def toCochain : (descendedComplex π P).carrier →+
    (Finset (Root n 1) → (productSpace S).Point → P.carrier) :=
  (invariantCochains (productPullback P)).subtype.toAddMonoidHom

theorem toCochain_mem (m : (descendedComplex π P).carrier) :
    toCochain m ∈ invariantCochains (productPullback P) :=
  (show invariantCochains (productPullback P) from m).2

include hP in
/-- Modulo boundaries, a cycle of the derived invariants has only a part of degree zero. -/
theorem exists_sub_differential (k : ℕ) {m : (descendedComplex π P).carrier}
    (hdeg : ∀ T, k < T.card → toCochain m T = 0)
    (hz : (descendedComplex π P).differential m = 0) :
    ∃ y, ∀ T, T ≠ ∅ → toCochain (m - (descendedComplex π P).differential y) T = 0 := by
  induction k generalizing m with
  | zero =>
    refine ⟨0, fun T hT => ?_⟩
    rw [map_zero, sub_zero]
    exact hdeg T (Finset.card_pos.2 (Finset.nonempty_of_ne_empty hT))
  | succ k ih =>
    obtain ⟨y, hy, hyk, e⟩ := exists_degree_ce_eq k (m := degreePart _ _ (k + 1) (toCochain m))
      (degreePart_mem_invariantCochains (k + 1) (toCochain_mem m))
      (degreePart_degreePart (k + 1) _) (by
        rw [ce_degreePart P.rational (toCochain_mem m).1]
        funext T
        rw [degreePart_apply]
        split_ifs with hT
        · rw [← total_apply_of_eq_zero hP (hdeg T (by omega))]
          exact congrFun (congrArg toCochain hz) T
        · rfl)
    let y₁ : (descendedComplex π P).carrier := ⟨y, hy⟩
    obtain ⟨y₂, h₂⟩ := ih (m := m - (descendedComplex π P).differential y₁) (fun T hT => by
        have h₀ : y T = 0 := (congrFun hyk T).symm.trans ((degreePart_apply _ _ _).trans
          (if_neg (by omega)))
        have h₁ : toCochain ((descendedComplex π P).differential y₁) T = toCochain m T := by
          refine (total_apply_of_eq_zero hP h₀).trans ((congrFun e T).trans
            ((degreePart_apply _ _ _).trans ?_))
          split_ifs with h
          exacts [rfl, (hdeg T (by omega)).symm]
        rw [map_sub, Pi.sub_apply, h₁, sub_self])
      (by rw [map_sub, hz, PeriodicComplex.differential_differential, sub_zero])
    refine ⟨y₁ + y₂, fun T hT => ?_⟩
    rw [map_add, ← sub_sub]
    exact h₂ T hT

include hP in
/-- A cycle of degree zero is that of a regular section which the differential kills. -/
theorem exists_eq_zeroCochain {m : (descendedComplex π P).carrier}
    (hdeg : ∀ T, T ≠ ∅ → toCochain m T = 0) (hz : (descendedComplex π P).differential m = 0) :
    ∃ u ∈ regularMaps S.ring P.carrier,
      (∀ z, P.diff ∅ z (u z) = 0) ∧ toCochain m = zeroCochain u := by
  have hm := toCochain_mem m
  have e : Forms.single ∅ (toCochain m ∅) = toCochain m := funext fun T => by
    by_cases hT : T = ∅
    · rw [hT, Forms.single_apply_self]
    · rw [Forms.single_apply_ne hT, hdeg T hT]
  have hz' : (productPullback P).total (toCochain m) = 0 := congrArg toCochain hz
  have hce : (productSpace S).ce P.rep (toCochain m) = 0 := funext fun T => by
    by_cases hT : T = ∅
    · rw [hT]
      exact ce_empty P.rational hm.1
    · rw [← total_apply_of_eq_zero hP (hdeg T hT), hz']
      rfl
  have hf : toCochain m ∅ ∈ equivariantMaps (productSpace S) P.rep :=
    (mem_equivariantMaps_iff P.rational).2
      ⟨hm.1 ∅, fun t => by rw [e]; exact hm.2 t, by rw [e, hce]⟩
  refine ⟨fun z => toCochain m ∅ ((1, z) : ProductPoint S), ?_, fun z => ?_, ?_⟩
  · exact comp_mem_regularMaps (fun z : S.Point => ((1, z) : ProductPoint S))
      (fun _ => comp_one_mem) hf.1
  · have h := congrFun (congrFun ((total_productPullback hP _).symm.trans hz') ∅)
      ((1, z) : ProductPoint S)
    rw [hce, zero_add] at h
    exact ((one_smul ℂ _).symm.trans (congrArg (· • _) (pow_zero (-1 : ℂ)).symm)).trans h
  · exact e.symm.trans (congrArg (Forms.single ∅) (eq_moveBack hf))

/-- The value of the part of degree zero at the identity, as a regular section. -/
def valueAtIdentity (m : (descendedComplex π P).carrier) : S.regularModule P.carrier :=
  ⟨fun z => toCochain m ∅ ((1, z) : ProductPoint S),
    comp_mem_regularMaps (fun z : S.Point => ((1, z) : ProductPoint S)) (fun _ => comp_one_mem)
      ((toCochain_mem m).1 ∅)⟩

theorem valueAtIdentity_toQuotient (u : (pushedComplex π P hs).carrier) :
    valueAtIdentity ((toQuotient π hP hs).linear u) = u := by
  let u' : S.regularModule P.carrier := u
  refine Subtype.ext (funext fun z => ?_)
  refine (zeroCochain_empty u'.1 ((1, z) : ProductPoint S)).trans ?_
  show P.rep (borelIncl Unit n 1⁻¹) (u'.1 (borelIncl Unit n 1 • z)) = u'.1 z
  rw [inv_one, map_one, one_smul, map_one, Module.End.one_apply]

include hP in
theorem valueAtIdentity_differential (m : (descendedComplex π P).carrier) :
    valueAtIdentity ((descendedComplex π P).differential m) =
      (pushedComplex π P hs).differential (valueAtIdentity m) := by
  refine Subtype.ext (funext fun z => ?_)
  have h := congrFun (congrFun (total_productPullback hP (toCochain m)) ∅) ((1, z) : ProductPoint S)
  refine h.trans ?_
  rw [Pi.add_apply, ce_empty P.rational (toCochain_mem m).1, zero_add]
  exact (congrArg (· • _) (pow_zero (-1 : ℂ))).trans (one_smul ℂ _)

variable (π)

theorem bijective_homologyMap_toQuotient :
    Function.Bijective (PeriodicComplex.homologyMap (toQuotient π hP hs)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using Submodule.Quotient.induction_on with
    | H u =>
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨valueAtIdentity y, ?_⟩
      exact (valueAtIdentity_differential hP hs y).symm.trans
        ((congrArg valueAtIdentity hy).trans (valueAtIdentity_toQuotient hP hs u.1))
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      obtain ⟨y, hy⟩ := exists_sub_differential hP (Fintype.card (Root n 1)) (m := m.1)
        (fun T hT => absurd hT (Finset.card_le_univ T).not_gt) m.2
      obtain ⟨u, hu, hd, e⟩ := exists_eq_zeroCochain hP hy (by
        rw [map_sub, PeriodicComplex.differential_differential, sub_zero]
        exact m.2)
      refine ⟨Submodule.Quotient.mk ⟨(⟨u, hu⟩ : S.regularModule P.carrier),
        Subtype.ext (funext hd)⟩, (Submodule.Quotient.eq _).2 ⟨-y, ?_⟩⟩
      have h : (toQuotient π hP hs).linear (⟨u, hu⟩ : S.regularModule P.carrier) =
          m.1 - (descendedComplex π P).differential y := Subtype.ext e.symm
      refine (map_neg _ y).trans ?_
      show _ = (toQuotient π hP hs).linear (⟨u, hu⟩ : S.regularModule P.carrier) - m.1
      rw [h, sub_sub_cancel_left]

theorem stableQuasiIsos_toQuotient : stableQuasiIsos n (toQuotient π hP hs) := fun _ _ =>
  have h := bijective_homologyMap_toQuotient π hP hs
  ⟨LocalizedModule.map_injective _ _ h.1, LocalizedModule.map_surjective _ _ h.2⟩

include hP in
/-- **The derived invariants of a strictly equivariant factorization are its push-forward.** -/
theorem nonempty_pushedComplex_iso :
    Nonempty ((stableQuasiIsos n).Q.obj (pushedComplex π P hs) ≅
      (stableQuasiIsos n).Q.obj (descendedComplex π P)) :=
  have := (stableQuasiIsos n).Q_inverts _ (stableQuasiIsos_toQuotient π hP hs)
  ⟨asIso ((stableQuasiIsos n).Q.map (toQuotient π hP hs))⟩

end Exactness

end FurtherTheory
