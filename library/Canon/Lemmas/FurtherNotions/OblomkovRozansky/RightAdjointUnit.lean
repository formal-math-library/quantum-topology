/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Induction
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.RightAdjoint
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Twist
import Canon.Lemmas.OblomkovRozansky.UnitLaw
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandValue
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.UnitStabiliser

/-!
# The push-forward of the straight strands

On the reduced space the straight strands are the push-forward `i_* 𝒪` of the trivial line from the
points with `g` in the Borel subgroup.  For this to be the unit of the convolution, the push-forward
has to be the left adjoint of the restriction, for which the entries of `g` multiply in the Koszul
complex.  The right adjoint differs from it by the product of the characters of these entries, and
by their number.  At the point `X = 0`, `g = 1`, `Y = 0` this character is not trivial on the
diagonal matrices.  So the right adjoint does not give the unit.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_knorrer_pushForward`: how the two push-forwards from a
  parabolic subgroup differ.
* `FurtherNotions.OblomkovRozansky.exists_convolution_leftAdjoint`: the left adjoint gives the unit.
* `FurtherNotions.OblomkovRozansky.convolution_rightAdjoint`: the right adjoint does not.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace EquivariantFactorization
open OblomkovRozansky FurtherTheory

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- The character of the product of the entries of `g` below the diagonal blocks, divided by a power
of `μ`. -/
def outerCharacter (G : Type) [Group G] (A : Finset (Root n 1)) : EquivGroup G n 2 →* ℂˣ :=
  ∏ a ∈ A, copyEntry G 0 a.col * (copyEntry G 1 a.row)⁻¹ *
    ((MonoidHom.snd ℂˣ ℂˣ).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹

theorem outerCharacter_mem {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    (A : Finset (Root n 1)) :
    (fun g => (outerCharacter G A g : ℂ)) ∈ equivGroupRing R₀ n 2 := by
  convert prod_mem fun a (_ : a ∈ A) => mul_mem (mul_mem (copyEntry_mem (G := G) 0 a.col)
    (copyEntry_inv_mem 1 a.row)) (show (fun g : EquivGroup G n 2 => (g.2.2.2 : ℂ)⁻¹) ∈ _ from
      Algebra.subset_adjoin (Or.inr (by simp))) using 1
  exact funext fun g => by simp [outerCharacter, Finset.prod_apply]

/-- The adjoints of the restriction to the zeros of some entries of `g` differ by the product of the
characters of these entries, and by their number. -/
theorem hasTwistedAdjoints_lowerLocus (A : Finset (Root n 1)) (hA : IsWideClosed A) :
    HasTwistedAdjoints ((reducedSpace n).inclusion (lowerLocus A hA)) (outerCharacter Unit A)
      A.card := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact hasTwistedAdjoints_inclusion _ fun z a ha => absurd ha (Finset.notMem_empty a)
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      obtain ⟨lift, h₁, h₂, -⟩ := exists_equivariantLift (lowerIncl A hA hB)
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨b, hb, rfl⟩)
        (by
          rintro _ ⟨b, hb, rfl⟩
          exact ⟨_, ⟨b, hb, rfl⟩, fun _ => rfl⟩) (fun _ _ => rfl) (fun k : Empty => k.elim)
        (fun k => k.elim) linearIndependent_empty_type
      rw [outerCharacter, ← Finset.mul_prod_erase A _ ha, ← Finset.card_erase_add_one ha,
        add_comm]
      exact (lowerStep ha hB lift h₁ h₂).hasTwistedAdjoints.comp
        (ih _ (Finset.erase_ssubset ha) hB)

/-- The Knörrer functor commutes with twists by characters and shifts of the parity. -/
theorem nonempty_knorrer_twistShift {χ : EquivGroup Unit n 2 →* ℂˣ} (hχ)
    {ψ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} (hψ) (e : ∀ g, ψ g = χ (1, g.2)) (p : ℕ)
    (X : LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false)) :
    Nonempty ((knorrerFunctor n).obj
        ((characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p).obj X) ≅
      (characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy p).obj ((knorrerFunctor n).obj X)) := by
  let i := upperInclusion n
  obtain ⟨d⟩ := nonempty_rightAdjoint_iso (upperAdjunction n)
    (twistEquivalence (potential n) hψ (inv_character_mem (S := configurationSpace n 2) hψ) p)
    (twistEquivalence (fun z => potential n (i.toFun z)) hψ
      (inv_character_mem (S := configurationSpace n 2) hψ) p)
    (Functor.isoWhiskerLeft (characterTwistHomotopy ψ hψ) (shiftPullback i p) ≪≫
      Functor.isoWhiskerRight (twistPullback hψ i) (shiftParityHomotopy p))
  let t : ConstantIso (upperPullbackObj ((shiftParity p).obj ((characterTwist χ hχ).obj X.as)))
      ((shiftParity p).obj ((characterTwist ψ hψ).obj (upperPullbackObj X.as))) :=
    { toEquiv := LinearEquiv.refl ℂ X.as.carrier
      isConstant :=
        { map_rep := fun g v => congrArg (fun c : ℂˣ => (c : ℂ) • X.as.rep (1, g.2) v) (e g).symm
          map_sign := fun _ => rfl
          map_total := fun v T z => congrFun (congrFun ((total_upperPullback _ v).trans
            ((congrArg ((upperProjection n).pull (W := X.as.carrier))
              (total_twistShift X.as _)).trans ((total_upperPullback X.as v).symm.trans
                (total_twistShift (upperPullbackObj X.as) _).symm))) T) z } }
  exact ⟨(exists_upperPushForward n).choose.mapIso
    ((CategoryTheory.Quotient.functor _).mapIso t.iso) ≪≫ d.app _⟩

/-- The two adjoints of the restriction to a parabolic subgroup differ by a character and the
parity. -/
theorem nonempty_pushForward_iso {b : Fin n → ℕ} (hb : Monotone b)
    {R : LargeHomotopyCategory (parabolicSpace b hb) (fun z => -reducedPotential n z.1) true false ⥤
      LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) true false}
    (adj : ((parabolicInclusion b hb).pullbackHomotopy :
      LargeHomotopyCategory _ (fun z => -reducedPotential n z) true false ⥤ _) ⊣ R) :
    Nonempty (parabolicPushForward neg_reducedPotential_mem_span hb ≅
      R ⋙ characterTwistHomotopy (outerCharacter _ (outerRoots b)) (outerCharacter_mem _) ⋙
        shiftParityHomotopy (outerRoots b).card) := by
  have H := (hasTwistedAdjoints_lowerLocus _ (isWideClosed_outerRoots hb)).of_eq
    (lowerLocus_outerRoots hb)
  have aL := pushForwardAdjunction (neg_reducedPotential_mem_span (n := n)) hb
  have := adj.isLeftAdjoint
  have := aL.isRightAdjoint
  obtain ⟨hχ, ⟨e⟩⟩ := H.nonempty_iso neg_reducedPotential_mem neg_reducedPotential_smul
  exact ⟨aL.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) ≪≫ e.symm ≪≫
    Functor.isoWhiskerRight ((Adjunction.ofIsLeftAdjoint _).rightAdjointUniq adj)
      (characterTwistHomotopy _ hχ ⋙ shiftParityHomotopy _)⟩

/-- The Knörrer functor takes the two push-forwards from a parabolic subgroup, the left and the
right adjoint of the restriction, to twists of each other. -/
theorem nonempty_knorrer_pushForward {b : Fin n → ℕ} (hb : Monotone b)
    {R : LargeHomotopyCategory (parabolicSpace b hb) (fun z => -reducedPotential n z.1) true false ⥤
      LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) true false}
    (adj : ((parabolicInclusion b hb).pullbackHomotopy :
      LargeHomotopyCategory _ (fun z => -reducedPotential n z) true false ⥤ _) ⊣ R)
    (M : LargeHomotopyCategory (parabolicSpace b hb) (fun z => -reducedPotential n z.1)
      true false) :
    Nonempty ((knorrerFunctor n).obj
        ((parabolicPushForward neg_reducedPotential_mem_span hb).obj M) ≅
      (characterTwistHomotopy (outerCharacter _ (outerRoots b)) (outerCharacter_mem _) ⋙
        shiftParityHomotopy (outerRoots b).card).obj ((knorrerFunctor n).obj (R.obj M))) := by
  obtain ⟨e⟩ := nonempty_pushForward_iso hb adj
  obtain ⟨f⟩ := nonempty_knorrer_twistShift (outerCharacter_mem (outerRoots b))
    (outerCharacter_mem (outerRoots b))
    (fun g => by simp [outerCharacter, MonoidHom.finsetProd_apply]; rfl) (outerRoots b).card
    (R.obj M)
  exact ⟨(knorrerFunctor n).mapIso (e.app M) ≪≫ f⟩

/-- The push-forward of the trivial line gives the unit, in another degree. -/
theorem nonempty_knorrer_borelLine (n : ℕ) :
    Nonempty ((knorrerFunctor n).obj ((parabolicPushForward neg_reducedPotential_mem_span
        Fin.val_strictMono.monotone).obj ((Quotient.functor _).obj (borelLine n))) ≅
      (homotopyClass n).obj ((unitMatrixFactorization n).twist
        (scalingCharacter _ n 2 (n * (n - 1)) 0))) :=
  nonempty_straightStrands_iso n

theorem outerCharacter_stabiliserElement (A : Finset (Root n 1)) (c : Fin n → ℂˣ) :
    outerCharacter _ A (strongIncl _ n 2 (stabiliserElement c 1)) =
      ∏ a ∈ A, c a.col / c a.row := by
  simp only [outerCharacter, MonoidHom.finsetProd_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
    copyEntry_strongIncl]
  exact Finset.prod_congr rfl fun a _ => by simp [stabiliserElement, strongIncl, div_eq_mul_inv]

section Unit

variable {b : Fin n → ℕ} {hb : Monotone b}
  {R : LargeHomotopyCategory (parabolicSpace b hb) (fun z => -reducedPotential n z.1)
      (split := false) ⥤
    LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) (split := false)}
  (adj : (parabolicInclusion b hb).pullbackHomotopy (F := fun z => -reducedPotential n z) ⊣ R)
  {M : LargeHomotopyCategory (parabolicSpace b hb) (fun z => -reducedPotential n z.1)
    (split := false)}
  {σ φ : TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2}

include adj

/-- If the left adjoint of the restriction to a parabolic subgroup gives the unit in some degree of
`T_sc`, then the right adjoint gives it in no degree, with neither parity. -/
theorem isEmpty_rightAdjoint_iso_unit (hA : (outerRoots b).Nonempty)
    (f : (knorrerFunctor n).obj ((parabolicPushForward neg_reducedPotential_mem_span hb).obj M) ≅
      (homotopyClass n).obj ((unitMatrixFactorization n).twist σ))
    (hσ : ∀ g, g.2.2 = 1 → σ.char g = 1) (hφ : ∀ g, g.2.2 = 1 → φ.char g = 1) (q : ℕ) :
    IsEmpty ((characterTwistHomotopy φ.char φ.regular ⋙ shiftParityHomotopy q).obj
        ((knorrerFunctor n).obj (R.obj M)) ≅
      (homotopyClass n).obj (unitMatrixFactorization n)) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨e⟩ := nonempty_knorrer_pushForward hb adj M
  let A := outerRoots b
  let ψ := outerCharacter (GL (Fin n) ℂ) A
  have hψ : (fun g => (ψ g : ℂ)) ∈
    equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 := outerCharacter_mem A
  have hψ' := inv_character_mem (S := configurationSpace n 2) hψ
  let E := twistEquivalence (potential n) hψ hψ' A.card
  let U := unitMatrixFactorization n
  have j : (characterTwistHomotopy φ.char φ.regular ⋙ shiftParityHomotopy q).obj
      (E.inverse.obj ((homotopyClass n).obj (U.twist σ))) ≅ (homotopyClass n).obj U :=
    ((characterTwistHomotopy φ.char φ.regular ⋙ shiftParityHomotopy q).mapIso
      (E.unitIso.app ((knorrerFunctor n).obj (R.obj M)) ≪≫
        E.inverse.mapIso (e.symm ≪≫ f))).symm ≪≫ i
  let c (i : Fin n) : ℂˣ := Units.mk0 2 two_ne_zero ^ (i : ℕ)
  let g := strongIncl (GL (Fin n) ℂ) n 2 (stabiliserElement c 1)
  -- the traces of `g` at the origin agree
  have ht : LinearMap.trace ℂ U.carrier (((-1 : ℂ) ^ q • (-1 : ℂ) ^ A.card • U.sign) ∘ₗ
      ((φ.char g : ℂ) • (ψ⁻¹ g : ℂ) • (σ.char g : ℂ) • U.rep g)) =
        LinearMap.trace ℂ U.carrier (U.sign ∘ₗ U.rep g) :=
    trace_eq_of_iso (X := (shiftParity q).obj ((characterTwist φ.char φ.regular).obj
      ((shiftParity A.card).obj ((characterTwist ψ⁻¹ hψ').obj (U.twist σ))))) j
        diff_unit_configurationOrigin diff_unit_configurationOrigin (stabiliserElement_smul c 1)
  have hc (a b : Fin n) (hab : a < b) : c a ≠ c b := fun e => by
    have e' : (2 : ℂ) ^ (a : ℕ) = 2 ^ (b : ℕ) := by simpa [c] using congrArg Units.val e
    exact hab.ne (Fin.ext (Nat.pow_right_injective le_rfl (by exact_mod_cast e')))
  have hT : LinearMap.trace ℂ U.carrier (U.sign ∘ₗ U.rep g) ≠ 0 := trace_unit_ne_zero fun k => by
    have hk := hc _ _ k.row_lt_col
    rw [unitWeight_stabiliserElement]
    split_ifs <;> simp [div_eq_one, hk, hk.symm]
  rw [hφ g rfl, hσ g rfl, LinearMap.smul_comp, LinearMap.smul_comp] at ht
  simp only [Units.val_one, one_smul, LinearMap.comp_smul, map_smul, smul_eq_mul] at ht
  -- so the character `ψ` has absolute value `1` at `g`
  let N := ∑ a ∈ A, ((a.col : ℕ) - a.row)
  have hψN : ψ g = Units.mk0 2 two_ne_zero ^ N := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (outerCharacter_stabiliserElement A c).trans (Finset.prod_congr rfl fun a _ => by
      rw [pow_sub _ (Fin.le_def.1 a.row_lt_col.le), div_eq_mul_inv])
  have hN : N ≠ 0 := (Finset.sum_pos (fun a _ => Nat.sub_pos_of_lt a.row_lt_col) hA).ne'
  have h1 := congrArg norm ht
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h1
  replace h1 := (mul_eq_right₀ (norm_ne_zero_iff.2 hT)).1 h1
  rw [MonoidHom.inv_apply, hψN, Units.val_inv_eq_inv_val, norm_inv, inv_eq_one] at h1
  exact (one_lt_pow₀ one_lt_two hN).ne' (by simpa using h1)

end Unit

/-- The push-forward `i_* 𝒪` of the trivial line from the points with `g` in the Borel subgroup, by
the left adjoint of the restriction, is the unit of the convolution, in one degree of `T_sc`. -/
theorem exists_convolution_leftAdjoint (n : ℕ) :
    ∃ φ : TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2,
      (∀ g, g.2.2 = 1 → φ.char g = 1) ∧ ∀ X,
      Nonempty ((convolution n).obj ((characterTwistHomotopy φ.char φ.regular).obj
        ((knorrerFunctor n).obj ((parabolicPushForward neg_reducedPotential_mem_span
          Fin.val_strictMono.monotone).obj ((Quotient.functor _).obj (borelLine n)))), X) ≅ X) ∧
      Nonempty ((convolution n).obj (X, (characterTwistHomotopy φ.char φ.regular).obj
        ((knorrerFunctor n).obj ((parabolicPushForward neg_reducedPotential_mem_span
          Fin.val_strictMono.monotone).obj ((Quotient.functor _).obj (borelLine n))))) ≅ X) := by
  obtain ⟨f⟩ := nonempty_knorrer_borelLine n
  have hU := isUnitFactorization_unitMatrixFactorization n
  obtain ⟨l⟩ := hU.nonempty_leftUnitor
  obtain ⟨r⟩ := hU.nonempty_rightUnitor
  have e := twistIso (-(n * (n - 1))) (-0) f
  rw [twist_twist, neg_add_cancel, neg_zero, zero_add] at e
  have e' := e ≪≫ ((homotopyClass n).mapIso (twistZero _).iso).symm
  exact ⟨scalingCharacter _ n 2 (-(n * (n - 1))) 0, fun g hg => by
    rw [scalingCharacter_char, hg]; simp, fun X =>
    ⟨⟨(convolution n).mapIso (e'.prod (Iso.refl X)) ≪≫ l.app X⟩,
      ⟨(convolution n).mapIso ((Iso.refl X).prod e') ≪≫ r.app X⟩⟩⟩

/-- The push-forward `i_* 𝒪` by the right adjoint is a unit on neither side, in no degree of `T_sc`
and with neither parity. -/
theorem convolution_rightAdjoint (hn : 2 ≤ n)
    {R : LargeHomotopyCategory (parabolicSpace (Fin.val : Fin n → ℕ) Fin.val_strictMono.monotone)
        (fun z => -reducedPotential n z.1) true false ⥤
      LargeHomotopyCategory (reducedSpace n) (fun z => -reducedPotential n z) true false}
    (adj : ((parabolicInclusion (Fin.val : Fin n → ℕ)
      Fin.val_strictMono.monotone).pullbackHomotopy :
        LargeHomotopyCategory _ (fun z => -reducedPotential n z) true false ⥤ _) ⊣ R)
    {φ : TwistCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2}
    (hφ : ∀ g, g.2.2 = 1 → φ.char g = 1) (q : ℕ) :
    (∃ X, IsEmpty ((convolution n).obj ((characterTwistHomotopy φ.char φ.regular ⋙
        shiftParityHomotopy q).obj ((knorrerFunctor n).obj
          (R.obj ((Quotient.functor _).obj (borelLine n)))), X) ≅ X)) ∧
      ∃ X, IsEmpty ((convolution n).obj (X, (characterTwistHomotopy φ.char φ.regular ⋙
        shiftParityHomotopy q).obj ((knorrerFunctor n).obj
          (R.obj ((Quotient.functor _).obj (borelLine n))))) ≅ X) := by
  obtain ⟨f⟩ := nonempty_knorrer_borelLine n
  have hU := isUnitFactorization_unitMatrixFactorization n
  obtain ⟨l⟩ := hU.nonempty_leftUnitor
  obtain ⟨r⟩ := hU.nonempty_rightUnitor
  have h := isEmpty_rightAdjoint_iso_unit adj (M := (Quotient.functor _).obj (borelLine n))
    ⟨⟨0, ⟨0, by omega⟩, ⟨1, hn⟩, Fin.mk_lt_mk.2 one_pos⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, one_pos⟩⟩ f
    (fun g hg => by rw [scalingCharacter_char, hg]; simp) hφ q
  exact ⟨⟨_, ⟨fun e => h.false ((r.app _).symm ≪≫ e)⟩⟩,
    ⟨_, ⟨fun e => h.false ((l.app _).symm ≪≫ e)⟩⟩⟩

end FurtherNotions.OblomkovRozansky
