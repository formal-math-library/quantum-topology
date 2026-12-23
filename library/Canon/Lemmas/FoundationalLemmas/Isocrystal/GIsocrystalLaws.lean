import Canon.Lemmas.FoundationalLemmas.Isocrystal.TrivialStructure
import Canon.Lemmas.NumberTheory.CyclotomicIrreducible
import Canon.RingTheory.WittVector.Isocrystal.Kottwitz

/-!
# What the laws of an isocrystal with `G`-structure force

* Naturality and the unit law fix the Frobenius on a representation with trivial action: it is
  `σ ⊗ 1`, so the trivial group has one isocrystal with `G`-structure.
* The tensor law makes the value at the sign character of the two-element group a square root
  of `1`, and both square roots occur as values at `N_b`.
* In particular no isocrystal with the structure of the two-element group has the value `p` there.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

variable {G : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0}}

omit [PerfectRing k p] in
/-- The field `K(p, k)` has characteristic zero. -/
theorem charZero_fractionRing : CharZero K(p, k) :=
  have : CharZero (WittVector p k) := WittVector.charZero
  charZero_of_injective_algebraMap (IsFractionRing.injective (WittVector p k) K(p, k))

/-- On a representation with trivial action every isocrystal with `G`-structure has Frobenius
`σ ⊗ 1`. -/
theorem frob_eq_baseChange_of_trivial (N : GIsocrystal p k G) {V : Type} [AddCommGroup V]
    [Module (FixedField p k) V] [FiniteDimensional (FixedField p k) V]
    (ρ : AlgebraicGroup.Representation G V) (hρ : ∀ R, ρ.act R = 1)
    (x : K(p, k) ⊗[(FixedField p k)] V) :
    N.frob ρ x = FractionRing.frobeniusBaseChange p k V x := by
  obtain ⟨act, nat⟩ := ρ
  obtain rfl : act = fun _ => 1 := funext hρ
  exact LinearEquiv.congr_fun (frob_trivial_eq N V) x

/-- Over the trivial group every isocrystal with `G`-structure is `V ↦ (L ⊗ V, σ ⊗ 1)`. -/
theorem frob_eq_baseChange_of_subsingleton (N : GIsocrystal p k G)
    (hG : ∀ R, Subsingleton (G.obj R)) {V : Type} [AddCommGroup V] [Module (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] (ρ : AlgebraicGroup.Representation G V) (x : K(p, k)
      ⊗[(FixedField p k)] V) :
    N.frob ρ x = FractionRing.frobeniusBaseChange p k V x :=
  frob_eq_baseChange_of_trivial N ρ (fun R => MonoidHom.ext fun g => by
    rw [(hG R).elim g 1, map_one, MonoidHom.one_apply]) x

/-- `σ ⊗ 1` fixes `1 ⊗ v`. -/
theorem frobeniusBaseChange_one_tmul {V : Type} [AddCommGroup V] [Module (FixedField p k) V] (v : V)
    :
    FractionRing.frobeniusBaseChange p k V (1 ⊗ₜ v) = 1 ⊗ₜ v := by
  change φ(p, k) 1 ⊗ₜ[(FixedField p k)] v = _
  rw [map_one]

/-- `N_b(V)` takes `a ⊗ v` to `σ(a) • ρ(b)(1 ⊗ v)`. -/
theorem ofElement_frob_tmul (b : G.obj (fieldL p k)) {V : Type} [AddCommGroup V] [Module
    (FixedField p k) V]
    [FiniteDimensional (FixedField p k) V] (ρ : AlgebraicGroup.Representation G V) (a : K(p, k)) (v
      : V) :
    (GIsocrystal.ofElement b).frob ρ (a ⊗ₜ v) = φ(p, k) a • (ρ.act (fieldL p k) b).1 (1 ⊗ₜ v) := by
  rw [show a ⊗ₜ[(FixedField p k)] v = a • ((1 : K(p, k)) ⊗ₜ[(FixedField p k)] v) by rw [smul_tmul',
      smul_eq_mul, mul_one],
    LinearEquiv.map_smulₛₗ]
  congr 1
  simp only [GIsocrystal.ofElement, GIsocrystal.frobeniusOfElement, LinearEquiv.trans_apply,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv, frobeniusBaseChange_one_tmul]

section Sign

variable (p k)

/-- The constant group functor at the two-element group `{1, -1}`. -/
abbrev signGroup : CommAlgCat.{0} (FixedField p k) ⥤ GrpCat.{0} :=
  constant (FixedField p k) ℤˣ

/-- The sign character of the two-element group. -/
def signRep : AlgebraicGroup.Representation (signGroup p k) (FixedField p k) :=
  ofAbstract (FixedField p k) ((algebraMap ℤ
    (Module.End (FixedField p k) (FixedField p k))).toMonoidHom.comp (Units.coeHom ℤ))

/-- The sign character multiplies `1 ⊗ 1` by the sign. -/
theorem signRep_act_one (R : CommAlgCat.{0} (FixedField p k)) (g : ℤˣ) :
    ((signRep p k).act R g).1 (1 ⊗ₜ 1) =
      (g : ℤ) • ((1 : R) ⊗ₜ[FixedField p k] (1 : FixedField p k)) := by
  change (algebraMap ℤ (Module.End (FixedField p k) (FixedField p k)) (g : ℤ)).baseChange R
    (1 ⊗ₜ 1) = _
  rw [LinearMap.baseChange_tmul, ← TensorProduct.tmul_smul]
  congr 1

/-- The coordinate of the Frobenius at the sign character in the basis `1 ⊗ 1`. -/
def signValue (N : GIsocrystal p k (signGroup p k)) : K(p, k) :=
  TensorProduct.AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k) (N.frob (signRep p k)
      (1 ⊗ₜ 1))

variable {p k}

/-- The tensor law makes the value at the sign character a square root of `1`, as the square of
the sign character is trivial. -/
theorem signValue_mul_self (N : GIsocrystal p k (signGroup p k)) :
    signValue p k N * signValue p k N = 1 := by
  refine frob_sign_sq ((algebraMap ℤ
    (Module.End (FixedField p k) (FixedField p k))).toMonoidHom.comp (Units.coeHom ℤ))
    (fun g => ?_) N _
    ((TensorProduct.AlgebraTensorModule.rid (FixedField p k) K(p, k) K(p, k)).symm_apply_apply
      _).symm
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp

/-- At the sign character `N_b` has the value `b`, for `b = 1` and for `b = -1`. -/
theorem signValue_ofElement (b : ℤˣ) :
    signValue p k (GIsocrystal.ofElement (G := signGroup p k) b) = ((b : ℤ) : K(p, k)) := by
  rw [signValue, ofElement_frob_tmul, map_one, one_smul, signRep_act_one]
  rw [map_zsmul, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul, zsmul_one]

/-- No isocrystal with the structure of the two-element group has the value `p` at the sign
character. -/
theorem signValue_ne_p (N : GIsocrystal p k (signGroup p k)) :
    signValue p k N ≠ (p : K(p, k)) := by
  intro h
  have h' := signValue_mul_self N
  rw [h] at h'
  have : CharZero K(p, k) := charZero_fractionRing
  have hp : p * p = 1 := by exact_mod_cast h'
  exact (Fact.out : p.Prime).ne_one (mul_eq_one.1 hp).1

end Sign

end FoundationalLemmas.Isocrystal
