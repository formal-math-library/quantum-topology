import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Content

/-!
# A ring whose Picard group is infinite cyclic

Let `R` be the ring of the pairs of polynomials in `x, y` over `ℚ` that agree on the hyperbola
`xy = 1`, so that `Spec R` is two planes glued along a hyperbola.  Invertible modules on the
planes are free and the units of the hyperbola are the monomials, so the Picard group of `R` is
infinite cyclic: the pairs `(f, g)` with `f = x ^ n g` on the hyperbola form the `n`-th power of
a generator.

## Main results

* `LanglandsTheory.RankOne.CyclicPicard.GluedPlanes`: the ring.
* `LanglandsTheory.RankOne.CyclicPicard.exists_generator_pic`: its Picard group is infinite cyclic.
-/

noncomputable section

open Polynomial Module

namespace LanglandsTheory.RankOne.CyclicPicard

open scoped LaurentPolynomial

/-- An invertible module is cyclic on a factor of the ring with trivial Picard group. -/
theorem exists_generator_of_factor {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Subsingleton (CommRing.Pic A)] (s : A →ₗ[R] R) (hs : ∀ a b, s (a * b) = s a * s b)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    ∃ m : M, ∀ x : M, ∃ a : A, s 1 • x = s a • m := by
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free A (TensorProduct R A M))
  let ψ : TensorProduct R A M →ₗ[R] M := TensorProduct.lift ((LinearMap.lsmul R M).comp s)
  have hψ : ∀ (a : A) (t : TensorProduct R A M), ψ (a • t) = s a • ψ t := fun a t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b y => simp [ψ, TensorProduct.smul_tmul', hs, mul_smul]
    | add y z hy hz => simp [hy, hz]
  refine ⟨ψ (e.symm 1), fun x => ⟨e (1 ⊗ₜ[R] x), ?_⟩⟩
  rw [← hψ, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  simp [ψ]

/-- An invertible module over a product of rings with trivial Picard groups is free. -/
theorem subsingleton_pic_prod (A B : Type) [CommRing A] [CommRing B]
    [Subsingleton (CommRing.Pic A)] [Subsingleton (CommRing.Pic B)] :
    Subsingleton (CommRing.Pic (A × B)) := by
  refine CommRing.Pic.subsingleton_iff.2 fun M _ _ _ => ?_
  obtain ⟨m₁, h₁⟩ : ∃ m : M, ∀ x : M, ∃ a : A, ((1, 0) : A × B) • x = ((a, 0) : A × B) • m := by
    let _ : Algebra (A × B) A := (RingHom.fst A B).toAlgebra
    exact exists_generator_of_factor
      { toFun := fun a => ((a, 0) : A × B)
        map_add' := fun a b => by simp
        map_smul' := fun r a => Prod.ext rfl (mul_zero r.2).symm } (fun a b => by simp) M
  obtain ⟨m₂, h₂⟩ : ∃ m : M, ∀ x : M, ∃ b : B, ((0, 1) : A × B) • x = ((0, b) : A × B) • m := by
    let _ : Algebra (A × B) B := (RingHom.snd A B).toAlgebra
    exact exists_generator_of_factor
      { toFun := fun b => ((0, b) : A × B)
        map_add' := fun a b => by simp
        map_smul' := fun r b => Prod.ext (mul_zero r.1).symm rfl } (fun a b => by simp) M
  let m := ((1, 0) : A × B) • m₁ + ((0, 1) : A × B) • m₂
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton (A × B) M m) := fun x => by
    obtain ⟨a, ha⟩ := h₁ x
    obtain ⟨b, hb⟩ := h₂ x
    refine ⟨(a, b), ?_⟩
    have h1 : ((1, 0) : A × B) + (0, 1) = 1 := by simp
    conv_rhs => rw [← one_smul (A × B) x, ← h1, add_smul, ha, hb]
    simp [m, smul_add, smul_smul]
  exact .of_equiv (LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective hsurj))

/-- The functions on two copies of the plane. -/
abbrev TwoPlanes : Type := ℚ[X][X] × ℚ[X][X]

/-- The hyperbola in the plane: `x ↦ T`, `y ↦ T⁻¹`. -/
def hyperbola : ℚ[X][X] →ₐ[ℚ] ℚ[T;T⁻¹] :=
  RingHom.toRatAlgHom (Polynomial.eval₂RingHom (Polynomial.toLaurent (R := ℚ))
    (LaurentPolynomial.T (-1)))

/-- The restriction of the functions on the first plane to the hyperbola. -/
def fstRestriction : TwoPlanes →ₐ[ℚ] ℚ[T;T⁻¹] :=
  hyperbola.comp (AlgHom.fst ℚ _ _)

/-- The restriction of the functions on the second plane to the hyperbola. -/
def sndRestriction : TwoPlanes →ₐ[ℚ] ℚ[T;T⁻¹] :=
  hyperbola.comp (AlgHom.snd ℚ _ _)

/-- The ring of two planes glued along a hyperbola. -/
def gluedPlanes : Subalgebra ℚ TwoPlanes :=
  AlgHom.equalizer fstRestriction sndRestriction

/-- The ring of two planes glued along a hyperbola, as a type. -/
abbrev GluedPlanes : Type := ↥gluedPlanes

/-- Membership in the ring is agreement on the hyperbola. -/
theorem mem_gluedPlanes {f : TwoPlanes} :
    f ∈ gluedPlanes ↔ fstRestriction f = sndRestriction f :=
  Iff.rfl

/-- The pairs that differ on the hyperbola by the factor `u`. -/
def twist (u : ℚ[T;T⁻¹]) : Submodule GluedPlanes TwoPlanes where
  carrier := {f | fstRestriction f = u * sndRestriction f}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, map_add, mul_add] at hf hg ⊢
    rw [hf, hg]
  zero_mem' := by simp
  smul_mem' r f hf := by
    show fstRestriction (r.1 * f) = u * sndRestriction (r.1 * f)
    rw [map_mul, map_mul, mem_gluedPlanes.1 r.2, show fstRestriction f = _ from hf]
    ring

/-- Membership in a twist. -/
theorem mem_twist {u : ℚ[T;T⁻¹]} {f : TwoPlanes} :
    f ∈ twist u ↔ fstRestriction f = u * sndRestriction f :=
  Iff.rfl

/-- Twists multiply with their factors. -/
theorem twist_mul_le (u v : ℚ[T;T⁻¹]) : twist u * twist v ≤ twist (u * v) :=
  Submodule.mul_le.2 fun f hf g hg => by
    rw [mem_twist] at hf hg ⊢
    rw [map_mul, map_mul, hf, hg]
    ring

/-- The twist by one is the ring itself. -/
theorem twist_one : twist 1 = 1 := by
  ext f
  rw [mem_twist, one_mul, Submodule.mem_one]
  exact ⟨fun h => ⟨⟨f, h⟩, rfl⟩, by rintro ⟨r, rfl⟩; exact r.2⟩

/-- An invertible submodule between the twists by `u` and `v = u⁻¹` is the twist. -/
theorem eq_twist {u v : ℚ[T;T⁻¹]} (huv : u * v = 1) {I : (Submodule GluedPlanes TwoPlanes)ˣ}
    (h : I.1 ≤ twist u) (h' : (I⁻¹).1 ≤ twist v) : I.1 = twist u := by
  refine le_antisymm h fun f hf => ?_
  have hle : twist u * ((I⁻¹).1 * I.1) ≤ I.1 := by
    rw [← mul_assoc]
    calc twist u * (I⁻¹).1 * I.1 ≤ twist u * twist v * I.1 :=
          mul_le_mul' (mul_le_mul' le_rfl h') le_rfl
      _ ≤ twist (u * v) * I.1 := mul_le_mul' (twist_mul_le u v) le_rfl
      _ = I.1 := by rw [huv, twist_one]; exact Submodule.one_mul _
  rw [I.inv_mul] at hle
  simp only [mul_one] at hle
  exact hle hf

/-- Every invertible submodule is a twist. -/
theorem exists_eq_twist (I : (Submodule GluedPlanes TwoPlanes)ˣ) :
    ∃ u : (ℚ[T;T⁻¹])ˣ, I.1 = twist u.1 := by
  have hR : ∀ (J : (Submodule GluedPlanes TwoPlanes)ˣ) {f g : TwoPlanes}, f ∈ J.1 →
      g ∈ (J⁻¹).1 → fstRestriction (f * g) = sndRestriction (f * g) := by
    intro J f g hf hg
    have h : f * g ∈ twist 1 := by rw [twist_one, ← J.mul_inv]; exact Submodule.mul_mem_mul hf hg
    rwa [mem_twist, one_mul] at h
  have key : ∀ J : (Submodule GluedPlanes TwoPlanes)ˣ, ∃ u, J.1 ≤ twist u := by
    intro J
    suffices h : ∀ z ∈ J.1 * (J⁻¹).1, ∃ u, ∀ f ∈ J.1,
        fstRestriction f * sndRestriction z = u * sndRestriction f by
      have h1 : (1 : TwoPlanes) ∈ J.1 * (J⁻¹).1 := by
        rw [J.mul_inv, ← twist_one, mem_twist, one_mul, map_one, map_one]
      obtain ⟨u, hu⟩ := h 1 h1
      exact ⟨u, fun f hf => by simpa [mem_twist] using hu f hf⟩
    intro z hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      refine ⟨fstRestriction x * sndRestriction y, fun f hf => ?_⟩
      have h1 := hR J hx hy
      have h2 := hR J hf hy
      simp only [map_mul] at h1 h2 ⊢
      linear_combination -(fstRestriction f) * h1 + fstRestriction x * h2
    | add x _ y _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, fun f hf => by rw [map_add, mul_add, ha f hf, hb f hf, add_mul]⟩
  obtain ⟨u, hu⟩ := key I
  obtain ⟨v, hv⟩ := key I⁻¹
  have huv : u * v = 1 := by
    suffices h : ∀ z ∈ I.1 * (I⁻¹).1, fstRestriction z = u * v * sndRestriction z by
      have h1 : (1 : TwoPlanes) ∈ I.1 * (I⁻¹).1 := by
        rw [I.mul_inv, ← twist_one, mem_twist, one_mul, map_one, map_one]
      simpa using (h 1 h1).symm
    intro z hz
    exact mem_twist.1 (twist_mul_le u v (mul_le_mul' hu hv hz))
  exact ⟨Units.mkOfMulEqOne u v huv, eq_twist huv hu hv⟩

/-- The unit `x` of the hyperbola. -/
def hyperbolaUnit : (ℚ[T;T⁻¹])ˣ :=
  (LaurentPolynomial.isUnit_T 1).unit

/-- The powers of `x` on the hyperbola. -/
theorem val_hyperbolaUnit_zpow (n : ℤ) :
    ((hyperbolaUnit ^ n : (ℚ[T;T⁻¹])ˣ) : ℚ[T;T⁻¹]) = LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]
    rfl
  | pred n ih =>
    have h : (LaurentPolynomial.T (-n : ℤ) : ℚ[T;T⁻¹]) =
        LaurentPolynomial.T (-n - 1) * hyperbolaUnit.1 := by
      rw [show (hyperbolaUnit.1 : ℚ[T;T⁻¹]) = LaurentPolynomial.T 1 from rfl,
        ← LaurentPolynomial.T_add, sub_add_cancel]
    rw [zpow_sub_one, Units.val_mul, ih, h, mul_assoc, Units.mul_inv, mul_one]

/-- The units of the hyperbola are the monomials. -/
theorem exists_eq_C_mul_T_of_isUnit {f : ℚ[T;T⁻¹]} (hf : IsUnit f) :
    ∃ (c : ℚ) (n : ℤ), c ≠ 0 ∧ f = LaurentPolynomial.C c * LaurentPolynomial.T n := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  obtain ⟨a, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨b, q, hq⟩ := LaurentPolynomial.exists_T_pow g
  have hpq : p * q = X ^ (a + b) := by
    refine Polynomial.toLaurent_injective ?_
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, LaurentPolynomial.T_add]
    linear_combination LaurentPolynomial.T (a : ℤ) * LaurentPolynomial.T (b : ℤ) * hg
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).1 (Dvd.intro q hpq)
  obtain ⟨u, hu⟩ := hi.symm
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  refine ⟨c, (i : ℤ) - a, hc.ne_zero, ?_⟩
  have h : f * LaurentPolynomial.T (a : ℤ) =
      LaurentPolynomial.C c * LaurentPolynomial.T (i : ℤ) := by
    rw [← hp, ← hu, map_mul, ← hcu, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, mul_comm]
  rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, ← h, mul_assoc,
    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

/-- The twist by `x`, an invertible submodule. -/
theorem exists_unit_twist :
    ∃ I : (Submodule GluedPlanes TwoPlanes)ˣ,
      I.1 = twist hyperbolaUnit.1 ∧ (I⁻¹).1 = twist (hyperbolaUnit⁻¹).1 := by
  let u := hyperbolaUnit.1
  let v := (hyperbolaUnit⁻¹).1
  have huv : u * v = 1 := hyperbolaUnit.mul_inv
  have hx : hyperbola (C X) = u := by
    simp [hyperbola, u, hyperbolaUnit]
  have hy : hyperbola X = v := by
    have h : (LaurentPolynomial.T (-1) : ℚ[T;T⁻¹]) = v := by
      rw [← val_hyperbolaUnit_zpow, zpow_neg_one]
    rw [← h]
    simp [hyperbola]
  have hmem : ∀ {w : ℚ[T;T⁻¹]} {a : ℚ[X][X]}, hyperbola a = w →
      ((a, 1) : TwoPlanes) ∈ twist w := fun {w a} h => by
    simp [mem_twist, fstRestriction, sndRestriction, h]
  have hone : (1 : TwoPlanes) ∈ twist u * twist v := by
    let f : TwoPlanes := (C X, 1)
    let g : TwoPlanes := (X, 1)
    have hj : ∀ w, 1 - f * g ∈ twist w := fun w => by
      simp [mem_twist, fstRestriction, sndRestriction, f, g, hx, hy, huv]
    have hjg : (1 - f * g) * g ∈ twist v := by
      simp [mem_twist, fstRestriction, sndRestriction, f, g, hx, hy, huv]
    have e : (1 : TwoPlanes) =
        f * g + f * ((1 - f * g) * g) + (1 - f * g) * (1 - f * g) := by ring
    rw [e]
    exact add_mem (add_mem (Submodule.mul_mem_mul (hmem hx) (hmem hy))
      (Submodule.mul_mem_mul (hmem hx) hjg)) (Submodule.mul_mem_mul (hj u) (hj v))
  have h : twist u * twist v = 1 :=
    le_antisymm ((twist_mul_le u v).trans (by rw [huv, twist_one])) (Submodule.one_le.2 hone)
  exact ⟨⟨twist u, twist v, h, (Submodule.mul_comm (twist v) (twist u)).trans h⟩, rfl, rfl⟩

/-- The powers of the twist by `x` lie in the twists by the powers of `x`. -/
theorem zpow_le_twist {I : (Submodule GluedPlanes TwoPlanes)ˣ}
    (hI : I.1 ≤ twist hyperbolaUnit.1) (hI' : (I⁻¹).1 ≤ twist (hyperbolaUnit⁻¹).1) (n : ℤ) :
    (I ^ n).1 ≤ twist (hyperbolaUnit ^ n).1 := by
  induction n using Int.induction_on with
  | zero => simp [twist_one]
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul]
    exact (mul_le_mul' ih hI).trans (twist_mul_le _ _)
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul]
    exact (mul_le_mul' ih hI').trans (twist_mul_le _ _)

/-- **The Picard group of two planes glued along a hyperbola is infinite cyclic.** -/
theorem exists_generator_pic :
    ∃ g : CommRing.Pic GluedPlanes,
      (∀ c, ∃ n : ℤ, c = g ^ n) ∧ ∀ n : ℤ, g ^ n = 1 → n = 0 := by
  obtain ⟨I, hI, hI'⟩ := exists_unit_twist
  let p := Submodule.unitsToPic GluedPlanes TwoPlanes
  refine ⟨p I, fun c => ?_, fun n hn => ?_⟩
  · have := subsingleton_pic_prod ℚ[X][X] ℚ[X][X]
    obtain ⟨J, rfl⟩ : c ∈ (Submodule.unitsToPic GluedPlanes TwoPlanes).range := by
      rw [Submodule.range_unitsToPic, CommRing.relPic_eq_top]
      trivial
    obtain ⟨u, hu⟩ := exists_eq_twist J
    obtain ⟨c, n, hc, hun⟩ := exists_eq_C_mul_T_of_isUnit u.isUnit
    refine ⟨n, ?_⟩
    let a : TwoPlanesˣ := Units.mkOfMulEqOne
      (C (C c), 1) (C (C c⁻¹), 1) (by simp [← map_mul, hc])
    let K := Units.map (Submodule.spanSingleton GluedPlanes).toMonoidHom a
    have hK : ∀ (b : TwoPlanesˣ) (r : ℚ), fstRestriction b.1 = LaurentPolynomial.C r →
        sndRestriction b.1 = 1 →
        (Units.map (Submodule.spanSingleton GluedPlanes).toMonoidHom b).1 ≤
          twist (LaurentPolynomial.C r) := fun b r h₁ h₂ => by
      show Submodule.span GluedPlanes {b.1} ≤ _
      rw [Submodule.span_singleton_le_iff_mem, mem_twist, h₁, h₂, mul_one]
    have hC : ∀ r : ℚ, fstRestriction ((C (C r), 1) : TwoPlanes) = LaurentPolynomial.C r ∧
        sndRestriction ((C (C r), 1) : TwoPlanes) = 1 := fun r => by
      simp [fstRestriction, sndRestriction, hyperbola]
    have hKn : J = K * I ^ n := by
      refine Units.ext (hu.trans (eq_twist u.mul_inv ?_ ?_).symm)
      · rw [Units.val_mul, hun, ← val_hyperbolaUnit_zpow]
        exact (mul_le_mul' (hK a c (hC c).1 (hC c).2)
          (zpow_le_twist hI.le hI'.le n)).trans (twist_mul_le _ _)
      · have hinv : (u⁻¹).1 = LaurentPolynomial.C c⁻¹ * (hyperbolaUnit ^ (-n)).1 := by
          rw [Units.inv_eq_of_mul_eq_one_right (a := LaurentPolynomial.C c⁻¹ *
            (hyperbolaUnit ^ (-n)).1)]
          rw [hun, val_hyperbolaUnit_zpow, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hc,
            map_one, one_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
        rw [mul_inv_rev, Units.val_mul, ← map_inv, ← zpow_neg, hinv, mul_comm (LaurentPolynomial.C
            _)]
        exact (mul_le_mul' (zpow_le_twist hI.le hI'.le (-n))
          (hK a⁻¹ c⁻¹ (hC _).1 (hC _).2)).trans (twist_mul_le _ _)
    show p J = p I ^ n
    rw [hKn, map_mul, map_zpow, show p K = 1 from MonoidHom.mem_ker.1
      ((Submodule.ker_unitsToPic GluedPlanes TwoPlanes).symm ▸ ⟨a, rfl⟩), one_mul]
  · rw [← map_zpow, ← MonoidHom.mem_ker, Submodule.ker_unitsToPic] at hn
    obtain ⟨a, ha⟩ := hn
    have hmem : a.1 ∈ twist (hyperbolaUnit ^ n).1 := by
      refine zpow_le_twist hI.le hI'.le n ?_
      rw [← ha]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨ha₁, ha₂⟩ := (Prod.isUnit_iff).1 a.isUnit
    have key : ∀ {f : ℚ[X][X]}, IsUnit f → ∃ c : ℚ, c ≠ 0 ∧ hyperbola f = LaurentPolynomial.C c :=
      fun {f} hf => by
        obtain ⟨p, hp, rfl⟩ := Polynomial.isUnit_iff.1 hf
        obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hp
        exact ⟨c, hc.ne_zero, by simp [hyperbola]⟩
    obtain ⟨c₁, hc₁, h₁⟩ := key ha₁
    obtain ⟨c₂, -, h₂⟩ := key ha₂
    have h := mem_twist.1 hmem
    simp only [fstRestriction, sndRestriction, AlgHom.comp_apply, AlgHom.fst_apply,
      AlgHom.snd_apply, h₁, h₂, val_hyperbolaUnit_zpow] at h
    rw [LaurentPolynomial.T_mul, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C] at h
    by_contra hne
    refine hc₁ ?_
    have h0 := congrArg (fun f : ℚ[T;T⁻¹] => f.coeff 0) h
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne' hne] at h0
    exact h0

end LanglandsTheory.RankOne.CyclicPicard

end
