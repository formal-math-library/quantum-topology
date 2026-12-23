/-
Ample generators do not depend on the choice of the semistable objects.
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Sections
import Canon.Lemmas.StatementNotions.AmpleGenerator.FunctionBundle
import Canon.StatementNotions.AmpleGenerator

/-!
# Ample generators and the choice of semistable objects

`StatementNotions.IsAmpleGenerator P L` refers to a class `P` of semistable objects, because a stack
has no stability of its own.  The choice is harmless: if no positive power of the dual of an ample
generator has a non-zero section, then every ample generator is isomorphic to it, for any class of
semistable objects.  So it is the generator of the group of line bundles that is positive in the
sense that some positive power has a non-zero section.

On the stack of tuples of functions up to units, the quotient of affine space by scaling, the powers
of the dual of the bundle of linear functions have no sections.

## Main results

* `FurtherNotions.nonempty_iso_of_isAmpleGenerator`: ample generators for two classes of semistable
  objects are isomorphic.
* `FurtherNotions.sections_eq_bot_of_hasCocycle`: bundles of negative degree on the quotient of affine
  space by scaling.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry StackModule StatementNotions ScaledFunction

namespace FurtherNotions

/-- Let `c` and `d` be powers of each other or inverse to such, and let both have a positive power
in `S`.  If no inverse of a positive power of `c` lies in `S`, then `c` and `d` are equal. -/
theorem eq_of_positive {G : Type*} [CommGroup G] {c d : G} {S : Set G}
    (hcd : ∃ a : ℕ, d = c ^ a ∨ d * c ^ a = 1) (hdc : ∃ b : ℕ, c = d ^ b ∨ c * d ^ b = 1)
    (hc : ∃ m > 0, c ^ m ∈ S) (hd : ∃ m > 0, d ^ m ∈ S) (h : ∀ m > 0, (c⁻¹) ^ m ∉ S) : d = c := by
  obtain ⟨l, -, hl⟩ := hc
  obtain ⟨m, hm, hdm⟩ := hd
  have hne (n : ℕ) (hn : 0 < n) : c ^ n ≠ 1 := fun h1 => by
    have hle : l + 1 ≤ n * (l + 1) := Nat.le_mul_of_pos_left _ hn
    refine h (n * (l + 1) - l) (Nat.sub_pos_of_lt hle) ?_
    rwa [inv_pow, pow_sub _ (Nat.le_of_succ_le hle), pow_mul, h1, one_pow, one_mul, inv_inv]
  obtain ⟨a, rfl | ha⟩ := hcd
  · obtain ⟨b, hb | hb⟩ := hdc
    · rw [← pow_mul] at hb
      obtain hab | hab | hab := lt_trichotomy (a * b) 1
      · rw [Nat.lt_one_iff.1 hab, pow_zero] at hb
        exact (hne 1 one_pos ((pow_one c).trans hb)).elim
      · rw [Nat.eq_one_of_mul_eq_one_right hab, pow_one]
      · refine (hne (a * b - 1) (Nat.sub_pos_of_lt hab) (mul_left_cancel (a := c) ?_)).elim
        rw [← pow_succ', Nat.sub_add_cancel hab.le, ← hb, mul_one]
    · rw [← pow_mul, ← pow_succ'] at hb
      exact (hne _ (Nat.succ_pos _) hb).elim
  · obtain rfl | h0 := Nat.eq_zero_or_pos a
    · rw [pow_zero, mul_one] at ha
      obtain ⟨b, hb⟩ := hdc
      rw [ha, one_pow, mul_one, or_self] at hb
      exact ha.trans hb.symm
    · refine (h (a * m) (Nat.mul_pos h0 hm) ?_).elim
      rwa [pow_mul, inv_pow, ← eq_inv_of_mul_eq_one_left ha]

section Stack

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L M : StackModule π}

/-- The powers of a line bundle and their inverses, on classes. -/
theorem exists_class_eq_pow (hL : L.IsLineBundle) (hM : M.IsLineBundle)
    (h : ∃ m : ℕ, Nonempty (M ≅ L.tensorPow m) ∨
      Nonempty (M.tensor (L.tensorPow m) ≅ L.tensorPow 0)) :
    ∃ m : ℕ, hM.class = hL.class ^ m ∨ hM.class * hL.class ^ m = 1 := by
  obtain ⟨m, h⟩ := h
  refine ⟨m, h.imp (fun h => ?_) fun h => ?_⟩
  · rwa [← hL.class_tensorPow, hM.class_eq_iff]
  · rwa [← hL.class_tensorPow, ← IsLineBundle.class_eq_mul (hM.tensor (hL.tensorPow m)) hM
      (hL.tensorPow m) (Iso.refl _), ← pow_zero hL.class, ← hL.class_tensorPow,
      (hM.tensor (hL.tensorPow m)).class_eq_iff]

/-- Isomorphic modules have non-zero sections together. -/
theorem sections_ne_bot_of_iso (i : L ≅ M) (h : L.sections ≠ ⊥) : M.sections ≠ ⊥ := by
  obtain ⟨s, hs, h0⟩ := (Submodule.ne_bot_iff _).1 h
  refine (Submodule.ne_bot_iff _).2 ⟨fun y => (i.hom.app y).app ⊤ (s y),
    mem_sections_iff.2 fun f => ?_, fun h => h0 (funext fun y => ?_)⟩
  · rw [restrictSection_naturality, mem_sections_iff.1 hs]
  · exact congr((($(i.hom_inv_id)).app y).app ⊤ (s y)).symm.trans
      ((congrArg ((i.inv.app y).app ⊤) (congrFun h y)).trans (map_zero _))

end Stack

/-- **Ample generators do not depend on the choice of the semistable objects:** if no positive power
of the inverse `D` of an ample generator `L` has a non-zero section, then any ample generator is
isomorphic to `L`, whatever its class of semistable objects. -/
theorem nonempty_iso_of_isAmpleGenerator {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
    {π : Y ⥤ Over (Spec (CommRingCat.of k))} {L M D : StackModule π} {P Q : ObjectProperty Y}
    (hL : IsAmpleGenerator P L) (hM : IsAmpleGenerator Q M) (hD : D.IsLineBundle)
    (hDL : Nonempty (D.tensor L ≅ L.tensorPow 0)) (h : ∀ m > 0, (D.tensorPow m).sections = ⊥) :
    Nonempty (M ≅ L) := by
  obtain ⟨hL, hgL, -, -, -, l, -, -, hl, hsL, -⟩ := hL
  obtain ⟨hM, hgM, -, -, -, m, -, -, hm, hsM, -⟩ := hM
  refine (hM.class_eq_iff hL).1 (eq_of_positive (S := {x | ∃ (N : StackModule π)
    (hN : N.IsLineBundle), hN.class = x ∧ N.sections ≠ ⊥}) (exists_class_eq_pow hL hM (hgL M hM))
    (exists_class_eq_pow hM hL (hgM L hL)) ⟨l, hl, _, hL.tensorPow l, hL.class_tensorPow l, hsL⟩
    ⟨m, hm, _, hM.tensorPow m, hM.class_tensorPow m, hsM⟩ ?_)
  rintro n hn ⟨N, hN, h1, hs⟩
  have h2 : hD.class * hL.class = 1 := by
    rwa [← IsLineBundle.class_eq_mul (hD.tensor hL) hD hL (Iso.refl _), ← pow_zero hL.class,
      ← hL.class_tensorPow, (hD.tensor hL).class_eq_iff]
  rw [← eq_inv_of_mul_eq_one_left h2, ← hD.class_tensorPow, hN.class_eq_iff] at h1
  exact sections_ne_bot_of_iso h1.some hs (h n hn)

section Quotient

open Scheme.Modules hiding pullback

variable (k ι : Type u) [Field k]

/-- The functions on affine space. -/
def universalFunctions : MvPolynomial ι k ≃+* Γ((universal k ι).base.left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι k))).symm.commRingCatIsoToRingEquiv

/-- The functions on the product of affine space with the multiplicative group. -/
def pairRing : LaurentRing k ι ≃+* Γ((unitPair k ι).base.left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (LaurentRing k ι))).symm.commRingCatIsoToRingEquiv

variable {k ι}

/-- The polynomials in the multiples of the coordinates by `p`. -/
def scalePolynomial (p : Polynomial (MvPolynomial ι k)) :
    MvPolynomial ι k →+* Polynomial (MvPolynomial ι k) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun i =>
    p * Polynomial.C (MvPolynomial.X i)

/-- The universal tuple and a polynomial that is invertible away from zero give a map to affine
space. -/
theorem exists_unitPair_toUniversal (p : Polynomial (MvPolynomial ι k))
    {u : (LaurentRing k ι)ˣ} (hu : algebraMap _ _ p = u.val) :
    ∃ f : unitPair k ι ⟶ universal k ι, f.unit = Units.map (pairRing k ι).toMonoidHom u ∧
      ∀ P, pullFunction f.map (universalFunctions k ι P) =
        pairRing k ι (algebraMap _ _ (scalePolynomial p P)) := by
  refine exists_toOfRing (a := unitPair k ι) (v := MvPolynomial.X)
    ((pairRing k ι).toRingHom.comp ((algebraMap _ (LaurentRing k ι)).comp
      (scalePolynomial p))) ?_ _ fun i => ?_
  · refine RingHom.ext fun c => Eq.trans ?_ (scalarHom_ofRing _ c).symm
    have h : scalePolynomial p (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
      MvPolynomial.eval₂Hom_C _ _ c
    refine congrArg (pairRing k ι) ((congrArg (algebraMap _ (LaurentRing k ι)) h).trans ?_)
    exact (IsScalarTower.algebraMap_apply k (Polynomial (MvPolynomial ι k)) (LaurentRing k ι)
      c).symm
  · have h : scalePolynomial p (MvPolynomial.X i) = p * Polynomial.C (MvPolynomial.X i) :=
      MvPolynomial.eval₂Hom_X' _ _ i
    refine (congrArg (pairRing k ι) ((congrArg (algebraMap _ (LaurentRing k ι)) h).trans
      (map_mul _ _ _))).trans ?_
    rw [hu]
    exact map_mul (pairRing k ι) _ _

/-- **The bundles inverse to the bundle of linear functions and its powers have no sections.** -/
theorem sections_eq_bot_of_hasCocycle {L : StackModule (toBase (k := k) (ι := ι))}
    {c : ∀ {a b : ScaledFunction k ι}, (a ⟶ b) → Γ((toBase.obj a).left, ⊤)} (h : HasCocycle L c)
    {m : ℕ} (hm : 0 < m) (hcm : ∀ {a b : ScaledFunction k ι} (f : a ⟶ b), c f = f.unit.val ^ m) :
    L.sections = ⊥ := by
  obtain ⟨e, he, hc⟩ := h
  refine (Submodule.eq_bot_iff _).2 fun σ hσ => ?_
  have hσ' {a b : ScaledFunction k ι} (f : a ⟶ b) : restrictSection L f (σ b) = σ a :=
    mem_sections_iff.1 hσ f
  obtain ⟨r, hr⟩ := (he (universal k ι) ⊤ le_rfl).2 (σ (universal k ι))
  simp only [res_self] at hr
  have hr0 : r = 0 := by
    obtain ⟨P, hP⟩ := (universalFunctions k ι).surjective r
    obtain ⟨f, hf, hf'⟩ := exists_unitPair_toUniversal (k := k) (ι := ι) 1 (u := 1) (map_one _)
    obtain ⟨g, hg, hg'⟩ := exists_unitPair_toUniversal (k := k) (ι := ι) Polynomial.X
      (u := laurentVariable k ι) rfl
    have h1 := (hσ' f).trans (hσ' g).symm
    rw [← hr, restrictSection_smul, restrictSection_smul, hc, hc, smul_smul, smul_smul] at h1
    have h2 : pullFunction f.map r * f.unit.val ^ m = pullFunction g.map r * g.unit.val ^ m := by
      exact (congrArg (pullFunction f.map r * ·) (hcm f).symm).trans
        (((he _).smul_injective h1).trans (congrArg (pullFunction g.map r * ·) (hcm g)))
    rw [hf, hg, ← hP, hf', hg', map_one, Units.val_one, one_pow, mul_one] at h2
    have h3 : algebraMap _ (LaurentRing k ι) (scalePolynomial 1 P) =
        algebraMap _ (LaurentRing k ι) (scalePolynomial Polynomial.X P * Polynomial.X ^ m) := by
      refine (pairRing k ι).injective ?_
      rw [map_mul, map_pow, map_mul, map_pow]
      exact h2
    have h4 := IsLocalization.injective (LaurentRing k ι)
      (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)) h3
    have h5 : scalePolynomial 1 = (Polynomial.C : MvPolynomial ι k →+* _) :=
      MvPolynomial.ringHom_ext (fun c => MvPolynomial.eval₂Hom_C _ _ c) fun i =>
        (MvPolynomial.eval₂Hom_X' _ _ i).trans (one_mul _)
    have h6 : P = 0 := by
      simpa [h5, Polynomial.coeff_mul_X_pow', hm.ne] using congr(($h4).coeff 0)
    exact hP.symm.trans (h6 ▸ map_zero _)
  refine funext fun y => ?_
  obtain ⟨f, -⟩ := existsUnique_toUniversal y 1
  rw [← hσ' f, ← hr, hr0, restrictSection_smul, map_zero, zero_smul]
  rfl

end Quotient

end FurtherNotions

end
