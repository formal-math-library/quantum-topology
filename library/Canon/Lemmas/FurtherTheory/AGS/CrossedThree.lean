import Canon.AGS.Monodromy
import Canon.Lemmas.CoendAlgebra.CrossedCharacter
import Canon.Lemmas.CoendAlgebra.CrossedFlat
import Canon.Lemmas.CoendAlgebra.CrossedTorus
import Canon.Lemmas.FurtherTheory.AGS.CrossedFraming
import Canon.Lemmas.AGS.Normalisation
import Mathlib.Data.ZMod.Basic

/-!
# Crossed sets of a group of exponent three

In the crossed sets of a group the twist that moves a point by its degree is a ribbon structure.
When every element of the group has order dividing `3` it is a square root of its own inverse, so
it serves as the framing factor, and it tells the powers of the framing factor apart modulo `3`.
The Heisenberg group of order `27` is such a group and is not commutative.

## Main results

* `FurtherTheory.AGS.isRibbon_degreeTwist`: the ribbon structure.
* `FurtherTheory.AGS.degreeTwist_root`: the root.
* `FurtherTheory.AGS.three_dvd_of_scale_one_eq`: the powers are told apart modulo `3`.
* `FurtherTheory.AGS.Heisenberg`: the group of order `27`.
-/

open CategoryTheory MonoidalCategory BraidedCategory MomentMapModels CategoryTheory.CrossedRel
open _root_.AGS

namespace FurtherTheory.AGS

variable (G : Type) [Group G]

/-- Tensoring crossed sets has a right adjoint. -/
instance isLeftAdjoint_tensorLeft_crossedRel (X : CrossedRel G) : (tensorLeft X).IsLeftAdjoint :=
  (ihom.adjunction X).isLeftAdjoint

/-- Acting on a point by its degree permutes a crossed set. -/
def degreeEquiv (X : CrossedRel G) : X.α ≃ X.α where
  toFun x := X.deg x • x
  invFun x := (X.deg x)⁻¹ • x
  left_inv x := by simp [X.deg_smul]
  right_inv x := by simp [X.deg_smul]

/-- The twist of degrees, a natural automorphism of the identity of crossed sets. -/
def degreeTwist : 𝟭 (CrossedRel G) ≅ 𝟭 (CrossedRel G) :=
  NatIso.ofComponents
    (fun X => isoOfEquiv (degreeEquiv G X)
      (fun g x => show X.deg (g • x) • g • x = g • X.deg x • x by simp [X.deg_smul, smul_smul])
      fun x => show X.deg (X.deg x • x) = X.deg x by simp [X.deg_smul])
    fun {X Y} f => hom_ext fun x y => by
      have hd : ∀ {a b}, Hom.rel f a b → X.deg a = Y.deg b := fun h => deg_eq f h
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨X.deg x • x, rfl, by
          have h := smul_rel f (X.deg x) hz
          rwa [hd hz] at h ⊢⟩
      · rintro ⟨_, rfl, h⟩
        refine ⟨(X.deg x)⁻¹ • y, (rel_smul_left f _).1 h, ?_⟩
        have e : X.deg (X.deg x • x) = Y.deg y := hd h
        rw [X.deg_smul, mul_inv_cancel_right] at e
        show Y.deg ((X.deg x)⁻¹ • y) • (X.deg x)⁻¹ • y = y
        simp [Y.deg_smul, e, smul_smul]

/-- The twist of degrees is the first power of the degree. -/
theorem degreeTwist_eq_degPow : degreeTwist G = CrossedFraming.degPow G 1 :=
  Iso.ext (NatTrans.ext (funext fun X => hom_ext fun x y =>
    show X.deg x • x = y ↔ (X.deg x) ^ (1 : ℤ) • x = y by rw [zpow_one]))

/-- The twist of degrees is a ribbon structure. -/
theorem isRibbon_degreeTwist : TensorCat.IsRibbon (degreeTwist G) :=
  degreeTwist_eq_degPow G ▸ CrossedFraming.isRibbon_degPow_one G

variable {G} (hG : ∀ a : G, a * a * a = 1)

include hG

/-- For a group of exponent three the twist of degrees is a root of its inverse. -/
theorem degreeTwist_root : degreeTwist G ≪≫ degreeTwist G = (degreeTwist G).symm := by
  rw [degreeTwist_eq_degPow]
  exact CrossedFraming.degPow_sq (n := 1) fun g => by rw [pow_succ, pow_two]; exact hG g

/-- With the twist of degrees as framing factor the ribbon condition holds. -/
theorem isRibbon_root : TensorCat.IsRibbon (degreeTwist G ≪≫ degreeTwist G).symm := by
  rw [degreeTwist_root hG, Iso.symm_symm_eq]
  exact isRibbon_degreeTwist G

/-- A power of the twist of degrees times the unit matrix is the unit matrix only when its exponent
is divisible by `3`, provided that the unit of the algebra is not zero and some element of the
group is not `1`. -/
theorem three_dvd_of_scale_one_eq [Nontrivial G] {A : CrossedRel G} [MonObj A]
    (hA : ∃ q, Hom.rel (MonObj.one (X := A)) PUnit.unit q) {e : ℤ}
    (h : Monodromy.scale (degreeTwist G) e (1 : Monodromy A) = 1) : (3 : ℤ) ∣ e := by
  obtain ⟨q, hq⟩ := hA
  obtain ⟨d, hd⟩ := exists_ne (1 : G)
  by_contra h3
  -- reduce the exponent to `1` or `2`
  have hpow : ∀ (V : CrossedRel G) (m : ℤ) (v w : V.α),
      Hom.rel ((show Aut V from (degreeTwist G).app V) ^ m).hom v w → w = (V.deg v) ^ m • v := by
    have hn : ∀ (V : CrossedRel G) (m : ℕ) (v w : V.α),
        Hom.rel ((show Aut V from (degreeTwist G).app V) ^ m).hom v w →
          w = (V.deg v) ^ m • v := fun V m => by
      induction m with
      | zero => intro v w h; rw [pow_zero, one_smul]; exact (show v = w from h).symm
      | succ m ih =>
        intro v w h
        rw [pow_succ] at h
        obtain ⟨z, hz, hw⟩ := h
        obtain rfl : V.deg v • v = z := hz
        rw [ih _ w hw, V.deg_smul, mul_inv_cancel_right, smul_smul, ← pow_succ]
    intro V m v w h
    obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [zpow_natCast] at h ⊢
      exact hn V m v w h
    · rw [zpow_neg, zpow_natCast] at h
      have hi : Hom.rel ((show Aut V from (degreeTwist G).app V) ^ m).hom w v := by
        have hm : ∀ (k : ℕ) (z : V.α),
            Hom.rel ((show Aut V from (degreeTwist G).app V) ^ k).hom z ((V.deg z) ^ k • z) := by
          intro k
          induction k with
          | zero => intro z; rw [pow_zero, pow_zero, one_smul]; rfl
          | succ k ih =>
            intro z
            rw [pow_succ]
            refine ⟨V.deg z • z, rfl, ?_⟩
            have := ih (V.deg z • z)
            rwa [V.deg_smul, mul_inv_cancel_right, smul_smul, ← pow_succ] at this
        have hcomp : Hom.rel (((show Aut V from (degreeTwist G).app V) ^ m)⁻¹.hom ≫
            ((show Aut V from (degreeTwist G).app V) ^ m).hom) v ((V.deg w) ^ m • w) :=
          ⟨w, h, hm m w⟩
        change Hom.rel (((show Aut V from (degreeTwist G).app V) ^ m) *
            ((show Aut V from (degreeTwist G).app V) ^ m)⁻¹).hom v _ at hcomp
        rw [mul_inv_cancel] at hcomp
        have hv : v = (V.deg w) ^ m • w := hcomp
        rw [hv]
        exact hm m w
      have hv := hn V m w v hi
      have hdeg : V.deg v = V.deg w := by
        rw [hv, V.deg_smul, (Commute.self_pow (V.deg w) m).eq.symm, mul_inv_cancel_right]
      rw [zpow_neg, zpow_natCast, hdeg, hv, inv_smul_smul]
  have rel_one : ∀ (V : CrossedRel G) (v w : V.α) (q : A.α),
      Hom.rel ((1 : Monodromy A) V) ((v, w) : V.α × V.α) q ↔
        v = w ∧ Hom.rel (MonObj.one (X := A)) PUnit.unit q := fun V v w q => by
    show Hom.rel ((ε_ V (Vᘁ : CrossedRel G)) ≫ MonObj.one (X := A)) _ _ ↔ _
    simp only [rel_comp, rel_evaluation]
    exact ⟨fun ⟨_, a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨PUnit.unit, a, b⟩⟩
  have h1 : Hom.rel ((1 : Monodromy A) (orbit d)) (((1 : G), (1 : G)) : G × G) q :=
    (rel_one (orbit d) (1 : G) (1 : G) q).2 ⟨rfl, hq⟩
  rw [← h] at h1
  obtain ⟨⟨v', z⟩, ⟨hv', hz⟩, hz'⟩ := h1
  obtain rfl : (1 : G) = v' := hv'
  obtain ⟨rfl, -⟩ := (rel_one (orbit d) (1 : G) z q).1 hz'
  have hde := hpow (orbit d) e (1 : G) (1 : G) hz
  rw [show (orbit d).deg (1 : G) = d by simp] at hde
  have hde' : d ^ e = 1 := by
    have : (1 : G) = d ^ e * 1 := hde
    rw [mul_one] at this
    exact this.symm
  have hd3 : d ^ (3 : ℤ) = 1 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, pow_succ, pow_two, hG]
  have hmod : d ^ (e % 3) = 1 := by
    rw [Int.emod_def, zpow_sub, zpow_mul, hd3, one_zpow, hde', inv_one, mul_one]
  have : e % 3 = 1 ∨ e % 3 = 2 := by omega
  rcases this with h' | h' <;> rw [h'] at hmod
  · exact hd (by simpa using hmod)
  · refine hd ?_
    have := hG d
    rw [zpow_two] at hmod
    rwa [hmod, one_mul] at this

/-- Distinct powers of the twist of degrees modulo `3` give distinct multiples of an invertible
family of matrices. -/
theorem three_dvd_sub_of_scale_eq [Nontrivial G] {A : CrossedRel G} [MonObj A]
    (hA : ∃ q, Hom.rel (MonObj.one (X := A)) PUnit.unit q) {e f : ℤ} (X : (Monodromy A)ˣ)
    (h : Monodromy.scale (degreeTwist G) e X.1 = Monodromy.scale (degreeTwist G) f X.1) :
    (3 : ℤ) ∣ e - f := by
  rw [← Monodromy.mul_scale_one (degreeTwist G) e X.1,
    ← Monodromy.mul_scale_one (degreeTwist G) f X.1] at h
  have h' := (Units.mul_right_inj X).1 h
  refine three_dvd_of_scale_one_eq hG hA ?_
  rw [sub_eq_add_neg, add_comm, ← Monodromy.scale_scale, h', Monodromy.scale_scale,
    neg_add_cancel, Monodromy.scale_zero]

omit hG

/-- The Heisenberg group over the integers modulo `3`. -/
@[ext]
structure Heisenberg where
  /-- The first coordinate. -/
  fst : ZMod 3
  /-- The second coordinate. -/
  snd : ZMod 3
  /-- The central coordinate. -/
  central : ZMod 3
deriving DecidableEq

instance : Mul Heisenberg :=
  ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd, a.central + b.central + a.fst * b.snd⟩⟩

instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩

instance : Inv Heisenberg := ⟨fun a => ⟨-a.fst, -a.snd, -a.central + a.fst * a.snd⟩⟩

instance : Group Heisenberg where
  mul_assoc a b c := Heisenberg.ext (add_assoc _ _ _) (add_assoc _ _ _) (by
    show (a.central + b.central + a.fst * b.snd) + c.central + (a.fst + b.fst) * c.snd =
      a.central + (b.central + c.central + b.fst * c.snd) + a.fst * (b.snd + c.snd)
    ring)
  one_mul a := Heisenberg.ext (zero_add _) (zero_add _) (by
    show 0 + a.central + 0 * a.snd = a.central
    ring)
  mul_one a := Heisenberg.ext (add_zero _) (add_zero _) (by
    show a.central + 0 + a.fst * 0 = a.central
    ring)
  inv_mul_cancel a := Heisenberg.ext (neg_add_cancel _) (neg_add_cancel _) (by
    show -a.central + a.fst * a.snd + a.central + -a.fst * a.snd = 0
    ring)

instance : Nontrivial Heisenberg := ⟨⟨⟨1, 0, 0⟩, 1, by decide⟩⟩

/-- Every element of the Heisenberg group has order dividing `3`. -/
theorem Heisenberg.cube (a : Heisenberg) : a * a * a = 1 := by
  have h : (3 : ZMod 3) = 0 := rfl
  refine Heisenberg.ext ?_ ?_ ?_
  · show a.fst + a.fst + a.fst = 0
    linear_combination a.fst * h
  · show a.snd + a.snd + a.snd = 0
    linear_combination a.snd * h
  · show a.central + a.central + a.fst * a.snd + a.central + (a.fst + a.fst) * a.snd = 0
    linear_combination (a.central + a.fst * a.snd) * h

end FurtherTheory.AGS
