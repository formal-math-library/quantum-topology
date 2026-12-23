import Canon.Lemmas.FurtherTheory.StolzTeichner.DualLines
import Canon.Lemmas.FurtherTheory.StolzTeichner.IdentityFock
import Canon.Lemmas.FurtherTheory.StolzTeichner.PfaffianTorus

/-!
# How isometries act on the lines of all degrees

An isometry of a closed surface that multiplies its line in degree `-1` by a number acts on the
lines of the other degrees by powers of this number.  So a field theory of degree `n` is zero on the
square torus unless `n` is divisible by eight.

## Main results

* `FurtherTheory.ModuleSheaf.Bilinear.IsTensor.injective`: sections `x` are determined by `x ⊗ e`.
* `FurtherTheory.FermionicPowers.map_eq_smul`: the action on the lines.
* `FurtherTheory.FermionicPowers.map_squareMap`, `FurtherTheory.FermionicPowers.act_square`: the
  square torus.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

variable {S : CSManifold.{u}}

namespace ModuleSheaf

variable {V V' W O : ModuleSheaf S}

/-- The multiplication of a family by a number. -/
def scale (V : ModuleSheaf S) (c : ℂ) : Hom (.id S) V V :=
  .ofLinear (fun _ => c • LinearMap.id)
    (fun U => by
      let := S.functionsTopology U
      exact ((V.continuous_smul U).comp
        (Continuous.prodMk_right (algebraMap ℂ (S.functions U) c))).congr (algebraMap_smul _ c))
    (fun h x => ((V.restrict h).map_smul c x).symm) fun U x => ((V.parity U).map_smul c x).symm

/-- A map of families over the identity. -/
def BaseChange.toHom (L : BaseChange (.id S) V W) : Hom (.id S) V W where
  app U := L.app U
  continuous := L.continuous
  natural := L.natural
  app_smul := L.app_smul
  app_parity := L.app_parity

/-- A bilinear map, for the opposite gradings of the second argument and of the values. -/
def Bilinear.ofReversed (b : Bilinear V (reversed V') W) : Bilinear V V' (reversed W) where
  app U := b.app U
  continuous := b.continuous
  natural := b.natural
  app_smul_left := b.app_smul_left
  app_smul_right_even := b.app_smul_right_even
  app_smul_right_odd := b.app_smul_right_odd
  app_parity U x y := by
    have h : W.parity U (b.app U x y) = b.app U (V.parity U x) (-V'.parity U y) :=
      b.app_parity U x y
    exact (congrArg Neg.neg h).trans ((congrArg Neg.neg (map_neg _ _)).trans (neg_neg _))

/-- In the tensor product with a family that is free on `e`, sections `x` are determined by
`x ⊗ e`. -/
theorem Bilinear.IsTensor.injective {m : Bilinear V O W} (hm : m.IsTensor) {e : O.sections ⊤}
    (he : O.IsFreeOn e) {k : ℕ} (hk : O.HasDegree e k) (U : Opens S.space) :
    Function.Injective fun x => m.app U x (O.restrict le_top e) := by
  suffices ∃ (W' : ModuleSheaf S) (b : Bilinear V O W'),
      Function.Injective fun x => b.app U x (O.restrict le_top e) by
    obtain ⟨W', b, hb⟩ := this
    obtain ⟨L, hL, -⟩ := hm W' b
    exact fun x y h => hb ((hL U _ _).symm.trans ((congrArg (L.app U) h).trans (hL U _ _)))
  have key {O : ModuleSheaf S} {e : O.sections ⊤} (he : O.IsFreeOn e) (hp : O.parity ⊤ e = e) :
      ∃ b : Bilinear V O V, ∀ x, b.app U x (O.restrict le_top e) = x :=
    ⟨(smulBilinear V).swap.precomp (.id V) (he.coordinate hp), fun x =>
      (congrArg ((smulBilinear V).swap.app U x) (he.coordinate_self hp U)).trans
        (((smulBilinear V).swapApp_of_even (map_one (S.functions U).parity) x).trans
          (one_smul (S.functions U) x))⟩
  rcases k.even_or_odd with h | h
  · rw [HasDegree, h.neg_one_pow, one_smul] at hk
    obtain ⟨b, hb⟩ := key he hk
    exact ⟨V, b, Function.LeftInverse.injective (g := id) hb⟩
  · rw [HasDegree, h.neg_one_pow, neg_one_smul] at hk
    obtain ⟨b, hb⟩ := key (O := reversed O) he (neg_eq_iff_eq_neg.2 hk)
    exact ⟨reversed V, b.ofReversed, Function.LeftInverse.injective (g := id) hb⟩

end ModuleSheaf

variable {T T' P : Twist.{u} 𝓘(ℝ, Unit) Unit} {A₀ A₁ : Collar.OverPoint S} {B : Bordism.Over A₀ A₁}
  {φ : Map (.id S) B B} {c d : ℂ}

/-- Isometries of closed surfaces do not change the values of a field theory. -/
theorem FieldTheory.act_map (Φ : FieldTheory T 𝓘(ℝ, Unit) Unit) [IsEmpty A₀.1.core.space]
    [IsEmpty A₁.1.core.space] (φ : Map (.id S) B B) (U) (x : (T.obj B).sections U) :
    (Φ.act B).app U ((T.map φ).app U x) = (Φ.act B).app U x := by
  have h (A : Collar.OverPoint S) [IsEmpty A.1.core.space] (e : (Φ.obj A).sections U) :
      (Φ.map (default : Map (.id S) (refl A) (refl A))).app U e = e :=
    Φ.map_id _ (Subsingleton.elim _ _) U e
  refine LinearMap.ext fun e => ?_
  have key := Φ.map_act φ default default (Subsingleton.elim _ _) (Subsingleton.elim _ _) U x e
  rw [h, h] at key
  exact key.symm

namespace FermionicPowers

theorem IsConstant.map_eq (h : IsConstant P) : (P.map φ).toHom = .id _ := by
  obtain ⟨e, he, hφ, -⟩ := h
  refine Hom.ext_app fun U x => ?_
  let := S.functionsTopology U
  obtain ⟨a, rfl⟩ := ((he B).2 U).surjective x
  refine ((P.map φ).toHom.app_smul U a _).trans (congrArg (a • ·) ?_)
  exact ((P.map φ).toHom.app_restrict le_top (e B)).trans (congrArg _ (hφ φ))

theorem IsProduct.map_eq_scale (h : IsProduct T T' P) (hT : (T.map φ).toHom = scale _ c)
    (hT' : (T'.map φ).toHom = scale _ d) : (P.map φ).toHom = scale _ (c * d) := by
  obtain ⟨m, hm, hφ, -⟩ := h
  refine (hm B _ ((m B).postcomp (scale _ (c * d)))).unique (fun U x y => ?_) fun _ _ _ => rfl
  refine (hφ φ U x y).trans ?_
  have h₁ : (T.map φ).app U x = c • x := congrArg (fun L : Hom (.id S) _ _ => L.app U x) hT
  have h₂ : (T'.map φ).app U y = d • y := congrArg (fun L : Hom (.id S) _ _ => L.app U y) hT'
  refine (congrArg₂ ((m B).app U · ·) h₁ h₂).trans ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rfl

/-- If an isometry multiplies the value of a twist by a number, then it multiplies those of its
tensor powers by the powers of this number. -/
theorem IsPower.map_eq_scale (hT : (T.map φ).toHom = scale _ c) :
    ∀ {n : ℕ} {P : Twist.{u} 𝓘(ℝ, Unit) Unit}, IsPower T n P → (P.map φ).toHom = scale _ (c ^ n)
  | 0, _, h => h.map_eq.trans (Hom.ext_app fun _ x => by rw [pow_zero]; exact (one_smul ℂ x).symm)
  | n + 1, _, ⟨_, hQ, h⟩ => pow_succ c n ▸ h.map_eq_scale (hQ.map_eq_scale hT) hT

/-- If an isometry acts on a product by the identity and multiplies the second factor, a line, by a
number, then it divides the first factor by this number. -/
theorem IsProduct.map_eq_scale_inv (h : IsProduct T T' P) (hP : ∀ U x, (P.map φ).app U x = x)
    {e : (T'.obj B).sections ⊤} (he : (T'.obj B).IsFreeOn e) {k : ℕ} (hk : (T'.obj B).HasDegree e k)
    (hc : c ≠ 0) (hT' : (T'.map φ).toHom = scale _ c) : (T.map φ).toHom = scale _ c⁻¹ := by
  obtain ⟨m, hm, hφ, -⟩ := h
  refine Hom.ext_app fun U x => ?_
  have h₁ := (hφ φ U x ((T'.obj B).restrict le_top e)).symm.trans (hP U _)
  have h₂ : (T'.map φ).app U ((T'.obj B).restrict le_top e) = c • (T'.obj B).restrict le_top e :=
    congrArg (fun L : Hom (.id S) _ _ => L.app U _) hT'
  rw [h₂] at h₁
  have h₃ : c • (show (T.obj B).sections U from (T.map φ).app U x) = x :=
    (hm B).injective he hk U
      ((LinearMap.map_smul₂ ((m B).app U) c _ _).trans ((map_smul _ c _).symm.trans h₁))
  exact ((inv_smul_eq_iff₀ hc).2 h₃.symm).symm

variable [IsEmpty A₀.1.core.space] [IsEmpty A₁.1.core.space]

/-- If an isometry of a closed surface multiplies its line in degree `-1` by a number, then it
multiplies those in the other degrees by the powers of this number. -/
theorem map_eq_scale (P : FermionicPowers.{u}) {e : ((P.twist (-1)).obj B).sections ⊤}
    (he : ((P.twist (-1)).obj B).IsFreeOn e) {k : ℕ} (hk : ((P.twist (-1)).obj B).HasDegree e k)
    (hc : c ≠ 0) (h : ((P.twist (-1)).map φ).toHom = scale _ c) (n : ℤ) :
    ((P.twist n).map φ).toHom = scale _ (c ^ (-n)) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · obtain ⟨Q, hQ, Φ, hΦ⟩ := P.exists_isEquivalence
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (P.isPower n).map_eq_scale
      (hQ.map_eq_scale_inv (fun U x => (hΦ.2 B U).1 (Φ.act_map φ U x)) he hk hc h)
  · rw [neg_neg, zpow_natCast]
    exact (P.isPower_neg n).map_eq_scale h

/-- If an isometry of a closed surface over the point multiplies the harmonic spinors by a number,
then it multiplies the line in degree `n` by the power of this number whose exponent is `n` times
the dimension of the harmonic spinors. -/
theorem map_eq_smul (P : FermionicPowers.{u}) (hS : S.IsPoint) [Module.Finite ℂ B.closedSpinors]
    (hc : c ≠ 0) (h : ∀ a ∈ B.closedSpinors, φ.onSurface.IsPullback a (c • a)) (n : ℤ)
    (x : ((P.twist n).obj B).sections ⊤) :
    ((P.twist n).map φ).app ⊤ x = c ^ (n * finrank ℂ B.closedSpinors) • x := by
  obtain ⟨F⟩ := P.isFermionic
  obtain ⟨e, he, hk⟩ := F.exists_isFreeOn hS B rfl
  have := P.map_eq_scale he hk (pow_ne_zero _ (inv_ne_zero hc))
    (hom_ext_point hS (F.map_eq_smul hS B φ hc h)) n
  rw [inv_pow, inv_zpow', neg_neg, ← zpow_natCast, ← zpow_mul, mul_comm] at this
  exact congrArg (fun L : Hom (.id _) _ _ => L.app ⊤ x) this

/-- The rotation of the square torus by `v` multiplies the line in degree `n` by `v ^ (-n)`. -/
theorem map_squareMap (P : FermionicPowers.{0}) (n : ℤ) {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I)
    (x : ((P.twist n).obj
      (SuperTorus.pointTorus contDiffOn_const SuperTorus.im_I_pos 1)).sections ⊤) :
    ((P.twist n).map (SuperTorus.squareMap hv)).app ⊤ x = (v : ℂ) ^ (-n) • x := by
  have hk := SuperTorus.finrank_periodic (τ := fun _ => Complex.I) (hτ := contDiffOn_const)
    (h0 := SuperTorus.im_I_pos)
  have := Module.finite_of_finrank_pos (hk ▸ one_pos)
  refine (P.map_eq_smul isPoint_superDomain (Circle.coe_ne_zero v⁻¹)
    (fun a ha => SuperTorus.isPullback_squareMap hv ha) n x).trans ?_
  rw [hk, Nat.cast_one, mul_one, Circle.coe_inv, inv_zpow']

/-- A field theory of degree `n` is zero on the square torus with periodic spin structure unless `n`
is divisible by eight. -/
theorem act_square (P : FermionicPowers.{0}) {n : ℤ} (hn : ¬ 8 ∣ n)
    (Φ : FieldTheory (P.twist n) 𝓘(ℝ, Unit) Unit) : (Φ.act
      (SuperTorus.pointTorus (τ := fun _ => Complex.I) contDiffOn_const SuperTorus.im_I_pos 1)).app
        ⊤ = 0 := by
  have hv : (Circle.exp (Real.pi / 4) : ℂ) ^ 2 = Complex.I := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    refine (congrArg Complex.exp ?_).trans Complex.exp_pi_div_two_mul_I
    push_cast
    ring
  refine LinearMap.ext fun x => by_contra fun hx => hn ?_
  have h := (map_smul ((Φ.act _).app ⊤) _ x).symm.trans
    ((congrArg _ (P.map_squareMap n hv x).symm).trans (Φ.act_map (SuperTorus.squareMap hv) ⊤ x))
  have h1 := smul_left_injective ℂ hx (h.trans (one_smul ℂ _).symm)
  change (Circle.exp (Real.pi / 4) : ℂ) ^ (-n) = 1 at h1
  rw [Circle.coe_exp, ← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have hπ := mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  have e : (n : ℂ) = 8 * -m := mul_right_cancel₀ hπ (by
    push_cast at hm
    linear_combination -4 * hm)
  exact ⟨-m, by exact_mod_cast e⟩

end FermionicPowers

end FurtherTheory

end
