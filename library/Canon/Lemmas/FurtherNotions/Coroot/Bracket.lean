/-
The bracket of the tangent vectors of opposite root homomorphisms.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootTangent
import Mathlib.Algebra.DualNumber

/-!
# The bracket of opposite root vectors

Two root homomorphisms and a cocharacter that satisfy to first order the relation between the
unitriangular and the diagonal matrices have tangent vectors of which the third is the bracket of
the first two.

## Main results

* `FurtherNotions.Coroot.lie_eq_torusLie`: the bracket.
-/

noncomputable section

open HopfAlgebra WithConv

namespace FurtherNotions.Coroot

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : Type*} [CommRing R]
  [Algebra k R]

variable (R) in
/-- A tangent vector at the unit as a linear form with values in an algebra. -/
def form (ξ : PointDerivation k H) : WithConv (H →ₗ[k] R) :=
  toConv ((Algebra.ofId k R).toLinearMap ∘ₗ PointDerivation.toForm k H ξ)

/-- The bracket is the commutator for the convolution product. -/
theorem form_lie (ξ η : PointDerivation k H) :
    form R ⁅ξ, η⁆ = form R ξ * form R η - form R η * form R ξ := by
  have h (ξ η : PointDerivation k H) := LinearMap.algHom_comp_convMul_distrib (Algebra.ofId k R)
    (toConv (PointDerivation.toForm k H ξ)) (toConv (PointDerivation.toForm k H η))
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  have h1 := LinearMap.congr_fun (h ξ η) f
  have h2 := LinearMap.congr_fun (h η ξ) f
  exact ((congrArg (algebraMap k R) (PointDerivation.toForm_lie ξ η f)).trans (map_sub _ _ _)).trans
    (congrArg₂ (· - ·) h1 h2)

/-- The value of a polynomial at an element of square zero. -/
theorem aeval_of_mul_self_eq_zero {s : R} (hs : s * s = 0) (p : Polynomial k) :
    Polynomial.aeval s p = algebraMap k R (p.coeff 0) + s * algebraMap k R (p.coeff 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]; ring
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    match n with
    | 0 => simp
    | 1 => simp [Polynomial.coeff_monomial, mul_comm]
    | n + 2 => simp [Polynomial.coeff_monomial, pow_succ, mul_assoc, hs]

variable {X : Type*} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {α : X}
  {u : H →ₐ[k] Polynomial k}

/-- A root homomorphism to first order. -/
theorem toConvForm_rootPoint (hu : IsRootHom (φ : H →ₐ[k] AddMonoidAlgebra k X) α u)
    {ξ : PointDerivation k H} (hξ : ∀ f, PointDerivation.toForm k H ξ f = (u f).coeff 1) {s : R}
    (hs : s * s = 0) : (rootPoint u s).toConvForm = 1 + s • form R ξ :=
  WithConv.ofConv_injective (LinearMap.ext fun f => by
    refine (aeval_of_mul_self_eq_zero hs (u f)).trans ?_
    rw [hu.coeff_zero, ← hξ]
    rfl)

/-- The integral powers of a unit near one. -/
theorem val_zpow_of_mul_self_eq_zero {b : Rˣ} {r : R} (hb : (b : R) = 1 + r) (hr : r * r = 0)
    (n : ℤ) : ((b ^ n : Rˣ) : R) = 1 + n * r := by
  have hb' : (↑b⁻¹ : R) = 1 - r :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hb]; linear_combination -hr)
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, hb]
    push_cast
    linear_combination (n : R) * hr
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hb']
    push_cast
    linear_combination (n : R) * hr

/-- A cocharacter to first order. -/
theorem toConvForm_torusPoint (c : X →ₗ[ℤ] ℤ) {b : Rˣ} {r : R} (hb : (b : R) = 1 + r)
    (hr : r * r = 0) :
    (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterPoint c b)).toConvForm =
      1 + r • form R (torusLie φ ((Int.castAddHom k).comp c.toAddMonoidHom)) := by
  have key (p : AddMonoidAlgebra k X) : AddMonoidAlgebra.lift k R X (cocharacterPoint c b) p =
      algebraMap k R (Coalgebra.counit p) +
        r * algebraMap k R (characterForm ((Int.castAddHom k).comp c.toAddMonoidHom) p) := by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]; ring
    | single x a =>
      have h1 : cocharacterPoint c b (Multiplicative.ofAdd x) = 1 + (c x : ℤ) * r :=
        val_zpow_of_mul_self_eq_zero hb hr _
      rw [AddMonoidAlgebra.lift_single, characterForm_single, AddMonoidAlgebra.counit_single, h1,
        Algebra.smul_def]
      simp
      ring
  refine WithConv.ofConv_injective (LinearMap.ext fun a => (key (φ a)).trans ?_)
  rw [show Coalgebra.counit (R := k) (φ a) = Coalgebra.counit (R := k) a by simp]
  rfl

variable {v : H →ₐ[k] Polynomial k} {β : X} (hu : IsRootHom (φ : H →ₐ[k] AddMonoidAlgebra k X) α u)
  (hv : IsRootHom (φ : H →ₐ[k] AddMonoidAlgebra k X) β v) {ξ η : PointDerivation k H}
  (hξ : ∀ f, PointDerivation.toForm k H ξ f = (u f).coeff 1)
  (hη : ∀ f, PointDerivation.toForm k H η f = (v f).coeff 1) {c : X →ₗ[ℤ] ℤ}

include hu hv hξ hη

/-- The bracket of the tangent vectors of two root homomorphisms, over an algebra. -/
theorem mul_algebraMap_lie_sub {s t : R} (hs : s * s = 0) (ht : t * t = 0)
    (h : ∀ b : Rˣ, (b : R) = 1 + s * t → rootPoint u s * rootPoint v t = rootPoint v t *
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterPoint c b) * rootPoint u s)
    (a : H) : s * t * algebraMap k R (PointDerivation.toForm k H
      (⁅ξ, η⁆ - torusLie φ ((Int.castAddHom k).comp c.toAddMonoidHom)) a) = 0 := by
  have hst : s * t * (s * t) = 0 := by linear_combination t * t * hs
  let b : Rˣ := ⟨1 + s * t, 1 - s * t, by linear_combination -hst, by linear_combination -hst⟩
  have h1 := congrArg Points.toConvForm (h b rfl)
  rw [Points.toConvForm_mul, Points.toConvForm_mul, Points.toConvForm_mul,
    toConvForm_rootPoint hu hξ hs, toConvForm_rootPoint hv hη ht,
    toConvForm_torusPoint (φ := φ) c (b := b) rfl hst, ← sub_eq_zero] at h1
  have h2 : (s * t) • (form R ⁅ξ, η⁆ -
      form R (torusLie φ ((Int.castAddHom k).comp c.toAddMonoidHom))) = 0 := by
    rw [form_lie, ← h1]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, smul_sub]
    match_scalars <;> grind
  rw [map_sub, LinearMap.sub_apply, map_sub]
  exact LinearMap.congr_fun (congrArg WithConv.ofConv h2) a

/-- **The bracket of opposite root vectors.**  If two root homomorphisms and a cocharacter satisfy
to first order the relation of the unitriangular and the diagonal matrices, then the bracket of
the tangent vectors of the first two is that of the third. -/
theorem lie_eq_torusLie (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (s t : R) (b : Rˣ),
      s * s = 0 → t * t = 0 → (b : R) = 1 + s * t → rootPoint u s * rootPoint v t = rootPoint v t *
        torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterPoint c b) * rootPoint u s) :
    ⁅ξ, η⁆ = torusLie φ ((Int.castAddHom k).comp c.toAddMonoidHom) := by
  obtain ⟨s, t, hs, ht, hst⟩ : ∃ s t : DualNumber (DualNumber k), s * s = 0 ∧ t * t = 0 ∧
      ∀ r : k, s * t * algebraMap k _ r = 0 → r = 0 := by
    refine ⟨DualNumber.eps, TrivSqZeroExt.inl DualNumber.eps, DualNumber.eps_mul_eps,
      (TrivSqZeroExt.inl_mul _ _ _).symm.trans ((congrArg TrivSqZeroExt.inl
        DualNumber.eps_mul_eps).trans (TrivSqZeroExt.inl_zero _)), fun r hr => ?_⟩
    have h1 := congrArg (fun x => x.snd.snd) hr
    have h2 : algebraMap k (DualNumber (DualNumber k)) r =
      TrivSqZeroExt.inl (TrivSqZeroExt.inl r) := rfl
    rw [h2] at h1
    simpa using h1
  rw [← sub_eq_zero]
  exact PointDerivation.ext fun a => hst _ (mul_algebraMap_lie_sub hu hv hξ hη hs ht
    (fun b => h _ s t b hs ht) a)

end FurtherNotions.Coroot
