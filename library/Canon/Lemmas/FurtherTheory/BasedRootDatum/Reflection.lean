/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Relation
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep

/-!
# The torus of a split reductive group determines its coroots

For every root `α` a splitting of a reductive group contains an element that moves the torus by
the reflection of `α`.  The weights of a faithful representation are stable under such a
reflection.  They are finite in number, so two reflections `x ↦ x - l(x) α` and `x ↦ x - l'(x) α`
that elements of the group induce are equal, and with them the coroots `l` and `l'`.

* `FurtherTheory.exists_point_reflection`: the element that induces a reflection.
* `FurtherTheory.coroot_eq_of_reflection`: the reflections determine the coroots.
-/

noncomputable section

open HopfAlgebra RootPairing
open Multiplicative (ofAdd toAdd)

universe u

namespace FurtherTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Finite ℤ X]

/-- For each root a splitting gives an element of the group that moves the torus by the
reflection of the root. -/
theorem exists_point_reflection {ι Y : Type*} [Finite ι] [AddCommGroup Y] [Module.Finite ℤ Y]
    (S : SplitReductiveGroup k H ι X Y) (i : ι) :
    ∃ w : Points k H k, ∀ t : Multiplicative X →* k,
      torusPoint (S.torus : H →ₐ[k] AddMonoidAlgebra k X) t * w =
        w * torusPoint (S.torus : H →ₐ[k] AddMonoidAlgebra k X)
          (t.comp (AddMonoidHom.toMultiplicative
            (S.rootDatum.reflection i).toAddMonoidHom)) := by
  obtain ⟨u, hu, hrel, -⟩ := S.exists_rootHom
  set j := S.rootDatum.reflectionPerm i i
  have hj : S.rootDatum.root j = -S.rootDatum.root i := by
    rw [root_reflectionPerm, reflection_apply_self]
  set α := S.rootDatum.root i with hα
  let T : (Multiplicative X →* k) →* Points k H k :=
    { toFun := torusPoint (S.torus : H →ₐ[k] AddMonoidAlgebra k X)
      map_one' := torusPoint_one _
      map_mul' := torusPoint_mul _ }
  let h : kˣ → (Multiplicative X →* k) := cocharacterPoint (S.rootDatum.coroot' i)
  have hh : ∀ c : kˣ, h c * h c⁻¹ = 1 := fun c => by
    ext x
    change ((c ^ S.rootDatum.coroot' i (toAdd x) : kˣ) : k) *
      ((c⁻¹ ^ S.rootDatum.coroot' i (toAdd x) : kˣ) : k) = 1
    rw [← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]
  obtain ⟨w, hw⟩ : ∃ w : Points k H k, ∀ (t : Multiplicative X →* k) (c : kˣ), t (ofAdd α) = c →
      T t * w = T (h c) * w * T t := by
    refine ⟨rootPoint (u i) 1 * rootPoint (u j) (-1) * rootPoint (u i) 1, fun t c hc => ?_⟩
    have hc' : t (ofAdd (-α)) = (c⁻¹ : kˣ) := by
      refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
      rw [← hc, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    let χ : LaurentPolynomial k →ₐ[k] k :=
      AddMonoidAlgebra.lift k k ℤ ((Units.coeHom k).comp (zpowersHom kˣ c))
    have hχ : Units.map (χ : LaurentPolynomial k →* k) (universalUnit k) = c := Units.ext <| by
      show χ (AddMonoidAlgebra.single 1 1) = c
      rw [AddMonoidAlgebra.lift_single]
      simp
    have hr := congrArg (pointsMap k H χ) (hrel i)
    rw [map_mul, map_inv, map_mul, map_mul, map_mul, map_mul, pointsMap_rootPoint,
      pointsMap_rootPoint, pointsMap_rootPoint, pointsMap_rootPoint, pointsMap_torusPoint,
      comp_cocharacterPoint, map_one, map_neg, map_neg, map_one, hχ,
      show χ (universalUnit k) = c from congrArg Units.val hχ,
      show χ ↑(universalUnit k)⁻¹ = ↑c⁻¹ from congrArg (fun x : kˣ => ((x⁻¹ : kˣ) : k)) hχ,
      mul_inv_eq_iff_eq_mul] at hr
    have hz : ∀ a b c : Points k H k, T t * (a * b * c) * (T t)⁻¹ =
        (T t * a * (T t)⁻¹) * (T t * b * (T t)⁻¹) * (T t * c * (T t)⁻¹) := fun a b c => by group
    refine mul_inv_eq_iff_eq_mul.1 ((hz _ _ _).trans ?_)
    change (torusPoint _ t * _ * (torusPoint _ t)⁻¹) * (torusPoint _ t * _ * (torusPoint _ t)⁻¹) *
      (torusPoint _ t * _ * (torusPoint _ t)⁻¹) = _
    rw [(hu i).conj_rootPoint, (hu j).conj_rootPoint, hj, hc', ← hα, hc, mul_one, mul_neg_one]
    exact hr
  refine ⟨w, fun t => ?_⟩
  let t' := t.comp (AddMonoidHom.toMultiplicative (S.rootDatum.reflection i).toAddMonoidHom)
  have ht' : ∀ x, t' (ofAdd x) = t (ofAdd (S.rootDatum.reflection i x)) := fun x => rfl
  obtain ⟨c, hc⟩ : IsUnit (t (ofAdd α)) := IsUnit.of_mul_eq_one (t (ofAdd (-α))) (by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one])
  have hc' : t' (ofAdd α) = (c⁻¹ : kˣ) := by
    refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
    rw [hc, ht', reflection_apply_self, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero,
      map_one]
  have ht : h c * t' = t := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := ofAdd.surjective x
    have hα : t.toHomUnits (ofAdd α) = c := Units.ext hc.symm
    have hx : t.toHomUnits (ofAdd (S.rootDatum.reflection i x)) =
        t.toHomUnits (ofAdd x) * (c ^ S.rootDatum.coroot' i x)⁻¹ := by
      rw [reflection_apply, sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv, ofAdd_zsmul,
        map_zpow, hα]
    have hx' : c ^ S.rootDatum.coroot' i x * t.toHomUnits (ofAdd (S.rootDatum.reflection i x)) =
        t.toHomUnits (ofAdd x) := by
      rw [hx, mul_comm, inv_mul_cancel_right]
    exact congrArg Units.val hx'
  calc T t * w = T (h c) * (T t' * w) := by rw [← mul_assoc, ← map_mul, ht]
    _ = w * T t' := by rw [hw t' _ hc', mul_assoc, ← mul_assoc, ← map_mul, hh, map_one, one_mul]

variable [CharZero k] [Module.Free ℤ X]

omit [Module.Finite ℤ X] in
/-- The weights of a faithful representation are stable under a map of the characters that an
element of the group induces. -/
theorem exists_weight_eq {φ : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep φ n)
    {s : X →+ X} {w : Points k H k} (hw : ∀ t : Multiplicative X →* k,
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * w =
        w * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (t.comp s.toMultiplicative))
    (q : Fin n) : ∃ p, V.χ p = s (V.χ q) := by
  obtain ⟨p, hp⟩ : ∃ p, V.mat w p q ≠ 0 := by
    by_contra! h
    have h1 := congrFun (congrFun (V.mat_inv_mul w) q) q
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    exact zero_ne_one ((Finset.sum_eq_zero fun p _ => by rw [h, mul_zero]).symm.trans h1)
  refine ⟨p, BorelTorus.eq_of_forall_character (k := k) fun t => ?_⟩
  have h := congrFun (congrFun (congrArg V.mat (hw t)) p) q
  rw [V.mat_mul, V.mat_mul, V.mat_torusPoint, V.mat_torusPoint, Matrix.diagonal_mul,
    Matrix.mul_diagonal, mul_comm] at h
  exact mul_left_cancel₀ hp h

/-- **The reflections of a torus determine the coroots.** -/
theorem coroot_eq_of_reflection [Algebra.FiniteType k H] {φ : H →ₐc[k] AddMonoidAlgebra k X}
    (hφ : Function.Surjective φ) {α : X} (hα : α ≠ 0) {l l' : X →ₗ[ℤ] ℤ} (hl : l α = 2)
    (hl' : l' α = 2) {s s' : X →+ X}
    (hs : ∀ x, s x = x - l x • α) (hs' : ∀ x, s' x = x - l' x • α) {w w' : Points k H k}
    (hw : ∀ t : Multiplicative X →* k, torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * w =
      w * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (t.comp s.toMultiplicative))
    (hw' : ∀ t : Multiplicative X →* k, torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * w' =
      w' * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (t.comp s'.toMultiplicative)) :
    l = l' := by
  obtain ⟨n, -, V, -⟩ := exists_weightRep φ
  have hss : ∀ x, s (s' x) = x + (l' x - l x) • α := fun x => by
    rw [hs, hs', map_sub, map_smul, hl]
    module
  have hmem : ∀ (q : Fin n) (m : ℕ), ∃ p, V.χ p = V.χ q + m • (l' (V.χ q) - l (V.χ q)) • α := by
    intro q m
    induction m with
    | zero => exact ⟨q, by simp⟩
    | succ m ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨p', hp'⟩ := exists_weight_eq V hw' p
      obtain ⟨p'', hp''⟩ := exists_weight_eq V hw p'
      refine ⟨p'', ?_⟩
      rw [hp'', hp', hss, hp]
      simp only [map_add, map_smul, map_nsmul, hl, hl']
      module
  have hχ : ∀ q, l' (V.χ q) = l (V.χ q) := fun q => by
    choose f hf using hmem q
    obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
    have h := (hf a).symm.trans ((congrArg V.χ hfab).trans (hf b))
    rw [add_right_inj, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul] at h
    have h' := smul_left_injective ℤ hα h
    rw [mul_eq_mul_right_iff, Nat.cast_inj] at h'
    exact sub_eq_zero.1 (h'.resolve_left hab)
  refine LinearMap.ext fun x => ?_
  let c : kˣ := Units.mk0 2 two_ne_zero
  have h1 : torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterPoint (l - l') c) = 1 := by
    refine V.ext_mat ?_
    rw [← torusPoint_one φ, V.mat_torusPoint, V.mat_torusPoint]
    congr 1
    funext q
    rw [cocharacterPoint_apply, LinearMap.sub_apply, hχ, sub_self, zpow_zero, Units.val_one]
    rfl
  obtain ⟨a, ha⟩ := hφ (AddMonoidAlgebra.single x 1)
  have h2 := congrArg (fun g => Points.toAlgHom g a) (h1.trans (torusPoint_one φ).symm)
  simp only [torusPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply, BialgHom.coe_toAlgHom, ha,
    AddMonoidAlgebra.lift_single, one_smul, MonoidHom.one_apply, cocharacterPoint_apply] at h2
  have h3 : (2 : ℚ) ^ ((l - l') x) = 1 := by
    apply Rat.cast_injective (α := k)
    rw [Rat.cast_zpow, Rat.cast_one, Rat.cast_ofNat, ← h2, Units.val_zpow_eq_zpow_val,
      Units.val_mk0]
  exact sub_eq_zero.1 ((zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h3)

end FurtherTheory
