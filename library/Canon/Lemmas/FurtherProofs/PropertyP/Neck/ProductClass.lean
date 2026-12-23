/-
Classes of maps to the circle on the product of a circle and a space.
-/
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Lemmas.Topology.CirclePower
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Maps to the circle on a product

The class of a map of a product to the circle is determined by its restrictions to the two factors.
Every class which is not zero is a multiple of the class of a map which is onto on the fundamental
group.

## Main results

* `Bruschlinsky.eq_zero_of_pullback_slices`: a class which is zero on both factors is zero.
* `Bruschlinsky.exists_cls_eq_zsmul`: classes are multiples of primitive ones.
-/

open Function Set
open scoped unitInterval

noncomputable section

namespace Bruschlinsky

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A loop along which the angle returns has winding number zero. -/
theorem loopDegree_mk_eq_one {x : X} {u : C(X, Circle)} {l : Path x x}
    (h : Circle.displacement u l = 0) :
    loopDegree x u (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1 := by
  obtain ⟨L, hL⟩ := Circle.exists_angle u l
  rw [Circle.displacement_eq u _ L hL, div_eq_zero_iff, or_iff_left Real.two_pi_pos.ne'] at h
  exact (Circle.fundamentalGroupEquiv_apply_eq_iff (l.map u.continuous) L hL 0).2
    (by push_cast; linarith)

/-- The angle along a loop returns when the map has an angle near the loop. -/
theorem displacement_eq_zero_of_isNull {u : C(X, Circle)} {f : C(Y, X)} (h : IsNull (u.comp f))
    {y : Y} {l : Path y y} {l' : Path (f y) (f y)} (hl : ∀ t, l' t = f (l t)) :
    Circle.displacement u l' = 0 := by
  obtain ⟨F, hF⟩ := h
  rw [Circle.displacement_eq u l' (F.comp l.toContinuousMap) fun t => by
    rw [hl]; exact (hF (l t)).symm]
  simp

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **The classes of a product** are determined by their restrictions to the factors. -/
theorem eq_zero_of_pullback_slices [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] {x₀ : X}
    {y₀ : Y} {a : H1 (X × Y)} (h₁ : pullback ⟨fun x => (x, y₀), by fun_prop⟩ a = 0)
    (h₂ : pullback ⟨fun y => (x₀, y), by fun_prop⟩ a = 0) : a = 0 := by
  obtain ⟨u, rfl⟩ := cls_surjective a
  rw [pullback_cls, cls_eq_zero_iff] at h₁ h₂
  refine cls_eq_zero_iff.2 (isNull_of_loopDegree_eq_one (x₀, y₀) (MonoidHom.ext fun γ => ?_))
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  refine loopDegree_mk_eq_one ?_
  let q₁ : Path (x₀, y₀) (x₀, y₀) := (γ.map continuous_fst).prod (Path.refl y₀)
  let q₂ : Path (x₀, y₀) (x₀, y₀) := (Path.refl x₀).prod (γ.map continuous_snd)
  have hq : γ.Homotopic (q₁.trans q₂) := by
    rw [show q₁.trans q₂ = ((γ.map continuous_fst).trans (Path.refl x₀)).prod
      ((Path.refl y₀).trans (γ.map continuous_snd)) from Path.trans_prod_eq_prod_trans _ _ _ _]
    exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl (γ.map continuous_fst)).symm
      (Path.Homotopy.reflTrans (γ.map continuous_snd)).symm⟩
  rw [Circle.displacement_homotopic u hq, Circle.displacement_trans,
    displacement_eq_zero_of_isNull h₁ (l := γ.map continuous_fst) fun _ => rfl,
    displacement_eq_zero_of_isNull h₂ (l := γ.map continuous_snd) fun _ => rfl, add_zero]

/-- The classes of the product of a circle and a space. -/
theorem eq_degree_zsmul_add [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] (y₀ : Y)
    (a : H1 (Circle × Y)) : a =
      degree ⟨fun z => (z, y₀), by fun_prop⟩ a • cls ContinuousMap.fst +
        pullback ContinuousMap.snd (pullback ⟨fun y => (1, y), by fun_prop⟩ a) := by
  have := Circle.locallyPathConnectedSpace
  obtain ⟨u, rfl⟩ := cls_surjective a
  refine sub_eq_zero.1 (eq_zero_of_pullback_slices (x₀ := 1) (y₀ := y₀) (degree_id_injective ?_) ?_)
  · have h1 : (ContinuousMap.fst.comp ⟨fun z => (z, y₀), by fun_prop⟩ : C(Circle, Circle)) =
        ContinuousMap.id Circle := rfl
    have h2 : ((u.comp ⟨fun y => (1, y), by fun_prop⟩).comp (ContinuousMap.snd.comp
        ⟨fun z => (z, y₀), by fun_prop⟩) : C(Circle, Circle)) = ContinuousMap.const _ (u (1, y₀)) :=
      rfl
    rw [degree_pullback, ContinuousMap.comp_id, map_sub, map_add, map_zsmul, degree_pullback,
      pullback_cls, degree_cls, degree_cls, degree_cls, h1, h2, Circle.degree_id,
      Circle.degree_const, smul_eq_mul, mul_one, add_zero, sub_self, map_zero]
  · have h1 : (ContinuousMap.fst.comp ⟨fun y => (1, y), by fun_prop⟩ : C(Y, Circle)) = 1 := rfl
    rw [map_sub, map_add, map_zsmul, pullback_cls, pullback_cls, pullback_cls, pullback_cls, h1,
      cls_one, smul_zero, zero_add]
    exact sub_self _

/-- **Primitive classes.** -/
theorem exists_cls_eq_zsmul {a : H1 X} (ha : a ≠ 0) (x : X) :
    ∃ (c : C(X, Circle)) (k : ℤ), Surjective (loopDegree x c) ∧ a = k • cls c := by
  obtain ⟨u, rfl⟩ := cls_surjective a
  obtain ⟨⟨g, γ, hγ⟩, hg⟩ := exists_zpow_surjective (loopDegree x u).range
  have hg' : ∀ δ, ∃ k : ℤ, loopDegree x u δ = g ^ k := fun δ => by
    obtain ⟨k, hk⟩ := hg ⟨_, δ, rfl⟩
    exact ⟨k, (congrArg Subtype.val hk).symm⟩
  have hn : 0 < g.toAdd.natAbs := Int.natAbs_pos.2 fun h => ha (cls_eq_zero_iff.2
    (isNull_of_loopDegree_eq_one x (MonoidHom.ext fun δ => by
      obtain ⟨k, hk⟩ := hg' δ
      rw [hk, toAdd_eq_zero.1 h, one_zpow, MonoidHom.one_apply])))
  obtain ⟨c, hc⟩ := Circle.exists_zpow_eq_of_fundamentalGroupEquiv_map u x hn fun δ => by
    obtain ⟨k, hk⟩ := hg' δ
    obtain ⟨s, hs⟩ := Int.natAbs_dvd.2 (dvd_refl g.toAdd)
    refine ⟨Multiplicative.ofAdd (s * k), hk.trans (Multiplicative.toAdd.injective ?_)⟩
    rw [toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul, toAdd_ofAdd]
    conv_lhs => rw [hs]
    ring
  obtain rfl : c ^ (g.toAdd.natAbs : ℤ) = u := ContinuousMap.ext hc
  refine ⟨c, g.toAdd.natAbs, fun k => ?_, cls_zsmul _ _⟩
  have h1 : loopDegree x (c ^ (g.toAdd.natAbs : ℤ)) γ = loopDegree x c γ ^ (g.toAdd.natAbs : ℤ) :=
    DFunLike.congr_fun (map_zpow (MonoidHom.mk' (loopDegree x) (loopDegree_mul x)) c _) γ
  have h2 := congrArg (fun a => a.toAdd.natAbs) (h1.symm.trans hγ)
  simp only [toAdd_zpow, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at h2
  have h3 := Nat.eq_of_mul_eq_mul_left hn (h2.trans (mul_one _).symm)
  refine ⟨γ ^ (k.toAdd * (loopDegree x c γ).toAdd), Multiplicative.toAdd.injective ?_⟩
  rw [map_zpow, toAdd_zpow, smul_eq_mul, mul_assoc, ← Int.natAbs_mul_self, h3, Nat.mul_one,
    Nat.cast_one, mul_one]

end Bruschlinsky
