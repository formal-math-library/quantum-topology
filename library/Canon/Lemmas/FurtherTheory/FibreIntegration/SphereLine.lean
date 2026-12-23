/-
The class of a point of the projective line is a sphere class.
-/
import Canon.Lemmas.ConfigurationSpace.CircleClass
import Canon.Lemmas.Khovanov.Equivariant.SphereClass
import Canon.Lemmas.SingularHomology.SphereTopology

/-!
# The point class of the projective line as a sphere class

The projective line is covered by two affine lines that meet in a punctured line, so it carries a
sphere class of degree two.  Every class of degree two being a multiple of it and the class of a
point having infinite order, the class of a point is plus or minus that class, hence itself a
sphere class: the cohomology of every product `Y × ℂP^1` is free over that of `Y` on `1` and the
class of a point.

## Main results

* `FurtherTheory.eq_smul_one_of_subsingleton`: degree zero of a point.
* `FurtherTheory.exists_isSphereClass_pointClass`: the class of a point is a sphere class.
-/

open AlgebraicTopology KhovanovB Topology Set
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory

/-- The affine part `{[v] | v i ≠ 0}` of the projective line is the complex line, through the
other coordinate of the normalised representative. -/
def affineLineHomeo (i j : Fin 2) (hij : i ≠ j) :
    ↥(GVectorBundle.affineSet (m := 1) i) ≃ₜ ℂ where
  toFun x := GVectorBundle.normalVec i x.1 j
  invFun c :=
    ⟨Projectivization.mk ℂ (fun k => if k = i then 1 else c) fun h => one_ne_zero
        ((if_pos rfl : (if i = i then (1 : ℂ) else c) = 1).symm.trans (congrFun h i)),
      (GVectorBundle.normalVec_mk i ⟨fun k => if k = i then 1 else c, fun h => one_ne_zero
        ((if_pos rfl : (if i = i then (1 : ℂ) else c) = 1).symm.trans (congrFun h i))⟩).1.2
          (by simp)⟩
  left_inv := by
    rintro ⟨x, hx⟩
    induction x using Projectivization.ind with
    | h v hv =>
      have hvi : v i ≠ 0 := (GVectorBundle.normalVec_mk i ⟨v, hv⟩).1.1 hx
      refine Subtype.ext ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(v i)⁻¹,
          funext fun k => ?_⟩)
      change (v i)⁻¹ * v k = if k = i then 1 else GVectorBundle.normalVec i _ j
      rw [(GVectorBundle.normalVec_mk i ⟨v, hv⟩).2]
      by_cases hk : k = i
      · rw [if_pos hk, hk, inv_mul_cancel₀ hvi]
      · rw [if_neg hk, show k = j by omega]
        rfl
  right_inv c := by
    change GVectorBundle.normalVec i (Projectivization.mk ℂ _ _) j = c
    rw [(GVectorBundle.normalVec_mk i ⟨fun k => if k = i then 1 else c, fun h => one_ne_zero
      ((if_pos rfl : (if i = i then (1 : ℂ) else c) = 1).symm.trans (congrFun h i))⟩).2]
    simp [hij.symm]
  continuous_toFun := (continuous_apply j).comp
    ((GVectorBundle.continuousOn_normalVec i).comp_continuous continuous_subtype_val fun x => x.2)
  continuous_invFun := (GVectorBundle.isOpenQuotientMap_projectivization_mk.continuous.comp
    ((continuous_pi fun k => by
      by_cases hk : k = i
      · exact continuous_const.congr fun c => (if_pos hk).symm
      · exact continuous_id.congr fun c => (if_neg hk).symm).subtype_mk
      fun c h => one_ne_zero
        ((if_pos rfl : (if i = i then (1 : ℂ) else c) = 1).symm.trans (congrFun h i)))).subtype_mk _

/-- The two affine parts meet in the punctured line. -/
def affineOverlapHomeo : ↥(GVectorBundle.affineSet (m := 1) 0 ∩ GVectorBundle.affineSet 1) ≃ₜ
    ↥({0}ᶜ : Set ℂ) :=
  have key : ∀ x : ↥(GVectorBundle.affineSet (m := 1) 0),
      x.1 ∈ GVectorBundle.affineSet (m := 1) 1 ↔ affineLineHomeo 0 1 (by decide) x ≠ 0 := by
    rintro ⟨x, hx⟩
    induction x using Projectivization.ind with
    | h v hv =>
      have hv0 : v 0 ≠ 0 := (GVectorBundle.normalVec_mk 0 ⟨v, hv⟩).1.1 hx
      rw [(GVectorBundle.normalVec_mk 1 ⟨v, hv⟩).1]
      change v 1 ≠ 0 ↔ GVectorBundle.normalVec 0 (Projectivization.mk ℂ v hv) 1 ≠ 0
      rw [(GVectorBundle.normalVec_mk 0 ⟨v, hv⟩).2]
      simp [hv0]
  { toFun := fun x => ⟨affineLineHomeo 0 1 (by decide) ⟨x.1, x.2.1⟩,
      (key ⟨x.1, x.2.1⟩).1 x.2.2⟩
    invFun := fun c => ⟨((affineLineHomeo 0 1 (by decide)).symm c.1).1,
      ((affineLineHomeo 0 1 (by decide)).symm c.1).2,
      (key _).2 (by rw [Homeomorph.apply_symm_apply]; exact c.2)⟩
    left_inv := fun x => Subtype.ext
      (congrArg Subtype.val
        ((affineLineHomeo 0 1 (by decide)).symm_apply_apply ⟨x.1, x.2.1⟩) :)
    right_inv := fun c => Subtype.ext ((affineLineHomeo 0 1 (by decide)).apply_symm_apply c.1)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- A class of degree zero of a one-point space is an integral multiple of the unit. -/
theorem eq_smul_one_of_subsingleton {P : Type} [TopologicalSpace P] [Subsingleton P] [Nonempty P]
    (β : singularCohomologyB ℤ P ℤ 0) :
    ∃ v : ℤ, β = v • (GradedMonoid.GOne.one : singularCohomologyB ℤ P ℤ 0) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq β
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨φ.1 (SingularSimplex.vertexAt p), congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
  funext σ
  obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt σ
  rw [Subsingleton.elim y p]
  exact (mul_one _).symm

/-- The unit class is a left unit. -/
theorem cup_smul_one_left {X : Type} [TopologicalSpace X] {n : ℕ} (v : ℤ)
    (a : singularCohomologyB ℤ X ℤ n) :
    DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) (0 + n) (cupProductB (LinearMap.mul ℤ ℤ)
      (v • (GradedMonoid.GOne.one : singularCohomologyB ℤ X ℤ 0)) a) =
      DirectSum.of (fun k => singularCohomologyB ℤ X ℤ k) n (v • a) := by
  refine (DirectSum.of_mul_of (A := fun k => singularCohomologyB ℤ X ℤ k)
    (v • (GradedMonoid.GOne.one : singularCohomologyB ℤ X ℤ 0)) a).symm.trans ?_
  rw [map_zsmul, smul_mul_assoc, map_zsmul]
  exact congrArg (v • ·) (one_mul _)

/-- Every class in the degree of a sphere class is an integral multiple of it. -/
theorem exists_eq_smul_of_isSphereClass {S : Type} [TopologicalSpace S] {d : ℕ} (hd : d ≠ 0)
    {x : singularCohomologyB ℤ S ℤ d} {e : S} (hx : IsSphereClass ℤ d x e)
    (c : singularCohomologyB ℤ S ℤ d) : ∃ v : ℤ, c = v • x := by
  obtain ⟨α, β, h⟩ := hx.exists_eq PUnit 0
    (singularCohomologyB.map ℤ ℤ (0 + d) (prodProjSnd PUnit S)
      (singularCohomologyB.map ℤ ℤ (0 + d) (ContinuousMap.id S)
        (cupProductB (LinearMap.mul ℤ ℤ) GradedMonoid.GOne.one c)))
  obtain ⟨v, rfl⟩ := eq_smul_one_of_subsingleton β
  have := subsingleton_singularCohomology_of_subsingleton ℤ PUnit.{1} ℤ (n := 0 + d) (by omega)
  rw [Subsingleton.elim α 0, map_zero] at h
  replace h := (zero_add _).symm.trans h
  have h' := congrArg (singularCohomologyB.map ℤ ℤ (0 + d)
    ((ContinuousMap.const S PUnit.unit).prodMk (ContinuousMap.id S))) h
  have e1 : (prodProjSnd PUnit S).comp
      ((ContinuousMap.const S PUnit.unit).prodMk (ContinuousMap.id S)) = ContinuousMap.id S := rfl
  rw [singularCohomologyB.map_cupProductB, singularCohomologyB.map_map, singularCohomologyB.map_map,
    singularCohomologyB.map_map, e1] at h'
  simp only [singularCohomologyB.map_id, LinearMap.id_apply] at h'
  rw [map_zsmul (singularCohomologyB.map ℤ ℤ 0 _),
      show singularCohomologyB.map ℤ ℤ 0 _ GradedMonoid.GOne.one =
    (GradedMonoid.GOne.one : singularCohomologyB ℤ S ℤ 0) from rfl] at h'
  have h1 := congrArg (DirectSum.of (fun k => singularCohomologyB ℤ S ℤ k) (0 + d)) h'
  refine ⟨v, DirectSum.of_injective d (.symm ?_)⟩
  exact (cup_smul_one_left v x).symm.trans (h1.trans ((one_mul _).symm.trans
    (DirectSum.of_mul_of (A := fun k => singularCohomologyB ℤ S ℤ k) _ _)).symm)

/-- A sphere class times a unit is a sphere class. -/
theorem isSphereClass_units_smul {S : Type} [TopologicalSpace S] {d : ℕ}
    {x : singularCohomologyB ℤ S ℤ d} {e : S} (hx : IsSphereClass ℤ d x e) (u : ℤˣ) :
    IsSphereClass ℤ d ((u : ℤ) • x) e := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [Units.val_one, one_zsmul]
    exact hx
  rw [Units.val_neg, Units.val_one, neg_one_zsmul]
  refine ⟨fun Y _ => by rw [map_neg, hx.map_point Y, neg_zero], hx.low, fun Y _ m γ => ?_,
    fun Y _ m α β h => ?_⟩
  · obtain ⟨α, β, h⟩ := hx.exists_eq Y m γ
    refine ⟨α, -β, ?_⟩
    rw [map_neg, map_neg, map_neg, map_neg, LinearMap.neg_apply, neg_neg, h]
  · refine neg_eq_zero.1 (hx.unique Y m α (-β) ?_)
    rw [map_neg, map_neg, LinearMap.neg_apply]
    rwa [map_neg, map_neg] at h

/-- The projective line carries a sphere class of degree two. -/
theorem exists_isSphereClass_projectiveLine :
    ∃ (x : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2) (e : ℙ ℂ (Fin 2 → ℂ)),
      IsSphereClass ℤ 2 x e := by
  obtain ⟨c, e₀, hc⟩ := exists_isSphereClass_units_smul_circleGenerator ℤ
  obtain ⟨h⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere (F := ℂ)
  obtain ⟨x', hx'⟩ := hc.exists_of_homotopyEquiv
    (h.symm.trans affineOverlapHomeo.symm.toHomotopyEquiv)
  have := (affineLineHomeo 0 1 (by decide)).contractibleSpace
  have := (affineLineHomeo 1 0 (by decide)).contractibleSpace
  obtain ⟨x, hx⟩ := hx'.exists_suspension (GVectorBundle.isOpen_affineSet (m := 1) 0)
    (GVectorBundle.isOpen_affineSet (m := 1) 1) (eq_univ_of_forall fun p => by
      obtain ⟨i, hi⟩ := GVectorBundle.exists_mem_affineSet p
      match i, hi with
      | 0, hi => exact Or.inl hi
      | 1, hi => exact Or.inr hi)
  exact ⟨x, _, hx⟩

/-- **The class of a point of the projective line is a sphere class.** -/
theorem exists_isSphereClass_pointClass {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2}
    (hw : IsPointClass w) : ∃ e, IsSphereClass ℤ 2 w e := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_projectiveLine
  obtain ⟨k, hk⟩ := exists_eq_smul_isPointClass hw x
  obtain ⟨l, hl⟩ := exists_eq_smul_of_isSphereClass two_ne_zero hx w
  have h : l * k = 1 := sub_eq_zero.1 (eq_zero_of_smul_isPointClass hw (k := l * k - 1) (by
    rw [sub_zsmul, one_zsmul, mul_zsmul, ← hk, ← hl, add_neg_cancel]))
  obtain ⟨u, rfl⟩ : IsUnit l := IsUnit.of_mul_eq_one k h
  exact ⟨e, hl ▸ isSphereClass_units_smul hx u⟩

end FurtherTheory

end
