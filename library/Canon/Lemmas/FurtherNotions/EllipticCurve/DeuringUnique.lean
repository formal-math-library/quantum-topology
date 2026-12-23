import Canon.Lemmas.FurtherNotions.EllipticCurve.Deformation

/-!
# Rigidity of the curve `y² + 3bxy + y = x³`

## Main results

* `FurtherNotions.WeierstrassScheme.Deuring.eq_baseChangeMap`: a morphism to the universal curve
  `y² + 3bxy + y = x³` that preserves the zero section is determined by its values modulo an ideal
  of square zero.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

namespace FurtherNotions.WeierstrassScheme.Deuring

/-- The coordinates of a point in a chart. -/
theorem hasCoord_algHom {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {W : Projective R}
    {i : Fin 2} (φ : ChartRing W i.succ →ₐ[R] B) :
    HasCoord W (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chart W i)
      fun k => φ (chartCoord W i.succ k) := by
  have h : φ (chartCoord W i.succ i.succ) = 1 := by rw [chartCoord_self, map_one]
  exact ⟨i, φ, .of_mul_eq_one 1 ((mul_one _).trans h),
    fun k => (congrArg (· * φ (chartCoord W i.succ k)) h).trans (one_mul _), rfl⟩

variable {R A : Type u} [CommRing R] [CommRing A] {W : Projective R} {V : Projective A}
  {σ : R →+* A} {g : scheme V ⟶ scheme W}

/-- A morphism between Weierstrass curves over different rings that preserves a chart is given there
by a ring homomorphism. -/
theorem exists_chartHom
    (hg : g ≫ structureMap W = structureMap V ≫ Spec.map (CommRingCat.ofHom σ)) {i : Fin 2}
    (hi : Set.range (chart V i ≫ g) ⊆ Set.range (chart W i)) :
    ∃ ψ : ChartRing W i.succ →+* ChartRing V i.succ,
      Spec.map (CommRingCat.ofHom ψ) ≫ chart W i = chart V i ≫ g ∧
      ∀ r, ψ (algebraMap R _ r) = algebraMap A _ (σ r) := by
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift (chart W i) (chart V i ≫ g) hi)
  have h1 : Spec.map ψ ≫ chart W i = chart V i ≫ g := by rw [hψ, IsOpenImmersion.lift_fac]
  have h2 : CommRingCat.ofHom (algebraMap R (ChartRing W i.succ)) ≫ ψ =
      CommRingCat.ofHom σ ≫ CommRingCat.ofHom (algebraMap A (ChartRing V i.succ)) :=
    Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_comp, ← chart_structureMap, ← Category.assoc, h1, Category.assoc,
        hg, ← Category.assoc, chart_structureMap])
  exact ⟨ψ.hom, h1, fun r => congrArg (fun f => f.hom r) h2⟩

variable {ψ₀ : ChartRing W 1 →+* ChartRing V 1} {ψ₁ : ChartRing W 2 →+* ChartRing V 2}

/-- The images of the coordinates on the two charts agree on the overlap. -/
theorem overlap_eq (h₀ : Spec.map (CommRingCat.ofHom ψ₀) ≫ chart W 0 = chart V 0 ≫ g)
    (h₁ : Spec.map (CommRingCat.ofHom ψ₁) ≫ chart W 1 = chart V 1 ≫ g)
    (hσ₀ : ∀ r, ψ₀ (algebraMap R _ r) = algebraMap A _ (σ r))
    (hσ₁ : ∀ r, ψ₁ (algebraMap R _ r) = algebraMap A _ (σ r)) :
    restrictOne V (ψ₀ (chartCoord W 1 2)) * restrictTwo V (ψ₁ (chartCoord W 2 1)) = 1 ∧
      restrictTwo V (ψ₁ (chartCoord W 2 0)) =
        restrictOne V (ψ₀ (chartCoord W 1 0)) * restrictTwo V (ψ₁ (chartCoord W 2 1)) := by
  let : Algebra R (OverlapRing V 2 1) := ((algebraMap A (OverlapRing V 2 1)).comp σ).toAlgebra
  let χ₀ : ChartRing W 1 →ₐ[R] OverlapRing V 2 1 :=
    ⟨(restrictOne V).toRingHom.comp ψ₀, fun r =>
      (congrArg (restrictOne V) (hσ₀ r)).trans ((restrictOne V).commutes _)⟩
  let χ₁ : ChartRing W 2 →ₐ[R] OverlapRing V 2 1 :=
    ⟨(restrictTwo V).toRingHom.comp ψ₁, fun r =>
      (congrArg (restrictTwo V) (hσ₁ r)).trans ((restrictTwo V).commutes _)⟩
  have h : Spec.map (CommRingCat.ofHom χ₀.toRingHom) ≫ chart W 0 =
      Spec.map (CommRingCat.ofHom χ₁.toRingHom) ≫ chart W 1 := by
    have h2 : CommRingCat.ofHom χ₀.toRingHom =
        CommRingCat.ofHom ψ₀ ≫ CommRingCat.ofHom (restrictOne V).toRingHom := rfl
    have h3 : CommRingCat.ofHom χ₁.toRingHom =
        CommRingCat.ofHom ψ₁ ≫ CommRingCat.ofHom (restrictTwo V).toRingHom := rfl
    rw [h2, h3, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, h₀, h₁,
      ← Category.assoc, ← Category.assoc, specMap_restrictOne, specMap_restrictTwo]
  have h0 := hasCoord_algHom (i := 0) χ₀
  have h1 := hasCoord_algHom (i := 1) χ₁
  rw [h] at h0
  obtain ⟨u, -, hu⟩ := h0.exists_smul h1
  have e0 : χ₁ (chartCoord W 2 0) = u * χ₀ (chartCoord W 1 0) := congrFun hu 0
  have e1 : χ₁ (chartCoord W 2 1) = u * χ₀ (chartCoord W 1 1) := congrFun hu 1
  have e2 : χ₁ (chartCoord W 2 2) = u * χ₀ (chartCoord W 1 2) := congrFun hu 2
  rw [chartCoord_self, map_one, mul_one] at e1
  rw [chartCoord_self, map_one] at e2
  constructor
  · change χ₀ (chartCoord W 1 2) * χ₁ (chartCoord W 2 1) = 1
    rw [e1, e2, mul_comm]
  · change χ₁ (chartCoord W 2 0) = χ₀ (chartCoord W 1 0) * χ₁ (chartCoord W 2 1)
    rw [e0, e1, mul_comm]

/-- The image of the coordinate `x / y` vanishes at the zero section. -/
theorem zeroSection_coord_eq_zero {z : ChartRing V 1 →+* A} (hz : ∀ a, z (algebraMap A _ a) = a)
    (h₀ : Spec.map (CommRingCat.ofHom ψ₀) ≫ chart W 0 = chart V 0 ≫ g)
    (hσ₀ : ∀ r, ψ₀ (algebraMap R _ r) = algebraMap A _ (σ r))
    (h : Spec.map (CommRingCat.ofHom z) ≫ chart V 0 ≫ g =
      Spec.map (CommRingCat.ofHom σ) ≫ (zeroSection W).left) : z (ψ₀ (chartCoord W 1 0)) = 0 := by
  let : Algebra R A := σ.toAlgebra
  let χ : ChartRing W 1 →ₐ[R] A := ⟨z.comp ψ₀, fun r => (congrArg z (hσ₀ r)).trans (hz _)⟩
  have h1 : Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ chart W 0 =
      Spec.map (CommRingCat.ofHom (Algebra.ofId R A).toRingHom) ≫ (zeroSection W).left := by
    refine Eq.trans ?_ h
    have h2 : CommRingCat.ofHom χ.toRingHom = CommRingCat.ofHom ψ₀ ≫ CommRingCat.ofHom z := rfl
    rw [h2, Spec.map_comp, Category.assoc, h₀]
  have h3 := hasCoord_algHom (i := 0) χ
  rw [h1] at h3
  obtain ⟨u, -, hu⟩ := ((hasCoord_zeroSection W).map (Algebra.ofId R A)).exists_smul h3
  refine (congrFun hu 0).trans ?_
  exact (congrArg (u * ·) (map_zero (Algebra.ofId R A))).trans (mul_zero u)

section

variable [Algebra R A] {b : R} (hW : IsDeuring W b) {B : Type u} [CommRing B] [Algebra A B]

include hW in
/-- A morphism of Weierstrass curves that preserves the zero section is determined by its values
modulo an ideal of square zero. -/
theorem eq_baseChangeMap {g : scheme (W⁄A) ⟶ scheme W} (hb : IsUnit (3 * (b ^ 3 - 1)))
    (hR : ∀ {φ ψ : R →+* A}, φ b = ψ b → φ = ψ)
    (hφ : Function.Surjective (algebraMap A B)) (hk : RingHom.ker (algebraMap A B) ^ 2 = ⊥)
    (hg : g ≫ structureMap W = structureMap (W⁄A) ≫ Spec.map (CommRingCat.ofHom σ))
    (hg0 : (zeroSection (W⁄A)).left ≫ g =
      Spec.map (CommRingCat.ofHom σ) ≫ (zeroSection W).left)
    (hσ : (algebraMap A B).comp σ = (algebraMap A B).comp (algebraMap R A))
    (h : baseChangeMap (W⁄A) B ≫ g = baseChangeMap (W⁄A) B ≫ baseChangeMap W A) :
    σ = algebraMap R A ∧ g = baseChangeMap W A := by
  have hr (i : Fin 2) : Set.range (chart (W⁄A) i ≫ g) ⊆ Set.range (chart W i) := by
    have := Thickening.surjective (isPullback_baseChangeMap (W⁄A) B) hφ hk
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := (baseChangeMap (W⁄A) B).surjective (chart (W⁄A) i z)
    have h1 : (chart (W⁄A) i ≫ g) z = (baseChangeMap (W⁄A) B ≫ g) z' := congrArg g hz'.symm
    have h2 : (baseChangeMap (W⁄A) B ≫ baseChangeMap W A) z' =
        (chart (W⁄A) i ≫ baseChangeMap W A) z := congrArg (baseChangeMap W A) hz'
    rw [h1, h, h2, chart_baseChangeMap]
    exact ⟨_, rfl⟩
  choose ψ hψ hψσ using fun i => exists_chartHom hg (hr i)
  have hψB (i : Fin 2) (p : ChartRing W i.succ) :
      ψ i p - chartBaseChange W A i.succ p ∈
        (RingHom.ker (algebraMap A B)).map (algebraMap A (ChartRing (W⁄A) i.succ)) := by
    have h1 : CommRingCat.ofHom (ψ i) ≫
        CommRingCat.ofHom (chartBaseChange (W⁄A) B i.succ).toRingHom =
        CommRingCat.ofHom (chartBaseChange W A i.succ).toRingHom ≫
          CommRingCat.ofHom (chartBaseChange (W⁄A) B i.succ).toRingHom := by
      refine Spec.map_injective ((cancel_mono (chart W i)).1 ?_)
      have h2 := chart_baseChangeMap W A i
      have h3 := chart_baseChangeMap (W⁄A) B i
      rw [chartBaseChangeMap] at h2 h3
      rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hψ, ← h2, ← Category.assoc,
        ← Category.assoc, ← h3, Category.assoc, Category.assoc, h]
    have h4 := (Thickening.surjective_of_isPushout
      (isPushout_chartBaseChange (W⁄A) B i.succ) hφ).2
    refine h4.le (RingHom.mem_ker.2 ?_)
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun f => f.hom p) h1
  obtain ⟨h1', h2'⟩ := overlap_eq (hψ 0) (hψ 1) (hψσ 0) (hψσ 1)
  obtain ⟨z, hz, hz'⟩ := (hasCoord_zeroSection (W⁄A)).exists_algHom (i := 0) isUnit_one
  have hz₀ (k : Fin 3) (hk : ![(0 : A), 1, 0] k = 0) : z (chartCoord (W⁄A) 1 k) = 0 :=
    (one_mul _).symm.trans ((hz k).trans hk)
  have hV := hW.baseChange A
  have hx := hW.isPoint_two.map (ψ 1)
  have ht := hW.isPoint_one.map (ψ 0)
  have hx0 (k : Fin 3) := hψB 1 (chartCoord W 2 k)
  have ht0 (k : Fin 3) := hψB 0 (chartCoord W 1 k)
  obtain ⟨e1, e2, e3, e4, e5⟩ := eq_of_glued (restrictOne (W⁄A)) (restrictTwo (W⁄A)) hk
    (isUnit_map (algebraMap R A) hb) hV.isPoint_two hV.isPoint_one (b' := σ b)
    (x' := ψ 1 (chartCoord W 2 0)) (y' := ψ 1 (chartCoord W 2 1)) (t' := ψ 0 (chartCoord W 1 0))
    (w' := ψ 0 (chartCoord W 1 2)) (hψσ 1 b ▸ hx) (hψσ 0 b ▸ ht)
    (by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      exact congrArg (fun f => f b) hσ)
    (chartBaseChange_chartCoord W A 2 0 ▸ hx0 0) (chartBaseChange_chartCoord W A 2 1 ▸ hx0 1)
    (chartBaseChange_chartCoord W A 1 0 ▸ ht0 0) (chartBaseChange_chartCoord W A 1 2 ▸ ht0 2)
    (restrictOne_mul_restrictTwo _)
    ((mul_comm _ _).trans (restrictTwo_mul_restrictOne _ 0)).symm h1' h2'
    (fun s₀ s₁ a h => hV.eq_zero_of_add h) z (hz₀ 0 rfl) (hz₀ 2 rfl)
    (zeroSection_coord_eq_zero (z := z.toRingHom) z.commutes (hψ 0) (hψσ 0)
      (by rw [← hg0, ← hz', Category.assoc]))
  have e0 := hR e1
  have h1 (i : Fin 2) : ψ i (chartCoord W i.succ i.succ) = chartCoord (W⁄A) i.succ i.succ := by
    rw [chartCoord_self, chartCoord_self, map_one]
  have h2 (i : Fin 2) (k : Fin 3) : ψ i (chartCoord W i.succ k) = chartCoord (W⁄A) i.succ k :=
    match i, k with
    | 0, 0 => e4
    | 0, 1 => h1 0
    | 0, 2 => e5
    | 1, 0 => e2
    | 1, 1 => e3
    | 1, 2 => h1 1
  have hψ' (i : Fin 2) : ψ i = (chartBaseChange W A i.succ).toRingHom := by
    let χ : ChartRing W i.succ →ₐ[R] ChartRing (W⁄A) i.succ := ⟨ψ i, fun r =>
      (hψσ i r).trans (by rw [e0, ← IsScalarTower.algebraMap_apply])⟩
    have : χ = chartBaseChange W A i.succ := chart_algHom_ext fun k => by
      rw [chartBaseChange_chartCoord]
      exact h2 i k
    exact congrArg AlgHom.toRingHom this
  refine ⟨e0, (chartCover (W⁄A)).hom_ext _ _ (fun i : Fin 2 => ?_ : ∀ i : Fin 2,
    chart (W⁄A) i ≫ g = chart (W⁄A) i ≫ baseChangeMap W A)⟩
  rw [chart_baseChangeMap, ← hψ, hψ']
  rfl

end

end FurtherNotions.WeierstrassScheme.Deuring
