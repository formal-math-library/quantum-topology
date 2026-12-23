import Canon.Lemmas.FurtherNotions.EllipticCurve.Gluing

/-!
# Homogeneous coordinates of the points of a Weierstrass curve

A morphism from the spectrum of an `R`-algebra `B` to a projective Weierstrass curve over `R` can
have homogeneous coordinates in `B`.  The coordinates determine the morphism, and the morphism
determines them up to a unit.  Every morphism has coordinates if `B` is local.

## Main definitions

* `FurtherNotions.WeierstrassScheme.structureMap`: the structure morphism of the curve.
* `FurtherNotions.WeierstrassScheme.HasCoord`: a point has given homogeneous coordinates.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R] (W : Projective R)

/-- The structure morphism of a projective Weierstrass curve. -/
def structureMap : scheme W ⟶ Spec (.of R) :=
  pushout.desc (Spec.map (CommRingCat.ofHom (algebraMap R _)))
    (Spec.map (CommRingCat.ofHom (algebraMap R _))) (by
      rw [overlapInl, overlapInr, Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact ((transition W 2 1).comp_algebraMap).symm)

/-- The charts `Y ≠ 0` and `Z ≠ 0` of a projective Weierstrass curve. -/
def chart : (i : Fin 2) → (Spec (.of (ChartRing W i.succ)) ⟶ scheme W)
  | 0 => pushout.inr _ _
  | 1 => pushout.inl _ _

theorem chart_structureMap (i : Fin 2) : chart W i ≫ structureMap W =
    Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing W i.succ))) :=
  match i with
  | 0 => pushout.inr_desc _ _ _
  | 1 => pushout.inl_desc _ _ _

variable {B : Type u} [CommRing B] [Algebra R B]

variable {W} in
theorem map_chart_zero_eq (φ : ChartRing W 1 →ₐ[R] B) (ψ : ChartRing W 2 →ₐ[R] B)
    (h : ∀ k, ψ (chartCoord W 2 1) * φ (chartCoord W 1 k) = ψ (chartCoord W 2 k)) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chart W 0 =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chart W 1 := by
  have h1 : IsUnit (ψ (chartCoord W 2 1)) := .of_mul_eq_one (φ (chartCoord W 1 2)) (by
    rw [h, chartCoord_self, map_one])
  let χ : OverlapRing W 2 1 →ₐ[R] B :=
    overlapLift (fun k => ψ (chartCoord W 2 k)) (equation_algHom ψ)
      (by rw [chartCoord_self, map_one]) h1
  have hχ (k : Fin 3) : χ (overlapCoord W 2 1 k) = ψ (chartCoord W 2 k) :=
    overlapLift_overlapCoord _ _ _ h1 k
  have hψ : χ.comp (IsScalarTower.toAlgHom R (ChartRing W 2) _) = ψ := chart_algHom_ext hχ
  have hφ : (χ.comp (transition W 2 1)).comp (IsScalarTower.toAlgHom R (ChartRing W 1) _) = φ :=
    chart_algHom_ext fun k => by
      rw [← h1.mul_right_inj, h]
      change ψ (chartCoord W 2 1) * χ (transition W 2 1 (overlapCoord W 1 2 k)) = _
      rw [transition_overlapCoord, ← hχ, ← map_mul, overlapCoord'_mul, hχ]
  rw [← hψ, ← hφ]
  change Spec.map (CommRingCat.ofHom (algebraMap _ _) ≫
      CommRingCat.ofHom (transition W 2 1).toRingHom ≫ CommRingCat.ofHom χ.toRingHom) ≫
      pushout.inr _ _ =
    Spec.map (CommRingCat.ofHom (algebraMap _ _) ≫ CommRingCat.ofHom χ.toRingHom) ≫ pushout.inl _ _
  have h := pushout.condition (f := overlapInl W) (g := overlapInr W)
  simp only [overlapInl, overlapInr, Category.assoc] at h
  simp only [Spec.map_comp, Category.assoc]
  exact (congrArg (Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ ·) h).symm

instance (i : Fin 2) : IsOpenImmersion (chart W i) :=
  match i with
  | 0 => isOpenImmersion_inr _ _
  | 1 => isOpenImmersion_inl _ _

theorem exists_chart_eq (x : ↥(scheme W)) : ∃ i y, chart W i y = x := by
  obtain ⟨y, h⟩ | ⟨y, h⟩ := inl_or_inr (overlapInl W) (overlapInr W) x
  · exact ⟨1, y, h⟩
  · exact ⟨0, y, h⟩

/-- `HasCoord W p P` says that the point `p` with values in `B` has homogeneous coordinates `P`, of
which the second or the third is a unit. -/
def HasCoord (p : Spec (.of B) ⟶ scheme W) (P : Fin 3 → B) : Prop :=
  ∃ (i : Fin 2) (φ : ChartRing W i.succ →ₐ[R] B), IsUnit (P i.succ) ∧
    (∀ k, P i.succ * φ (chartCoord W i.succ k) = P k) ∧
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chart W i = p

variable {W} {p q : Spec (.of B) ⟶ scheme W} {P Q : Fin 3 → B}

theorem HasCoord.equation (h : HasCoord W p P) : (W⁄B).Equation P := by
  obtain ⟨i, φ, -, h, -⟩ := h
  rw [show P = P i.succ • fun k => φ (chartCoord W i.succ k) from funext fun k => (h k).symm]
  exact equation_smul_algebra (equation_algHom φ) _

theorem HasCoord.comp_structureMap (h : HasCoord W p P) :
    p ≫ structureMap W = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  obtain ⟨i, φ, -, -, rfl⟩ := h
  rw [Category.assoc, chart_structureMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact φ.comp_algebraMap

theorem exists_hasCoord (hP : (W⁄B).Equation P) {i : Fin 2} (hi : IsUnit (P i.succ)) :
    ∃ p, HasCoord W p P := by
  refine ⟨_, i, chartLift ((↑hi.unit⁻¹ : B) • P) (equation_smul_algebra hP _) ?_, hi, fun k => ?_,
    rfl⟩
  · exact hi.val_inv_mul
  · rw [chartLift_chartCoord, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hi.mul_val_inv, one_mul]

theorem HasCoord.smul (h : HasCoord W p P) {b : B} (hb : IsUnit b) : HasCoord W p (b • P) := by
  obtain ⟨i, φ, hu, h, hp⟩ := h
  refine ⟨i, φ, hb.mul hu, fun k => ?_, hp⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, h]

theorem HasCoord.map (h : HasCoord W p P) {C : Type u} [CommRing C] [Algebra R C] (f : B →ₐ[R] C) :
    HasCoord W (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ p) (f ∘ P) := by
  obtain ⟨i, φ, hu, h, rfl⟩ := h
  refine ⟨i, f.comp φ, hu.map f, fun k => ?_, ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, AlgHom.comp_apply, ← map_mul, h]
  · rw [← Category.assoc, ← Spec.map_comp]
    rfl

theorem HasCoord.unique (h : HasCoord W p P) (h' : HasCoord W q P) : p = q := by
  obtain ⟨i, φ, hu, h, rfl⟩ := h
  obtain ⟨i', φ', hu', h', rfl⟩ := h'
  have key : ∀ (φ : ChartRing W 1 →ₐ[R] B) (ψ : ChartRing W 2 →ₐ[R] B), IsUnit (P 1) →
      IsUnit (P 2) → (∀ k, P 1 * φ (chartCoord W 1 k) = P k) →
      (∀ k, P 2 * ψ (chartCoord W 2 k) = P k) →
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chart W 0 =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chart W 1 := by
    intro φ ψ h1 h2 hφ hψ
    refine map_chart_zero_eq φ ψ fun k => ?_
    rw [← h2.mul_right_inj, ← mul_assoc, hψ, hψ, hφ]
  match i, i' with
  | 0, 0 | 1, 1 =>
    have : φ = φ' := chart_algHom_ext fun k => by rw [← hu.mul_right_inj, h, h']
    rw [this]
  | 0, 1 => exact key φ φ' hu hu' h h'
  | 1, 0 => exact (key φ' φ hu' hu h' h).symm

theorem isUnit_of_map_chart_eq {φ : ChartRing W 1 →ₐ[R] B} {ψ : ChartRing W 2 →ₐ[R] B}
    (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chart W 0 =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ chart W 1) : IsUnit (ψ (chartCoord W 2 1)) := by
  by_contra hu
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
  let x : Spec (.of B) := ⟨m, hm.isPrime⟩
  have hx : pushout.inl (overlapInl W) (overlapInr W) (Spec.map (CommRingCat.ofHom ψ.toRingHom) x) =
      pushout.inr (overlapInl W) (overlapInr W) (Spec.map (CommRingCat.ofHom φ.toRingHom) x) :=
    congrArg (fun f => f x) h.symm
  obtain ⟨z, hz, -⟩ := (inl_eq_inr_iff _ _).1 hx
  have h1 : chartCoord W 2 1 ∈ (overlapInl W z).asIdeal := by
    rw [hz]
    exact hmem
  exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (isUnit_overlapCoord W 2 1))

theorem HasCoord.exists_algHom (h : HasCoord W p P) {i : Fin 2} (hi : IsUnit (P i.succ)) :
    ∃ φ : ChartRing W i.succ →ₐ[R] B, (∀ k, P i.succ * φ (chartCoord W i.succ k) = P k) ∧
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chart W i = p := by
  let φ : ChartRing W i.succ →ₐ[R] B :=
    chartLift ((↑hi.unit⁻¹ : B) • P) (equation_smul_algebra h.equation _) hi.val_inv_mul
  have hφ (k : Fin 3) : P i.succ * φ (chartCoord W i.succ k) = P k := by
    rw [chartLift_chartCoord, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hi.mul_val_inv, one_mul]
  exact ⟨φ, hφ, HasCoord.unique ⟨i, φ, hi, hφ, rfl⟩ h⟩

theorem HasCoord.exists_isUnit (h : HasCoord W p P) (h' : HasCoord W p Q) :
    ∃ i : Fin 2, IsUnit (P i.succ) ∧ IsUnit (Q i.succ) := by
  obtain ⟨i, φ, hu, h, hp⟩ := h
  obtain ⟨i', φ', hu', h', hp'⟩ := h'
  match i, i' with
  | 0, 0 => exact ⟨0, hu, hu'⟩
  | 1, 1 => exact ⟨1, hu, hu'⟩
  | 0, 1 =>
    refine ⟨0, hu, ?_⟩
    rw [← h']
    exact hu'.mul (isUnit_of_map_chart_eq (hp.trans hp'.symm))
  | 1, 0 =>
    refine ⟨0, ?_, hu'⟩
    rw [← h]
    exact hu.mul (isUnit_of_map_chart_eq (hp'.trans hp.symm))

/-- The homogeneous coordinates of a point are determined up to a unit. -/
theorem HasCoord.exists_smul (h : HasCoord W p P) (h' : HasCoord W p Q) :
    ∃ b : B, IsUnit b ∧ Q = b • P := by
  obtain ⟨i, hP, hQ⟩ := h.exists_isUnit h'
  obtain ⟨φ, hφ, hp⟩ := h.exists_algHom hP
  obtain ⟨φ', hφ', hp'⟩ := h'.exists_algHom hQ
  obtain rfl : φ = φ' := AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((cancel_mono (chart W i)).1 (hp.trans hp'.symm))))
  refine ⟨Q i.succ * ↑hP.unit⁻¹, hQ.mul hP.unit⁻¹.isUnit, funext fun k => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← hφ k, ← hφ' k, mul_assoc, ← mul_assoc _ (P i.succ),
    hP.val_inv_mul, one_mul]

/-- A point that lies in a chart and is compatible with the structure maps has coordinates. -/
theorem exists_hasCoord_of_range_subset
    (hp : p ≫ structureMap W = Spec.map (CommRingCat.ofHom (algebraMap R B))) {i : Fin 2}
    (hi : Set.range p ⊆ Set.range (chart W i)) : ∃ P, P i.succ = 1 ∧ HasCoord W p P := by
  let g := IsOpenImmersion.lift (chart W i) p hi
  have hg : g ≫ chart W i = p := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g
  have hφR : CommRingCat.ofHom (algebraMap R (ChartRing W i.succ)) ≫ φ =
      CommRingCat.ofHom (algebraMap R B) := Spec.map_injective (by
    rw [Spec.map_comp, hφ, ← chart_structureMap, ← Category.assoc, hg, hp])
  let φ' : ChartRing W i.succ →ₐ[R] B :=
    ⟨φ.hom, fun r => congrArg (fun f => f.hom r) hφR⟩
  have h1 : φ' (chartCoord W i.succ i.succ) = 1 := by rw [chartCoord_self, map_one]
  refine ⟨fun k => φ' (chartCoord W i.succ k), h1, i, φ',
    IsUnit.of_mul_eq_one 1 ((mul_one _).trans h1), fun k => ?_, ?_⟩
  · exact (congrArg (· * φ' (chartCoord W i.succ k)) h1).trans (one_mul _)
  · rw [← hg, ← hφ]
    rfl

/-- Points with values in a local ring have coordinates. -/
theorem exists_hasCoord_of_isLocalRing [IsLocalRing B]
    (hp : p ≫ structureMap W = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    ∃ (i : Fin 2) (P : Fin 3 → B), P i.succ = 1 ∧ HasCoord W p P := by
  obtain ⟨i, y, hy⟩ := exists_chart_eq W (p (IsLocalRing.closedPoint B))
  refine ⟨i, exists_hasCoord_of_range_subset hp ?_⟩
  rintro _ ⟨x, rfl⟩
  have hs : p x ⤳ chart W i y := by
    rw [hy]
    exact (IsLocalRing.specializes_closedPoint x).map p.continuous
  exact hs.mem_open (chart W i).isOpenEmbedding.isOpen_range ⟨y, rfl⟩

end FurtherNotions.WeierstrassScheme
