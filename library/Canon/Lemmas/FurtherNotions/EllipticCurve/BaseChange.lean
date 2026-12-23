import Canon.Lemmas.FurtherNotions.EllipticCurve.Proper

/-!
# Base change of projective Weierstrass curves

The Weierstrass curve with the same coefficients over an algebra is the pullback of the curve over
the ring.

## Main results

* `FurtherNotions.WeierstrassScheme.isPullback_baseChangeMap`: the pullback square.
* `FurtherNotions.WeierstrassScheme.HasCoord.baseChange`: the base change map keeps coordinates.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R] (W : Projective R)

variable {W} in
/-- A field-valued point lies in a chart if and only if the corresponding coordinate is not zero. -/
theorem mem_range_chart_iff {K : Type u} [Field K] [Algebra R K] {p : Spec (.of K) ⟶ scheme W}
    {P : Fin 3 → K} (h : HasCoord W p P) (x : Spec (.of K)) {i : Fin 2} :
    p x ∈ Set.range (chart W i) ↔ P i.succ ≠ 0 := by
  constructor
  · intro hx
    obtain ⟨Q, hQ1, hQ⟩ := exists_hasCoord_of_range_subset h.comp_structureMap (i := i) (by
      rintro _ ⟨y, rfl⟩
      rwa [Subsingleton.elim y x])
    obtain ⟨b, -, hb⟩ := h.exists_smul hQ
    intro h0
    have := congrFun hb i.succ
    rw [Pi.smul_apply, h0, smul_zero, hQ1] at this
    exact one_ne_zero this
  · intro h0
    obtain ⟨φ, -, rfl⟩ := h.exists_algHom (i := i) h0.isUnit
    exact ⟨_, rfl⟩

variable {W} in
theorem HasCoord.congr_coord {B : Type u} [CommRing B] [Algebra R B] {p : Spec (.of B) ⟶ scheme W}
    {P Q : Fin 3 → B} (h : HasCoord W p P) (hPQ : P = Q) : HasCoord W p Q :=
  hPQ ▸ h

/-- Every point of a Weierstrass curve is the image of a field-valued point with coordinates. -/
theorem exists_hasCoord_of_point (x : ↥(scheme W)) : ∃ (K : Type u) (_ : Field K) (_ : Algebra R K)
    (p : Spec (.of K) ⟶ scheme W) (y : Spec (.of K)) (P : Fin 3 → K), p y = x ∧ HasCoord W p P := by
  let K := (scheme W).residueField x
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((scheme W).fromSpecResidueField x ≫ structureMap W)
  let := φ.hom.toAlgebra
  obtain ⟨i, P, -, hP⟩ := exists_hasCoord_of_isLocalRing (W := W) (B := K) hφ.symm
  exact ⟨K, inferInstance, inferInstance, _, IsLocalRing.closedPoint K, P,
    Scheme.fromSpecResidueField_apply x _, hP⟩

section BaseChange

variable (A : Type u) [CommRing A] [Algebra R A]

theorem equation_baseChange_iff {B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] (P : Fin 3 → B) : ((W⁄A)⁄B).Equation P ↔ (W⁄B).Equation P := by
  rw [equation_algebra_iff, equation_algebra_iff]
  simp only [IsScalarTower.algebraMap_apply R A B]
  rfl

/-- The base change of the ring of functions on a chart. -/
def chartBaseChange (j : Fin 3) : ChartRing W j →ₐ[R] ChartRing (W⁄A) j :=
  chartLift (chartCoord (W⁄A) j)
    ((equation_baseChange_iff W A _).1 (equation_chartCoord (W⁄A) j)) (chartCoord_self _ _)

theorem chartBaseChange_chartCoord (j k : Fin 3) :
    chartBaseChange W A j (chartCoord W j k) = chartCoord (W⁄A) j k :=
  chartLift_chartCoord ..

/-- The base change of a chart. -/
def chartBaseChangeMap (i : Fin 2) : Spec (.of (ChartRing (W⁄A) i.succ)) ⟶ scheme W :=
  Spec.map (CommRingCat.ofHom (chartBaseChange W A i.succ).toRingHom) ≫ chart W i

theorem hasCoord_chartBaseChangeMap (i : Fin 2) :
    HasCoord W (chartBaseChangeMap W A i) (chartCoord (W⁄A) i.succ) := by
  refine ⟨i, chartBaseChange W A i.succ, ?_, fun k => ?_, rfl⟩
  · rw [chartCoord_self]
    exact isUnit_one
  · rw [chartCoord_self, one_mul, chartBaseChange_chartCoord]

/-- The base change map of a projective Weierstrass curve. -/
def baseChangeMap : scheme (W⁄A) ⟶ scheme W :=
  pushout.desc (chartBaseChangeMap W A 1) (chartBaseChangeMap W A 0) (by
    have h1 := (hasCoord_chartBaseChangeMap W A 1).map
      (IsScalarTower.toAlgHom R (ChartRing (W⁄A) 2) (OverlapRing (W⁄A) 2 1))
    let φ : ChartRing (W⁄A) 1 →ₐ[R] OverlapRing (W⁄A) 2 1 :=
      ((transition (W⁄A) 2 1).restrictScalars R).comp (IsScalarTower.toAlgHom R _ _)
    have h0 := ((hasCoord_chartBaseChangeMap W A 0).map φ).smul (isUnit_overlapCoord (W⁄A) 2 1)
    have hφ : overlapInr (W⁄A) = Spec.map (CommRingCat.ofHom φ.toRingHom) :=
      (Spec.map_comp _ _).symm
    have hc : overlapCoord (W⁄A) 2 1 1 • φ ∘ chartCoord (W⁄A) 1 = overlapCoord (W⁄A) 2 1 :=
      funext fun k => (congrArg (overlapCoord (W⁄A) 2 1 1 * ·)
        (transition_overlapCoord (W⁄A) 2 1 k)).trans (overlapCoord'_mul (W⁄A) 2 1 k)
    rw [hφ]
    exact h1.unique (h0.congr_coord hc))

theorem chart_baseChangeMap (i : Fin 2) :
    chart (W⁄A) i ≫ baseChangeMap W A = chartBaseChangeMap W A i :=
  match i with
  | 0 => pushout.inr_desc _ _ _
  | 1 => pushout.inl_desc _ _ _

variable {W A} in
theorem HasCoord.baseChange {B : Type u} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] {p : Spec (.of B) ⟶ scheme (W⁄A)} {P : Fin 3 → B}
    (h : HasCoord (W⁄A) p P) : HasCoord W (p ≫ baseChangeMap W A) P := by
  obtain ⟨i, φ, hu, h, rfl⟩ := h
  refine ⟨i, (φ.restrictScalars R).comp (chartBaseChange W A i.succ), hu, fun k => ?_, ?_⟩
  · rw [AlgHom.comp_apply, chartBaseChange_chartCoord]
    exact h k
  · rw [Category.assoc, chart_baseChangeMap, chartBaseChangeMap, ← Category.assoc, ← Spec.map_comp]
    rfl

variable {W A} in
theorem existsUnique_chartBaseChange {j : Fin 3} {C : Type*} [CommRing C]
    (f : ChartRing W j →+* C) (g : A →+* C)
    (h : f.comp (algebraMap R _) = g.comp (algebraMap R A)) :
    ∃! l : ChartRing (W⁄A) j →+* C,
      l.comp (chartBaseChange W A j).toRingHom = f ∧ l.comp (algebraMap A _) = g := by
  let := g.toAlgebra
  let := (g.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A C := .of_algebraMap_eq fun _ => rfl
  let ψ : ChartRing W j →ₐ[R] C := ⟨f, fun r => congrArg (fun f => f r) h⟩
  let l : ChartRing (W⁄A) j →ₐ[A] C := chartLift (fun k => ψ (chartCoord W j k))
    ((equation_baseChange_iff W A _).2 (equation_algHom ψ)) (by rw [chartCoord_self, map_one])
  have hl (k : Fin 3) : l (chartCoord (W⁄A) j k) = f (chartCoord W j k) :=
    chartLift_chartCoord _ _ _ k
  have hl' : (l.restrictScalars R).comp (chartBaseChange W A j) = ψ := chart_algHom_ext fun k => by
    rw [AlgHom.comp_apply, chartBaseChange_chartCoord]
    exact hl k
  refine ⟨l.toRingHom, ⟨congrArg AlgHom.toRingHom hl', l.comp_algebraMap⟩, ?_⟩
  rintro m ⟨rfl, hm⟩
  let m' : ChartRing (W⁄A) j →ₐ[A] C := ⟨m, fun a => congrArg (fun f => f a) hm⟩
  have : m' = l := chart_algHom_ext fun k => by
    rw [hl]
    exact congrArg m (chartBaseChange_chartCoord W A j k).symm
  exact congrArg AlgHom.toRingHom this

theorem isPushout_chartBaseChange (j : Fin 3) :
    IsPushout (CommRingCat.ofHom (algebraMap R (ChartRing W j)))
      (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (chartBaseChange W A j).toRingHom)
      (CommRingCat.ofHom (algebraMap A (ChartRing (W⁄A) j))) := by
  refine ⟨⟨CommRingCat.hom_ext (chartBaseChange W A j).comp_algebraMap⟩,
    ⟨PushoutCocone.isColimitAux' _ fun s => ?_⟩⟩
  have h := existsUnique_chartBaseChange s.inl.hom s.inr.hom (congrArg (·.hom) s.condition)
  exact ⟨CommRingCat.ofHom h.choose, CommRingCat.hom_ext h.choose_spec.1.1,
    CommRingCat.hom_ext h.choose_spec.1.2, fun {m} hm hm' => CommRingCat.hom_ext
      (h.choose_spec.2 m.hom ⟨congrArg (·.hom) hm, congrArg (·.hom) hm'⟩)⟩

theorem isPullback_chart (i : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartBaseChange W A i.succ).toRingHom))
      (chart (W⁄A) i) (chart W i) (baseChangeMap W A) := by
  refine IsOpenImmersion.isPullback _ _ _ _ (chart_baseChangeMap W A i) ?_
  ext x
  obtain ⟨K, _, _, p, y, P, rfl, hP⟩ := exists_hasCoord_of_point (W⁄A) x
  let := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := .of_algebraMap_eq fun _ => rfl
  exact (mem_range_chart_iff hP.baseChange y).trans (mem_range_chart_iff hP y).symm

/-- The base change of a Weierstrass curve is the Weierstrass curve with the same coefficients. -/
theorem isPullback_baseChangeMap :
    IsPullback (baseChangeMap W A) (structureMap (W⁄A)) (structureMap W)
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (chartCover W) fun i => ?_
  have h := isPullback_chart W A i
  refine (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_chartBaseChange W A i.succ)).of_iso
    h.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans h.flip.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans ((chart_structureMap (W⁄A) i).symm.trans
      (h.flip.isoPullback_hom_fst_assoc _).symm)
  · exact (Category.comp_id _).trans ((chart_structureMap W i).symm.trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end BaseChange

end FurtherNotions.WeierstrassScheme
