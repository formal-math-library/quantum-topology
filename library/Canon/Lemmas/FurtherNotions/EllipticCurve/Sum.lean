import Canon.Lemmas.FurtherNotions.EllipticCurve.Integral
import Canon.Lemmas.FurtherNotions.EllipticCurve.AdditionLaw
import Canon.Lemmas.FurtherNotions.EllipticCurve.FieldPoints

/-!
# Addition of morphisms to an elliptic curve

The field-valued points of an elliptic curve in Weierstrass form are the points of Mathlib's group.
We add morphisms from a reduced scheme to an elliptic curve pointwise.

## Main definitions

* `FurtherNotions.WeierstrassScheme.toPoint`: the element of Mathlib's group given by a point.

## Main results

* `FurtherNotions.WeierstrassScheme.exists_hom_add`, `FurtherNotions.WeierstrassScheme.exists_hom_neg`: sums
  and inverses of morphisms.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R] {W : Projective R}

variable (W) in
/-- The projective Weierstrass curve, as a scheme over the spectrum of the ring. -/
abbrev curve : Over (Spec (.of R)) := Over.mk (structureMap W)

section Field

variable {K : Type u} [Field K] [Algebra R K]

theorem HasCoord.ne_zero {p : Spec (.of K) ⟶ scheme W} {P : Fin 3 → K} (h : HasCoord W p P) :
    P ≠ 0 := by
  obtain ⟨i, -, hi, -⟩ := h
  rintro rfl
  exact not_isUnit_zero hi

theorem HasCoord.nonsingular [W.IsElliptic] {p : Spec (.of K) ⟶ scheme W} {P : Fin 3 → K}
    (h : HasCoord W p P) : (W⁄K).Nonsingular P :=
  nonsingular_of_equation _ h.equation h.ne_zero

theorem HasCoord.equiv_iff {p : Spec (.of K) ⟶ scheme W} {P Q : Fin 3 → K} (h : HasCoord W p P) :
    HasCoord W p Q ↔ Q ≈ P := by
  constructor
  · intro h'
    obtain ⟨b, hb, rfl⟩ := h.exists_smul h'
    exact smul_equiv P hb
  · rintro ⟨u, rfl⟩
    exact h.smul u.isUnit

theorem exists_hasCoord_of_nonsingular {P : Fin 3 → K} (hP : (W⁄K).Nonsingular P) :
    ∃ p, HasCoord W p P := by
  have h0 := ne_zero_of_nonsingular hP
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  obtain ⟨i, hi⟩ := exists_isUnit_of_equation hP.1 (j := j) (isUnit_iff_ne_zero.2 hj)
  exact exists_hasCoord hP.1 hi

theorem exists_hasCoord_left (a : specOver R K ⟶ curve W) : ∃ P, HasCoord W a.left P := by
  obtain ⟨-, P, -, hP⟩ := exists_hasCoord_of_isLocalRing (p := a.left) (Over.w a)
  exact ⟨P, hP⟩

variable [W.IsElliptic]

/-- The element of Mathlib's group of points given by a field-valued point of an elliptic curve. -/
def toPoint (a : specOver R K ⟶ curve W) : (W⁄K).Point where
  point := ⟦(exists_hasCoord_left a).choose⟧
  nonsingular := (exists_hasCoord_left a).choose_spec.nonsingular

theorem toPoint_point_eq_iff (a : specOver R K ⟶ curve W) (P : Fin 3 → K) :
    (toPoint a).point = ⟦P⟧ ↔ HasCoord W a.left P :=
  eq_comm.trans (Quotient.eq.trans (exists_hasCoord_left a).choose_spec.equiv_iff.symm)

theorem toPoint_injective : Function.Injective (toPoint (W := W) (K := K)) := by
  intro a b h
  obtain ⟨P, hP⟩ := exists_hasCoord_left a
  ext1
  refine hP.unique ((toPoint_point_eq_iff b P).1 ?_)
  rw [← h]
  exact (toPoint_point_eq_iff a P).2 hP

theorem toPoint_surjective : Function.Surjective (toPoint (W := W) (K := K)) := by
  rintro @⟨⟨P⟩, hP⟩
  obtain ⟨p, hp⟩ := exists_hasCoord_of_nonsingular (W := W) (P := P) hP
  refine ⟨Over.homMk p hp.comp_structureMap, ?_⟩
  ext1
  exact (toPoint_point_eq_iff _ P).2 hp

end Field

section Map

variable {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

/-- The morphism of spectra given by a homomorphism of algebras. -/
def specOverMap (f : B →ₐ[R] C) : specOver R C ⟶ specOver R B :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact f.comp_algebraMap)

@[reassoc]
theorem specOverMap_comp {D : Type u} [CommRing D] [Algebra R D] (f : B →ₐ[R] C) (g : C →ₐ[R] D) :
    specOverMap g ≫ specOverMap f = specOverMap (g.comp f) := by
  ext1
  exact (Spec.map_comp _ _).symm

theorem exists_specOverMap_eq (t : specOver R C ⟶ specOver R B) :
    ∃ f : B →ₐ[R] C, specOverMap f = t := by
  obtain ⟨f, hf⟩ := Spec.map_surjective t.left
  have h : CommRingCat.ofHom (algebraMap R B) ≫ f = CommRingCat.ofHom (algebraMap R C) :=
    Spec.map_injective (by
      rw [Spec.map_comp, hf]
      exact Over.w t)
  refine ⟨⟨f.hom, fun r => congrArg (fun f => f.hom r) h⟩, ?_⟩
  ext1
  exact hf

/-- Over a reduced ring the Weierstrass equation can be checked at field-valued points. -/
theorem equation_of_field [_root_.IsReduced B] {T : Fin 3 → B}
    (h : ∀ (K : Type u) [Field K] [Algebra R K] (φ : B →ₐ[R] K), (W⁄K).Equation (φ ∘ T)) :
    (W⁄B).Equation T := by
  rw [equation_algebra_iff]
  refine IsNilpotent.eq_zero (nilpotent_iff_mem_prime.2 fun p hp => ?_)
  have h := h p.ResidueField (IsScalarTower.toAlgHom R B p.ResidueField)
  rw [equation_algebra_iff] at h
  rw [← Ideal.algebraMap_residueField_eq_zero, ← h]
  simp only [map_sub, map_add, map_mul, map_pow,
    ← IsScalarTower.algebraMap_apply R B p.ResidueField]
  rfl

end Map

/-- A morphism from a reduced scheme to an elliptic curve can be given by its values at field-valued
points, if these values are locally given by homogeneous coordinates. -/
theorem exists_hom_of_coord [W.IsElliptic] {T : Over (Spec (.of R))} [IsReduced T.left]
    (F : ∀ (K : Type u) [Field K] [Algebra R K], (specOver R K ⟶ T) → (W⁄K).Point)
    (h : ∀ x : T.left, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (k : specOver R B ⟶ T)
      (_ : IsOpenImmersion k.left) (y : Spec (.of B)) (S : Fin 3 → B), k.left y = x ∧
        (∃ j, S j ∉ y.asIdeal) ∧ ∀ (K : Type u) [Field K] [Algebra R K] (φ : B →ₐ[R] K),
          ∃ (Q : Fin 3 → K) (c : K), (F K (specOverMap φ ≫ k)).point = ⟦Q⟧ ∧ φ ∘ S = c • Q) :
    ∃ r : T ⟶ curve W, ∀ (K : Type u) [Field K] [Algebra R K] (t : specOver R K ⟶ T),
      toPoint (t ≫ r) = F K t := by
  suffices ∃ r : T ⟶ curve W, ∀ (K : Type u) [Field K] [Algebra R K] (t : specOver R K ⟶ T),
      t ≫ r = (toPoint_surjective (F K t)).choose by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, fun K _ _ t => hr K t ▸ (toPoint_surjective _).choose_spec⟩
  have : IsSeparated (curve W).hom := inferInstanceAs (IsSeparated (structureMap W))
  refine exists_hom_of_field _ fun x => ?_
  obtain ⟨B, _, _, k, hk, y, S, rfl, ⟨j, hj⟩, hS⟩ := h x
  have : IsReduced (Spec (.of B)) := isReduced_of_isOpenImmersion k.left
  have : _root_.IsReduced B := (affine_isReduced_iff (.of B)).1 this
  have := y.isPrime
  have hSe : (W⁄B).Equation S := equation_of_field fun K _ _ φ => by
    obtain ⟨Q, c, hQ, hc⟩ := hS K φ
    have hQn : (W⁄K).NonsingularLift ⟦Q⟧ := hQ ▸ (F K (specOverMap φ ≫ k)).nonsingular
    rw [hc]
    exact equation_smul_algebra hQn.1 c
  obtain ⟨i, hi⟩ := exists_isUnit_of_equation (hSe.baseChange
    (IsScalarTower.toAlgHom R B y.asIdeal.ResidueField)) (j := j)
    (isUnit_iff_ne_zero.2 fun h => hj (Ideal.algebraMap_residueField_eq_zero.1 h))
  let ψ : B →ₐ[R] Localization.Away (S i.succ) := IsScalarTower.toAlgHom R B _
  obtain ⟨r, hr⟩ := exists_hasCoord (hSe.baseChange ψ) (i := i)
    (IsLocalization.Away.algebraMap_isUnit (S i.succ))
  refine ⟨specOver R (Localization.Away (S i.succ)), specOverMap ψ ≫ k,
    Over.homMk r hr.comp_structureMap, ?_, ?_, fun K _ _ t => toPoint_injective ?_⟩
  · exact inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap B (Localization.Away (S i.succ)))) ≫ k.left))
  · obtain ⟨z, hz⟩ : y ∈ Set.range (PrimeSpectrum.comap
        (algebraMap B (Localization.Away (S i.succ)))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ (S i.succ)]
      exact fun h => hi.ne_zero (Ideal.algebraMap_residueField_eq_zero.2 h)
    exact ⟨z, congrArg k.left hz⟩
  · obtain ⟨φ, rfl⟩ := exists_specOverMap_eq t
    refine Eq.trans ?_ (toPoint_surjective _).choose_spec.symm
    obtain ⟨Q, c, hQ, hc⟩ := hS K (φ.comp ψ)
    have hr' := hr.map φ
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hr'.ne_zero (hc.trans (zero_smul _ _))
    have := hr'.smul (inv_ne_zero hc0).isUnit
    rw [show φ ∘ ψ ∘ S = _ from hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    ext1
    rw [specOverMap_comp_assoc, hQ]
    exact (toPoint_point_eq_iff _ _).2 this

/-- Locally two morphisms to a Weierstrass curve are given by homogeneous coordinates. -/
theorem exists_affine_hasCoord {T : Over (Spec (.of R))} (p q : T ⟶ curve W) (x : T.left) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (k : specOver R B ⟶ T)
      (_ : IsOpenImmersion k.left) (y : Spec (.of B)) (P Q : Fin 3 → B), k.left y = x ∧
        HasCoord W (k ≫ p).left P ∧ HasCoord W (k ≫ q).left Q := by
  obtain ⟨i, x₁, hx₁⟩ := exists_chart_eq W (p.left x)
  obtain ⟨j, x₂, hx₂⟩ := exists_chart_eq W (q.left x)
  obtain ⟨B, k, hk, ⟨y, hy⟩, hB⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := p.left ⁻¹ᵁ (chart W i).opensRange ⊓ q.left ⁻¹ᵁ (chart W j).opensRange)
    (x := x) ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (k ≫ T.hom)
  let := φ.hom.toAlgebra
  let k' : specOver R B ⟶ T := Over.homMk k hφ.symm
  obtain ⟨P, -, hP⟩ := exists_hasCoord_of_range_subset (p := (k' ≫ p).left) (Over.w (k' ≫ p))
    (i := i) (by
      rintro _ ⟨z, rfl⟩
      exact (hB ⟨z, rfl⟩).1)
  obtain ⟨Q, -, hQ⟩ := exists_hasCoord_of_range_subset (p := (k' ≫ q).left) (Over.w (k' ≫ q))
    (i := j) (by
      rintro _ ⟨z, rfl⟩
      exact (hB ⟨z, rfl⟩).2)
  exact ⟨B, inferInstance, inferInstance, k', hk, y, P, Q, hy, hP, hQ⟩

section Group

variable [W.IsElliptic] {T : Over (Spec (.of R))}

theorem toPoint_point_specOverMap {B K : Type u} [CommRing B] [Algebra R B] [Field K] [Algebra R K]
    {p : T ⟶ curve W} {k : specOver R B ⟶ T} {P : Fin 3 → B} (h : HasCoord W (k ≫ p).left P)
    (φ : B →ₐ[R] K) : (toPoint ((specOverMap φ ≫ k) ≫ p)).point = ⟦φ ∘ P⟧ :=
  (toPoint_point_eq_iff _ _).2 (h.map φ)

variable [IsReduced T.left]

/-- Two morphisms from a reduced scheme to an elliptic curve can be added. -/
theorem exists_hom_add (p q : T ⟶ curve W) : ∃ r : T ⟶ curve W, ∀ (K : Type u) [Field K]
    [Algebra R K] (t : specOver R K ⟶ T), toPoint (t ≫ r) = toPoint (t ≫ p) + toPoint (t ≫ q) := by
  refine exists_hom_of_coord _ fun x => ?_
  obtain ⟨B, _, _, k, hk, y, P, Q, hy, hP, hQ⟩ := exists_affine_hasCoord p q x
  have := y.isPrime
  let f := IsScalarTower.toAlgHom R B y.asIdeal.ResidueField
  obtain ⟨S, hS0, hS⟩ := exists_sumCoord P Q f (hP.map f).nonsingular (hQ.map f).nonsingular
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hS0
  refine ⟨B, _, _, k, hk, y, S, hy, ⟨j, fun h => hj (Ideal.algebraMap_residueField_eq_zero.2 h)⟩,
    fun K _ _ φ => ?_⟩
  obtain ⟨c, hc⟩ := hS K φ (hP.map φ).nonsingular (hQ.map φ).nonsingular
  refine ⟨_, c, ?_, hc⟩
  rw [Projective.Point.add_point, toPoint_point_specOverMap hP, toPoint_point_specOverMap hQ,
    addMap_eq]

/-- A morphism from a reduced scheme to an elliptic curve has an additive inverse. -/
theorem exists_hom_neg (p : T ⟶ curve W) : ∃ r : T ⟶ curve W, ∀ (K : Type u) [Field K]
    [Algebra R K] (t : specOver R K ⟶ T), toPoint (t ≫ r) = -toPoint (t ≫ p) := by
  refine exists_hom_of_coord _ fun x => ?_
  obtain ⟨B, _, _, k, hk, y, P, -, hy, hP, -⟩ := exists_affine_hasCoord p p x
  have := y.isPrime
  let f := IsScalarTower.toAlgHom R B y.asIdeal.ResidueField
  have hf := ne_zero_of_nonsingular (nonsingular_neg (hP.map f).nonsingular)
  rw [baseChange_neg] at hf
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf
  refine ⟨B, _, _, k, hk, y, (W⁄B).neg P, hy,
    ⟨j, fun h => hj (Ideal.algebraMap_residueField_eq_zero.2 h)⟩, fun K _ _ φ => ?_⟩
  refine ⟨_, 1, ?_, (one_smul _ _).symm⟩
  rw [Projective.Point.neg_point, toPoint_point_specOverMap hP, negMap_eq, ← baseChange_neg]

end Group

end FurtherNotions.WeierstrassScheme
