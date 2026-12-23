import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Analysis.Complex.Basic

/-!
# Étale charts to the union of two axes

A smooth curve is étale over the affine line near each of its points. The line without a point is
an open part of the union of the two axes of the plane.

## Main definitions

* `FurtherNotions.StableMap.AxesRing`: the functions on the union of the axes.
* `FurtherNotions.StableMap.HasAxesChart`: a point has an étale chart to the union of the axes.

## Main results

* `FurtherNotions.StableMap.hasAxesChart_of_smooth`: the points of a smooth curve have such charts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits MvPolynomial

namespace FurtherNotions.StableMap

/-- The ring of functions on the union of the two axes. -/
abbrev AxesRing : Type := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) ℂ)}

/-- The two coordinates of the union of the axes. -/
def axesCoord (i : Fin 2) : AxesRing := Ideal.Quotient.mk _ (X i)

/-- The product of the two coordinates vanishes on the union of the axes. -/
theorem axesCoord_mul : axesCoord 0 * axesCoord 1 = 0 := by
  rw [axesCoord, axesCoord, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

variable {B : Type} [CommRing B] [Algebra ℂ B]

/-- A point of the union of the axes with values in an algebra: a pair with product zero. -/
def axesPoint (a b : B) (h : a * b = 0) : AxesRing →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ _ (aeval ![a, b]) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    simp [h]

/-- The first coordinate of the point of the axes given by a pair `(a, b)` with product zero is `a`.
-/
@[simp]
theorem axesPoint_zero (a b : B) (h : a * b = 0) : axesPoint a b h (axesCoord 0) = a :=
  (Ideal.Quotient.lift_mk ..).trans (by simp)

/-- The second coordinate of the point of the axes given by a pair `(a, b)` with product zero is
`b`. -/
@[simp]
theorem axesPoint_one (a b : B) (h : a * b = 0) : axesPoint a b h (axesCoord 1) = b :=
  (Ideal.Quotient.lift_mk ..).trans (by simp)

/-- Two maps out of the ring of functions on the union of the axes are equal if they agree on the
two coordinates. -/
theorem axesHom_ext {f g : AxesRing →ₐ[ℂ] B} (h : ∀ i, f (axesCoord i) = g (axesCoord i)) :
    f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

/-- An algebra étale over the affine line by an invertible function is étale over the union of the
axes, by that function on the first axis. -/
theorem etale_axesPoint (g : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] B) (hg : g.toRingHom.Etale)
    (hu : IsUnit (g (X 0))) : (axesPoint (g (X 0)) 0 (mul_zero _)).toRingHom.Etale := by
  let P := MvPolynomial (Fin 1) ℂ
  let L := Localization.Away (X 0 : P)
  let q : AxesRing →ₐ[ℂ] P := axesPoint (X 0) 0 (mul_zero _)
  let s : P →ₐ[ℂ] AxesRing := aeval fun _ => axesCoord 0
  have hs : s (X 0) = axesCoord 0 := aeval_X _ _
  have hq : q (axesCoord 0) = X 0 := axesPoint_zero _ _ _
  have hqs : ∀ p : P, q (s p) = p := fun p => by
    have : q.comp s = AlgHom.id ℂ P :=
      MvPolynomial.algHom_ext fun i => by
        rw [Subsingleton.elim i 0, AlgHom.comp_apply, AlgHom.id_apply, hs, hq]
    exact DFunLike.congr_fun this p
  have hsq : ∀ z, axesCoord 0 * s (q z) = axesCoord 0 * z := fun z => by
    let I : Ideal AxesRing := LinearMap.ker (LinearMap.mulLeft AxesRing (axesCoord 0))
    have : (Ideal.Quotient.mkₐ ℂ I).comp (s.comp q) = Ideal.Quotient.mkₐ ℂ I := by
      refine axesHom_ext (B := AxesRing ⧸ I) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · rw [AlgHom.comp_apply, AlgHom.comp_apply, hq, hs]
      · have : axesCoord 1 ∈ I := axesCoord_mul
        rw [AlgHom.comp_apply, AlgHom.comp_apply, axesPoint_one, map_zero, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.2 this).symm
    have : s (q z) - z ∈ I := Ideal.Quotient.eq.1 (DFunLike.congr_fun this z)
    exact sub_eq_zero.1 ((mul_sub _ _ _).symm.trans this)
  algebraize [q.toRingHom, g.toRingHom, (algebraMap P L).comp q.toRingHom]
  have hL : ∀ z : AxesRing, algebraMap AxesRing L z = algebraMap P L (q z) := fun _ => rfl
  have : IsLocalization.Away (axesCoord 0) L := by
    refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {x y} h => ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [hL, map_pow, map_pow, hq]
      exact (IsLocalization.Away.algebraMap_isUnit (X 0 : P)).pow n
    · obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (X 0 : P)) z
      refine ⟨(s p, ⟨_, n, rfl⟩), ?_⟩
      rw [hL, hL, hqs, map_pow, hq]
      exact h
    · rw [hL, hL] at h
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (X 0 : P)) h
      refine ⟨⟨_, n + 1, rfl⟩, ?_⟩
      have := congrArg (axesCoord 0 * s ·) hn
      simp only [map_mul, map_pow, hs] at this
      change axesCoord 0 ^ (n + 1) * x = axesCoord 0 ^ (n + 1) * y
      linear_combination this - axesCoord 0 ^ n * hsq x + axesCoord 0 ^ n * hsq y
  let f : L →+* B := IsLocalization.Away.lift (X 0 : P) (g := g.toRingHom) hu
  algebraize [f, f.comp (algebraMap AxesRing L)]
  have : IsScalarTower P L B := .of_algebraMap_eq' (IsLocalization.Away.lift_comp ..).symm
  have : Algebra.Etale AxesRing L := .of_isLocalizationAway (axesCoord 0)
  have : Algebra.Etale P L := .of_isLocalizationAway (X 0)
  have : Algebra.Etale L B := .of_restrictScalars P L B
  have h : (axesPoint (g (X 0)) 0 (mul_zero _)).toRingHom = algebraMap AxesRing B := by
    have h1 : axesPoint (g (X 0)) 0 (mul_zero _) = g.comp q :=
      axesHom_ext (Fin.forall_fin_two.2 ⟨by rw [AlgHom.comp_apply, hq, axesPoint_zero],
        by rw [AlgHom.comp_apply, axesPoint_one, axesPoint_one, map_zero]⟩)
    rw [h1]
    refine RingHom.ext fun z => ?_
    exact (IsLocalization.Away.lift_eq (X 0 : P) hu (q z)).symm
  rw [h, RingHom.etale_algebraMap]
  exact .comp AxesRing L B

/-- A point of a scheme over `ℂ` has an étale chart to the union of the two axes. -/
def HasAxesChart {C : Scheme.{0}} (p : C ⟶ Spec (CommRingCat.of ℂ)) (x : C) : Prop :=
  ∃ (U : Scheme.{0}) (i : U ⟶ C) (j : U ⟶ Spec (CommRingCat.of AxesRing)),
    Etale i ∧ Etale j ∧ x ∈ Set.range i ∧
      i ≫ p = j ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ AxesRing))

variable {C : Scheme.{0}} {p : C ⟶ Spec (CommRingCat.of ℂ)}

/-- Charts are inherited along étale maps. -/
theorem HasAxesChart.map {D : Scheme.{0}} (f : D ⟶ C) [Etale f] {y : D}
    (h : HasAxesChart (f ≫ p) y) : HasAxesChart p (f y) := by
  obtain ⟨U, i, j, hi, hj, ⟨u, rfl⟩, hw⟩ := h
  exact ⟨U, i ≫ f, j, inferInstance, hj, ⟨u, by simp⟩, by simpa using hw⟩

/-- Étale charts are restricted along étale maps. -/
theorem exists_chart_comap {D S Y : Scheme.{0}} {p : C ⟶ S} {q : Y ⟶ S} (f : D ⟶ C) [Etale f]
    {y : D} (h : ∃ (U : Scheme.{0}) (i : U ⟶ C) (j : U ⟶ Y),
      Etale i ∧ Etale j ∧ f y ∈ Set.range i ∧ i ≫ p = j ≫ q) :
    ∃ (U : Scheme.{0}) (i : U ⟶ D) (j : U ⟶ Y),
      Etale i ∧ Etale j ∧ y ∈ Set.range i ∧ i ≫ f ≫ p = j ≫ q := by
  obtain ⟨U, i, j, hi, hj, ⟨u, hu⟩, hw⟩ := h
  refine ⟨pullback i f, pullback.snd i f, pullback.fst i f ≫ j, inferInstance, inferInstance,
    ?_, ?_⟩
  · obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback u y hu
    exact ⟨z, hz⟩
  · rw [← pullback.condition_assoc, hw, Category.assoc]

/-- Charts to the union of the axes are restricted along étale maps. -/
theorem HasAxesChart.comap {D : Scheme.{0}} (f : D ⟶ C) [Etale f] {y : D}
    (h : HasAxesChart p (f y)) : HasAxesChart (f ≫ p) y :=
  exists_chart_comap f h

/-- An affine scheme étale over the line has charts to the union of the axes. -/
theorem hasAxesChart_of_etale (g : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] B) (hg : g.toRingHom.Etale)
    (y : Spec (CommRingCat.of B)) :
    HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) y := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, g (X 0) - algebraMap ℂ B a ∉ y.asIdeal := by
    by_contra! h
    refine y.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have := sub_mem (h 0) (h 1)
    simpa using this
  let τ (b : ℂ) : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := aeval fun i => X i + C b
  have hτ (b i) : τ b (X i) = X i + C b := aeval_X _ _
  have hτ' (b : ℂ) : (τ b).comp (τ (-b)) = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply, hτ, map_add, hτ, AlgHom.id_apply, algHom_C, algebraMap_eq, map_neg,
      add_neg_cancel_right]
  have hbij : Function.Bijective (τ (-a)) :=
    Function.bijective_iff_has_inverse.2 ⟨τ a, fun z => DFunLike.congr_fun (hτ' a) z,
      fun z => by simpa using DFunLike.congr_fun (hτ' (-a)) z⟩
  let B' := Localization.Away (g (X 0) - algebraMap ℂ B a)
  let g' : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] B' := (IsScalarTower.toAlgHom ℂ B B').comp (g.comp (τ (-a)))
  have hg' : g' (X 0) = algebraMap B B' (g (X 0) - algebraMap ℂ B a) := by
    refine congrArg (algebraMap B B') ((congrArg g (hτ (-a) 0)).trans ?_)
    rw [map_add, algHom_C, map_neg, sub_eq_add_neg]
  have hB : (algebraMap B B').Etale := RingHom.etale_algebraMap.2 inferInstance
  have hE : g'.toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective hbij) hg) hB
  have hu : IsUnit (g' (X 0)) := hg' ▸ IsLocalization.Away.algebraMap_isUnit _
  refine ⟨Spec (CommRingCat.of B'), Spec.map (CommRingCat.ofHom (algebraMap B B')),
    Spec.map (CommRingCat.ofHom (axesPoint (g' (X 0)) 0 (mul_zero _)).toRingHom),
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 hB,
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (etale_axesPoint g' hE hu), ?_, ?_⟩
  · exact (PrimeSpectrum.localization_away_comap_range B' (g (X 0) - algebraMap ℂ B a)).ge ha
  · rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
    exact ((axesPoint (g' (X 0)) 0 (mul_zero _)).commutes c).symm

/-- **A smooth curve has étale charts to the union of the axes.** -/
theorem hasAxesChart_of_smooth (p : C ⟶ Spec (CommRingCat.of ℂ)) [SmoothOfRelativeDimension 1 p]
    (x : C) : HasAxesChart p x := by
  obtain ⟨R, i, _, y, rfl⟩ := C.exists_Spec_apply_eq x
  refine HasAxesChart.map i ?_
  obtain ⟨f, hf⟩ := Spec.map_surjective (i ≫ p)
  have hs : SmoothOfRelativeDimension 1 (i ≫ p) := by
    have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
      HasRingHomProperty.instIsZariskiLocalAtSource
        (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
    exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{0} 1) ‹_› _
  rw [← hf] at hs ⊢
  obtain ⟨s, hs, h⟩ := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))).1 hs
  obtain ⟨t, ht, hty⟩ : ∃ t ∈ s, t ∉ y.asIdeal := by
    by_contra! hle
    exact y.isPrime.ne_top (top_le_iff.1 (hs.ge.trans (Ideal.span_le.2 hle)))
  obtain ⟨g, hgC, hg⟩ := (h t ht).exists_etale_mvPolynomial
  let := ((algebraMap R (Localization.Away t)).comp f.hom).toAlgebra
  obtain ⟨z, hz⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away t) t).ge hty
  have hE : Etale (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away t)))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance)
  rw [← show Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away t))) z = y from hz]
  refine HasAxesChart.map _ ?_
  rw [← Spec.map_comp]
  exact hasAxesChart_of_etale (B := Localization.Away t)
    { g with commutes' := fun c => DFunLike.congr_fun hgC c } hg z

end FurtherNotions.StableMap
