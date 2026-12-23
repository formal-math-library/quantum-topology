import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.EtaleCoordinate
import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.GenericFibre
import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.IntegralClosure
import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.Sections
import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.SmoothCurve

/-!
# Models of curves

Let `A` be a domain and `K` an algebraically closed field that is algebraic over `A`. Let `E` be a
finite étale algebra over the open part `h ≠ 0` of the line over `A`. We show that the curve `E` has
a good compactification over the line when `A` is replaced by a normal ring `V` between `A` and `K`
in which some nonzero element of `A` is invertible: the integral closure of `V[t]` is smooth over
`V`, and the zeros of `h` on it are disjoint sections.

## Main definitions

* `IsCurveModel B h n`: the integral closure of `V[t]` in `B` is smooth, `B` is its open part
  `h ≠ 0`, and the closed part `h = 0` is the disjoint union of `n` sections.

## Main results

* `exists_isCurveModel`: over all large normal rings the base changes of `E` have this property,
  with the same number `n` of sections.
-/

universe u

open Polynomial TensorProduct

attribute [local instance] Polynomial.algebra

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Let `B` be an algebra over the line `V[t]`. The integral closure `C` of `V[t]` in `B` is a
smooth curve over `V`, which contains `B` as the open part `h ≠ 0`, and the closed part `h = 0` is
the disjoint union of `n` sections. -/
structure IsCurveModel {V : Type*} (B : Type*) [CommRing V] [CommRing B] [Algebra V B]
    [Algebra V[X] B] [IsScalarTower V V[X] B] (h : V[X]) (n : ℕ) : Prop where
  /-- The curve is finite over the line. -/
  finite : Module.Finite V[X] (integralClosure V[X] B)
  /-- The curve is smooth. -/
  smooth : Algebra.Smooth V (integralClosure V[X] B)
  /-- Locally the curve is étale over a line. -/
  exists_etale (P : Ideal (integralClosure V[X] B)) [P.IsPrime] : ∃ g ∉ P,
    ∃ u : Localization.Away g, (aeval u : V[X] →ₐ[V] Localization.Away g).toRingHom.Etale
  /-- The algebra `B` is the open part `h ≠ 0` of the curve. -/
  isLocalization : IsLocalization.Away (algebraMap V[X] (integralClosure V[X] B) h) B
  /-- The closed part `h = 0` of the curve is a disjoint union of sections. -/
  exists_sections : ∃ s : integralClosure V[X] B →ₐ[V] (Fin n → V), Function.Surjective s ∧
    RingHom.ker s = (Ideal.span {algebraMap V[X] (integralClosure V[X] B) h}).radical

/-- A polynomial has finitely many zeros on a finite cover of the line. -/
theorem finite_quotient_span (K C : Type*) [Field K] [CommRing C] [Algebra K[X] C] [Algebra K C]
    [IsScalarTower K K[X] C] [Module.Finite K[X] C] {h : K[X]} (hh : h ≠ 0) :
    Module.Finite K (C ⧸ Ideal.span {algebraMap K[X] C h}) := by
  have : Module.Finite K (K[X] ⧸ Ideal.span {h}) := (AdjoinRoot.powerBasis hh).finite
  rw [← Set.image_singleton, ← Ideal.map_span]
  let D := C ⧸ (Ideal.span {h}).map (algebraMap K[X] C)
  have : IsScalarTower K (K[X] ⧸ Ideal.span {h}) D :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := K[X] ⧸ Ideal.span {h}) (A := D) fun c ↦
      congrArg (Ideal.Quotient.mk _) (IsScalarTower.algebraMap_apply K K[X] C c)
  exact .trans (K[X] ⧸ Ideal.span {h}) D

/-- The closures of the line over the large normal subrings of `K` are smooth, and the zeros of a
polynomial `h` on them are disjoint sections. -/
theorem eventually_smooth_lineClosure (A : Type*) (K Q : Type u) {F : Type u} [CommRing A] [Field K]
    [IsAlgClosed K] [Algebra A K] [Field Q] [Algebra K[X] Q] [IsFractionRing K[X] Q] [CommRing F]
    [Algebra K[X] F] [Algebra Q F] [IsScalarTower K[X] Q F] [Algebra.Etale Q F] [Algebra K F]
    [IsScalarTower K K[X] F] {h : K[X]} (hh : h ≠ 0) : ∃ n : ℕ,
      ∀ᶠ V : Subalgebra A K in largeSubalgebras A K, IsIntegrallyClosed V → IsFractionRing V K →
        Algebra.Smooth V (lineClosure V (algebraMap K[X] F X)) ∧
        ∀ hF : algebraMap K[X] F h ∈ lineClosure V (algebraMap K[X] F X),
          ∃ s : lineClosure V (algebraMap K[X] F X) →ₐ[V] (Fin n → V), Function.Surjective s ∧
            RingHom.ker s = (Ideal.span {(⟨_, hF⟩ : lineClosure V _)}).radical := by
  obtain ⟨_, hsm⟩ := smooth_integralClosure K Q F
  let t : F := algebraMap K[X] F X
  have hline : lineClosure K t = (integralClosure K[X] F).restrictScalars K :=
    lineClosure_algebraMap_X K F
  have : Algebra.Smooth K (lineClosure K t) := by
    rw [hline]
    exact hsm
  have hη (S : Subalgebra K F) (hS : (integralClosure K[X] F).restrictScalars K = S)
      (hF : algebraMap K[X] F h ∈ S) : Module.Finite K (S ⧸ Ideal.span {(⟨_, hF⟩ : S)}) := by
    subst hS
    exact finite_quotient_span K (integralClosure K[X] F) hh
  let η : lineClosure K t := ⟨algebraMap K[X] F h, hline.ge isIntegral_algebraMap⟩
  have : Module.Finite K (lineClosure K t ⧸ Ideal.span {η}) := hη _ hline.symm η.2
  obtain ⟨T, hT, h₁⟩ := exists_adjoin_eq_lineClosure A (K := K) t
  obtain ⟨n, h₂⟩ := exists_sections A t η
  refine ⟨n, ?_⟩
  filter_upwards [h₁, h₂] with V h₁ h₂ hV hVK using ⟨(h₁ hV hVK).2, h₂ hV hVK⟩

section

variable {V : Type u} (Q : Type*) {B : Type u} (F : Type*) [CommRing V] [IsDomain V]
  [IsIntegrallyClosed V] [Field Q] [Algebra V[X] Q] [IsFractionRing V[X] Q] [CommRing B]
  [Algebra V[X] B] [Algebra.Etale V[X] B] [Algebra V B] [IsScalarTower V V[X] B] [CommRing F]
  [Algebra V[X] F] [Algebra Q F] [IsScalarTower V[X] Q F] [Algebra B F] [IsScalarTower V[X] B F]
  [Algebra V F] [IsScalarTower V V[X] F] [Algebra.IsPushout V[X] Q B F]

variable (V B) in
include Q in
/-- The closure of the line in an étale algebra is its closure in the generic fibre. -/
theorem exists_algEquiv_lineClosure : ∃ e : integralClosure V[X] B ≃ₐ[V]
    lineClosure V (algebraMap V[X] F X), ∀ x, (e x : F) = algebraMap B F x := by
  have := isIntegrallyClosedIn_of_isPushout V[X] Q B F
  have : IsScalarTower V B F := .of_algebraMap_eq fun v ↦ by
    rw [IsScalarTower.algebraMap_apply V V[X] F, IsScalarTower.algebraMap_apply V[X] B F,
      ← IsScalarTower.algebraMap_apply V V[X] B]
  have h := map_lineClosure (V := V) F (algebraMap V[X] B X)
  rw [lineClosure_algebraMap_X, ← IsScalarTower.algebraMap_apply] at h
  exact ⟨(((integralClosure V[X] B).restrictScalars V).equivMapOfInjective
    (IsScalarTower.toAlgHom V B F) (IsIntegralClosure.algebraMap_injective B B F)).trans
      (Subalgebra.equivOfEq _ _ h), fun x ↦ rfl⟩

include Q F in
/-- If the closure of the line is smooth and étale over the line at the points of `B`, it has étale
coordinates everywhere. -/
theorem exists_etale_aeval_integralClosure [Algebra.Smooth V (integralClosure V[X] B)]
    [Algebra.FormallyEtale (integralClosure V[X] B) B] (P : Ideal (integralClosure V[X] B))
    [P.IsPrime] : ∃ g ∉ P, ∃ u : Localization.Away g,
      (aeval u : V[X] →ₐ[V] Localization.Away g).toRingHom.Etale := by
  have := isIntegrallyClosedIn_of_isPushout V[X] Q B F
  have := formallyEtale_of_isPushout V[X] Q B F
  have : Algebra.FormallyEtale (integralClosure V[X] B) F := .comp _ B F
  have : Algebra.FormallyEtale V[X] F := .comp V[X] B F
  have : FaithfulSMul (integralClosure V[X] B) F := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((IsIntegralClosure.algebraMap_injective B B F).comp Subtype.val_injective)
  have : IsScalarTower V (integralClosure V[X] B) F := .of_algebraMap_eq fun v ↦ by
    rw [IsScalarTower.algebraMap_apply V V[X] F, IsScalarTower.algebraMap_apply V[X] B F,
      ← IsScalarTower.algebraMap_apply V V[X] B]
    rfl
  exact exists_etale_aeval F P

include Q in
/-- The properties of a model of a curve can be checked in the generic fibre. -/
theorem isCurveModel_of_lineClosure {n : ℕ} {h : V[X]}
    (hB : IsLocalization.Away (algebraMap V[X] (integralClosure V[X] B) h) B)
    (hsm : Algebra.Smooth V (lineClosure V (algebraMap V[X] F X)))
    (hs : ∀ hF : algebraMap V[X] F h ∈ lineClosure V (algebraMap V[X] F X),
      ∃ s : lineClosure V (algebraMap V[X] F X) →ₐ[V] (Fin n → V), Function.Surjective s ∧
        RingHom.ker s = (Ideal.span {(⟨_, hF⟩ : lineClosure V _)}).radical) :
    IsCurveModel B h n := by
  obtain ⟨e, he⟩ := exists_algEquiv_lineClosure V Q B F
  have : Algebra.Smooth V (integralClosure V[X] B) := .of_equiv e.symm
  have : Algebra.FiniteType V[X] (integralClosure V[X] B) := .of_restrictScalars_finiteType V _ _
  have : Algebra.FormallyEtale (integralClosure V[X] B) B := .of_isLocalization
    (Submonoid.powers (algebraMap V[X] (integralClosure V[X] B) h))
  refine ⟨Algebra.IsIntegral.finite, inferInstance, fun P _ ↦
    exists_etale_aeval_integralClosure Q F P, hB, ?_⟩
  have heh : (e (algebraMap V[X] _ h) : F) = algebraMap V[X] F h := by
    rw [he, IsScalarTower.algebraMap_apply V[X] B F]
    rfl
  have hF : algebraMap V[X] F h ∈ lineClosure V (algebraMap V[X] F X) :=
    heh ▸ (e (algebraMap V[X] _ h)).2
  have hη : (⟨_, hF⟩ : lineClosure V (algebraMap V[X] F X)) = e (algebraMap V[X] _ h) :=
    Subtype.ext heh.symm
  obtain ⟨s, hs, hk⟩ := hs hF
  refine ⟨s.comp e, hs.comp e.surjective, Ideal.ext fun x ↦ ?_⟩
  have hx : x ∈ RingHom.ker (s.comp (e : _ →ₐ[V] _)) ↔ e x ∈ RingHom.ker s := Iff.rfl
  rw [hx, hk, hη, Ideal.mem_radical_iff, Ideal.mem_radical_iff]
  refine exists_congr fun m ↦ ?_
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← map_pow, map_dvd_iff e]

end

/-- The theorem `exists_isCurveModel` with a given generic fibre `F`, over the field `Q` of rational
functions. -/
theorem exists_isCurveModel_aux {A K : Type u} (Q F : Type u) {R E : Type u} [CommRing A]
    [IsDomain A] [Field K] [IsAlgClosed K] [Algebra A K] [FaithfulSMul A K]
    [Algebra.IsAlgebraic A K] [Field Q] [Algebra K[X] Q] [IsFractionRing K[X] Q] [Algebra A[X] Q]
    [IsScalarTower A[X] K[X] Q] {h : A[X]} (hh : h ≠ 0) [CommRing R] [Algebra A[X] R]
    [IsLocalization.Away h R] [CommRing E] [Algebra R E] [Algebra.Etale R E] [Module.Finite R E]
    [Algebra A[X] E] [IsScalarTower A[X] R E] [CommRing F] [Algebra Q F] [Algebra E F]
    [Algebra A[X] F] [IsScalarTower A[X] Q F] [IsScalarTower A[X] E F]
    [Algebra.IsPushout A[X] Q E F] [Algebra K[X] F] [IsScalarTower K[X] Q F] [Algebra K F]
    [IsScalarTower K K[X] F] :
    ∃ a : A, a ≠ 0 ∧ ∃ n : ℕ, ∀ V : Subalgebra A K, (algebraMap A K a)⁻¹ ∈ V →
      IsIntegrallyClosedIn V K → ∀ (B : Type u) [CommRing B] [Algebra V B] [Algebra V[X] B]
      [IsScalarTower V V[X] B] [Algebra A[X] B] [Algebra E B] [IsScalarTower A[X] V[X] B]
      [IsScalarTower A[X] E B] [Algebra.IsPushout A[X] V[X] E B],
      IsCurveModel B (h.map (algebraMap A V)) n := by
  have : Algebra.Etale A[X] R := .of_isLocalizationAway h
  have : Algebra.Etale A[X] E := .comp A[X] R E
  have : Algebra.Etale Q F := etale_of_isPushout A[X] Q E F
  have hinj := FaithfulSMul.algebraMap_injective A K
  have hh' : h.map (algebraMap A K) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hh
  obtain ⟨n, hn⟩ := eventually_smooth_lineClosure A K Q (F := F) hh'
  obtain ⟨a, ha, H⟩ := exists_of_eventually hn
  refine ⟨a, ha, n, fun V hV hVK B ↦ ?_⟩
  intros
  have : Algebra.IsAlgebraic V K := .extendScalars (R := A) fun x y h ↦
    hinj (congrArg Subtype.val h)
  have : IsFractionRing V K := IsIntegralClosure.isFractionRing_of_algebraic V V
    fun x hx ↦ Subtype.ext hx
  have : IsIntegrallyClosed V := (isIntegrallyClosed_iff_isIntegrallyClosedIn K).2 hVK
  let : Algebra V[X] Q := Algebra.compHom Q (algebraMap V[X] K[X])
  have : IsScalarTower V[X] K[X] Q := .of_algebraMap_eq' rfl
  have : IsFractionRing V[X] Q := isFractionRing_polynomial V K Q
  let : Algebra V[X] F := Algebra.compHom F (algebraMap V[X] Q)
  have : IsScalarTower V[X] Q F := .of_algebraMap_eq' rfl
  have : IsScalarTower A[X] V[X] Q := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply V[X] K[X] Q, ← IsScalarTower.algebraMap_apply A[X] V[X] K[X],
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨_, _, _⟩ := exists_isPushout_of_isPushout (S := A[X]) (S' := V[X]) (Q := Q) (E := E)
    (B := B) (F := F)
  have : Algebra.Etale V[X] B := etale_of_isPushout A[X] V[X] E B
  have hVF (p : V[X]) : algebraMap V[X] F p = algebraMap K[X] F (p.map (algebraMap V K)) := by
    rw [IsScalarTower.algebraMap_apply K[X] Q F]
    rfl
  have : IsScalarTower V V[X] F := .of_algebraMap_eq fun x ↦ by
    rw [hVF, algebraMap_eq, map_C, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X] F]
    rfl
  have hX : algebraMap V[X] F X = algebraMap K[X] F X := by rw [hVF, map_X]
  have hhF : algebraMap V[X] F (h.map (algebraMap A V)) =
      algebraMap K[X] F (h.map (algebraMap A K)) := by
    rw [hVF, Polynomial.map_map]
    rfl
  have hloc : IsLocalization.Away
      (algebraMap V[X] (integralClosure V[X] B) (h.map (algebraMap A V))) B := by
    refine isLocalization_away_integralClosure ?_ fun b ↦ ?_
    · change IsUnit (algebraMap V[X] B (algebraMap A[X] V[X] h))
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A[X] E B,
        IsScalarTower.algebraMap_apply A[X] R E]
      exact ((IsLocalization.Away.algebraMap_isUnit h).map _).map _
    · obtain ⟨m, hm⟩ := exists_isIntegral_pow_smul (S' := V[X]) (E := E) R h b
      rw [← algebraMap_smul V[X], map_pow] at hm
      exact ⟨m, hm⟩
  obtain ⟨hsm, hs⟩ := H V hV hVK inferInstance inferInstance
  rw [← hX] at hsm hs
  exact isCurveModel_of_lineClosure Q F hloc hsm (by rwa [hhF])

/-- Let `E` be a finite étale algebra over the open part `h ≠ 0` of the line over a domain `A`, and
let `K` be an algebraically closed field that is algebraic over `A`. There are a nonzero `a` in `A`
and a number `n` such that over every normal ring `V` between `A[1/a]` and `K` the integral closure
of `V[t]` in the base change `B` of `E` is a smooth curve, and the zeros of `h` on it are `n`
disjoint sections. -/
theorem exists_isCurveModel {A K : Type u} (R : Type u) {E : Type u} [CommRing A] [IsDomain A]
    [Field K] [IsAlgClosed K] [Algebra A K] [FaithfulSMul A K] [Algebra.IsAlgebraic A K]
    {h : A[X]} (hh : h ≠ 0) [CommRing R] [Algebra A[X] R] [IsLocalization.Away h R] [CommRing E]
    [Algebra R E] [Algebra.Etale R E] [Module.Finite R E] [Algebra A[X] E]
    [IsScalarTower A[X] R E] :
    ∃ a : A, a ≠ 0 ∧ ∃ n : ℕ, ∀ V : Subalgebra A K, (algebraMap A K a)⁻¹ ∈ V →
      IsIntegrallyClosedIn V K → ∀ (B : Type u) [CommRing B] [Algebra V B] [Algebra V[X] B]
      [IsScalarTower V V[X] B] [Algebra A[X] B] [Algebra E B] [IsScalarTower A[X] V[X] B]
      [IsScalarTower A[X] E B] [Algebra.IsPushout A[X] V[X] E B],
      IsCurveModel B (h.map (algebraMap A V)) n := by
  let Q := FractionRing K[X]
  let F := Q ⊗[A[X]] E
  let : Algebra E F := Algebra.TensorProduct.rightAlgebra
  exact exists_isCurveModel_aux (R := R) Q F hh

end ComparisonTheorems.GeometricCanonicalBasis
