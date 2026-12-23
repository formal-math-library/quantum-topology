/-
The values of the Blanchfield pairing as intersection numbers, and the pairing.
-/
import Canon.Lemmas.Knot.Blanchfield.IndexCount
import Canon.Lemmas.Knot.Blanchfield.PairingValue

/-!
# The Blanchfield pairing on classes

In the covering of the linking number, its homology being torsion, `Knot.IsBlanchfieldValue` is
the graph of a pairing.  Any continuous admissible data compute it; it is sesquilinear and Hermitian.

## Main results

* `Knot.isBlanchfieldValue_iff`: continuous data compute the value.
* `Knot.exists_sesquilinear_blanchfieldValue`: the pairing.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology LaurentPolynomial
open scoped Manifold

noncomputable section

namespace Knot

variable {E : Type} [TopologicalSpace E] {t : E ≃ₜ E}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : E → K.complement}
  (hp : IsLinkingNumberCovering K p t) (htor : Module.IsTorsion ℤ[T;T⁻¹] t.homologyModule)
include hp htor

/-- **Any admissible data compute the value.** -/
theorem isBlanchfieldValue_iff {α β : singularChain E 1} {Δ : ℤ[T;T⁻¹]} {c : singularChain E 2}
    {a b : t.homologyModule} (hα : singularChainBoundary E 1 α = 0) (ha : chainClass t α = a)
    (hβ : singularChainBoundary E 1 β = 0) (hb : chainClass t β = b) (h : Avoids t α β)
    (hΔ : Δ ≠ 0) (hc : singularChainBoundary E 2 c = polynomialTranslate t Δ β)
    (q : FractionRing ℤ[T;T⁻¹] ⧸
      LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))) :
    IsBlanchfieldValue hp a b q ↔ q = pairingFraction (equivariantIndex hp.1 α c) Δ := by
  constructor
  · rintro ⟨α', β', Δ', c', hα', ha', hβ', hb', hd, hΔ', hc', hgp, rfl⟩
    rw [(intersectionPolynomial_eq_equivariantIndex hp.1 α' c' hgp).2]
    exact pairingFraction_eq_of_cycleClass_eq hp.1 htor hα' hα hβ' hβ (ha.trans ha'.symm)
      (hb.trans hb'.symm) (Avoids.of_disjoint_image hp.1 hd) h hΔ' hΔ hc' hc
  · rintro rfl
    obtain ⟨Δ', hΔ'⟩ := @htor b
    obtain ⟨α', β', c', hα', ha', hβ', hb', hd, hc', hgp⟩ := exists_generalPosition hp.1 a b hΔ'
    refine ⟨α', β', Δ', c', hα', ha', hβ', hb', hd, nonZeroDivisors.coe_ne_zero Δ', hc', hgp, ?_⟩
    rw [(intersectionPolynomial_eq_equivariantIndex hp.1 α' c' hgp).2]
    exact pairingFraction_eq_of_cycleClass_eq hp.1 htor hα hα' hβ hβ' (ha'.trans ha.symm)
      (hb'.trans hb.symm) h (Avoids.of_disjoint_image hp.1 hd) hΔ (nonZeroDivisors.coe_ne_zero Δ')
      hc hc'

/-- Exactly one value belongs to a pair of classes. -/
theorem existsUnique_isBlanchfieldValue (a b : t.homologyModule) :
    ∃! q, IsBlanchfieldValue hp a b q := by
  obtain ⟨α, -, β, hα, ha, -, -, hβ, hb, h, -⟩ := exists_cycles_add hp.1 a a b htor
  obtain ⟨Δ, c, hΔ, hc⟩ := exists_bound htor hβ
  have key := isBlanchfieldValue_iff hp htor hα ha hβ hb h hΔ hc
  exact ⟨_, (key _).2 rfl, fun q hq => (key q).1 hq⟩

/-- The value is additive in the first class. -/
theorem IsBlanchfieldValue.add {a a' b : t.homologyModule} {q q'}
    (h : IsBlanchfieldValue hp a b q) (h' : IsBlanchfieldValue hp a' b q') :
    IsBlanchfieldValue hp (a + a') b (q + q') := by
  obtain ⟨α, α', β, hα, ha, hα', ha', hβ, hb, d, d'⟩ := exists_cycles_add hp.1 a a' b htor
  obtain ⟨Δ, c, hΔ, hc⟩ := exists_bound htor hβ
  rw [(isBlanchfieldValue_iff hp htor hα ha hβ hb d hΔ hc q).1 h,
    (isBlanchfieldValue_iff hp htor hα' ha' hβ hb d' hΔ hc q').1 h',
    ← pairingFraction_add_left hp.1 hα hα' d d' hc]
  exact (isBlanchfieldValue_iff hp htor (by rw [map_add, hα, hα', add_zero])
    (by rw [chainClass_add hα hα', ha, ha']) hβ hb (d.add_left d') hΔ hc _).2 rfl

/-- The value is linear in the first class. -/
theorem IsBlanchfieldValue.smul {a b : t.homologyModule} {q}
    (h : IsBlanchfieldValue hp a b q) (f : ℤ[T;T⁻¹]) :
    IsBlanchfieldValue hp (f • a) b (f • q) := by
  obtain ⟨α, -, β, hα, ha, -, -, hβ, hb, d, -⟩ := exists_cycles_add hp.1 a a b htor
  obtain ⟨Δ, c, hΔ, hc⟩ := exists_bound htor hβ
  have hadm : IsAdmissible t α c :=
    IsAdmissible.of_cycle hα (by rw [hc]; exact d.polynomialTranslate_right Δ)
  obtain ⟨hfα, hfa⟩ := chainClass_polynomialTranslate (t := t) f hα
  rw [(isBlanchfieldValue_iff hp htor hα ha hβ hb d hΔ hc q).1 h, ← pairingFraction_mul,
    ← (equivariantIndex_polynomialTranslate_left hp.1 hadm f).2]
  exact (isBlanchfieldValue_iff hp htor hfα (by rw [hfa, ha]) hβ hb (d.polynomialTranslate_left f)
    hΔ hc _).2 rfl

/-- The values on a pair and on the exchanged pair are conjugate fractions. -/
theorem IsBlanchfieldValue.exists_conj (a b : t.homologyModule) :
    ∃ P Δ : ℤ[T;T⁻¹], Δ ≠ 0 ∧ IsBlanchfieldValue hp a b (pairingFraction P Δ) ∧
      IsBlanchfieldValue hp b a (pairingFraction (invert P) (invert Δ)) := by
  obtain ⟨α, -, β, hα, ha, -, -, hβ, hb, d, -⟩ := exists_cycles_add hp.1 a a b htor
  obtain ⟨Δ, c, hΔ, hc⟩ := exists_bound htor hβ
  obtain ⟨δ, γ, hδ, hγ⟩ := exists_bound htor hα
  refine ⟨equivariantIndex hp.1 α c, Δ, hΔ,
    (isBlanchfieldValue_iff hp htor hα ha hβ hb d hΔ hc _).2 rfl,
    (isBlanchfieldValue_iff hp htor hβ hb hα ha d.symm hδ hγ _).2
      (pairingFraction_congr ((map_ne_zero_iff _ invert.injective).2 hΔ) hδ ?_)⟩
  have h := congrArg (invert (R := ℤ)) (exists_cross_mul_eq hp.1 hα hβ d hγ hc)
  rw [map_mul, map_mul, involutive_invert, involutive_invert] at h
  rw [involutive_invert]
  linear_combination h

/-- Conjugate values of exchanged pairs. -/
theorem IsBlanchfieldValue.swap {a b : t.homologyModule} {f g : ℤ[T;T⁻¹]} (hg : g ≠ 0)
    (h : IsBlanchfieldValue hp a b (pairingFraction f g)) :
    IsBlanchfieldValue hp b a (pairingFraction (invert f) (invert g)) := by
  obtain ⟨P, Δ, hΔ, hab, hba⟩ := IsBlanchfieldValue.exists_conj hp htor a b
  have e := (existsUnique_isBlanchfieldValue hp htor a b).unique h hab
  have h0 : ∀ {D : ℤ[T;T⁻¹]}, D ≠ 0 →
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) D ≠ 0 := fun hD =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD
  rw [pairingFraction, pairingFraction, Submodule.Quotient.eq] at e
  obtain ⟨L, hL⟩ := e
  have hg' : invert g ≠ 0 := (map_ne_zero_iff _ invert.injective).2 hg
  have hΔ' : invert Δ ≠ 0 := (map_ne_zero_iff _ invert.injective).2 hΔ
  rw [Algebra.linearMap_apply, eq_sub_iff_add_eq, eq_div_iff (h0 hg'), add_mul,
    div_mul_eq_mul_div, add_div', div_eq_iff (h0 hΔ')] at hL
  · simp only [← map_mul, ← map_add] at hL
    have hL' := congrArg (invert (R := ℤ)) (IsFractionRing.injective _ _ hL)
    simp only [map_add, map_mul, involutive_invert _] at hL'
    convert hba using 1
    rw [← pairingFraction_add_mul (P := invert P) hΔ' (invert L)]
    refine pairingFraction_congr hg' hΔ' ?_
    simp only [involutive_invert _]
    linear_combination -hL'
  · exact h0 hΔ'

/-- **The Blanchfield pairing.**  It is conjugate linear in the first, linear in the second
variable and its value on `a`, `b` is the value of `Knot.IsBlanchfieldValue` on `b`, `a`. -/
theorem exists_sesquilinear_blanchfieldValue :
    ∃ Bl : t.homologyModule →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
        (t.homologyModule →ₗ[ℤ[T;T⁻¹]] FractionRing ℤ[T;T⁻¹] ⧸
          LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))),
      ∀ a b q, IsBlanchfieldValue hp b a q ↔ q = Bl a b := by
  choose v hv huniq using fun a b => existsUnique_isBlanchfieldValue hp htor b a
  have hval : ∀ a b q, IsBlanchfieldValue hp b a q → v a b = q :=
    fun a b q hq => (huniq a b q hq).symm
  -- linear in the second variable
  let L : t.homologyModule → (t.homologyModule →ₗ[ℤ[T;T⁻¹]] FractionRing ℤ[T;T⁻¹] ⧸
      LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))) := fun a =>
    { toFun := v a
      map_add' := fun b b' =>
        hval _ _ _ (IsBlanchfieldValue.add hp htor (hv a b) (hv a b'))
      map_smul' := fun f b => hval _ _ _ (IsBlanchfieldValue.smul hp htor (hv a b) f) }
  -- a value as a fraction
  have hfrac : ∀ a b, ∃ f g : ℤ[T;T⁻¹], g ≠ 0 ∧ v a b = pairingFraction f g ∧
      v b a = pairingFraction (invert f) (invert g) := fun a b => by
    obtain ⟨P, Δ, hΔ, h1, h2⟩ := IsBlanchfieldValue.exists_conj hp htor b a
    exact ⟨P, Δ, hΔ, hval _ _ _ h1, hval _ _ _ h2⟩
  have hadd : ∀ a a' b, v (a + a') b = v a b + v a' b := by
    intro a a' b
    obtain ⟨P, g, hg, h1, h2⟩ := hfrac a b
    obtain ⟨P', g', hg', h1', h2'⟩ := hfrac a' b
    have hi : invert g ≠ 0 := (map_ne_zero_iff _ invert.injective).2 hg
    have hi' : invert g' ≠ 0 := (map_ne_zero_iff _ invert.injective).2 hg'
    have e1 : pairingFraction (invert P) (invert g) =
        pairingFraction (invert P * g') (invert g * invert g') :=
      pairingFraction_congr hi (mul_ne_zero hi hi') (by
        simp only [map_mul, involutive_invert _]; ring)
    have e2 : pairingFraction (invert P') (invert g') =
        pairingFraction (invert P' * g) (invert g * invert g') :=
      pairingFraction_congr hi' (mul_ne_zero hi hi') (by
        simp only [map_mul, involutive_invert _]; ring)
    have hs : v b (a + a') =
        pairingFraction (invert P * g' + invert P' * g) (invert g * invert g') := by
      rw [pairingFraction_add, ← e1, ← e2, ← h2, ← h2']
      exact (L b).map_add a a'
    have := IsBlanchfieldValue.swap hp htor (mul_ne_zero hi hi') (hs ▸ hv b (a + a'))
    rw [hval _ _ _ this, h1, h1']
    rw [map_add, map_mul, map_mul, map_mul, involutive_invert _, involutive_invert _,
      involutive_invert _, involutive_invert _, pairingFraction_add]
    congr 1 <;> exact pairingFraction_congr (mul_ne_zero hg hg') (by assumption)
      (by rw [map_mul]; ring)
  have hsmul : ∀ (f : ℤ[T;T⁻¹]) a b, v (f • a) b = invert f • v a b := by
    intro f a b
    obtain ⟨P, g, hg, h1, h2⟩ := hfrac a b
    have hi : invert g ≠ 0 := (map_ne_zero_iff _ invert.injective).2 hg
    have hs : v b (f • a) = pairingFraction (f * invert P) (invert g) := by
      rw [pairingFraction_mul, ← h2]
      exact (L b).map_smul f a
    have := IsBlanchfieldValue.swap hp htor hi (hs ▸ hv b (f • a))
    rw [hval _ _ _ this, h1, ← pairingFraction_mul, map_mul, involutive_invert _,
      involutive_invert _]
  refine ⟨⟨⟨L, fun a a' => LinearMap.ext (hadd a a')⟩, fun f a => LinearMap.ext (hsmul f a)⟩,
    fun a b q => ⟨fun hq => (hval a b q hq).symm, fun hq => hq ▸ hv a b⟩⟩

end Knot
