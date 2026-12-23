/-
The product formula for equivariant Euler classes.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Normalisation

/-!
# Naturality and the product formula for Euler classes

Let `S` be an orbibundle with an equivariant map to another one, over a map of the bases, that
vanishes on the zero section alone.  If the products of the weights agree, then the Euler class of
`S` is the pull-back of that of the other orbibundle.  For two maps to orbibundles that vanish
together on the zero section alone it is the product of the pull-backs.

## Main results

* `GromovWitten.Orbibundle.isPureDegree_coeff_eulerPolynomial`: the degrees of its coefficients.
* `GromovWitten.Orbibundle.map_eulerPolynomial`: naturality.
* `GromovWitten.Orbibundle.eulerPolynomial_of_coordinates`: trivial bundles.
* `GromovWitten.Orbibundle.map_eulerPolynomial_mul`: the product formula.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

variable {B B₁ : Type} [TopologicalSpace B] [TopologicalSpace B₁] [CompactSpace B₁]
  [Nonempty B₁] [T2Space B₁] {D₁ m₁ : ℕ} {chart₁ : B₁ → OrbifoldChart D₁ B₁}
  {w₁ : Fin (m₁ + 1) → ℕ} (E₁ : Orbibundle chart₁ w₁)

/-- The Euler class vanishes on every space with an equivariant map to the non-zero vectors. -/
theorem borelPullback_map_eulerPolynomial {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]
    [ContinuousSMul (Unit → ℂˣ) P] {p : C(P, B)} (hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = p x)
    (f : C(B, B₁)) (g : C(P, E₁.Total)) (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t • g x)
    (h : ∀ x, E₁.proj (g x) = f (p x)) (h0 : ∀ x, g x ∉ range E₁.zero) :
    borelPullback p hp (E₁.eulerPolynomial.map (ComplexCohomology.pullback f).toRingHom) = 0 := by
  let g' : C(P, ↥E₁.nonzero) := ⟨fun x => ⟨g x, h0 x⟩, g.continuous.subtype_mk _⟩
  rw [← pullback_borelPullback (comp_subInclusion_smul (fun t x => E₁.proj_scale (t ()) x)
    E₁.nonzero) hp f g' (fun t x => Subtype.ext (hg t x)) h,
    E₁.borelPullback_nonzero_eq_zero_iff.2 ⟨1, (one_mul _).symm⟩, map_zero]

variable [CompactSpace B] [Nonempty B]

/-- The coefficients of the Euler class are homogeneous. -/
theorem isPureDegree_coeff_eulerPolynomial {D m : ℕ} {chart : B → OrbifoldChart D B}
    {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w) (j : ℕ) :
    IsPureDegree (2 * (m + 1 - j)) (E.eulerPolynomial.coeff j) := by
  refine ⟨E.eulerPolynomial.coeff j (2 * (m + 1 - j)), DFinsupp.ext fun i => ?_⟩
  rcases eq_or_ne i (2 * (m + 1 - j)) with rfl | hi
  · exact (DirectSum.of_eq_same _ _).symm
  · refine Eq.trans ?_ (DirectSum.of_eq_of_ne _ _ _ hi).symm
    by_contra h
    have := add_eq_of_coeff_ne_zero _ h
    omega

variable [T2Space B] {D s : ℕ} {chart : B → OrbifoldChart D B}
  {w : Fin (s + 1) → ℕ} (S : Orbibundle chart w)

/-- **The Euler class is natural.** -/
theorem map_eulerPolynomial {f : C(B, B₁)} {φ : C(S.Total, E₁.Total)}
    (h : ∀ x, E₁.proj (φ x) = f (S.proj x)) (hs : ∀ t x, φ (S.scale t x) = E₁.scale t (φ x))
    (h0 : ∀ x, φ x ∈ range E₁.zero → x ∈ range S.zero) (hm : m₁ = s) (hw : ∏ i, w₁ i = ∏ i, w i) :
    E₁.eulerPolynomial.map (ComplexCohomology.pullback f).toRingHom = S.eulerPolynomial := by
  subst hm
  refine eq_eulerPolynomial (natDegree_map_le.trans E₁.natDegree_eulerPolynomial_le) ?_
    (E₁.borelPullback_map_eulerPolynomial _ f (φ.comp (subInclusion S.nonzero))
      (fun t x => hs (t ()) x.1) (fun x => h x.1) fun x hx => x.2 (h0 x.1 hx))
  rw [coeff_map, E₁.coeff_eulerPolynomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_one]
  exact congrArg (· • 1) (by exact_mod_cast hw)

/-- **The Euler class of a bundle with coordinates on the fibres** is the product of the weights
times a power of the parameter. -/
theorem eulerPolynomial_of_coordinates (ℓ : C(S.Total, Fin (s + 1) → ℂ))
    (hℓ : ∀ t x, ℓ (S.scale t x) = weightScale w t (ℓ x)) (h0 : ∀ x, ℓ x = 0 → x ∈ range S.zero) :
    S.eulerPolynomial = C ((∏ i, (w i : ℂ)) • 1) * X ^ (s + 1) := by
  have h := (pointBundle w S.weight_pos).map_pointMap_eulerPolynomial ()
  rw [show (ComplexCohomology.pullback (pointMap ())).toRingHom = RingHom.id _ from
    congrArg AlgHom.toRingHom (singularCohomologyRingMap_id ..), Polynomial.map_id] at h
  rw [← (pointBundle w S.weight_pos).map_eulerPolynomial S (f := ContinuousMap.const _ ()) (φ := ℓ)
    (fun _ => rfl) hℓ (fun x ⟨_, hx⟩ => h0 x hx.symm) rfl rfl, h, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C]
  simp

variable {B₂ : Type} [TopologicalSpace B₂] [CompactSpace B₂] [Nonempty B₂] [T2Space B₂]
  {D₂ m₂ : ℕ} {chart₂ : B₂ → OrbifoldChart D₂ B₂} {w₂ : Fin (m₂ + 1) → ℕ}
  (E₂ : Orbibundle chart₂ w₂)

/-- **The product formula** for Euler classes. -/
theorem map_eulerPolynomial_mul {f₁ : C(B, B₁)} {f₂ : C(B, B₂)} {φ₁ : C(S.Total, E₁.Total)}
    {φ₂ : C(S.Total, E₂.Total)} (h₁ : ∀ x, E₁.proj (φ₁ x) = f₁ (S.proj x))
    (h₂ : ∀ x, E₂.proj (φ₂ x) = f₂ (S.proj x)) (hs₁ : ∀ t x, φ₁ (S.scale t x) = E₁.scale t (φ₁ x))
    (hs₂ : ∀ t x, φ₂ (S.scale t x) = E₂.scale t (φ₂ x))
    (h0 : ∀ x, φ₁ x ∈ range E₁.zero → φ₂ x ∈ range E₂.zero → x ∈ range S.zero)
    (hm : m₁ + 1 + m₂ = s) (hw : (∏ i, w₁ i) * ∏ i, w₂ i = ∏ i, w i) :
    E₁.eulerPolynomial.map (ComplexCohomology.pullback f₁).toRingHom *
      E₂.eulerPolynomial.map (ComplexCohomology.pullback f₂).toRingHom = S.eulerPolynomial := by
  subst hm
  have hd₁ := (natDegree_map_le (f := (ComplexCohomology.pullback f₁).toRingHom)).trans
    E₁.natDegree_eulerPolynomial_le
  have hd₂ := (natDegree_map_le (f := (ComplexCohomology.pullback f₂).toRingHom)).trans
    E₂.natDegree_eulerPolynomial_le
  refine eq_eulerPolynomial ((natDegree_mul_le.trans (add_le_add hd₁ hd₂)).trans (by omega)) ?_ ?_
  · refine (coeff_mul_add_eq_of_natDegree_le hd₁ hd₂).trans ?_
    rw [coeff_map, coeff_map, E₁.coeff_eulerPolynomial, E₂.coeff_eulerPolynomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_one, smul_mul_smul_comm,
      mul_one]
    exact congrArg (· • 1) (by exact_mod_cast hw)
  let U₁ : SubMulAction (Unit → ℂˣ) ↥S.nonzero :=
    { carrier := {x | φ₁ x.1 ∈ E₁.nonzero}
      smul_mem' := fun t x hx => mem_of_eq_of_mem (s := (E₁.nonzero : Set E₁.Total)) (hs₁ _ x.1)
        (E₁.nonzero.smul_mem t hx) }
  let U₂ : SubMulAction (Unit → ℂˣ) ↥S.nonzero :=
    { carrier := {x | φ₂ x.1 ∈ E₂.nonzero}
      smul_mem' := fun t x hx => mem_of_eq_of_mem (s := (E₂.nonzero : Set E₂.Total)) (hs₂ _ x.1)
        (E₂.nonzero.smul_mem t hx) }
  refine borelPullback_mul_eq_zero (U := U₁) (V := U₂) _
    (E₁.isClosed_range_zero.isOpen_compl.preimage (φ₁.continuous.comp continuous_subtype_val))
    (E₂.isClosed_range_zero.isOpen_compl.preimage (φ₂.continuous.comp continuous_subtype_val))
    (fun x => ?_) ?_ ?_
  · by_contra! h
    exact x.2 (h0 x.1 (not_not.1 h.1) (not_not.1 h.2))
  · exact E₁.borelPullback_map_eulerPolynomial _ f₁
      (φ₁.comp ((subInclusion S.nonzero).comp (subInclusion U₁))) (fun t x => hs₁ (t ()) x.1.1)
      (fun x => h₁ x.1.1) fun x => x.2
  · exact E₂.borelPullback_map_eulerPolynomial _ f₂
      (φ₂.comp ((subInclusion S.nonzero).comp (subInclusion U₂))) (fun t x => hs₂ (t ()) x.1.1)
      (fun x => h₂ x.1.1) fun x => x.2

end GromovWitten.Orbibundle
