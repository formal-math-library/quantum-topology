/-
The ordered monomials for a braiding of finite Cartan type and the official PBW monomials.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.PositiveParts
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.QuantumGroup.PBW

/-!
# Ordered monomials in root vectors for a braiding of finite Cartan type

The root vectors of a braiding of finite Cartan type at roots of unity are polynomials in letters.
For the braiding of `U_ζ` the values of their ordered monomials at the generators `E i` of `U_ζ` are
the official PBW monomials.  For another braiding this holds on each component, up to non-zero
factors, after a twist of the polynomials that takes the braiding to that of `U_ζ`.

## Main results

* `Published2.Links.CartanTypeMonomial.atE_rootMonomial`
* `Published2.Links.CartanTypeMonomial.exists_atE_twist_rootMonomial`
-/

noncomputable section

open QuantumGroup GarsideBaxter.FiniteGeneration.Pointed

namespace Published2.Links.CartanTypeMonomial

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- Polynomials in letters evaluated at the generators `E i` of `U_ζ`. -/
abbrev atE (C : CartanDatum ι) (ζ : kˣ) : FreeAlgebra k ι →ₐ[k] Uq k ζ (RootDatum.rootLattice C) :=
  FreeAlgebra.lift k (Uq.E k ζ (RootDatum.rootLattice C))

/-- The presented algebra embeds into the specialised form. -/
theorem specHom_injective (P : PositiveDatum k ι) :
    Function.Injective (Uq.specHom (k := k) P.isGoodValue) := by
  choose T hTE hTF hTK using
    Uq.exists_braidEnd P.finite P.one_lt P.odd P.coprime P.primitive P.isolated
  have hnum : ∀ i j, j ≠ i → ∀ t : ℕ, 0 < t → t ≤ (-P.C.cartan i j).toNat →
      (P.ζ ^ P.C.d i) ^ (2 * t) ≠ 1 := fun i j hj t h0 ht => by
    refine Uq.pow_d_two_mul_ne_one P.odd P.coprime P.primitive i h0 ?_
    have h1 := Uq.serreExp_le_of_coprime P.finite P.one_lt P.odd P.coprime (Ne.symm hj)
    have h2 := P.C.cartan_nonpos i j (Ne.symm hj)
    rw [CartanDatum.serreExp] at h1
    omega
  have hbij : Function.Bijective (Uq.specHom (k := k) P.isGoodValue) := by
    apply Uq.specHom_bijective P.finite P.isGoodValue
    all_goals first
      | exact fun i => ⟨T i, hTE i⟩
      | exact fun i => ⟨T i, hTF i⟩
      | exact hnum
      | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ _ _ _ _ => ⟨_, rfl⟩⟩
  exact hbij.1

/-- The polynomials chosen for the root vectors take the official root vectors as values. -/
theorem atE_baseRootVector (P : PositiveDatum k ι) (r : Fin P.w.length) :
    atE P.C P.ζ (P.baseRootVector r) = Uq.posRootVector k P.ζ P.C P.w r := by
  refine specHom_injective P ?_
  have h : (Uq.specHom P.isGoodValue).comp (atE P.C P.ζ) = toSpec P.C P.ζ :=
    FreeAlgebra.hom_ext (funext fun j => by simp [Uq.specHom_E])
  rw [← AlgHom.comp_apply, h, P.toSpec_baseRootVector, Uq.posRootVector, map_rootVectorE]
  simp only [Uq.specHom_E, Uq.specHom_F, Uq.specHom_K]
  rfl

/-- The monomials in these polynomials take the official monomials as values. -/
theorem atE_baseMonomial (P : PositiveDatum k ι) (e : Fin P.w.length → ℕ) :
    atE P.C P.ζ (P.baseMonomial e) = Uq.posPBWMonomial k P.ζ P.C P.w e := by
  rw [PositiveDatum.baseMonomial, map_list_prod, List.map_ofFn, Uq.posPBWMonomial]
  simp only [Function.comp_def, map_pow, atE_baseRootVector]

variable {q : ι → ι → k} (T : CartanTypeDatum q)

/-- **For the braiding of `U_ζ` the ordered monomials in the root vectors are the official PBW
monomials:** their values at the generators `E i` of `U_ζ` are the ordered monomials in the official
root vectors of the same word, with the same exponents. -/
theorem atE_rootMonomial {ζ : kˣ} (hζ : ∀ i, T.ζ i = ζ) (hq : q = baseBraiding T.C ζ)
    (α : Fin T.w.length → ℕ) :
    atE T.C ζ (T.rootMonomial α) = Uq.posPBWMonomial k ζ T.C T.w α := by
  have hr : ∀ r, atE T.C ζ (T.rootVec r) = Uq.posRootVector k ζ T.C T.w r := fun r => by
    set P := T.positiveDatum (T.w.get r) with hP
    have h1 : P.gamma = 1 := by
      funext a b
      have hb : P.q a b = baseBraiding P.C P.ζ a b := by
        simp only [hP, CartanTypeDatum.blockBraiding, hζ, hq, ite_self]
      rw [PositiveDatum.gamma, hb, div_self (baseBraiding_ne_zero a b), ite_self]
      rfl
    have h2 : T.rootVec r = P.baseRootVector r :=
      (congrArg (fun γ => twist γ (P.baseRootVector r)) h1).trans (twist_one_matrix _)
    have h3 := atE_baseRootVector P r
    rwa [← h2, show P.ζ = ζ from hζ _] at h3
  rw [CartanTypeDatum.rootMonomial, map_list_prod, List.map_ofFn, Uq.posPBWMonomial]
  simp only [Function.comp_def, map_pow, hr]

/-- **For any braiding of finite Cartan type the ordered monomials of a component are twists of the
official PBW monomials:** a twist that takes the braiding near the component to that of `U_ζ`, `ζ`
the root of unity of the component, takes each of them to a polynomial whose value at the generators
`E i` of `U_ζ` is a non-zero multiple of the official monomial with the same exponents. -/
theorem exists_atE_twist_rootMonomial (i : ι) :
    ∃ γ : ι → ι → k, (∀ a b, γ a b ≠ 0) ∧
      (∀ a b, component T.C a = component T.C i →
        baseBraiding T.C (T.ζ i) a b * γ a b = q a b * γ b a) ∧
      ∀ α : Fin T.w.length → ℕ,
        (∀ r, component T.C (T.w.get r) ≠ component T.C i → α r = 0) →
          ∃ c : kˣ, atE T.C (T.ζ i) (twist γ (T.rootMonomial α)) =
            (c : k) • Uq.posPBWMonomial k (T.ζ i) T.C T.w α := by
  set P := T.positiveDatum i with hP
  have h0 := P.gamma_ne_zero
  refine ⟨fun a b => (P.gamma a b)⁻¹, fun a b => inv_ne_zero (h0 a b), fun a b ha => ?_,
    fun α hα => ?_⟩
  · have h1 := P.q_mul_gamma a b
    have h2 := h0 a b
    have h3 := h0 b a
    have h4 : P.q a b = q a b := if_pos (Or.inl ha)
    rw [h4] at h1
    field_simp
    linear_combination -h1
  · obtain ⟨c, hc⟩ := P.exists_twist_baseMonomial α
    have h1 : (fun a b => (P.gamma a b)⁻¹) * P.gamma = 1 :=
      funext fun a => funext fun b => inv_mul_cancel₀ (h0 a b)
    have h2 : twist (fun a b => (P.gamma a b)⁻¹) (P.monomial α) =
        ((c⁻¹ : kˣ) : k) • P.baseMonomial α := by
      have h3 := congrArg (twist fun a b => (P.gamma a b)⁻¹) hc
      rw [twist_twist, h1, twist_one_matrix, map_smul] at h3
      rw [h3, smul_smul, Units.inv_mul, one_smul]
    exact ⟨c⁻¹, by rw [T.rootMonomial_eq hα, h2, map_smul, atE_baseMonomial P α]⟩

end Published2.Links.CartanTypeMonomial

end
