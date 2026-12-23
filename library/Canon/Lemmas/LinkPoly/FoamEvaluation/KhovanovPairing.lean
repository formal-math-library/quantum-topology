/-
The pairing of gl₃ foams at zero as Khovanov's pairing.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImageStack
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImageValue
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovRank
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceAtZero

/-!
# The pairing of `gl₃` foams at zero

A `gl₃` foam is, up to signs, a combination of foams of Khovanov with dots on the same facets: the
decorations are a polynomial in the dots.  The pairing of `gl₃` foams at zero becomes Khovanov's
pairing of these combinations.

## Main definitions

* `GlFoam.FoamBetween.IsExpansion`: a combination of foams of Khovanov stands for a `gl₃` foam.
* `GlFoam.FoamBetween.expansionMap`: such combinations.

## Main results

* `GlFoam.FoamBetween.IsExpansion.pairing_eq`, `GlFoam.FoamBetween.pairing_expansionMap`: the
  pairing.
* `GlFoam.FoamBetween.IsExpansion.stack`: foams without decorations can be stacked on a combination.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open Triangulation LinkPoly.FoamEvaluation MvPolynomial

/-- The linear map on polynomials in dots with given values on the monomials. -/
noncomputable abbrev dotForm {M : Type*} [AddCommGroup M] {T : ℕ} (φ : (Fin T → ℕ) → M) :
    MvPolynomial (Fin T) ℤ →ₗ[ℤ] M :=
  (basisMonomials (Fin T) ℤ).constr ℤ fun m => φ m

theorem dotForm_monomial {M : Type*} [AddCommGroup M] {T : ℕ} (φ : (Fin T → ℕ) → M)
    (m : Fin T →₀ ℕ) (a : ℤ) : dotForm φ (monomial m a) = a • φ m := by
  have h := (basisMonomials (Fin T) ℤ).constr_basis ℤ (fun m => φ m) m
  rw [coe_basisMonomials] at h
  rw [← mul_one a, ← smul_eq_mul, ← smul_monomial, map_smul, dotForm, h, smul_eq_mul, mul_one]

/-- The empty web without thicknesses. -/
theorem PlaneWeb.thinWeb_empty (h : PlaneWeb.empty.IsGl 2) :
    PlaneWeb.empty.thinWeb h = KhovanovFoam.Web.empty := by
  unfold PlaneWeb.thinWeb KhovanovFoam.Web.empty
  congr 1
  · funext e; exact e.elim0
  · funext e; exact e.elim0

namespace DecoratedFoam

variable {α : Type} [DecidableEq α] (F : DecoratedFoam α) {T : ℕ}
  (e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0})

/-- A polynomial in dots on the thin triangles, with symmetric coefficients, that gives the
decorations of a foam in every colouring. -/
def IsDotted (P : MvPolynomial (Fin T) (SymPoly 3 ℤ)) : Prop :=
  ∀ c : Colouring 3 F.toFoam, F.numerator c = aeval (fun t => X (c.thinColour (e t))) P

/-- The sign of a foam with dots: the parity of the Euler characteristic of its facets of thickness
three and the number of dots. -/
noncomputable def dotSign (m : Fin T → ℕ) : ℤˣ :=
  (eulerChar F.vertex (Colouring.fullPart (F := F.toFoam)) + ∑ t, m t).negOnePow

variable {F e}

/-- **The constant term of a closed foam** from its decorations as a polynomial in dots. -/
theorem evalZero_polynomialValue {F : DecoratedFoam ((ℝ × ℝ) × ℝ)}
    {e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0}} (he : F.toFoam.IsEmbedded id)
    (hF : F.toFoam.IsClosed) (h3 : ∀ f, F.thickness f ≤ 3)
    (h : KhovanovFoam.IsComplex (F.toFoam.thinVertex e)) {P : MvPolynomial (Fin T) (SymPoly 3 ℤ)}
    (hP : F.IsDotted e P) : evalZero 3 ℤ (F.polynomialValue 3 ℤ) =
      dotForm (fun m => F.dotSign m * KhovanovFoam.value (F.toFoam.thinVertex e) m)
        (map (evalZero 3 ℤ) P) := by
  choose p hp hp0 using fun m => Foam.exists_constantCoeff_eq he hF h3 h m
  have hq : algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
      (∑ m ∈ P.support, (coeff m P).1 * p m) = F.evaluation 3 := by
    rw [map_sum, evaluation]
    simp only [map_mul, hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [colourValue, hP c, aeval_def, eval₂_eq', map_sum, div_eq_mul_inv, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_prod]
    simp only [map_pow, div_eq_mul_inv]
    exact (mul_left_comm _ _ _).trans (congrArg _ (mul_assoc _ _ _).symm)
  have hv : (F.integralValue 3).1 = ∑ m ∈ P.support, (coeff m P).1 * p m :=
    IsFractionRing.injective _ _ ((F.algebraMap_integralValue 3 hF).trans hq.symm)
  have h0 : evalZero 3 ℤ (F.polynomialValue 3 ℤ) = constantCoeff (F.integralValue 3).1 := by
    show constantCoeff (map (Int.castRingHom ℤ) (F.integralValue 3).1) = _
    rw [constantCoeff_map]
    exact Int.cast_id
  rw [h0, hv, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, dotForm_monomial, map_mul, hp0]
  rfl

end DecoratedFoam

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {W₀ W₁ W₂ : KhovanovFoam.Web}

/-- A combination of foams of Khovanov that stands for a `gl₃` foam: its members have the thin
triangles of the foam, with dots, signs and constant coefficients of a polynomial in these dots that
gives the decorations. -/
def IsExpansion (F : FoamBetween Γ₀ Γ₁) (u : KhovanovFoam.Foam W₀ W₁ →₀ ℤ) : Prop :=
  (∀ f, F.thickness f ≤ 3) ∧ ∃ (T : ℕ) (e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0})
    (hc : KhovanovFoam.IsComplex (F.toFoam.thinVertex e))
    (hb : KhovanovFoam.IsBetween (F.toFoam.thinVertex e) W₀ W₁)
    (P : MvPolynomial (Fin T) (SymPoly 3 ℤ)), F.toDecoratedFoam.IsDotted e P ∧
      u = dotForm (fun m => Finsupp.single ⟨T, F.toFoam.thinVertex e, m, hc, hb⟩
        (F.toDecoratedFoam.dotSign m : ℤ)) (map (evalZero 3 ℤ) P)

/-- A foam that is part of a coloured closed foam has an expansion. -/
theorem IsThinLocal.exists_isExpansion {F : FoamBetween Γ₀ Γ₁} (h : F.IsThinLocal)
    (h3 : ∀ f, F.thickness f ≤ 3) (h₀ : Γ₀.IsGl 2) (h₁ : Γ₁.IsGl 2) (e₀ : Γ₀.thinWeb h₀ = W₀)
    (e₁ : Γ₁.thinWeb h₁ = W₁) : ∃ u : KhovanovFoam.Foam W₀ W₁ →₀ ℤ, F.IsExpansion u := by
  subst e₀ e₁
  obtain ⟨P, hP⟩ := F.exists_dots h3
  have e := Fintype.equivFin {t // F.toFoam.thinSign t ≠ 0}
  refine ⟨_, h3, _, e.symm, h.isComplex _ h3, isBetween_thin _ h3 h₀ h₁, rename e P, fun c => ?_,
    rfl⟩
  rw [hP, aeval_rename]
  congr 2
  funext t
  simp

/-- Exponents on the two parts of a sum. -/
theorem coe_mapDomain_add_mapDomain {T T' : ℕ} (m : Fin T →₀ ℕ) (n : Fin T' →₀ ℕ) :
    ⇑(m.mapDomain (Fin.castAdd T') + n.mapDomain (Fin.natAdd T)) = Fin.append m n := by
  funext t
  rw [Finsupp.add_apply]
  induction t using Fin.addCases with
  | left t =>
    rw [Fin.append_left, Finsupp.mapDomain_apply (Fin.castAdd_injective _ _),
      Finsupp.mapDomain_of_notMem_range, add_zero]
    rintro ⟨u, hu⟩
    have := congrArg Fin.val hu
    have := t.isLt
    simp at *
    omega
  | right t =>
    rw [Fin.append_right, Finsupp.mapDomain_apply (Fin.natAdd_injective _ _),
      Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨u, hu⟩
    have := congrArg Fin.val hu
    have := u.isLt
    simp at *
    omega

theorem dotSign_stack (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂) (h : Γ₁.IsGl 2) {T T' : ℕ}
    (m : Fin T → ℕ) (m' : Fin T' → ℕ) : (F.stack G).toDecoratedFoam.dotSign (Fin.append m m') =
      F.toDecoratedFoam.dotSign m * G.toDecoratedFoam.dotSign m' := by
  rw [DecoratedFoam.dotSign, DecoratedFoam.dotSign, DecoratedFoam.dotSign, ← Int.negOnePow_add,
    F.eulerChar_fullPart_stack G h, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  push_cast
  congr 1
  ring

/-- **The pairing of foams that stand for `gl₃` foams** is the value at zero of the composite. -/
theorem IsExpansion.pairing_eq {Γ : PlaneWeb} (h : Γ.IsGl 2) {F : FoamBetween PlaneWeb.empty Γ}
    {G : FoamBetween Γ PlaneWeb.empty} {u : KhovanovFoam.Foam KhovanovFoam.Web.empty W₁ →₀ ℤ}
    {v : KhovanovFoam.Foam W₁ KhovanovFoam.Web.empty →₀ ℤ} (hu : F.IsExpansion u)
    (hv : G.IsExpansion v) : KhovanovFoam.pairing W₁ u v =
      evalZero 3 ℤ ((F.stack G).toDecoratedFoam.polynomialValue 3 ℤ) := by
  obtain ⟨hF3, T, e, hc, hb, P, hP, rfl⟩ := hu
  obtain ⟨hG3, T', e', hc', hb', Q, hQ, rfl⟩ := hv
  have hst : KhovanovFoam.IsComplex ((F.stack G).toFoam.thinVertex (F.stackThin G e e')) := by
    rw [thinVertex_stackThin]
    exact (KhovanovFoam.Foam.stack ⟨T, _, 0, hc, hb⟩ ⟨T', _, 0, hc', hb'⟩).isComplex
  rw [DecoratedFoam.evalZero_polynomialValue (F.stack G).embedded (isClosed_stack F G)
    (thickness_stack_le F G hF3 hG3) hst (numerator_stack_eq_aeval e e' hP hQ), map_mul,
    map_rename, map_rename]
  have key : ∀ (p : MvPolynomial (Fin T) ℤ) (q : MvPolynomial (Fin T') ℤ),
      KhovanovFoam.pairing W₁
          (dotForm (fun m => Finsupp.single ⟨T, F.toFoam.thinVertex e, m, hc, hb⟩
            (F.toDecoratedFoam.dotSign m : ℤ)) p)
          (dotForm (fun m => Finsupp.single ⟨T', G.toFoam.thinVertex e', m, hc', hb'⟩
            (G.toDecoratedFoam.dotSign m : ℤ)) q) =
        dotForm (fun m => (F.stack G).toDecoratedFoam.dotSign m *
            KhovanovFoam.value ((F.stack G).toFoam.thinVertex (F.stackThin G e e')) m)
          (rename (Fin.castAdd T') p * rename (Fin.natAdd T) q) := by
    intro p q
    induction p using MvPolynomial.induction_on' with
    | add p p' hp hp' =>
      rw [map_add, map_add, LinearMap.add_apply, hp, hp', map_add, add_mul, map_add]
    | monomial m a =>
      induction q using MvPolynomial.induction_on' with
      | add q q' hq hq' => rw [map_add, map_add, hq, hq', map_add, mul_add, map_add]
      | monomial n b =>
        rw [dotForm_monomial, dotForm_monomial, rename_monomial, rename_monomial, monomial_mul,
          dotForm_monomial, coe_mapDomain_add_mapDomain, dotSign_stack F G h, thinVertex_stackThin]
        have hv : KhovanovFoam.pairing W₁
            (Finsupp.single ⟨T, F.toFoam.thinVertex e, m, hc, hb⟩ 1)
            (Finsupp.single ⟨T', G.toFoam.thinVertex e', n, hc', hb'⟩ 1) =
              KhovanovFoam.value (Fin.append (fun t k => lowerHalf (F.toFoam.thinVertex e t k))
                fun t k => upperHalf (G.toFoam.thinVertex e' t k)) (Fin.append m n) :=
          KhovanovFoam.pairing_single _ _
        rw [← hv, ← Finsupp.smul_single_one _ (F.toDecoratedFoam.dotSign m : ℤ),
          ← Finsupp.smul_single_one _ (G.toDecoratedFoam.dotSign n : ℤ)]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        push_cast
        ring
  exact key _ _

/-- A foam without decorations and without facets of thickness three can be stacked on every member
of an expansion. -/
theorem IsExpansion.stack (h₁ : Γ₁.IsGl 2) (h₂ : Γ₂.IsGl 2) {F : FoamBetween Γ₀ Γ₁}
    {S : FoamBetween Γ₁ Γ₂} (hS : S.IsThinLocal) (h2 : ∀ f, S.thickness f ≤ 2)
    (hn : ∀ c : Colouring 3 S.toFoam, S.numerator c = 1)
    {u : KhovanovFoam.Foam W₀ (Γ₁.thinWeb h₁) →₀ ℤ} (hu : F.IsExpansion u) :
    (F.stack S).IsExpansion (Finsupp.lmapDomain ℤ ℤ (fun U => U.stack
      (S.thinFoam hS (fun f => (h2 f).trans (by norm_num)) h₁ h₂ 0)) u) := by
  obtain ⟨h3, T, e, hc, hb, P, hP, rfl⟩ := hu
  set V := S.thinFoam hS (fun f => (h2 f).trans (by norm_num)) h₁ h₂ 0 with hV
  have hst := F.thinVertex_stackThin S e (Fintype.equivFin {t // S.toFoam.thinSign t ≠ 0}).symm
  have hc' : KhovanovFoam.IsComplex ((F.stack S).toFoam.thinVertex (F.stackThin S e
      (Fintype.equivFin {t // S.toFoam.thinSign t ≠ 0}).symm)) := by
    rw [hst]
    exact (KhovanovFoam.Foam.stack ⟨T, _, 0, hc, hb⟩ V).isComplex
  have hb' : KhovanovFoam.IsBetween ((F.stack S).toFoam.thinVertex (F.stackThin S e
      (Fintype.equivFin {t // S.toFoam.thinSign t ≠ 0}).symm)) W₀ (Γ₂.thinWeb h₂) := by
    rw [hst]
    exact (KhovanovFoam.Foam.stack ⟨T, _, 0, hc, hb⟩ V).isBetween
  refine ⟨thickness_stack_le F S h3 fun f => (h2 f).trans (by norm_num), _,
    F.stackThin S e (Fintype.equivFin _).symm, hc', hb', rename (Fin.castAdd _) P, fun c => ?_, ?_⟩
  · rw [numerator_stack_eq_aeval e _ hP (Q := 1) (fun c => by rw [hn, map_one]), map_one, mul_one]
  · have h0 : S.toDecoratedFoam.dotSign (0 : Fin V.numTriangles → ℕ) = 1 := by
      have : Colouring.fullPart (F := S.toFoam) = ∅ :=
        Finset.filter_false_of_mem fun t _ ht => by have := h2 (S.toFoam.facet t); omega
      simp [DecoratedFoam.dotSign, this, eulerChar]
    have hst' : ∀ m : Fin T →₀ ℕ, KhovanovFoam.Foam.stack ⟨T, _, m, hc, hb⟩ V =
        ⟨_, _, (m.mapDomain (Fin.castAdd V.numTriangles) : Fin (T + V.numTriangles) →₀ ℕ), hc',
          hb'⟩ := by
      intro m
      have hext : ∀ {n} {v v' : Fin n → Fin 3 → (ℝ × ℝ) × ℝ} (_ : v = v') {d d' : Fin n → ℕ}
          (_ : d = d') hc hb hc' hb', (⟨n, v, d, hc, hb⟩ : KhovanovFoam.Foam W₀ (Γ₂.thinWeb h₂)) =
            ⟨n, v', d', hc', hb'⟩ := by
        rintro n v _ rfl d _ rfl _ _ _ _
        rfl
      refine hext hst.symm ?_ _ _ _ _
      have := coe_mapDomain_add_mapDomain m (0 : Fin V.numTriangles →₀ ℕ)
      rw [Finsupp.mapDomain_zero, add_zero] at this
      exact this.symm
    have key : ∀ p : MvPolynomial (Fin T) ℤ, dotForm (fun m => Finsupp.single
        (⟨_, _, m, hc', hb'⟩ : KhovanovFoam.Foam W₀ (Γ₂.thinWeb h₂))
          ((F.stack S).toDecoratedFoam.dotSign m : ℤ)) (rename (Fin.castAdd _) p) =
        Finsupp.lmapDomain ℤ ℤ (fun U : KhovanovFoam.Foam W₀ (Γ₁.thinWeb h₁) => U.stack V)
          (dotForm (fun m => Finsupp.single ⟨T, F.toFoam.thinVertex e, m, hc, hb⟩
            (F.toDecoratedFoam.dotSign m : ℤ)) p) := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      | monomial m a =>
        rw [rename_monomial, dotForm_monomial, dotForm_monomial, map_smul,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hst']
        have hs := dotSign_stack F S h₁ m (0 : Fin V.numTriangles → ℕ)
        rw [h0, mul_one, ← Finsupp.coe_zero, ← coe_mapDomain_add_mapDomain, Finsupp.mapDomain_zero,
          add_zero] at hs
        rw [← hs]
        rfl
    rw [map_rename]
    exact (key _).symm

open Classical in
/-- A combination of foams of Khovanov that stands for a `gl₃` foam, and zero if there is none. -/
noncomputable def expansion (F : FoamBetween Γ₀ Γ₁) (W₀ W₁ : KhovanovFoam.Web) :
    KhovanovFoam.Foam W₀ W₁ →₀ ℤ :=
  if h : ∃ u : KhovanovFoam.Foam W₀ W₁ →₀ ℤ, F.IsExpansion u then h.choose else 0

theorem isExpansion_expansion {F : FoamBetween Γ₀ Γ₁}
    (h : ∃ u : KhovanovFoam.Foam W₀ W₁ →₀ ℤ, F.IsExpansion u) :
    F.IsExpansion (F.expansion W₀ W₁) := by
  rw [expansion, dif_pos h]
  exact h.choose_spec

/-- **The pairing of `gl₃` foams at zero** is Khovanov's pairing of the combinations of his foams
that stand for them. -/
theorem pairing_expansion {Γ : PlaneWeb} (h : Γ.IsGl 2) (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) : KhovanovFoam.pairing (Γ.thinWeb h)
      (F.expansion KhovanovFoam.Web.empty _) (G.expansion _ KhovanovFoam.Web.empty) =
        evalZero 3 ℤ ((F.stack G).toDecoratedFoam.polynomialValue 3 ℤ) := by
  have h₀ : PlaneWeb.empty.IsGl 2 := fun e => e.elim0
  rcases isEmpty_or_nonempty (Colouring 3 (F.stack G).toFoam) with hc | ⟨⟨c⟩⟩
  · have h0 : evalZero 3 ℤ ((F.stack G).toDecoratedFoam.polynomialValue 3 ℤ) = 0 := by
      have : (F.stack G).toDecoratedFoam.integralValue 3 = 0 :=
        DecoratedFoam.integralValue_eq _ _ (isClosed_stack F G) 0 (by
          simp [DecoratedFoam.evaluation])
      rw [show (F.stack G).toDecoratedFoam.polynomialValue 3 ℤ = 0 from Subtype.ext
        ((congrArg (map _) (congrArg Subtype.val this)).trans (map_zero _)), map_zero]
    by_cases hF : ∃ u : KhovanovFoam.Foam KhovanovFoam.Web.empty (Γ.thinWeb h) →₀ ℤ, F.IsExpansion u
    · by_cases hG : ∃ v : KhovanovFoam.Foam (Γ.thinWeb h) KhovanovFoam.Web.empty →₀ ℤ,
          G.IsExpansion v
      · exact (isExpansion_expansion hF).pairing_eq h (isExpansion_expansion hG)
      · rw [expansion, expansion, dif_neg hG, map_zero, h0]
    · rw [expansion, dif_neg hF, map_zero, LinearMap.zero_apply, h0]
  · have hl := isThinLocal_of_empty (F.stack G) c
    have h3 : ∀ {Γ Γ' : PlaneWeb} {H : FoamBetween Γ Γ'} (_ : Colouring 3 H.toFoam) f,
        H.thickness f ≤ 3 := fun c f => (c.2.1 f).symm.trans_le (Finset.card_le_univ _)
    exact (isExpansion_expansion (hl.lower.exists_isExpansion (h3 (F.lowerColouring G c)) h₀ h
      (PlaneWeb.thinWeb_empty h₀) rfl)).pairing_eq h (isExpansion_expansion
        (hl.upper.exists_isExpansion (h3 (F.upperColouring G c)) h h₀ rfl
          (PlaneWeb.thinWeb_empty h₀)))

/-- The combination of foams of Khovanov that stands for a combination of `gl₃` foams. -/
noncomputable abbrev expansionMap (Γ₀ Γ₁ : PlaneWeb) (W₀ W₁ : KhovanovFoam.Web) :
    (FoamBetween Γ₀ Γ₁ →₀ ℤ) →ₗ[ℤ] (KhovanovFoam.Foam W₀ W₁ →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun F => F.expansion W₀ W₁

/-- The pairing of combinations of `gl₃` foams at zero. -/
theorem pairing_expansionMap {Γ : PlaneWeb} (h : Γ.IsGl 2) (u : FoamBetween PlaneWeb.empty Γ →₀ ℤ)
    (v : FoamBetween Γ PlaneWeb.empty →₀ ℤ) : KhovanovFoam.pairing (Γ.thinWeb h)
      (expansionMap _ _ _ _ u) (expansionMap _ _ _ _ v) = zeroPairing 3 ℤ Γ u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hu']
  | single F a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => rw [map_add, map_add, map_add, hv, hv']
    | single G b => simp [zeroPairing, pairing_expansion h, mul_left_comm]

end FoamBetween

end GlFoam
