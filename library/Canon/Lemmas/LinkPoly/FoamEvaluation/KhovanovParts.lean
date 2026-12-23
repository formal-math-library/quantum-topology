/-
The degrees of gl₃ foams at zero as Khovanov's degrees.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImageDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovPairing
import Mathlib.Order.SupIndep

/-!
# The degrees of `gl₃` foams at zero

The group of a web in Khovanov's homology is the direct sum of its parts, and a `gl₃` foam with
homogeneous decorations stands for a combination of foams of Khovanov of its own degree.  So an
isomorphism of this group with the state space at zero that sends these combinations to the classes
of the foams keeps the degrees.

## Main results

* `KhovanovFoam.Space.iSupIndep_part`: the parts of the group are independent.
* `GlFoam.mem_part_iff_mem_partAtZero`: the degrees agree.
-/

set_option maxSynthPendingDepth 3

namespace KhovanovFoam.Space

variable {Γ : Web}

/-- The pairing of the elements of `F(Γ)` with a foam out of the web. -/
noncomputable def pairingWith (V : Foam Γ Web.empty) : Space Γ →ₗ[ℤ] ℤ :=
  Submodule.liftQ _ ((pairing Γ).flip (Finsupp.single V 1)) fun u hu => by
    simp [LinearMap.mem_ker.1 hu]

theorem pairingWith_foamClass (V : Foam Γ Web.empty) (U : Foam Web.empty Γ) :
    pairingWith V (foamClass U) = value (U.stack V).vertex (U.stack V).dots :=
  pairing_single U V

/-- An element of degree `j` pairs to zero with the foams whose degree is not `-j`. -/
theorem add_degree_eq_zero {j : ℤ} {x : Space Γ} (hx : x ∈ part Γ j) {V : Foam Γ Web.empty}
    (h : pairingWith V x ≠ 0) : j + V.degree = 0 := by
  by_contra hj
  refine h (LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hx))
  rintro _ ⟨U, rfl, rfl⟩
  by_contra hU
  refine hj ?_
  rw [← Foam.degree_stack]
  exact Foam.degree_eq_zero (by rwa [← pairingWith_foamClass])

theorem eq_zero_of_pairingWith {x : Space Γ} (h : ∀ V, pairingWith V x = 0) : x = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_ker.2 (Finsupp.lhom_ext' fun V => LinearMap.ext_ring (h V))

/-- The parts of `F(Γ)` are independent. -/
theorem iSupIndep_part (Γ : Web) : iSupIndep (part Γ) := fun j => by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  refine eq_zero_of_pairingWith fun V => ?_
  by_contra hV
  have hj := add_degree_eq_zero hx hV
  refine hV (LinearMap.mem_ker.1 ((iSup₂_le fun i hi y hy => ?_ :
    (⨆ (i) (_ : i ≠ j), part Γ i) ≤ LinearMap.ker (pairingWith V)) hx'))
  by_contra h
  exact hi (by linarith [add_degree_eq_zero hy h])

end KhovanovFoam.Space

namespace GlFoam

open MvPolynomial Triangulation StateSpace

/-- The homogeneous part of a polynomial in variables that are chosen among the pigments, with
symmetric polynomials as coefficients. -/
theorem exists_aeval_eq_homogeneousComponent {T : ℕ} (D : ℕ)
    (P : MvPolynomial (Fin T) (SymPoly 3 ℤ)) :
    ∃ Q : MvPolynomial (Fin T) (SymPoly 3 ℤ),
      (∀ m, evalZero 3 ℤ (coeff m Q) ≠ 0 → m.degree = D) ∧ ∀ c : Fin T → Fin 3,
        aeval (fun t => (X (c t) : MvPolynomial (Fin 3) ℤ)) Q =
          homogeneousComponent D (aeval (fun t => X (c t)) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    refine ⟨if m.degree ≤ D then monomial m (symmetricComponent (D - m.degree) a) else 0,
      fun m' h => ?_, fun c => ?_⟩
    · split_ifs at h with hD
      · rw [coeff_monomial] at h
        split_ifs at h with hm'
        · subst hm'
          change constantCoeff (homogeneousComponent _ a.1) ≠ 0 at h
          rw [constantCoeff_eq, coeff_homogeneousComponent, map_zero] at h
          split_ifs at h with h'
          · omega
          · exact absurd rfl h
        · exact absurd (map_zero _) h
      · exact absurd (map_zero _) h
    · have h₁ : ∀ b : SymPoly 3 ℤ, aeval (fun t => (X (c t) : MvPolynomial (Fin 3) ℤ))
          (monomial m b) = b.1 * m.prod fun t n => X (c t) ^ n := fun b => by
        rw [aeval_monomial]
        rfl
      have hm : (m.prod fun t n => (X (c t) : MvPolynomial (Fin 3) ℤ) ^ n).IsHomogeneous m.degree :=
        IsHomogeneous.prod _ _ _ fun t _ => by simpa using (isHomogeneous_X ℤ (c t)).pow (m t)
      rw [h₁]
      conv_rhs => rw [← sum_homogeneousComponent a.1, Finset.sum_mul, map_sum]
      rw [Finset.sum_congr rfl fun i _ =>
        homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i a.1).mul hm)]
      split_ifs with hD
      · rw [h₁, Finset.sum_eq_single (D - m.degree)]
        · rw [if_pos (by omega)]
          rfl
        · exact fun i _ hi => if_neg (by omega)
        · intro hi
          rw [homogeneousComponent_eq_zero _ _ (Nat.lt_sub_of_add_lt (by simpa using hi)), zero_mul,
            ite_self]
      · rw [map_zero]
        exact (Finset.sum_eq_zero fun i _ => if_neg (by omega)).symm
  | add P P' h h' =>
    obtain ⟨Q, h₁, h₂⟩ := h
    obtain ⟨Q', h₁', h₂'⟩ := h'
    refine ⟨Q + Q', fun m h => ?_, fun c => by simp only [map_add, h₂, h₂']⟩
    by_contra hm
    refine h ?_
    rw [coeff_add, map_add, not_not.1 (mt (h₁ m) hm), not_not.1 (mt (h₁' m) hm), add_zero]

/-- Homogeneous decorations of a foam are a homogeneous polynomial in dots. -/
theorem DecoratedFoam.IsHomogeneous.exists_isDotted {α : Type} [DecidableEq α] {F : DecoratedFoam α}
    (hF : F.IsHomogeneous) (h3 : ∀ f, F.thickness f ≤ 3) {T : ℕ}
    (e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0}) :
    ∃ P : MvPolynomial (Fin T) (SymPoly 3 ℤ), F.IsDotted e P ∧ ∀ m, evalZero 3 ℤ (coeff m P) ≠ 0 →
      F.toFoam.degree 3 + 2 * ∑ t, (m t : ℤ) = F.degree 3 := by
  let : Fintype (Facet F.vertex) := Fintype.ofFinite _
  obtain ⟨P, hP⟩ := F.exists_dots h3
  obtain ⟨Q, hQ, h⟩ := exists_aeval_eq_homogeneousComponent
    (∑ f : Facet F.vertex, (F.decoration f).1.totalDegree) (rename e.symm P)
  refine ⟨Q, fun c => ?_, fun m hm => ?_⟩
  · rw [h fun t => c.thinColour (e t), aeval_rename, show (fun t => (X (c.thinColour (e t)) :
      MvPolynomial (Fin 3) ℤ)) ∘ e.symm = fun t => X (c.thinColour t.1) from
        funext fun t => by simp, ← hP, homogeneousComponent_of_mem, if_pos rfl]
    refine IsHomogeneous.prod _ _ _ fun f _ => ?_
    obtain ⟨d, hd⟩ := hF f
    by_cases h0 : (F.decoration f).1 = 0
    · rw [h0, map_zero]
      exact isHomogeneous_zero _ _ _
    · rw [hd.totalDegree h0]
      exact hd.rename_isHomogeneous
  · have := hQ m hm
    rw [Finsupp.degree_eq_sum] at this
    rw [DecoratedFoam.degree, finsum_eq_sum_of_fintype, ← Nat.cast_sum, this, Nat.cast_sum,
      Finset.mul_sum]

/-- A foam with homogeneous decorations that is part of a coloured closed foam has an expansion of
its degree. -/
theorem FoamBetween.exists_isExpansion_mem_part {Γ : PlaneWeb} {F : FoamBetween PlaneWeb.empty Γ}
    {G : FoamBetween Γ PlaneWeb.empty} (c : Colouring 3 (F.stack G).toFoam)
    (hF : F.toDecoratedFoam.IsHomogeneous) (h : Γ.IsGl 2) :
    ∃ u : KhovanovFoam.Foam KhovanovFoam.Web.empty (Γ.thinWeb h) →₀ ℤ, F.IsExpansion u ∧
      Submodule.Quotient.mk u ∈
        KhovanovFoam.Space.part (Γ.thinWeb h) (F.toDecoratedFoam.degree 3) := by
  have h₀ : PlaneWeb.empty.IsGl 2 := fun e => e.elim0
  have h3 : ∀ f, F.thickness f ≤ 3 := fun f =>
    ((F.lowerColouring G c).2.1 f).symm.trans_le (Finset.card_le_univ _)
  let e := (Fintype.equivFin {t // F.toFoam.thinSign t ≠ 0}).symm
  obtain ⟨P, hP, hdeg⟩ := hF.exists_isDotted h3 e
  have hb := isBetween_thin e h3 h₀ h
  rw [PlaneWeb.thinWeb_empty h₀] at hb
  have hc := ((F.stack G).isThinLocal_of_empty c).lower.isComplex e h3
  refine ⟨_, ⟨h3, _, e, hc, hb, P, hP, rfl⟩, ?_⟩
  rw [(map (evalZero 3 ℤ : SymPoly 3 ℤ →+* ℤ) P).as_sum, ← Submodule.mkQ_apply, map_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [dotForm_monomial, ← Finsupp.smul_single_one, map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩))
  rw [F.degree_thinVertex G c h3]
  refine hdeg m ?_
  simpa [coeff_map] using hm

/-- A foam into a web that is not part of a coloured closed foam has the class zero. -/
theorem StateSpace.classAtZero_eq_zero {Γ : PlaneWeb} {F : FoamBetween PlaneWeb.empty Γ}
    (h : ∀ G : FoamBetween Γ PlaneWeb.empty, IsEmpty (Colouring 3 (F.stack G).toFoam)) :
    classAtZero 3 ℤ F = 0 := by
  have : foamClass 3 ℤ F = 0 := eq_zero_of_pairingWith 3 ℤ fun G => by
    have := h G
    rw [pairingWith_foamClass]
    exact DecoratedFoam.polynomialValue_eq_sum (∅ : Finset Unit) _
      (fun _ => (F.stack G).toDecoratedFoam) (FoamBetween.isClosed_stack F G)
      (fun _ => FoamBetween.isClosed_stack F G)
      (by rw [DecoratedFoam.evaluation, Finset.univ_eq_empty]; rfl) ℤ
  rw [classAtZero, this]
  rfl

/-- The state space at zero is the sum of its parts. -/
theorem StateSpace.iSup_partAtZero (N : ℕ) (k : Type) [CommRing k] (Γ : PlaneWeb) :
    ⨆ j, partAtZero N k Γ j = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hy : y ∈ ⨆ j, part N k Γ j := by rw [iSup_part]; trivial
  induction hy using Submodule.iSup_induction' with
  | mem j y hy => exact Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hy)
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz

/-- **The degrees agree.**  An isomorphism of Khovanov's group of a web with the state space at zero
that sends the combinations of foams of Khovanov that stand for a `gl₃` foam to the class of this
foam keeps the degrees. -/
theorem mem_part_iff_mem_partAtZero {Γ : PlaneWeb} (h : Γ.IsGl 2)
    (E : KhovanovFoam.Space (Γ.thinWeb h) ≃ₗ[ℤ] AtZero 3 ℤ Γ)
    (hE : ∀ (F : FoamBetween PlaneWeb.empty Γ)
      (u : KhovanovFoam.Foam KhovanovFoam.Web.empty (Γ.thinWeb h) →₀ ℤ), F.IsExpansion u →
        E (Submodule.Quotient.mk u) = classAtZero 3 ℤ F)
    (x : KhovanovFoam.Space (Γ.thinWeb h)) (j : ℤ) :
    x ∈ KhovanovFoam.Space.part (Γ.thinWeb h) j ↔ E x ∈ partAtZero 3 ℤ Γ j := by
  have key : ∀ F : FoamBetween PlaneWeb.empty Γ, F.toDecoratedFoam.IsHomogeneous →
      E.symm (classAtZero 3 ℤ F) ∈
        KhovanovFoam.Space.part (Γ.thinWeb h) (F.toDecoratedFoam.degree 3) := by
    intro F hF
    by_cases hG : ∃ G : FoamBetween Γ PlaneWeb.empty, Nonempty (Colouring 3 (F.stack G).toFoam)
    · obtain ⟨G, ⟨c⟩⟩ := hG
      obtain ⟨u, hu, hu'⟩ := FoamBetween.exists_isExpansion_mem_part c hF h
      rwa [← hE F u hu, LinearEquiv.symm_apply_apply]
    · rw [classAtZero_eq_zero fun G => not_nonempty_iff.1 fun hc => hG ⟨G, hc⟩, map_zero]
      exact zero_mem _
  have hle : ∀ j y, y ∈ partAtZero 3 ℤ Γ j →
      E.symm y ∈ KhovanovFoam.Space.part (Γ.thinWeb h) j := by
    rintro j _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, d, F, hp, hF, rfl, rfl⟩ := hy
      rw [LinearMap.restrictScalars_apply, Submodule.mkQ_apply, mk_smul_atZero, map_smul]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [Nat.cast_zero, mul_zero, zero_add]
        exact Submodule.smul_mem _ (evalZero 3 ℤ p) (key F hF)
      · rw [show evalZero 3 ℤ p = 0 from hp.coeff_eq_zero (by simpa using hd.ne), zero_smul]
        exact zero_mem _
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, map_add]; exact add_mem hy hz
    | smul a y _ hy => rw [map_smul, map_smul]; exact Submodule.smul_mem _ a hy
  let A : ℤ → Submodule ℤ (KhovanovFoam.Space (Γ.thinWeb h)) := fun j =>
    (partAtZero 3 ℤ Γ j).comap E.toLinearMap
  have hA : ⨆ j, A j = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    have hx : E x ∈ ⨆ j, partAtZero 3 ℤ Γ j := by rw [iSup_partAtZero]; trivial
    rw [← E.symm_apply_apply x]
    generalize E x = y at hx
    induction hx using Submodule.iSup_induction' with
    | mem j y hy => exact Submodule.mem_iSup_of_mem j (by simpa [A] using hy)
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  rw [← ((KhovanovFoam.Space.iSupIndep_part (Γ.thinWeb h)).le_iff_eq_of_iSup_eq_top hA).1
    fun j x hx => by simpa using hle j _ hx]
  rfl

end GlFoam
