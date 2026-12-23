/-
Closed problems whose unknowns are changed by a matrix.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedExchange

/-!
# Other unknowns on the closed disc, by a matrix

The added unknowns of a problem on the closed disc may change by an invertible matrix and by images
of sections on which the added equations vanish.  The sign of the problem changes by the sign of the
determinant.

## Main results

* `KnotContact.relSign_matrix`: the relative sign of two framings that differ in this way.
* `KnotContact.EndProblem.HasClosedSign.of_matrix`: the sign of a problem on the closed disc.
-/

open FloerAnalysis.Orientation Set SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

section Algebra

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T} {m n : ℕ}
  {ψ : Fin m → T} {Q : U → Fin n → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}

/-- The unknowns of a framing change by an invertible matrix, and images are added to them of
unknowns on which the equations vanish.  It stays a framing, with the sign of the determinant as
relative sign. -/
theorem relSign_sum_image (hD : IsLinearMap ℝ fun u : U0 => D u) (hT : ∀ u ∈ U0, D u ∈ T0)
    (hg : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0) (hA : A.det ≠ 0)
    {h : Fin m → U0} (hh : ∀ j, Q (h j) = 0) :
    Border.IsFraming (⟨m, n, fun j => ∑ i, A i j • ψ i + D (h j), Q, 0⟩ : Border U T) D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0
        (⟨m, n, fun j => ∑ i, A i j • ψ i + D (h j), Q, 0⟩ : Border U T) ⟨m, n, ψ, Q, 0⟩ =
          SignType.sign A.det := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (Border.isFraming_mk_iff ψ Q 0).1 hg
  have hA' : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  let QL : U0 →ₗ[ℝ] Fin n → ℝ :=
    ⟨⟨fun u => Q u, fun u v => h3 _ u.2 _ v.2⟩, fun c u => h4 c _ u.2⟩
  have hQ (p : Fin m → ℝ) (u : U0) : Q (u + ∑ j, p j • h j : U0) = Q u := by
    refine (map_add QL _ _).trans ?_
    simp [QL, hh]
  let e : U × (Fin m → ℝ) ≃ U × (Fin m → ℝ) :=
    { toFun := fun x => (x.1 + (∑ j, x.2 j • h j : U0), A.mulVec x.2)
      invFun := fun x => (x.1 - (∑ j, A⁻¹.mulVec x.2 j • h j : U0), A⁻¹.mulVec x.2)
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA']
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA'] }
  have hf : Border.IsFraming (⟨m, n, fun j => ∑ i, A i j • ψ i + D (h j), Q, 0⟩ : Border U T) D
      U0 T0 Q0 := by
    refine (Border.isFraming_mk_iff _ Q 0).2 ⟨fun j => T0.add_mem
      (T0.sum_mem fun i _ => T0.smul_mem _ (h1 i)) (hT _ (h j).2), h2, h3, h4, fun f hf y => ?_⟩
    refine (e.existsUnique_congr (q := fun x => x.1 ∈ U0 ∧ Border.extend D ψ Q 0 x = (f, y))
      fun {x} => ?_).2 (h5 f hf y)
    rw [show (e x).1 ∈ U0 ↔ x.1 ∈ U0 from U0.add_mem_iff_left (Subtype.prop _)]
    refine and_congr_right fun hx => ?_
    rw [show Border.extend D (fun j => ∑ i, A i j • ψ i + D (h j)) Q 0 x =
      Border.extend D ψ Q 0 (e x) from Prod.ext ?_ ?_]
    · have h6 := (IsLinearMap.mk' _ hD).map_add ⟨x.1, hx⟩ (∑ j, x.2 j • h j)
      simp only [map_sum, map_smul, IsLinearMap.mk'_apply] at h6
      refine Eq.trans ?_ (congrArg (· + ∑ i, A.mulVec x.2 i • ψ i) h6.symm)
      have h7 : ∑ j, x.2 j • ∑ i, A i j • ψ i = ∑ i, A.mulVec x.2 i • ψ i := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
      simp only [Border.extend, smul_add, Finset.sum_add_distrib, h7]
      abel
    · exact congrArg₂ (· + ·) (hQ x.2 ⟨x.1, hx⟩).symm (by simp)
  refine ⟨hf, ?_⟩
  choose k hk using fun b : Fin n =>
    (((Border.isFraming_mk_iff _ Q 0).1 hf).2.2.2.2 0 T0.zero_mem (Pi.single b 1)).exists
  have key := relSign_mul_sign_det hD hf hg (P := A) (h := h) (k := fun b => ⟨_, (hk b).1⟩)
    (p := .of fun j b => (k b).2 j) (fun j => add_comm _ _) fun b => congrArg Prod.fst (hk b).2
  simp only [hQ] at key
  have h7 (b) : Q (k b).1 = Pi.single b 1 := by
    simpa [Border.extend] using congrArg Prod.snd (hk b).2
  have h8 : (Matrix.of fun i b => (Pi.single b 1 : Fin n → ℝ) i) = 1 := by
    ext i b
    simp [Matrix.one_apply, Pi.single_apply]
  simpa only [h7, h8, Matrix.zero_mul, add_zero, Matrix.det_one, sign_one, SignType.coe_one,
    mul_one] using key

/-- **Other unknowns** of a framing, by an invertible matrix and by images of unknowns on which the
equations vanish, and another order of the equations. -/
theorem relSign_matrix (hD : IsLinearMap ℝ fun u : U0 => D u) (hT : ∀ u ∈ U0, D u ∈ T0)
    (hg : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0) (hA : A.det ≠ 0)
    {π : Equiv.Perm (Fin n)} {h : Fin m → U0} (hh : ∀ j, Q (h j) = 0) {ψ' : Fin m → T}
    (hψ : ∀ j, ψ' j = ∑ i, A i j • ψ i + D (h j)) {Q' : U → Fin n → ℝ}
    (hQ : ∀ u i, Q' u i = Q u (π i)) :
    Border.IsFraming (⟨m, n, ψ', Q', 0⟩ : Border U T) D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0 (⟨m, n, ψ', Q', 0⟩ : Border U T) ⟨m, n, ψ, Q, 0⟩ =
        SignType.sign A.det * (Equiv.Perm.sign π : ℤ) := by
  have hQ0 : Q 0 = 0 := by
    simpa using ((Border.isFraming_mk_iff ψ Q 0).1 hg).2.2.2.1 0 0 U0.zero_mem
  obtain ⟨h1, h2⟩ := relSign_exchange hD hT hg (σ := 1) (c := fun _ => 1) (h := 0) (fun _ => hQ0)
    (ψ' := ψ) (fun j => by simpa using (IsLinearMap.mk' _ hD).map_zero) hQ
  obtain ⟨h3, h4⟩ := relSign_sum_image hD hT h1 hA fun j => funext fun i =>
    (hQ _ i).trans (congrFun (hh j) (π i))
  rw [funext hψ]
  refine ⟨h3, ?_⟩
  rw [← relSign_trans hD h3 h1 hg, h2, h4]
  simp

end Algebra

namespace EndProblem

variable {E E' : EndProblem}

/-- **Other unknowns of a problem on the closed disc**, by a matrix. -/
theorem HasClosedSign.of_matrix {σ τ : ℤˣ} (h : E.HasClosedSign σ)
    (hB : E.potential ∈ closedPotentials) (hF' : E'.frame = E.frame)
    (hB' : ∀ z ∈ upperHalf, E'.potential z = E.potential z)
    (u : Fin E'.unknowns ≃ Fin E.unknowns) (e : Fin E'.equations ≃ Fin E.equations)
    (hn : E'.equations = E.equations) {A : Matrix (Fin E.unknowns) (Fin E.unknowns) ℝ}
    (hA : 0 < ((τ : ℤ) : ℝ) * A.det) {S : Fin E.unknowns → ℂ → Vec}
    (hS : ∀ j, ContDiffOn ℝ ∞ (S j) upperHalf ∧ (∀ z ∉ upperHalf, S j z = 0) ∧
      (∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → S j z = 0) ∧ ∀ s : ℝ, S j s ∈ (E.frame s).range)
    (hqS : ∀ i j, E.form i (S j) = 0)
    (himage : ∀ j, E'.image (u.symm j) = ∑ i, A i j • E.image i +
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) E.potential (S j))
    (hform : ∀ i ξ, E'.form i ξ = E.form (e i) ξ) (hu : ∀ j, (u j : ℕ) = j) :
    E'.HasClosedSign (σ * τ * Equiv.Perm.sign (e.trans (finCongr hn.symm))) := by
  obtain ⟨F, B, m, ψ, n, q⟩ := E
  obtain ⟨F', B', m', ψ', n', q'⟩ := E'
  have hm : m' = m := by simpa using Fintype.card_congr u
  dsimp only at hF' hB' hm hn u e A S hS hqS himage hform hB hu
  subst hF' hm hn
  obtain rfl : u = Equiv.refl _ := Equiv.ext fun j => Fin.ext (hu j)
  obtain ⟨⟨Φ₀, hΦ₀⟩, h⟩ := h
  refine ⟨⟨Φ₀, hΦ₀⟩, fun Φ hΦ => ?_⟩
  have hs := h Φ hΦ
  have hB1 : gaugePotential Φ B ∈ closedPotentials :=
    IsClosedGauge.gaugePotential_mem (E := ⟨F', B, m', ψ, n', q⟩) hΦ hB
  have hi (z : ℂ) (hz : z ∈ upperHalf) := isInvertible_of_bijective (hΦ.2.1 z hz)
  have hST (j) : (fun z => Φ z ((Φ z).inverse (S j z))) = S j := funext fun z => by
    by_cases hz : z ∈ upperHalf
    · exact (hi z hz).self_apply_inverse _
    · simp [(hS j).2.1 z hz]
  have hT (j) : (fun z => (Φ z).inverse (S j z)) ∈ closedSections := by
    obtain ⟨h1, h2, ⟨R, hR⟩, h3⟩ := hS j
    refine mem_closedSections_of_far (((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ
      ℝ).contDiff.comp_contDiffOn (contDiffOn_frame_inverse hΦ.1 hΦ.2.1)).clm_apply h1)
      (fun z hz => by simp [h2 z hz]) (R := R) (fun z hz h => by simp [hR z hz h]) fun s i => ?_
    obtain ⟨v, hv⟩ := h3 s
    have h4 : F' s v = Φ s fun i => (v i : ℂ) := hΦ.2.2.2 s v
    have h5 : (Φ s).inverse (S j s) = fun i => (v i : ℂ) := by
      rw [← hv]
      exact (congrArg _ h4).trans ((hi s (Complex.ofReal_im s).ge).inverse_apply_self _)
    rw [h5, Complex.ofReal_im]
  have hb : ClosedFrames (gaugedBorder ⟨F', B, m', ψ, n', q⟩ Φ) (gaugePotential Φ B) := by
    have := (TransportSign.isFraming hs σ.ne_zero).1
    rwa [segment_start] at this
  have hψ' (j) : (fun z => (Φ z).inverse (ψ' j z)) =
      ∑ i, A i j • (fun z => (Φ z).inverse (ψ i z)) + dbarOperator (Fin.elim0 : Fin 0 → ℝ)
        (gaugePotential Φ B) fun z => (Φ z).inverse (S j z) := by
    rw [dbarOperator_gaugePotential hΦ.1 hΦ.2.1 B (hT j).2.1, hST]
    funext z
    simp [show ψ' j = _ from himage j]
  obtain ⟨hb', hr⟩ := relSign_matrix (U0 := closedSectionSpace) (T0 := closedTargetSpace)
    (realises_closed hB1).isLinearMap (fun ξ hξ => dbarOperator_mem_closedTargets hB1 hξ) hb
    (A := A) (fun h0 => by simp [h0] at hA) (h := fun j => ⟨_, hT j⟩)
    (fun j => funext fun i => (congrArg (q i) (hST j)).trans (hqS _ _)) hψ' fun ξ i => hform i _
  have key := hs.of_relSign hB1 hb hb'
  have e1 : (fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z =>
      (1 - t) • gaugePotential Φ B' z) = fun t => dbarOperator Fin.elim0 fun z =>
        (1 - t) • gaugePotential Φ B z := funext fun t => dbarOperator_eq_of_forall fun z hz => by
    rw [gaugePotential, gaugePotential, hB' z hz]
  have e2 : ((σ * τ * Equiv.Perm.sign (e.trans (finCongr rfl)) : ℤˣ) : ℤ) =
      SignType.sign A.det * (Equiv.Perm.sign e : ℤ) * σ := by
    have h1 : ((SignType.sign A.det : SignType) : ℤ) = τ := by
      rcases Int.units_eq_one_or τ with rfl | rfl
      · rw [sign_pos (by simpa using hA)]; rfl
      · rw [sign_neg (by simpa using hA)]; rfl
    rw [h1]
    simp only [finCongr_refl, Equiv.trans_refl]
    push_cast
    ring
  change TransportSign _ _ _ _ _ _ _
  rw [e2, ← hr]
  exact e1 ▸ key

end EndProblem

end KnotContact

end
