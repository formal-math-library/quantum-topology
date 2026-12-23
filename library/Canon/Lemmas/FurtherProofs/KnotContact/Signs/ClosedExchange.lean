/-
Closed problems with other unknowns and another order of the equations.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChangeUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedTurn

/-!
# Other unknowns on the closed disc

The added unknowns of a problem on the closed disc may change by signs and by images of sections on
which the added equations vanish, and unknowns and equations may come in another order.  The sign of
the problem changes by those signs and by the signs of the two permutations.

## Main results

* `KnotContact.relSign_exchange`: the relative sign of two framings that differ in this way.
* `KnotContact.EndProblem.IsClosedGauge.gaugePotential_mem`: terms of order zero in another frame.
* `KnotContact.EndProblem.HasClosedSign.of_equiv`: the sign of a problem on the closed disc.
-/

open FloerAnalysis.Orientation Set SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

section Algebra

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T} {m n : ℕ}
  {ψ : Fin m → T} {Q : U → Fin n → ℝ}

/-- The unknowns of a framing get other signs, and images are added to them of unknowns on which the
equations vanish.  It stays a framing, with the product of the signs as relative sign. -/
theorem relSign_add_image (hD : IsLinearMap ℝ fun u : U0 => D u) (hT : ∀ u ∈ U0, D u ∈ T0)
    (hg : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0) (c : Fin m → ℤˣ)
    {h : Fin m → U0} (hh : ∀ j, Q (h j) = 0) :
    Border.IsFraming (⟨m, n, fun j => ((c j : ℤ) : ℝ) • ψ j + D (h j), Q, 0⟩ : Border U T) D U0 T0
        Q0 ∧
      relSign D (U0 : Set U) T0 Q0
        (⟨m, n, fun j => ((c j : ℤ) : ℝ) • ψ j + D (h j), Q, 0⟩ : Border U T) ⟨m, n, ψ, Q, 0⟩ =
          (∏ j, c j : ℤˣ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (Border.isFraming_mk_iff ψ Q 0).1 hg
  have hc (j) : ((c j : ℤ) : ℝ) * ((c j : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (c j) with h | h <;> simp [h]
  let QL : U0 →ₗ[ℝ] Fin n → ℝ :=
    ⟨⟨fun u => Q u, fun u v => h3 _ u.2 _ v.2⟩, fun c u => h4 c _ u.2⟩
  have hQ (p : Fin m → ℝ) (u : U0) : Q (u + ∑ j, p j • h j : U0) = Q u := by
    refine (map_add QL _ _).trans ?_
    simp [QL, hh]
  let e : U × (Fin m → ℝ) ≃ U × (Fin m → ℝ) :=
    { toFun := fun x => (x.1 + (∑ j, x.2 j • h j : U0), fun j => (c j : ℤ) * x.2 j)
      invFun := fun x => (x.1 - (∑ j, ((c j : ℤ) * x.2 j) • h j : U0), fun j => (c j : ℤ) * x.2 j)
      left_inv := fun x => by simp [← mul_assoc, hc]
      right_inv := fun x => by simp [← mul_assoc, hc] }
  have hf : Border.IsFraming (⟨m, n, fun j => ((c j : ℤ) : ℝ) • ψ j + D (h j), Q, 0⟩ : Border U T) D
      U0 T0 Q0 := by
    refine (Border.isFraming_mk_iff _ Q 0).2 ⟨fun j => T0.add_mem (T0.smul_mem _ (h1 j))
      (hT _ (h j).2), h2, h3, h4, fun f hf y => ?_⟩
    refine (e.existsUnique_congr (q := fun x => x.1 ∈ U0 ∧ Border.extend D ψ Q 0 x = (f, y))
      fun {x} => ?_).2 (h5 f hf y)
    rw [show (e x).1 ∈ U0 ↔ x.1 ∈ U0 from U0.add_mem_iff_left (Subtype.prop _)]
    refine and_congr_right fun hx => ?_
    rw [show Border.extend D (fun j => ((c j : ℤ) : ℝ) • ψ j + D (h j)) Q 0 x =
      Border.extend D ψ Q 0 (e x) from Prod.ext ?_ ?_]
    · have h6 := (IsLinearMap.mk' _ hD).map_add ⟨x.1, hx⟩ (∑ j, x.2 j • h j)
      simp only [map_sum, map_smul, IsLinearMap.mk'_apply] at h6
      refine Eq.trans ?_ (congrArg (· + ∑ j, ((c j : ℤ) * x.2 j : ℝ) • ψ j) h6.symm)
      simp only [Border.extend, smul_add, smul_smul, Finset.sum_add_distrib, mul_comm]
      abel
    · exact congrArg₂ (· + ·) (hQ x.2 ⟨x.1, hx⟩).symm (by simp)
  refine ⟨hf, ?_⟩
  choose k hk using fun b : Fin n =>
    (((Border.isFraming_mk_iff _ Q 0).1 hf).2.2.2.2 0 T0.zero_mem (Pi.single b 1)).exists
  have key := relSign_mul_sign_det hD hf hg (P := Matrix.diagonal fun j => ((c j : ℤ) : ℝ)) (h := h)
    (k := fun b => ⟨_, (hk b).1⟩) (p := .of fun j b => (k b).2 j)
    (fun j => by simp [Matrix.diagonal_apply, add_comm]) fun b => congrArg Prod.fst (hk b).2
  simp only [hQ] at key
  have h7 (b) : Q (k b).1 = Pi.single b 1 := by
    simpa [Border.extend] using congrArg Prod.snd (hk b).2
  have h8 : (Matrix.of fun i b => (Pi.single b 1 : Fin n → ℝ) i) = 1 := by
    ext i b
    simp [Matrix.one_apply, Pi.single_apply]
  have h9 : ∏ j, ((c j : ℤ) : ℝ) = (((∏ j, c j : ℤˣ) : ℤ) : ℝ) := by push_cast; rfl
  simp only [h7, h8, Matrix.zero_mul, add_zero, Matrix.det_one, sign_one, SignType.coe_one, mul_one,
    Matrix.det_diagonal, h9] at key
  rw [key]
  rcases Int.units_eq_one_or (∏ j, c j) with h | h <;> simp [h]

/-- **Another order** of the unknowns and equations of a framing, with other signs of the unknowns
and with images added to them of unknowns on which the equations vanish. -/
theorem relSign_exchange (hD : IsLinearMap ℝ fun u : U0 => D u) (hT : ∀ u ∈ U0, D u ∈ T0)
    (hg : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0) {σ : Equiv.Perm (Fin m)}
    {π : Equiv.Perm (Fin n)} {c : Fin m → ℤˣ} {h : Fin m → U0} (hh : ∀ j, Q (h j) = 0)
    {ψ' : Fin m → T} (hψ : ∀ j, ψ' j = ((c j : ℤ) : ℝ) • ψ (σ j) + D (h j)) {Q' : U → Fin n → ℝ}
    (hQ : ∀ u i, Q' u i = Q u (π i)) :
    Border.IsFraming (⟨m, n, ψ', Q', 0⟩ : Border U T) D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0 (⟨m, n, ψ', Q', 0⟩ : Border U T) ⟨m, n, ψ, Q, 0⟩ =
        ((∏ j, c j) * Equiv.Perm.sign σ * Equiv.Perm.sign π : ℤˣ) := by
  obtain rfl : Q' = fun u i => Q u (π i) := funext₂ hQ
  have h1 : Border.IsFraming (⟨m, n, fun j => ψ (σ j), fun u i => Q u (π i), 0⟩ : Border U T) D U0
    T0 Q0 := isFraming_submatrix σ π hg
  have h2 : relSign D (U0 : Set U) T0 Q0
      (⟨m, n, fun j => ψ (σ j), fun u i => Q u (π i), 0⟩ : Border U T) ⟨m, n, ψ, Q, 0⟩ = _ :=
    relSign_permute hD σ π h1 hg
  obtain ⟨h3, h4⟩ := relSign_add_image hD hT h1 c fun j => funext fun i => congrFun (hh j) (π i)
  rw [funext hψ]
  refine ⟨h3, ?_⟩
  rw [← relSign_trans hD h3 h1 hg, h2, h4]
  push_cast
  ring

end Algebra

/-- Smooth sections with real boundary values that vanish far out. -/
theorem mem_closedSections_of_far {ξ : ℂ → Vec} (h : ContDiffOn ℝ ∞ ξ upperHalf)
    (h0 : ∀ z ∉ upperHalf, ξ z = 0) {R : ℝ} (hR : ∀ z ∈ upperHalf, R ≤ ‖z‖ → ξ z = 0)
    (hr : ∀ (s : ℝ) i, (ξ s i).im = 0) : ξ ∈ closedSections := by
  obtain ⟨g, hg, hgξ⟩ := exists_invertForm_of_far h hR
  refine ⟨h0, h, hr, fun z => (starRingEnd ℂ) z ^ 2 • g z, ?_, fun i => by simp, fun z hz hz0 => ?_⟩
  · exact ((Complex.conjCLE.contDiff.pow 2).contDiffOn).smul hg
  · have h1 : (starRingEnd ℂ) z ^ 2 ≠ 0 := pow_ne_zero 2 ((map_ne_zero _).2 hz0)
    exact (congrArg _ (hgξ z hz hz0)).trans (smul_inv_smul₀ h1 _)

namespace EndProblem

variable {E E' : EndProblem} {Φ : ℂ → Vec →L[ℂ] Vec}

/-- The term of order zero in a trivialisation over the closed disc. -/
theorem IsClosedGauge.gaugePotential_mem (hΦ : E.IsClosedGauge Φ) {B : ℂ → Vec →L[ℝ] Vec}
    (hB : B ∈ closedPotentials) : gaugePotential Φ B ∈ closedPotentials := by
  obtain ⟨hs, hb, ⟨Ψ, hΨ, hΨ0, hΨΦ⟩, -⟩ := hΦ
  obtain ⟨hB, B', hB', hBB'⟩ := hB
  refine ⟨contDiffOn_gauged hs hb hB, gaugePotential Ψ B', contDiffOn_gauged hΨ (fun z hz => ?_)
    hB', fun z hz h0 => gaugePotential_invert hs hΨΦ hBB' hz h0⟩
  rcases eq_or_ne z 0 with rfl | h0
  · exact hΨ0
  · exact hΨΦ z hz h0 ▸ hb _ (invert_mem_upperHalf hz)

/-- **Other unknowns, and another order of the equations** of a problem on the closed disc.  The new
unknowns are, up to signs and to images of sections on which the equations vanish, the old ones. -/
theorem HasClosedSign.of_equiv {σ : ℤˣ} (h : E.HasClosedSign σ)
    (hB : E.potential ∈ closedPotentials) (hF' : E'.frame = E.frame)
    (hB' : ∀ z ∈ upperHalf, E'.potential z = E.potential z)
    (hu : E'.unknowns = E.unknowns) (u : Fin E'.unknowns ≃ Fin E.unknowns)
    (hn : E'.equations = E.equations) (e : Fin E'.equations ≃ Fin E.equations)
    {c : Fin E'.unknowns → ℤˣ} {S : Fin E'.unknowns → ℂ → Vec}
    (hS : ∀ j, ContDiffOn ℝ ∞ (S j) upperHalf ∧ (∀ z ∉ upperHalf, S j z = 0) ∧
      (∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → S j z = 0) ∧ ∀ s : ℝ, S j s ∈ (E.frame s).range)
    (hqS : ∀ i j, E.form i (S j) = 0)
    (himage : ∀ j, E'.image j = ((c j : ℤ) : ℝ) • E.image (u j) +
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) E.potential (S j))
    (hform : ∀ i ξ, E'.form i ξ = E.form (e i) ξ) :
    E'.HasClosedSign (σ * (∏ j, c j) * Equiv.Perm.sign (u.trans (finCongr hu.symm)) *
      Equiv.Perm.sign (e.trans (finCongr hn.symm))) := by
  obtain ⟨F, B, m, ψ, n, q⟩ := E
  obtain ⟨F', B', m', ψ', n', q'⟩ := E'
  dsimp only at hF' hB' hu hn u e c S hS hqS himage hform hB
  subst hF' hu hn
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
  have hψ' (j) : (fun z => (Φ z).inverse (ψ' j z)) = ((c j : ℤ) : ℝ) •
      (fun z => (Φ z).inverse (ψ (u j) z)) + dbarOperator (Fin.elim0 : Fin 0 → ℝ)
        (gaugePotential Φ B) fun z => (Φ z).inverse (S j z) := by
    rw [dbarOperator_gaugePotential hΦ.1 hΦ.2.1 B (hT j).2.1, hST]
    funext z
    simp [himage j]
  obtain ⟨hb', hr⟩ := relSign_exchange (U0 := closedSectionSpace) (T0 := closedTargetSpace)
    (realises_closed hB1).isLinearMap (fun ξ hξ => dbarOperator_mem_closedTargets hB1 hξ) hb
    (h := fun j => ⟨_, hT j⟩) (fun j => funext fun i => (congrArg (q i) (hST j)).trans (hqS _ _))
    hψ' fun ξ i => hform i _
  have key := hs.of_relSign hB1 hb hb'
  have e1 : (fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z =>
      (1 - t) • gaugePotential Φ B' z) = fun t => dbarOperator Fin.elim0 fun z =>
        (1 - t) • gaugePotential Φ B z := funext fun t => dbarOperator_eq_of_forall fun z hz => by
    rw [gaugePotential, gaugePotential, hB' z hz]
  have e2 : ((σ * (∏ j, c j) * Equiv.Perm.sign (u.trans (finCongr rfl)) *
      Equiv.Perm.sign (e.trans (finCongr rfl)) : ℤˣ) : ℤ) =
        ((∏ j, c j) * Equiv.Perm.sign u * Equiv.Perm.sign e : ℤˣ) * σ := by
    simp only [finCongr_refl, Equiv.trans_refl]
    push_cast
    ring
  change TransportSign _ _ _ _ _ _ _
  rw [e2, ← hr]
  exact e1 ▸ key

end EndProblem

end KnotContact

end
