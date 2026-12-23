/-
Solutions with insertions in general position are finite in number.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TorusInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Overlap
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FiniteInsertions

/-!
# Finitely many solutions

On a manifold with torus ends, there are finitely many classes of solutions with insertions in
general position, if the index is twice the number of the insertions.

## Main results

* `FurtherProofs.PropertyP.isLinearization_deformationOperator`: the linearised equation without
  perturbation.
* `FurtherProofs.PropertyP.IsInGeneralPosition.finite_quotient`: finitely many classes.
* `FurtherProofs.PropertyP.IsCountData.finite_quotient`: the data for the number of a space.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]} {A₀ : Fin 4 → M → ℍ[ℝ]}

/-- **The linearised equation without perturbation.** -/
theorem isLinearization_deformationOperator (ht : IsTwist e q) (hA : IsConnection I q A₀)
    (hm : MemLp (deformationPotential he A₀) ∞ (frameVolume e)) :
    IsLinearization he (0 : Perturbation (I := I) e q) A₀ (deformationOperator ht hA hm) :=
  fun J w h => by
    filter_upwards [coeFn_deformationOperator ht hA hm J, h.ae_eq] with x h1 h2
    have h3 : (0 : Perturbation (I := I) e q).deriv A₀ (components w) = 0 := rfl
    rw [h1, h2, h3, selfDualForm_zero, add_zero]

variable [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] {ν : Type*} [Finite ν] [Nonempty ν]
  {τ : M → ℝ} {Ψ : ν → TorusEnd e G} {P : Perturbation (I := I) e q}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {C : Insertions e G ι κ ℂ}

/-- **Solutions with insertions in general position** are finite in number modulo gauge
transformations, if the index is twice the number of the insertions. -/
theorem IsInGeneralPosition.finite_quotient (h : IsInGeneralPosition he P C)
    (hτ : IsEndSystem τ Ψ) (ht : IsTwist e q) (hq : HasNoInvariants q) (hdom : P.HasCompactDomain)
    {R : ℝ} (hPR : P.support ⊆ {x | τ x ≤ R}) (hC : C.IsAdmissible P)
    (hZ : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0})
    (hCG : ∀ x, {i | ∃ g : G, g • x ∈ C.region i}.ncard < Nat.card G) {c : ℝ}
    (hc : ∀ A D, IsSolution he P A → (∃ K, ∀ i x, ‖A i x‖ ≤ K) → IsLinearization he P A D →
      (D.toLinearMap.index : ℝ) = c + 2 * charge he A)
    (hA : IsConnection I q A₀) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    (hind : ∃ D, IsLinearization he (0 : Perturbation (I := I) e q) A₀ D ∧
      D.toLinearMap.index = 2 * Fintype.card ι) :
    Finite (Quotient (insertionSetoid he P C A₀)) := by
  have hτ' := hτ.isExhaustion he
  have : Fact (IsTwist e q) := ⟨ht⟩
  obtain ⟨V, hV⟩ := hτ.exists_frameVolume_le he
  obtain ⟨χ, hχ⟩ := hτ'.exists_isSlowCutoff hτ.smul hV
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ he
  have hN := (hτ.hasTranslations he).exists_structureFunction_le he (hτ.isCompact_le 1)
  have hbdd : ∀ {A}, IsConnection I q A → (∃ K, ∀ i x, ‖A i x‖ ≤ K) →
      MemLp (deformationPotential he A) ∞ (frameVolume e) := fun hA hb =>
    memLp_top_deformationPotential (fun i => (hA i).1.continuous) hN.choose_spec hb.choose_spec
  have hC₁ := hτ'.isEmbedded he hS q
  have hd : DenseRange (smoothJet (twistForm q) imaginaryForms he) :=
    denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ'
  have hP := isPerturbationPath_const (Λ := ℝ) P
  have hF := hτ.isFredholmFamily hP (fun _ => hdom) hN hA₀ ht hC₁ hd hA (hbdd hA hA₀) (by simp) hq
    fun _ => hPR
  obtain ⟨D, hD, hDι⟩ := hind
  rw [← hD.eq hd (isLinearization_deformationOperator ht hA (hbdd hA hA₀)), hDι] at hF
  have hlin : ∀ z : SolutionSpace he (fun _ : ℝ => P) A₀, IsLinearization he P z.form
      (z.linearisation hP hN hA₀ ht hC₁ hd ∘L .inr ℝ ℝ _) := fun z => by
    rw [SolutionSpace.linearisation_comp_inr]
    exact isLinearization_sliceDeriv ht z.isSolution.isConnection _ hC₁ hd
  refine finite_quotient_insertionSetoid hC hN hA₀ hC₁ hd (fun z hz => ?_) hF hτ' hχ hS
    fun y hy => ?_
  · let w : SolutionSpace he (fun _ : ℝ => P) A₀ := ⟨0, z.1, hz.1.1, hz.1.2⟩
    exact h.isRegularInsertion hz.1.1 (w.exists_norm_form_le hA₀) (hlin w) hz.2.1 hz.2.2
      (hF.index_eq w)
  · refine hτ.exists_tendsto_smul_insertions hq hP (fun _ => hdom) (fun _ => hPR)
      (fun k => k.elim0) (hC.isFamily 1) isCompact_singleton
      (L := fun i => {x | x ∈ C.domain i ∧ C.place i x = 0}) (T := C.region) hZ (fun i x hx => hx.1)
      (fun _ _ i x hx h0 => ⟨hx, h0⟩)
      (fun i k x hx hk s hs => hC.point_mem i k (hC.domain_subset i hx.1) hk s hs) hCG
      (fun t _ B J x hB hb hJ z => ?_) y hy
    have hD' := isLinearization_sliceDeriv (P := P) ht hB.isConnection (hbdd hB.isConnection hb) hC₁
      hd
    have h1 := h.two_mul_card_le hB hb hD' hJ
    have h2 := hc B _ hB hb hD'
    have h3 := hc z.form _ z.isSolution (z.exists_norm_form_le hA₀) (hlin z)
    rw [hF.index_eq z] at h3
    push_cast at h3
    have h4 : (2 * J.card : ℝ) ≤ c + 2 * charge he B := h2 ▸ (mod_cast h1)
    linarith

end General

section Places

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {Y : Piece G q} {l : List (Place Y)} {κ : Type}
  {C : Insertions Y.frame G (Fin l.length) κ ℂ} (h : C.IsAt l)
include h

/-- The places of insertions are compact. -/
theorem Insertions.IsAt.isCompact_zeros (i : Fin l.length) :
    IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0} := by
  have h1 := ((h.isCompact i).inter_right (isClosed_eq continuous_fst continuous_const :
    IsClosed {z : ℝ × Y | z.1 = 1})).image continuous_snd
  convert h1 using 1
  refine Set.ext fun x => ⟨fun hx => ⟨(1, x), ⟨⟨by simp, hx.1, by simp [hx.2]⟩, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨⟨t, x⟩, ⟨⟨-, h2, h3⟩, rfl : t = 1⟩, rfl⟩
  exact ⟨h2, by simpa using h3⟩

/-- Each orbit meets at most two regions. -/
theorem Insertions.IsAt.ncard_le (x : Y) : {i | ∃ g : G, g • x ∈ C.region i}.ncard ≤ 2 := by
  have h1 : {i | ∃ g : G, g • x ∈ C.region i} ⊆
      {i | x ∈ C.domain i} ∪ {i | x ∈ C.region i \ C.domain i} := by
    rintro i ⟨g, hg⟩
    have h2 := h.smul_mem_region i g⁻¹ hg
    rw [inv_smul_smul] at h2
    by_cases h3 : x ∈ C.domain i
    exacts [.inl h3, .inr ⟨h2, h3⟩]
  exact (ncard_le_ncard h1).trans ((ncard_union_le _ _).trans
    (add_le_add (ncard_setOf_mem_le_one (fun _ _ => h.disjoint_domain) x)
      (ncard_setOf_mem_le_one (fun _ _ => h.disjoint_region) x)))

end Places

/-- **The data for the number of a space**: there are finitely many classes of solutions with
insertions. -/
theorem IsCountData.finite_quotient {X : TwistedSpace} {l : List (Place X.toPiece)} {κ : Type}
    [Fintype κ] {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
    {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ} {A₀ : Fin 4 → X → ℍ[ℝ]}
    (h : IsCountData X l P C A₀) (hX : X.IsConnected) {c : ℝ}
    (hc : ∀ A D, IsSolution X.isLocalFrameOn P A → (∃ K, ∀ i x, ‖A i x‖ ≤ K) →
      IsLinearization X.isLocalFrameOn P A D →
        (D.toLinearMap.index : ℝ) = c + 2 * charge X.isLocalFrameOn A) :
    Finite (Quotient (insertionSetoid X.isLocalFrameOn P C A₀)) := by
  have := hX.preconnectedSpace
  have : Nonempty (Fin X.card) := ⟨0, hX.1⟩
  obtain ⟨r, S, hS⟩ := h.exists_isSlicedBy
  refine h.isInGeneralPosition.finite_quotient X.isEndSystem X.isTwist hasNoInvariants_pairTwist
    h.hasCompactDomain (R := r) hS.le_of_mem h.isAdmissible h.isAt.isCompact_zeros
    (fun x => (h.isAt.ncard_le x).trans_lt ?_) hc h.isTrivialFarOut.isConnection
    h.isTrivialFarOut.exists_norm_le ?_
  · simp
  · simpa using h.exists_index_eq

end FurtherProofs.PropertyP
