/-
The strata of lowest dimension for adjustable classes of families of equations with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Adjustable
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SameEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SameFamily

/-!
# Strata of lowest dimension

A sequence of solutions at which conditions hold may only lose dimension in the limit.  So in the
strata of the lowest dimension with solutions it has a limit in its class.

## Main results

* `FurtherProofs.PropertyP.IsAdjustable.index_eq`: the dimension is the index.
* `FurtherProofs.PropertyP.IsAdjustable.exists_isClose`: limits.
* `FurtherProofs.PropertyP.IsAdjustable.eventually_leDim`: small terms and small changes of the
  conditions give no solutions in new strata or new classes.
* `FurtherProofs.PropertyP.IsAdjustable.exists_finset_inClass`: finitely many classes.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {ι κ ν T : Type*} [Fintype κ] [Fintype ν] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [T2Space M] [Fintype G] [Fintype ι] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)]
  {hC₁ : IsEmbedded he q C₁} {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {C : Insertions e G ι κ ℂ} {L : Adjustment C ν} {F : ι → κ → Set M} {W : T → ι → κ → M → ℝ}
  {φ : T → ι → M → ℂ} {ρ : T → ℝ} {K : Set T} {S : Set (FiniteTerm I e q)}
  {dim : (Fin 4 → M → ℍ[ℝ]) → ℤ} {𝒜 : Set (T → Perturbation (I := I) e q)}

namespace IsAdjustable

variable (h : IsAdjustable hN hC₁ hd L F W φ ρ K S dim 𝒜) {P : T → Perturbation (I := I) e q}
  (hP : P ∈ 𝒜) {p₀ : (ι → ν → ℝ) × (ι → ℂ)} {n : ℤ}
  (hn : ∀ t ∈ K, (L.insertions W φ ρ (p₀, t)).LeDim he (P t) dim n)

include h in
/-- The points at which changed conditions hold lie in the supports of the cutoffs. -/
theorem mem_tsupport_cutoff {t : T} (ht : t ∈ K) {p : (ι → ν → ℝ) × (ι → ℂ)}
    {A : Fin 4 → M → ℍ[ℝ]} {J : Finset ι} {x : ι → M}
    (hx : (L.insertions W φ ρ (p, t)).Holds q A J x) {i : ι} (hi : i ∈ J) :
    x i ∈ tsupport (L.cutoff i) :=
  Insertions.mem_tsupport_of_addShifts_eq_zero
    (fun h0 => (h.cutoff_eq_one i ht (hx i hi).1 h0).self_of_nhds) (congrArg Prod.snd (hx i hi).2)

include h hP in
/-- The dimension is the index of the linearised equation. -/
theorem index_eq {t : T} (ht' : t ∈ K) {A : Fin 4 → M → ℍ[ℝ]} (hA : IsSolution he (P t) A)
    (hb : ∃ b, ∀ i x, ‖A i x‖ ≤ b) {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hD : IsLinearization he (P t) A D) : D.toLinearMap.index = dim A := by
  obtain ⟨m, Q, c, hPQ, -, hF⟩ := h.exists_isFredholmFamily hP
  let z : SolutionSpace he P A := ⟨t, A, hA, .refl A⟩
  have h1 := (isLinearization_congr (P := P t) (fun _ => by
    simp [z, SolutionSpace.withTerms, termFamily, Perturbation.addTerms_toFun]) ht.out hC₁ hd
      hA.isConnection (z.memLp_deformationPotential hN hb)).1
        ((z.withTerms (fun m : (∅ : Finset (FiniteTerm I e q)) => m.1.1)
          ρ).isLinearization_linearisation (hPQ.termFamily (fun m => m.1.2)
            (h.contDiff.of_le one_le_two)) hN hb hC₁ hd ht.out)
  rw [hD.eq hd h1]
  exact (hF hb ht' hA ∅ (by simp)).index_eq (z.withTerms _ ρ)

include h hP in
/-- Where `ρ` vanishes, the strata of negative dimension are empty. -/
theorem leDim_zero {t : T} (ht' : t ∈ K) (h0 : ρ t = 0) :
    (C.vary (W t) (φ t)).LeDim he (P t) dim 0 := fun A hA hb J x hx => by
  let z : SolutionSpace he P A := ⟨t, A, hA, .refl A⟩
  have hD := isLinearization_sliceDeriv (P := P t) ht.out hA.isConnection
    (z.memLp_deformationPotential hN hb) hC₁ hd
  rw [zero_add, ← h.index_eq hP ht' hA hb hD]
  exact (h.isInGeneralPosition hP ht' h0).two_mul_card_le hA hb hD hx

variable {R : Finset (FiniteTerm I e q)} (hR : ↑R ⊆ S)

include h hP hR in
/-- The terms vanish in the regions. -/
theorem disjoint_support_termFamily (i : ι) (w : R → ℝ) (t : T) :
    Disjoint (C.region i) (termFamily P (fun m : R => m.1.1) ρ (w, t)).support :=
  (disjoint_union_right.2 ⟨h.disjoint_support i t hP, disjoint_iUnion_right.2 fun m : R =>
    h.disjoint_term i (hR m.2)⟩).mono_right Perturbation.support_addTerms_subset

include h hP hn hR in
/-- **Limits in the strata of lowest dimension.** -/
theorem exists_isClose {w : ℕ → R → ℝ} {p : ℕ → (ι → ν → ℝ) × (ι → ℂ)} {t : ℕ → T}
    {A : ℕ → Fin 4 → M → ℍ[ℝ]} {J : Finset ι} {x : ℕ → ι → M} (hw : Tendsto w atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 p₀)) (htK : ∀ k, t k ∈ K)
    (hA : ∀ k, IsSolution he (termFamily P (fun m : R => m.1.1) ρ (w k, t k)) (A k))
    (hb : ∀ k, ∃ b, ∀ i x, ‖A k i x‖ ≤ b) (hdim : ∀ k, dim (A k) ≤ n + 2 * J.card)
    (hx : ∀ k, (L.insertions W φ ρ (p k, t k)).Holds q (A k) J (x k)) :
    ∃ (ψ : ℕ → ℕ) (t' : T) (x' : ι → M) (B : Fin 4 → M → ℍ[ℝ]), StrictMono ψ ∧ t' ∈ K ∧
      Tendsto (t ∘ ψ) atTop (𝓝 t') ∧ (∀ i ∈ J, Tendsto (fun k => x (ψ k) i) atTop (𝓝 (x' i))) ∧
      IsSolution he (P t') B ∧ (∃ b, ∀ i x, ‖B i x‖ ≤ b) ∧
      (L.insertions W φ ρ (p₀, t')).Holds q B J x' ∧ ∃ g : ℕ → M → ℍ[ℝ], ∀ k,
        g k ∈ gaugeGroup I q ∧ ∃ L, IsClose e L (gaugeTransform e (g k) (A (ψ k))) B (2⁻¹ ^ k) := by
  have hx' : ∀ k, ∀ i ∈ J, x k i ∈ tsupport (L.cutoff i) := fun k i hi =>
    h.mem_tsupport_cutoff (htK k) (hx k) hi
  obtain ⟨ψ, t', x', B, hψ, ht', hlim, hlim', hB, hBb, h1⟩ := h.exists_limit hP hR hw hp htK hA hb
    hdim fun k i hi => ⟨hx' k i hi, (hx k i hi).2⟩
  have h2 : ∀ i ∈ J, x' i ∈ C.domain i := fun i hi => L.tsupport_cutoff_subset i
    ((isClosed_tsupport _).mem_of_tendsto (hlim' i hi) (.of_forall fun k => hx' _ i hi))
  obtain ⟨h3, h4⟩ | ⟨J', hJ, h3, h4⟩ := h1
  · exact ⟨ψ, t', x', B, hψ, ht', hlim, hlim', hB, hBb, fun i hi => ⟨h2 i hi, h3 i hi⟩, h4⟩
  · have h5 := hn t' ht' hB hBb J' x' fun i hi => ⟨h2 i (hJ hi), h3 i hi⟩
    omega

include h hP hR in
/-- The solutions for small coefficients. -/
theorem eventually_mem_boundedSolutions : ∀ᶠ w in 𝓝 (0 : R → ℝ), ∀ t ∈ K, ∀ A,
    IsSolution he (termFamily P (fun m : R => m.1.1) ρ (w, t)) A → (∃ b, ∀ i x, ‖A i x‖ ≤ b) →
      A ∈ boundedSolutions he 𝒜 K :=
  (h.termFamily_mem hP hR).mono fun _ hw t ht _ hA hb => ⟨hb, _, hw, t, ht, hA⟩

include h hP hn hR in
/-- **Small terms and small changes of the conditions** give no solutions in strata of lower
dimension, and in the strata of the lowest dimension they give no solutions in new classes. -/
theorem eventually_leDim {Z : Finset ι → (Fin 4 → M → ℍ[ℝ]) → Prop}
    (hZ : ∀ J, ∀ A ∈ boundedSolutions he 𝒜 K, ∀ B ∈ boundedSolutions he 𝒜 K, InClass e q B A →
      Z J B → Z J A)
    (hnZ : ∀ t ∈ K, ∀ A, IsSolution he (P t) A → (∃ b, ∀ i x, ‖A i x‖ ≤ b) → ∀ J x,
      (L.insertions W φ ρ (p₀, t)).Holds q A J x → dim A = n + 2 * J.card → Z J A) :
    ∀ᶠ r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) in 𝓝 (0, p₀), ∀ t ∈ K, ∀ A,
      IsSolution he (termFamily P (fun m : R => m.1.1) ρ (r.1, t)) A →
      (∃ b, ∀ i x, ‖A i x‖ ≤ b) → ∀ J x, (L.insertions W φ ρ (r.2, t)).Holds q A J x →
        n + 2 * J.card ≤ dim A ∧ (dim A = n + 2 * J.card → Z J A) := by
  suffices h' : ∀ J : Finset ι, ∀ᶠ r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) in 𝓝 (0, p₀),
      ∀ t ∈ K, ∀ A, IsSolution he (termFamily P (fun m : R => m.1.1) ρ (r.1, t)) A →
      (∃ b, ∀ i x, ‖A i x‖ ≤ b) → ∀ x, (L.insertions W φ ρ (r.2, t)).Holds q A J x →
        n + 2 * J.card ≤ dim A ∧ (dim A = n + 2 * J.card → Z J A) by
    filter_upwards [eventually_all.2 h'] with r hr t ht A hA hb J x hx using hr J t ht A hA hb x hx
  intro J
  by_contra hf
  obtain ⟨r, hr, hf⟩ := exists_seq_forall_of_frequently (not_eventually.1 hf)
  push Not at hf
  choose t ht' A hA hb x hx hf using hf
  have hr1 : Tendsto (fun k => (r k).1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp hr
  obtain ⟨ψ, t', x', B, hψ, ht'', -, -, hB, hBb, hJ, g, hg⟩ := h.exists_isClose hP hn hR hr1
    ((continuous_snd.tendsto _).comp hr) ht' hA hb (fun k => by
      by_contra! h1
      exact absurd ((hf k h1.le).1) h1.ne') hx
  obtain ⟨k, hk⟩ := ((hr1.comp hψ.tendsto_atTop).eventually
    (h.eventually_mem_boundedSolutions hP hR)).exists
  have h1 := hk _ (ht' _) _ (hA (ψ k)) (hb _)
  have h2 : B ∈ boundedSolutions he 𝒜 K := ⟨hBb, P, hP, t', ht'', hB⟩
  obtain ⟨hgk, L', hL'⟩ := hg k
  have h3 : InClass e q B (A (ψ k)) := ⟨g k, hgk, hL'.isNear (ENNReal.pow_ne_top (by simp))
    ((hA _).gaugeTransform hgk ht.out).isConnection hB.isConnection⟩
  have h4 := hn t' ht'' hB hBb J x' hJ
  have h5 := h.dim_eq h1 h2 h3
  obtain ⟨h6, h7⟩ := hf (ψ k) (h5 ▸ h4)
  exact h7 (hZ J _ h1 _ h2 h3 (hnZ t' ht'' B hB hBb J x' hJ (h5 ▸ h6)))

include h hP hn in
/-- **Finitely many classes** contain the solutions in the strata of lowest dimension. -/
theorem exists_finset_inClass (J : Finset ι) : ∃ s : Finset (Fin 4 → M → ℍ[ℝ]),
    (∀ B ∈ s, (∃ b, ∀ i x, ‖B i x‖ ≤ b) ∧ dim B = n + 2 * J.card ∧
      ∃ t ∈ K, IsSolution he (P t) B) ∧
    ∀ t ∈ K, ∀ A, IsSolution he (P t) A → (∃ b, ∀ i x, ‖A i x‖ ≤ b) → ∀ x,
      (L.insertions W φ ρ (p₀, t)).Holds q A J x → dim A = n + 2 * J.card →
        ∃ B ∈ s, InClass e q B A := by
  by_contra! hf
  obtain ⟨A, hA, hA'⟩ := exists_seq_of_forall_finset_exists
    (fun A => (∃ b, ∀ i x, ‖A i x‖ ≤ b) ∧ dim A = n + 2 * J.card ∧ ∃ t ∈ K,
      IsSolution he (P t) A ∧ ∃ x, (L.insertions W φ ρ (p₀, t)).Holds q A J x)
    (fun B A => ¬InClass e q B A) fun s hs => by
      obtain ⟨t, ht', A, hA, hb, x, hx, hdim, h1⟩ := hf s fun B hB => ⟨(hs B hB).1, (hs B hB).2.1,
        (hs B hB).2.2.imp fun t h => ⟨h.1, h.2.1⟩⟩
      exact ⟨A, ⟨hb, hdim, t, ht', hA, x, hx⟩, h1⟩
  choose hb hdim t ht' hA x hx using hA
  have hsol : ∀ k, IsSolution he (termFamily P (fun m : (∅ : Finset (FiniteTerm I e q)) => m.1.1) ρ
      (0, t k)) (A k) := fun k =>
    (hA k).congr (by simp [termFamily, Perturbation.addTerms_toFun])
  obtain ⟨ψ, t', x', B, hψ, ht'', -, -, hB, hBb, hJ, g, hg⟩ := h.exists_isClose hP hn
    (R := ∅) (by simp) (w := fun _ => 0) tendsto_const_nhds tendsto_const_nhds ht' hsol hb
      (fun k => (hdim k).le) hx
  have h3 : ∀ k, InClass e q B (A (ψ k)) := fun k => by
    obtain ⟨hgk, L', hL'⟩ := hg k
    exact ⟨g k, hgk, hL'.isNear (ENNReal.pow_ne_top (by simp))
      ((hA _).gaugeTransform hgk ht.out).isConnection hB.isConnection⟩
  exact hA' _ _ (hψ one_pos) ((h3 1).trans (h3 0).symm)

end IsAdjustable

end FurtherProofs.PropertyP
