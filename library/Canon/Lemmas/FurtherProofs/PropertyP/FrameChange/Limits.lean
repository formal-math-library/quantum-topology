/-
Solutions with insertions for frames which converge to a frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TorusInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.Count.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.ApproximateSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.NearClasses
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FiniteInsertions

/-!
# Solutions with insertions for converging frames

Let the frames of a path change only off the perturbation.  Solutions with insertions for frames
which converge to a frame `e` converge to a solution for `e`, or they have a limit of smaller
charge, which loses fewer conditions than charge.  In general position the second case does not
occur.

## Main definition

* `FurtherProofs.PropertyP.IsSolutionInFrame he hf P P' A D`: solutions for another frame.

## Main results

* `FurtherProofs.PropertyP.IsFramePath.exists_isClose_or_charge_add_lt`: limits.
* `FurtherProofs.PropertyP.IsFramePath.eventually_two_mul_card_le`: general position for frames
  near `e`.
* `FurtherProofs.PropertyP.IsFramePath.exists_isClose`: limits in general position.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {e f : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E₄ ∞ e univ} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- In the frame `f`, the connection `A` is a bounded solution of the equation with the term of the
perturbation `P` for the frame `e`, which is that of `P'`, and the linearised equation is `D`. -/
structure IsSolutionInFrame (he : IsLocalFrameOn I E₄ ∞ e univ) (hf : IsLocalFrameOn I E₄ ∞ f univ)
    (P : Perturbation (I := I) e q) (P' : Perturbation (I := I) f q) (A : Fin 4 → M → ℍ[ℝ])
    (D : TwistedJets (twistForm q) imaginaryForms hf →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) : Prop where
  isSameTerm : IsSameTerm he P P'
  hasCompactDomain : P'.HasCompactDomain
  support_eq : P'.support = P.support
  isConnection : IsConnection I q A
  isSolution : IsSolution hf P' (formIn he f A)
  exists_norm_le : ∃ K, ∀ i x, ‖formIn he f A i x‖ ≤ K
  isLinearization : IsLinearization hf P' (formIn he f A) D

variable [T2Space M] [Fintype G] {τ : M → ℝ} {ν : Type*} {Φ : ν → TorusEnd e G}
  {P : Perturbation (I := I) e q} {ι κ : Type*} [Fintype ι] [Fintype κ] {C : Insertions e G ι κ ℂ}
  {p : ℝ → Fin 4 → (x : M) → TangentSpace I x} {K : Set M}

omit [Fintype G] in
/-- Solutions for different frames which are close have the same charge. -/
theorem IsFrameNear.charge_eq_of_isClose {hf : IsLocalFrameOn I E₄ ∞ f univ} {δ : ℝ}
    (h : IsFrameNear he f K δ) (hδ : δ ≤ 1 / 8) (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    {A B : Fin 4 → M → ℍ[ℝ]} {P' : Perturbation (I := I) f q} (hA : IsConnection I q A)
    (hA' : IsSolution hf P' (formIn he f A)) (hB : IsSolution he P B) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup I q) {L : Set M} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (hL : IsClose e L (gaugeTransform e g A) B ε) : charge he A = charge he B := by
  have h1 := hA.gaugeTransform ht he hg
  rw [← charge_gaugeTransform hg hA]
  exact (hL.isNear hε h1 hB.isConnection).charge_eq hτ h1 hB.isConnection
    ((h.integrable_energyDensity hδ hA' hA).congr
      (ae_of_all _ fun x => (energyDensity_gaugeTransform hg hA x).symm)) hB.integrable

variable (h : IsFramePath he p K) (hK : IsCompact K) (hτ : IsEndSystem τ Φ) (ht : IsTwist e q)
  (hq : HasNoInvariants q) (hP : P.HasCompactDomain) {R : ℝ} (hPR : P.support ⊆ {x | τ x ≤ R})
  (hPK : Disjoint K (closure P.support)) (hC : C.IsAdmissible P)
  (hZ : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0})
  (hCG : ∀ x, {i | ∃ g : G, g • x ∈ C.region i}.ncard < Nat.card G) {t₀ : ℝ} (h0 : p t₀ = e)
  {c : ℝ} (hc : ∀ (t : ℝ) P' A D, IsSolutionInFrame he (h.isLocalFrameOn t) P P' A D →
    (D.toLinearMap.index : ℝ) = c + 2 * charge he A) (hgen : IsInGeneralPosition he P C)

include hτ ht hP h0 hc in
/-- The index at a solution for the frame `e`. -/
theorem IsFramePath.exists_isLinearization {B : Fin 4 → M → ℍ[ℝ]} (hB : IsSolution he P B)
    (hb : ∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) :
    ∃ D, IsLinearization he P B D ∧ (D.toLinearMap.index : ℝ) = c + 2 * charge he B := by
  have hτ' := hτ.isExhaustion he
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ he
  obtain ⟨N, hN⟩ := (hτ.hasTranslations he).exists_structureFunction_le he (hτ.isCompact_le 1)
  have hd : DenseRange (smoothJet (twistForm q) imaginaryForms he) :=
    denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ'
  have hD := isLinearization_sliceDeriv (P := P) ht hB.isConnection (memLp_top_deformationPotential
    (fun i => (hB.isConnection i).1.continuous) hN hb.choose_spec) (hτ'.isEmbedded he hS q) hd
  refine ⟨_, hD, ?_⟩
  subst h0
  exact hc t₀ P B _ ⟨⟨fun _ => by simp, fun _ _ => by simp⟩, hP, rfl, hB.isConnection, by simpa,
    by simpa, by simpa⟩

variable [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] [Finite ν] [Nonempty ν]
include h hK hτ ht hq hP hPR hPK hC hZ hCG h0

/-- **Limits of solutions with insertions for frames which converge to `e`.** -/
theorem IsFramePath.exists_isClose_or_charge_add_lt {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t₀))
    {P' : ∀ n, Perturbation (I := I) (p (s n)) q} {A : ℕ → Fin 4 → M → ℍ[ℝ]}
    {D : ∀ n, TwistedJets (twistForm q) imaginaryForms (h.isLocalFrameOn (s n)) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (p (s n)))}
    (hA : ∀ n, IsSolutionInFrame he (h.isLocalFrameOn (s n)) P (P' n) (A n) (D n)) {a : ℝ}
    (ha : ∀ n, charge he (A n) ≤ a) {J : Finset ι} {x : ℕ → ι → M}
    (hx : ∀ n, ∀ i ∈ J, x n i ∈ C.domain i ∧ C.value q (A n) (x n) i = 0) :
    ∃ (ψ : ℕ → ℕ) (x' : ι → M) (B : Fin 4 → M → ℍ[ℝ]), StrictMono ψ ∧
      (∀ i ∈ J, Tendsto (fun n => x (ψ n) i) atTop (𝓝 (x' i)) ∧ x' i ∈ C.domain i) ∧
      IsSolution he P B ∧ (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) ∧
      (((∀ i ∈ J, C.value q B x' i = 0) ∧ ∃ g : ℕ → M → ℍ[ℝ], ∀ n,
        g n ∈ gaugeGroup I q ∧ ∃ L, IsClose e L (gaugeTransform e (g n) (A (ψ n))) B (2⁻¹ ^ n)) ∨
      ∃ J' ⊆ J, (∀ i ∈ J', C.value q B x' i = 0) ∧ charge he B + J.card < a + J'.card) := by
  have hτ' := hτ.isExhaustion he
  obtain ⟨V, hV⟩ := hτ.exists_frameVolume_le he
  obtain ⟨χ, hχ⟩ := hτ'.exists_isSlowCutoff hτ.smul hV
  obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ he
  obtain ⟨N, hN⟩ := (hτ.hasTranslations he).exists_structureFunction_le he (hτ.isCompact_le 1)
  obtain ⟨𝓑, hQ⟩ := hτ.exists_hasQuietEnds he ht hq hP hPR
  have := isLocallyFiniteMeasure_frameVolume he
  have hPv : frameVolume e P.support ≠ ⊤ :=
    ((measure_mono hPR).trans_lt (hτ.isCompact_le R).measure_lt_top).ne
  have hl : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hnear : ∀ δ > 0, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), IsFrameNear he (p (s n)) K δ :=
    fun δ hδ => by
      subst h0
      exact (hs.eventually (h.eventually_isFrameNear hK t₀ hδ)).filter_mono hl
  obtain ⟨ε₀, hε₀, happ⟩ := h.exists_isApproximateSolution hK hτ.contMDiff.continuous hPv hPK
    (hs.mono_left hl) hnear (fun n => (hA n).isSameTerm) (fun n => (hA n).isConnection)
    (fun n => (hA n).isSolution) (.of_forall ha)
  obtain ⟨r, hr⟩ := (hK.image hτ.contMDiff.continuous).bddAbove
  obtain ⟨ψ, x', B, hψ, -, h1, h2, h3, h4⟩ := hQ.exists_isClose_or_charge_add_lt ht hχ hτ' hτ.smul
    hN hS (fun x => hτ.hasOuterExtension he ht (Classical.arbitrary ν) x) hPv
    (hC.isFamily (Λ := ℝ) 1) hZ (T := C.region)
    (fun i k x hx hk s hs => hC.point_mem i k (hC.domain_subset i hx.1) hk s hs) hCG hl hε₀ happ
    (R := r) ((hnear (1 / 8) (by norm_num)).mono fun n hn x hx i =>
      hn.selfDualCurvature_add_eq_zero (hA n).isSameTerm (hA n).isConnection
        (fun hxK => (hr (mem_image_of_mem τ hxK)).not_gt hx)
        ((hA n).isSolution.selfDualCurvature_add i x))
    (.of_forall ha) (s := fun _ => (0 : ℝ)) tendsto_const_nhds (J := J) (x := x)
    (fun n i hi => ⟨(hx n i hi).1, congrArg Prod.snd (hx n i hi).2⟩) fun n i hi => (hx n i hi).2
  refine ⟨ψ, x', B, hψ, fun i hi => ⟨h1 i hi, ?_⟩, h2, h3, h4⟩
  exact ((hZ i).isClosed.mem_of_tendsto (h1 i hi) (.of_forall fun n =>
    ⟨(hx _ i hi).1, congrArg Prod.snd (hx _ i hi).2⟩)).1

include hc hgen

/-- **General position for frames near `e`**: the index is at least twice the number of the
conditions which hold. -/
theorem IsFramePath.eventually_two_mul_card_le : ∀ᶠ t in 𝓝 t₀, ∀ P' A D (x : ι → M) (J : Finset ι),
    IsSolutionInFrame he (h.isLocalFrameOn t) P P' A D →
    (∀ i ∈ J, x i ∈ C.domain i ∧ C.value q A x i = 0) →
      2 * (J.card : ℤ) ≤ D.toLinearMap.index := by
  have key : ∀ {B : Fin 4 → M → ℍ[ℝ]} {x : ι → M} {J : Finset ι}, IsSolution he P B →
      (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) → (∀ i ∈ J, x i ∈ C.domain i ∧ C.value q B x i = 0) →
        (2 * J.card : ℝ) ≤ c + 2 * charge he B := fun {B x J} hB hb hJ => by
    obtain ⟨D, hD, hDc⟩ := h.exists_isLinearization hτ ht hP h0 hc hB hb
    rw [← hDc]
    exact_mod_cast hgen.two_mul_card_le hB hb hD hJ
  have h1 : ∀ J : Finset ι, ∀ᶠ t in 𝓝 t₀, ∀ P' A D (x : ι → M),
      IsSolutionInFrame he (h.isLocalFrameOn t) P P' A D →
      (∀ i ∈ J, x i ∈ C.domain i ∧ C.value q A x i = 0) →
        2 * (J.card : ℤ) ≤ D.toLinearMap.index := fun J => by
    by_contra hnot
    obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
    push Not at hbad
    choose P' A D x hA hx hlt using hbad
    have ha : ∀ n, charge he (A n) ≤ (2 * J.card - 1 - c) / 2 := fun n => by
      have h1 := hc (s n) _ _ _ (hA n)
      have h2 : ((D n).toLinearMap.index : ℝ) ≤ 2 * J.card - 1 := by
        exact_mod_cast Int.le_sub_one_of_lt (hlt n)
      linarith
    obtain ⟨ψ, x', B, hψ, hx', hB', hb', ⟨h1, g, hg⟩ | ⟨J', hJ', h1, h2⟩⟩ :=
      h.exists_isClose_or_charge_add_lt hK hτ ht hq hP hPR hPK hC hZ hCG h0 hs hA ha hx
    · obtain ⟨n, hn⟩ : ∃ n, IsFrameNear he (p (s (ψ n))) K (1 / 8) := by
        subst h0
        exact ((hs.comp hψ.tendsto_atTop).eventually (h.eventually_isFrameNear hK t₀
          (by norm_num))).exists
      obtain ⟨hgn, L, hL⟩ := hg n
      have h5 := hn.charge_eq_of_isClose le_rfl (hτ.isExhaustion he) ht (hA (ψ n)).isConnection
        (hA (ψ n)).isSolution hB' hgn (by simp) hL
      linarith [ha (ψ n), key hB' hb' fun i hi => ⟨(hx' i hi).2, h1 i hi⟩]
    · linarith [key hB' hb' fun i hi => ⟨(hx' i (hJ' hi)).2, h1 i hi⟩]
  filter_upwards [eventually_all.2 h1] with t h2 P' A D x J hA hx
  exact h2 J P' A D x hA hx

/-- **Solutions with insertions for converging frames** converge to a regular solution, if the index
is twice the number of the insertions. -/
theorem IsFramePath.exists_isClose {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t₀))
    {P' : ∀ n, Perturbation (I := I) (p (s n)) q} {A : ℕ → Fin 4 → M → ℍ[ℝ]}
    {D : ∀ n, TwistedJets (twistForm q) imaginaryForms (h.isLocalFrameOn (s n)) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (p (s n)))}
    (hA : ∀ n, IsSolutionInFrame he (h.isLocalFrameOn (s n)) P (P' n) (A n) (D n))
    (hι : ∀ n, (D n).toLinearMap.index = 2 * (Fintype.card ι : ℤ)) {x : ℕ → ι → M}
    (hx : ∀ n i, x n i ∈ C.domain i) (hval : ∀ n, C.value q (A n) (x n) = 0) :
    ∃ (ψ : ℕ → ℕ) (x' : ι → M) (B : Fin 4 → M → ℍ[ℝ]) (g : ℕ → M → ℍ[ℝ]), StrictMono ψ ∧
      Tendsto (x ∘ ψ) atTop (𝓝 x') ∧ (∀ i, x' i ∈ C.domain i) ∧ IsSolution he P B ∧
      (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) ∧ C.value q B x' = 0 ∧ IsRegularInsertion he P C B x' ∧
      ∀ n, g n ∈ gaugeGroup I q ∧
        ∃ L, IsClose e L (gaugeTransform e (g n) (A (ψ n))) B (2⁻¹ ^ n) := by
  have ha : ∀ n, charge he (A n) = (2 * Fintype.card ι - c) / 2 := fun n => by
    have h1 := hc (s n) _ _ _ (hA n)
    rw [hι n] at h1
    push_cast at h1
    linarith
  obtain ⟨ψ, x', B, hψ, hx', hB', hb', ⟨h1, g, hg⟩ | ⟨J', hJ', h1, h2⟩⟩ :=
    h.exists_isClose_or_charge_add_lt hK hτ ht hq hP hPR hPK hC hZ hCG h0 hs hA
      (fun n => (ha n).le) (J := Finset.univ) fun n i _ => ⟨hx n i, congrFun (hval n) i⟩
  · have h2 : C.value q B x' = 0 := funext fun i => h1 i (Finset.mem_univ i)
    have h3 : ∀ i, x' i ∈ C.domain i := fun i => (hx' i (Finset.mem_univ i)).2
    refine ⟨ψ, x', B, g, hψ, tendsto_pi_nhds.2 fun i => (hx' i (Finset.mem_univ i)).1, h3, hB', hb',
      h2, ?_, hg⟩
    obtain ⟨n, hn⟩ : ∃ n, IsFrameNear he (p (s (ψ n))) K (1 / 8) := by
      subst h0
      exact ((hs.comp hψ.tendsto_atTop).eventually (h.eventually_isFrameNear hK t₀
        (by norm_num))).exists
    obtain ⟨hgn, L, hL⟩ := hg n
    have h5 := hn.charge_eq_of_isClose le_rfl (hτ.isExhaustion he) ht (hA (ψ n)).isConnection
      (hA (ψ n)).isSolution hB' hgn (by simp) hL
    obtain ⟨D, hD, hDc⟩ := h.exists_isLinearization hτ ht hP h0 hc hB' hb'
    refine hgen.isRegularInsertion hB' hb' hD h3 h2 ?_
    have h6 : (D.toLinearMap.index : ℝ) = 2 * Fintype.card ι := by
      rw [hDc, ← h5, ha]
      ring
    exact_mod_cast h6
  · obtain ⟨D, hD, hDc⟩ := h.exists_isLinearization hτ ht hP h0 hc hB' hb'
    have h3 : ((2 * J'.card : ℤ) : ℝ) ≤ D.toLinearMap.index := Int.cast_le.2
      (hgen.two_mul_card_le hB' hb' hD fun i hi => ⟨(hx' i (hJ' hi)).2, h1 i hi⟩)
    rw [Finset.card_univ] at h2
    push_cast at h3
    linarith

end FurtherProofs.PropertyP
