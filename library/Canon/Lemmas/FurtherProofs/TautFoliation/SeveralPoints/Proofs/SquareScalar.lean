/-
The square of the differential with one variable for each basepoint is one multiple of the identity.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.ScalarConstant
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleInputs

/-!
# The square of the differential of a diagram with several basepoints

A diagram of a rational homology sphere has an integral grading of its generators, but two of them
need not be joined by a class of discs.  For an admissible diagram with such a grading and at least
two basepoints the square of the differential with one variable for each basepoint is, at every good
path, one combination of the variables times the identity.

## Main results

* `FurtherProofs.TautFoliation.squareScalar_eq`: the diagonal of the square does not depend on the
  generator.
* `FurtherProofs.TautFoliation.exists_sq_eq`: the square is a multiple of the identity.
-/

open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Link
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.TautFoliation

variable {k : ℕ} {P : LinkPointed k} {M : P.D.Generator → ℤ}

/-- The facts about squares at a good path of an admissible diagram with a grading. -/
theorem squareFacts (hadm : P.D.IsAdmissible) (hM : IsMaslovRule P.D M) {A : AnalyticData P.D}
    {J : P.Path} (hJ : LinkPointed.IsGood P A J) : SquareFacts P.D J :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  squareFacts_of_isMinusRegular A (p := 3) (by norm_num) (by norm_num) hadm (J := ⟨J, hJ.1⟩) hJ.2 hM

/-- The diagonals of the squares at two good paths agree at exponents that include the
basepoints. -/
theorem squareScalar_eq_of_isGood (hadm : P.D.IsAdmissible) (hM : IsMaslovRule P.D M)
    {A A' : AnalyticData P.D} {J J' : P.Path} (hJ : LinkPointed.IsGood P A J)
    (hJ' : LinkPointed.IsGood P A' J') {l : ℕ} {W : Fin l → P.D.Surface}
    (hW : ∀ i, W i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hWw : ∀ m, ∃ i, W i = P.D.w m) (x : P.D.Generator) :
    squareScalar P.D J W x = squareScalar P.D J' W x := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hsame : ∀ (B : AnalyticData P.D) (K K' : P.Path), LinkPointed.IsGood P B K →
      LinkPointed.IsGood P B K' → squareScalar P.D K W x = squareScalar P.D K' W x := by
    intro B K K' h h'
    have hlow : ∀ {K : P.Path}, LinkPointed.IsGood P B K →
        MinusContinuation.HasRegularLowDiscs 3 K := fun {K} h =>
      ⟨fun x y => B.finite_indexOneDiscs_of_sum h2 h3 h.1 h.2 hadm hM x y,
        fun x y φ _ _ _ u hu hne => B.isRegularDisc_of_isMinusRegular h.1 h.2
          (TR.mem_moduliSpace_iff_isDisc (A := B) (J := ⟨K, h.1⟩).1 hu).1 hne⟩
    obtain ⟨L, hjoin, hL, hreg⟩ :=
      FloerAnalysis.Continuation.exists_genericFamily B h2 h3 h.1 h'.1
    obtain ⟨N, e, Tg⟩ := B.exists_isStripTarget
    exact squareScalar_eq_of_joining
      (MinusContinuation.isRegularJoining_of_members h2 h3 hadm (hlow h) (hlow h') hM hjoin hL hreg
        Tg) Tg.isClosedEmbedding.isEmbedding hadm (squareFacts hadm hM h) (squareFacts hadm hM h')
      hW hWw x
  refine A.rel_of_two_data A'
    (fun K => P.D.IsMinusRegular 3 K)
    (R := fun K K' => squareScalar P.D K W x = squareScalar P.D K' W x)
    (fun _ _ _ h h' => h.trans h') (fun K K' hK hK' hr hr' => hsame A K K' ⟨hK, hr⟩ ⟨hK', hr'⟩)
    (fun K K' hK hK' hr hr' => hsame A' K K' ⟨hK, hr⟩ ⟨hK', hr'⟩)
    (fun B _ => ?_) hJ.1 hJ.2 hJ'.1 hJ'.2
  obtain ⟨G, hG, hGd, hGP⟩ := P.holdsForGenericPath_isGood B
  exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩

/-- The grading of the diagram with the families interchanged is the opposite one. -/
theorem isMaslovRule_dual (hM : IsMaslovRule P.D M) :
    IsMaslovRule P.dual.D fun x => -M (Duality.dualGenerator P.D x) := by
  intro x y φ μ nw hμ hn
  obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
  have := hM (Duality.dualGenerator P.D y) (Duality.dualGenerator P.D x) ψ μ nw
    ((Duality.hasClassMaslovIndex_classEquiv_iff
      (x := (Duality.dualGenerator P.D y : SymmetricProductSpace P.D.Surface P.D.d))
      (y := (Duality.dualGenerator P.D x : SymmetricProductSpace P.D.Surface P.D.d))
      (q := SymmetricProductSpace.mk (S := P.D.Surface) (d := P.D.d))
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') P.D.isCurveFamily_lower
      P.D.isCurveFamily_upper P.D.crosses ψ μ).1 hμ)
    fun i => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hn i)
  beta_reduce
  rw [neg_sub_neg]
  exact this

/-- Points in every region of a triple may be moved off a further nowhere dense set. -/
private theorem exists_off_mem_component {S : Type*} [TopologicalSpace S] [LocallyConnectedSpace S]
    {U E : Set S} (hU : IsOpen U) (hE : Dense Eᶜ) {p : S} (hp : p ∈ U) :
    ∃ q ∈ connectedComponentIn U p, q ∉ E :=
  hE.inter_open_nonempty _ hU.connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩

/-- **One value.**  On an admissible diagram with a grading and at least two basepoints the diagonal
of the square at a good path is the same at all generators. -/
theorem squareScalar_eq (hadm : P.D.IsAdmissible) (hM : IsMaslovRule P.D M) (hk : 2 ≤ k)
    {A : AnalyticData P.D} {J : P.Path} (hJ : LinkPointed.IsGood P A J) (x y : P.D.Generator) :
    squareScalar P.D J P.w x = squareScalar P.D J P.w y := by
  classical
  have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
  have hadm' : P.dual.D.IsAdmissible := Duality.isAdmissible_dual _ hadm
  have hM' := isMaslovRule_dual hM
  obtain ⟨C, B, hC, hdC, hBC, hB, hwB, hBd, hBm, A₁, J₁, hJ₁, hr₁, hs₁⟩ :=
    exists_path_splitsAlong triangleFredholmInputs triangleEndsInputs hadm hM
  obtain ⟨C', B', hC', hdC', hAC', hB', hwB', hBd', hBm', A₂, J₂, hJ₂, hr₂, hs₂⟩ :=
    exists_path_splitsAlong triangleFredholmInputs triangleEndsInputs hadm' hM'
  set a := circleSet P.D.lower with ha
  set b := circleSet P.D.upper with hb
  change (a ∩ C').Finite at hAC'
  change Disjoint B' (b ∪ a ∪ C') at hBd'
  change ∀ p ∈ (b ∪ a ∪ C')ᶜ, ∃ q ∈ B', q ∈ connectedComponentIn (b ∪ a ∪ C')ᶜ p at hBm'
  change range P.D.w ⊆ B' at hwB'
  have hac : IsClosed a := isClosed_iUnion_of_finite P.D.isCurveFamily_lower.isClosed_range
  have hbc : IsClosed b := isClosed_iUnion_of_finite P.D.isCurveFamily_upper.isClosed_range
  have hO := ((hac.union hbc).union hC).isOpen_compl
  have hO' := ((hbc.union hac).union hC').isOpen_compl
  -- points in every region of both triples
  choose! q hq hqC using fun p (hp : p ∈ B) => exists_off_mem_component hO hdC'
    (p := p) (fun h => Set.disjoint_left.1 hBd hp h)
  choose! q' hq' hqC' using fun p (hp : p ∈ B') => exists_off_mem_component hO' hdC
    (p := p) (fun h => Set.disjoint_left.1 hBd' hp h)
  set T : Set P.D.Surface := range P.D.w ∪ q '' B ∪ q' '' B'
  have hT : T.Finite := ((finite_range _).union (hB.image _)).union (hB'.image _)
  have hToff : ∀ p ∈ T, p ∉ a ∪ b ∪ C ∧ p ∉ b ∪ a ∪ C' := by
    rintro p ((⟨m, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact ⟨fun h => Set.disjoint_left.1 hBd (hwB (mem_range_self m)) h,
        fun h => Set.disjoint_left.1 hBd' (hwB' (mem_range_self m)) h⟩
    · have h₁ : q s ∉ a ∪ b ∪ C := connectedComponentIn_subset _ _ (hq s hs)
      exact ⟨h₁, fun h => h.elim (fun h => h₁ (Or.inl h.symm)) (hqC s hs)⟩
    · have h₁ : q' s ∉ b ∪ a ∪ C' := connectedComponentIn_subset _ _ (hq' s hs)
      exact ⟨fun h => h.elim (fun h => h₁ (Or.inl h.symm)) (hqC' s hs), h₁⟩
  obtain ⟨l, W, hW⟩ : ∃ (l : ℕ) (W : Fin l → P.D.Surface), range W = T :=
    hT.fin_embedding.imp fun _ ⟨W, hW⟩ => ⟨W, hW⟩
  have hWT : ∀ i, W i ∈ T := fun i => hW ▸ mem_range_self i
  have hWoff : ∀ i, W i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) :=
    fun i h => (hToff _ (hWT i)).1 (Or.inl h)
  have hWw : ∀ m, ∃ i, W i = P.D.w m := fun m =>
    (show P.D.w m ∈ range W from hW ▸ Or.inl (Or.inl (mem_range_self m)))
  have hmeet : ∀ p ∈ (a ∪ b ∪ C)ᶜ, ∃ i, W i ∈ connectedComponentIn (a ∪ b ∪ C)ᶜ p := by
    intro p hp
    obtain ⟨s, hs, hsp⟩ := hBm p hp
    obtain ⟨i, hi⟩ : q s ∈ range W := hW ▸ Or.inl (Or.inr ⟨s, hs, rfl⟩)
    exact ⟨i, by rw [hi, connectedComponentIn_eq hsp]; exact hq s hs⟩
  have hmeet' : ∀ p ∈ (b ∪ a ∪ C')ᶜ, ∃ i, W i ∈ connectedComponentIn (b ∪ a ∪ C')ᶜ p := by
    intro p hp
    obtain ⟨s, hs, hsp⟩ := hBm' p hp
    obtain ⟨i, hi⟩ : q' s ∈ range W := hW ▸ Or.inr ⟨s, hs, rfl⟩
    exact ⟨i, by rw [hi, connectedComponentIn_eq hsp]; exact hq' s hs⟩
  -- the two splittings of one diagonal
  have hg₁ : LinkPointed.IsGood P A₁ J₁ := ⟨hJ₁, hr₁⟩
  have hg₂ : LinkPointed.IsGood P.dual A₂ J₂ := ⟨hJ₂, hr₂⟩
  have hg₂' : LinkPointed.IsGood P (Duality.dualData A₂)
      (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J₂) := hg₂.dual
  have hu₁ : squareScalar P.D J W = squareScalar P.D J₁ W :=
    funext (squareScalar_eq_of_isGood hadm hM hJ hg₁ hWoff hWw)
  have hs : SplitsAlong a C W (squareScalar P.D J W) :=
    hu₁ ▸ hs₁ l W (fun i => (hToff _ (hWT i)).1) hWw
  have hs' : SplitsAlong b C' W (squareScalar P.D J W) := by
    obtain ⟨c, v, hv, hvs⟩ := hs₂ l W (fun i => (hToff _ (hWT i)).2) hWw
    refine ⟨c, fun z => v ((Duality.dualGenerator P.D).symm z), fun z => ?_, fun z => hvs _⟩
    rw [squareScalar_eq_of_isGood hadm hM hJ hg₂' hWoff hWw, ← hv]
    have h := squareScalar_dual (D := P.D) (W := W)
      (J := Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J₂) ((Duality.dualGenerator P.D).symm z)
    rw [Duality.reversePath_reversePath, Equiv.apply_symm_apply] at h
    exact h.symm
  have hSF := squareFacts hadm hM hJ
  have hWx : squareScalar P.D J W x = squareScalar P.D J W y :=
    eq_of_splitsAlong P.D (hk.trans P.k_eq.ge) hWoff
      (fun z e he => hSF.exists_class hWoff z he) hC hC' hdC hdC' hBC hAC' hs hs' hmeet hmeet' x y
  -- back to the numbered basepoints
  have hσ : ∀ j, ∃ i, W i = P.w j := fun j => by
    obtain ⟨m, hm⟩ : P.w j ∈ range P.D.w := P.range_w ▸ mem_range_self j
    exact hm ▸ hWw m
  choose σ hσ using hσ
  have hσi : Injective σ := fun i j h => P.w_injective (by rw [← hσ i, ← hσ j, h])
  rw [← show W ∘ σ = P.w from funext hσ, squareScalar_subfamily hSF hWoff hσi,
    squareScalar_subfamily hSF hWoff hσi, hWx]

/-- **The square is a multiple of the identity** at a good path of an admissible diagram with a
grading and at least two basepoints. -/
theorem exists_sq_eq (hadm : P.D.IsAdmissible) (hM : IsMaslovRule P.D M) (hk : 2 ≤ k)
    {A : AnalyticData P.D} {J : P.Path} (hJ : LinkPointed.IsGood P A J) :
    ∃ u : MvPolynomial (Fin k) (ZMod 2), ∀ x,
      P.differential J (P.differential J (Finsupp.single x 1)) = Finsupp.single x u := by
  rcases isEmpty_or_nonempty P.D.Generator with h | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => h.elim x⟩
  refine ⟨squareScalar P.D J P.w x₀, fun x => ?_⟩
  rw [squareScalar_eq hadm hM hk hJ x₀ x]
  exact (squareFacts hadm hM hJ).sq_single P.w_mem_offCurves x

end FurtherProofs.TautFoliation

end
