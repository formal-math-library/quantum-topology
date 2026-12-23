/-
Halves of twisted spaces on which the solutions near the connection zero have one sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ListedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TrivialLimit
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.OneSign

/-!
# Halves with one sign

The neck is the only end of a connected half of a twisted space.  For small slice terms on the neck
all solutions near the connection zero may be regular, with relative sign `1`.  Then there is data
in general position for which the solutions with trivial limit are such solutions, and there is at
least one.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_isSolutionFamily_of_hasOneSign`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

section General

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {L : TwistedHalf f A c} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] {S : SliceTerm hf pairTwist} {V : Set N} {κ : Type*}
  {Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)} {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}

omit [BoundarylessManifold J N] in
/-- The term of the slices on a half vanishes at first. -/
theorem IsStartTerm.isEndTermAfter (hP : L.IsStartTerm S V P) :
    P.IsEndTermAfter S L.neckTime A L.neck startCut (1 / 4) where
  isEndTerm := hP.isEndTerm
  isLocalOver f h x hx := by
    rcases le_or_gt (L.neckTime x) 0 with h0 | h0
    · rw [hP.majorant_eq_zero f x h0, hP.majorant_eq_zero h x h0]
    · refine hP.isEndTerm.isLocalOver f h x fun y (hy : max 0 _ = max 0 _) => hx y ?_
      rw [max_eq_right h0.le] at hy
      rcases le_total (L.neckTime y) 0 with h1 | h1
      · rw [max_eq_left h1] at hy
        exact absurd hy h0.ne
      · rwa [max_eq_right h1] at hy
  support_subset x hx := by
    rw [hP.support_eq] at hx
    have h1 : 1 / 2 ≤ L.neckTime x := not_lt.1 fun h => hx fun h' => absurd h' h.not_ge
    exact (by norm_num : (1 / 4 : ℝ) < 1 / 2).trans_le h1
  contDiff := contDiff_startCut.of_le (by simp)
  monotone := monotone_startCut
  mem_Icc t := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  pos := by norm_num
  eq_zero t ht := startCut_eq_zero (by linarith)
  exists_eq_one := ⟨1, fun t ht => startCut_eq_one ht.le⟩

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- The further terms are terms of the slices of the neck. -/
theorem isLocalOver_of_mem_lateTerms {T : ℝ} {R : FiniteTerm (𝓡 4) L.toPiece.frame pairTwist}
    (hR : R ∈ L.lateTerms hf Ψ T) :
    R.1.IsLocalOver L.neckTime ∧ R.1.support ⊆ {x | T ≤ L.neckTime x} := by
  obtain ⟨k, a, b, ha, hR⟩ := mem_iUnion.1 hR
  refine ⟨fun f h x hx => ?_, fun x hx => ?_⟩
  · by_cases hxR : x ∈ ((Ψ k).strip hf L.isProductEnd).column (Icc a b)
    · obtain ⟨p, hp, -, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hxR
      refine hR.majorant_eq f h p hp fun y z => hx _ ?_
      rw [neckTime_strip k hp, neckTime_strip k (p := ![p 0, p 1, y, z]) hp]
      rfl
    · rw [hR.majorant_eq_zero f x hxR, hR.majorant_eq_zero h x hxR]
  · obtain ⟨p, hp, hpJ, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column (hR.support_subset hx)
    exact (ha.trans hpJ.1).trans_eq (neckTime_strip k hp).symm

end General

open InstantonFloer.Closed (OrientedFrame)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [Nonempty N] {o : Manifold.Orientation (𝓡 3) N}
  {f : OrientedFrame o} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {ht : IsTwist f.toFun pairTwist} {κ κ' : Type} [Finite κ] [Finite κ']
  {S : SliceTerm f.isFrame pairTwist} {V : Set N} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ}
  {Ψ : κ' → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)} {L : TwistedHalf f.toFun A c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]

/-- The relative sign for no conditions and no further unknowns. -/
private theorem relSign_border_of_subsingleton {X Y V W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Subsingleton V] [NormedAddCommGroup W] [NormedSpace ℝ W] [Subsingleton W]
    {D D' : X →L[ℝ] Y} (hD : D.IsInvertible) (hD' : D'.IsInvertible) (h : D' - D ∈ approximable X Y)
    (l l' : X →L[ℝ] V) (m m' : W →L[ℝ] V) :
    relSign (border D l m) (border D' l' m') = relSign D D' := by
  have h0 : (0 : W →L[ℝ] V).IsInvertible :=
    ⟨.equivOfInverse 0 0 (fun _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _, rfl⟩
  have h1 : ∀ (D : X →L[ℝ] Y) (l : X →L[ℝ] V) (m : W →L[ℝ] V),
      border D l m = D.prodMap (0 : W →L[ℝ] V) := fun D l m =>
    ContinuousLinearMap.ext fun x => Prod.ext rfl (Subsingleton.elim _ _)
  rw [h1, h1, relSign_prodMap hD hD' h h0 h0 (by simp), relSign_self, mul_one]

/-- **The solutions on a half with one sign.** -/
theorem exists_isSolutionFamily_of_hasOneSign [PreconnectedSpace L.toPiece] (h0 : L.card = 0)
    (hS : S.IsNeckSystem V x m) (hSl : S.IsLoopSum ht V) {a : ℝ} (hi : L.HasIndexFormula S x m a)
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    {θ : ℝ≥0} (hθ : 0 < θ)
    (h : HasOneSign L.toPiece.isLocalFrameOn f.isFrame ht L.neckTime A L.neck θ)
    (hSθ : S.IsSmallMinimum ht θ) {k₀ : κ} {v : N → ℍ[ℝ]} (hv : v ∈ gaugeGroup (𝓡 3) pairTwist)
    (hk₀ : gaugeTransform f.toFun v (x k₀) = 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place L.toPiece)).length)
        (Fin n) ℂ) (b₀ : ℝ≥0),
      (∀ A₁ ∈ solutionsNear L.toPiece.isLocalFrameOn P 0,
        ∀ A₂ ∈ solutionsNear L.toPiece.isLocalFrameOn P 0, ∀ y₁ y₂ D₁ D₂ l₁ l₂,
          IsInsertionLinearization (he := L.toPiece.isLocalFrameOn) P C A₁ y₁ D₁ l₁ →
          IsInsertionLinearization (he := L.toPiece.isLocalFrameOn) P C A₂ y₂ D₂ l₂ →
            relSign (border D₁ l₁ (C.derivPoints pairTwist A₁ y₁))
              (border D₂ l₂ (C.derivPoints pairTwist A₂ y₂)) = 1) ∧
      ∀ b ≥ b₀, ∃ (Z : Type) (_ : Fintype Z) (k : Z → κ) (z : _) (ξ : _) (w : _),
        (L.later b).IsSolutionFamily S V x m a P C k z ξ w ∧ (∃ s, k s = k₀) ∧
          ∀ s, k s = k₀ → ξ s = 0 ∧ w s = v ∧
            (z s).1 ∈ solutionsNear L.toPiece.isLocalFrameOn P 0 := by
  obtain ⟨P₀, hP₀⟩ := L.exists_isStartTerm hSl
  have hP₁ := hP₀.isEndTermAfter
  have hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y := fun y =>
    ⟨Classical.arbitrary N, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩
  obtain ⟨n₀, hn₀⟩ := hP₀.exists_isRegularData_mem hSl hS hΨ hV hVG hL hi (isOpen_startPart hV)
    (fun g x hx => smul_mem_startPart hVG g hx) subset_rfl (l := []) .nil (fun i => i.elim0)
    (𝒬 := {P | Perturbation.IsSolvableNear L.toPiece.isLocalFrameOn P P₀ L.neckTime (1 / 4) θ 0})
    (h.isSolvableNear hSθ hP₁ L.isProductEnd hθ) fun P hP R hR =>
      h.eventually_addTerms hSθ hP₁ hP L.isProductEnd L.toPiece.isTwist (L.isExhaustion_neckTime h0)
        (fun m => (isLocalOver_of_mem_lateTerms (hR m.2)).1)
        (fun m x hx => (by norm_num : (1 / 4 : ℝ) < 1).trans_le
          ((isLocalOver_of_mem_lateTerms (hR m.2)).2 hx)) fun m => m.1.2
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨P, C, b₀, hP, ⟨T, hT, hPT⟩, -, hb₀⟩ := hn₀ n hn
  obtain ⟨b', hb'⟩ := hPT.exists_isLateEndTerm hP₀ (one_pos.trans_le hT)
  obtain ⟨N₀, hN₀⟩ := L.exists_structureFunction_le
  obtain ⟨C₁, hC₁⟩ := L.exists_isSobolevPiece_univ
  have hC := L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hC₁ pairTwist
  have hd := denseRange_smoothJet (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
    L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion
  refine ⟨P, C, b₀, fun A₁ hA₁ A₂ hA₂ y₁ y₂ D₁ D₂ l₁ l₂ hD₁ hD₂ => ?_, fun b hb => ?_⟩
  · obtain ⟨h1, h2⟩ := h.relSign_eq_one hSθ hP₁ hP.toIsNearTerm hP.isRegularSolution hA₁ hA₂
      hD₁.isLinearization hD₂.isLinearization
    have h3 := (h.relSign_eq_one hSθ hP₁ hP.toIsNearTerm hP.isRegularSolution hA₂ hA₁
      hD₂.isLinearization hD₁.isLinearization).1
    have : IsEmpty (Fin ([] : List (Place L.toPiece)).length) := inferInstanceAs (IsEmpty (Fin 0))
    exact (relSign_border_of_subsingleton h1 h3 (hb'.sub_mem_approximable h0 hC hd
      hA₁.1.isConnection hA₂.1.isConnection (hA₁.2.exists_norm_le_of_bounded ⟨0, by simp⟩)
        (hA₂.2.exists_norm_le_of_bounded ⟨0, by simp⟩) (hA₂.2.trans hA₁.2.symm)
          hD₁.isLinearization hD₂.isLinearization) _ _ _ _).trans h2
  have : PreconnectedSpace (L.later b).toPiece := ‹_›
  refine (hb₀ b hb).exists_isSolutionFamily_zero hS ht
    (fun U hU => exists_one_lt_endTime_later hL b hU) ((L.later b).isExhaustion_neckTime h0) hv hk₀
    ?_ hP.nonempty
  obtain ⟨B, hB⟩ := hP.nonempty
  have hB1 := hB.2.exists_norm_le_of_bounded ⟨0, by simp⟩
  have hD := isLinearization_sliceDeriv (P := P) L.toPiece.isTwist hB.1.isConnection
    (memLp_top_deformationPotential (fun i => (hB.1.isConnection i).1.continuous) hN₀
      hB1.choose_spec) hC hd
  obtain ⟨-, h1⟩ := hi hb' hB.1 hB1 ((isAsymptotic_later hB.1.isConnection b).1
    (isAsymptotic_of_mem_solutionsNear (L := L.later b) hS.isQuietSystem ht
      (hb₀ b hb).isCountData.isEndTerm ⟨v, hv, hk₀⟩ hB)) hD
  have h2 := (h.relSign_eq_one hSθ hP₁ hP.toIsNearTerm hP.isRegularSolution hB hB hD hD).1.bijective
  rw [charge_eq_zero_of_isNear (L.isExhaustion_neckTime h0) hB.1 hB.2,
    LinearMap.index_of_surjective h2.2, LinearMap.ker_eq_bot.2 h2.1] at h1
  simp at h1
  linarith

end FurtherProofs.PropertyP.TwistedHalf
