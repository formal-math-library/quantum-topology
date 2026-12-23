/-
Functions which are defined up to sign on unions of halves, and the signs of glued solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedField
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionSigns

/-!
# Symmetries of the equation on a union

Let the equations on two halves have symmetries which agree on the neck up to sign.  They are glued
to a symmetry of the equation on the union, which carries glued solutions to glued solutions.  So
these have the same sign.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsDataUnion.insertionSign_eq`: the signs.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {j : OpenPartialHomeomorph L M} {s : L → ℝ} {σ : M → ℝ} {T : ℝ} {w : L → ℍ[ℝ]} {W : M → ℍ[ℝ]}

omit [MulAction G L] in
/-- Transforms of identified connections are identified. -/
theorem IsSignedField.signedTransform_apply (hW : IsSignedField I q univ W)
    (hj : IsFrameIdentification e' e j) {x : L} (hx : x ∈ j.source)
    (h : ∀ᶠ y in 𝓝 x, W (j y) = w y ∨ W (j y) = -w y) {A : Fin 4 → M → ℍ[ℝ]}
    {B : Fin 4 → L → ℍ[ℝ]} {i : Fin 4} (hAB : A i (j x) = B i x) :
    signedTransform e W A i (j x) = signedTransform e' w B i x := by
  obtain ⟨v, hv, hv1, hWv, h1⟩ := hW.exists_eventuallyEq (e := e) (j x)
  have h0 : v (j x) ≠ 0 := norm_ne_zero_iff.1 (by simp [hv1])
  have hc := j.continuousAt hx
  rw [(h1 A i).eq_of_nhds, signedTransform_eq (u := v ∘ j) (hv.continuous.continuousAt.comp hc) h0,
    gaugeTransform, gaugeTransform, hAB, hj.frameDeriv_comp hx i (hv.mdifferentiable (by simp) _),
    Function.comp_apply]
  filter_upwards [h, hc.eventually hWv] with y h2 h3
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact .inl (h2.symm.trans h3)
  · exact .inr (h2.symm.trans h3)
  · exact .inr (neg_eq_iff_eq_neg.1 (h2.symm.trans h3))
  · exact .inl (neg_inj.1 (h2.symm.trans h3))

omit [FiniteDimensional ℝ E] [MulAction G L] in
/-- Transforms commute with the change to the limit on the end. -/
theorem truncate_signedTransform (w : L → ℍ[ℝ]) (s : L → ℝ) (r : ℝ) (x a : Fin 4 → L → ℍ[ℝ]) :
    truncate s r (signedTransform e' w x) (signedTransform e' w a) =
      signedTransform e' w (truncate s r x a) :=
  funext fun i => funext fun y =>
    congrFun (congrFun (truncate_gaugeTransform e' (branchAt w y) s r x a) i) y

variable (h : IsNeckHalf G e' e j s σ T) (hs : IsNeckTimeFunction G e' s)
include h hs

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Gauge transformations on open sets of a half are gauge transformations on the images. -/
theorem IsLocalGauge.image {O : Set L} {u : L → ℍ[ℝ]} (hu : IsLocalGauge I q O u)
    (hO : O ⊆ {x | s x < 2 * T}) : IsLocalGauge I q (j '' O) (u ∘ j.symm) := by
  have hOj : O ⊆ j.source := h.source_eq ▸ hO
  refine ⟨j.isOpen_image_of_subset_source hu.isOpen hOj, fun y => hu.norm_eq_one _, ?_, ?_⟩
  · refine hu.contMDiffOn.comp (h.identification.contMDiffOn_symm.mono ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact j.map_source (hOj hx)
    · rintro _ ⟨x, hx, rfl⟩
      simpa [j.left_inv (hOj hx)] using hx
  · rintro g _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [← h.map_smul g x (hO hx)] at hxy ⊢
    have hgx : g • x ∈ j.source := by
      rw [h.source_eq]
      exact (hs.smul g x).trans_lt (hO hx)
    rw [j.injOn (hOj hy) hgx hxy] at hy
    simpa [j.left_inv hgx, j.left_inv (hOj hx)] using hu.smul g hx hy

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ L]
  [MeasurableSpace L] [BorelSpace L] [T2Space L] [SigmaCompactSpace L] [SigmaCompactSpace M]
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) e' q}

/-- **The perturbation on a union** commutes with a signed field if this is so on the halves. -/
theorem Perturbation.CommutesWith.of_isCarriedBy (hP : P'.CommutesWith w)
    (hc : P'.IsCarriedBy P (fun x => max 0 (s x)) j) (ht : IsTwist e q) (ht' : IsTwist e' q)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hw : IsSignedField I q univ w) (hW : IsSignedField I q univ W) {r : ℝ} (hr : 1 ≤ r)
    (hrT : r < T) (hWw : ∀ x, s x < 2 * T - r → W (j x) = w x ∨ W (j x) = -w x) {x : L}
    (hx : s x ≤ T) {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (i : Fin 3) :
    P.toFun (signedTransform e W A) i (j x) = (W (j x))⁻¹ * P.toFun A i (j x) * W (j x) := by
  have hxj : x ∈ j.source := by
    rw [h.source_eq]
    exact hx.trans_lt (by linarith)
  have h1 : ∀ y, max 0 (s y) = max 0 (s x) → s y < 2 * T - r := fun y hy =>
    (le_max_right _ _).trans_lt (hy.trans_lt (max_lt (by linarith) (by linarith)))
  have hc1 : ∀ y, s y < 2 * T - r → ∀ i, A i (j y) = carry j s T (A i) y :=
    fun y hy i => (carry_eq (by linarith)).symm
  have hA' := h.isConnection_carry hs hA
  rw [hc.toFun_eq i (hW.isConnection ht he hA) (hw.isConnection ht' he' hA') hxj fun y hy i =>
      hW.signedTransform_apply h.identification
        (h.source_eq.superset ((h1 y hy).trans_le (by linarith)))
        (mem_of_superset ((isOpen_lt hs.contMDiff.continuous continuous_const).mem_nhds (h1 y hy))
          hWw) (hc1 y (h1 y hy) i),
    hP hA', hc.toFun_eq i hA hA' hxj fun y hy => hc1 y (h1 y hy)]
  rcases hWw x (by linarith) with h3 | h3 <;> simp [h3, inv_neg]

end Forms

namespace TwistedHalf.IsDataUnion

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ f' univ}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist} {V V' : Set N}
  {l : List (Place L.toPiece)} {m : List (Place R.toPiece)} {ϑ : Type} [Fintype ϑ]
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
  {T : ℝ} {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin m.length) ϑ ℂ}
  {C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length ⊕ Fin m.length) ϑ ℂ}
  {ξ B : Fin 4 → L.toPiece → ℍ[ℝ]} {p : Fin l.length → L.toPiece}
  {η B' : Fin 4 → R.toPiece → ℍ[ℝ]} {p' : Fin m.length → R.toPiece}

/-- **The signs of glued solutions** do not change under symmetries of the equations on both halves
which agree on the neck. -/
theorem insertionSign_eq (h : L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C) (hU : L.IsUnion R X i k T)
    (hL : L.IsCountData S V l P₁ C₁) (hR : R.IsCountData S' V' m P₂ C₂) (hT : 4 ≤ T)
    (hr₁ : ∀ n, C₁.region n ⊆ {y | L.neckTime y ≤ T / 4})
    (hr₂ : ∀ n, C₂.region n ⊆ {y | R.neckTime y ≤ T / 4})
    (ha : IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime ξ B p)
    (hb : IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime η B' p')
    (hξη : ∀ n t t' y, 1 ≤ t → 1 ≤ t' → ξ n (L.neck (t, y)) = η n (R.neck (t', y)))
    {w : L.toPiece → ℍ[ℝ]} {w' : R.toPiece → ℍ[ℝ]} (hw : L.IsSymmetry P₁ C₁ w)
    (hw' : R.IsSymmetry P₂ C₂ w')
    (hww' : ∀ t t' y, 1 ≤ t → 1 ≤ t' → w (L.neck (t, y)) = w' (R.neck (t', y)) ∨
      w (L.neck (t, y)) = -w' (R.neck (t', y))) :
    insertionSign P C (gluedForm i k L.neckTime R.neckTime σ (T / 4)
        (signedTransform L.toPiece.frame w ξ) (signedTransform L.toPiece.frame w B)
        (signedTransform R.toPiece.frame w' η) (signedTransform R.toPiece.frame w' B'))
      (gluedPoints i k L.toPiece.frame R.toPiece.frame p p' 0) X.isTwist X.isComplexField =
    insertionSign P C (gluedForm i k L.neckTime R.neckTime σ (T / 4) ξ B η B')
      (gluedPoints i k L.toPiece.frame R.toPiece.frame p p' 0) X.isTwist X.isComplexField := by
  have hl := h.isLongNeck
  have hT0 : 0 < T / 4 := by linarith
  have hfit := fun n z => h.symm_eq_symm (hξη n) (z := z)
  obtain ⟨W, hW, hWi, hWk⟩ := hU.exists_isSignedField zero_le_one (by linarith) hw.isSignedField
    hw'.isSignedField fun t y ht ht' => hww' t _ y (by linarith) (by linarith)
  have hne : ∀ x, L.neckTime x ≤ T → ∀ᶠ y in 𝓝 x, W (i y) = w y ∨ W (i y) = -w y := fun x hx =>
    mem_of_superset ((isOpen_lt L.continuous_neckTime continuous_const).mem_nhds
      (show L.neckTime x < 2 * T - 1 by linarith)) hWi
  have hne' : ∀ x, R.neckTime x ≤ T → ∀ᶠ y in 𝓝 x, W (k y) = w' y ∨ W (k y) = -w' y :=
    fun x hx => mem_of_superset ((isOpen_lt R.continuous_neckTime continuous_const).mem_nhds
      (show R.neckTime x < 2 * T - 1 by linarith)) hWk
  -- the transform of the glued connection
  set Z := gluedForm i k L.neckTime R.neckTime σ (T / 4) ξ B η B'
  have hZ : gluedForm i k L.neckTime R.neckTime σ (T / 4)
      (signedTransform L.toPiece.frame w ξ) (signedTransform L.toPiece.frame w B)
      (signedTransform R.toPiece.frame w' η) (signedTransform R.toPiece.frame w' B') =
      signedTransform X.frame W Z := by
    funext n z
    rw [gluedForm, truncate_signedTransform, truncate_signedTransform, neckGlue]
    split_ifs with hz
    · have h1 : z ∈ i.target := hl.left.target_eq.superset (hz.trans_lt (by linarith) : σ z < T)
      have h2 := i.map_target h1
      have h3 := hl.left.apply_eq _ (hl.left.source_eq.subset h2)
      rw [i.right_inv h1] at h3
      have h4 : L.neckTime (i.symm z) ≤ T := by linarith
      conv_rhs => rw [← i.right_inv h1]
      exact (hW.signedTransform_apply hl.left.identification h2 (hne _ h4)
        (hl.gluedForm_left hT0.le (by linarith) hfit (by linarith) n)).symm
    · have h1 : z ∈ k.target := hl.right.target_eq.superset (by
        show -σ z < T
        linarith)
      have h2 := k.map_target h1
      have h3 := hl.right.apply_eq _ (hl.right.source_eq.subset h2)
      rw [k.right_inv h1] at h3
      have h4 : R.neckTime (k.symm z) ≤ T := by linarith
      conv_rhs => rw [← k.right_inv h1]
      exact (hW.signedTransform_apply hl.right.identification h2 (hne' _ h4)
        (hl.gluedForm_right hT0.le (by linarith) hfit (by linarith) n)).symm
  have hZc : IsConnection (𝓡 4) pairTwist Z := hl.isConnection_gluedForm hT0.le (by linarith) hfit
    ha.hasEndLimit.isConnection ha.isSolution.isConnection hb.hasEndLimit.isConnection
    hb.isSolution.isConnection
  have hbd : ∀ {ξ B : Fin 4 → L.toPiece → ℍ[ℝ]} {η B' : Fin 4 → R.toPiece → ℍ[ℝ]},
      IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime ξ B p →
      IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime η B' p' →
      ∃ K, ∀ n z, ‖gluedForm i k L.neckTime R.neckTime σ (T / 4) ξ B η B' n z‖ ≤ K :=
    fun ha hb => by
      obtain ⟨K₁, h1⟩ := ha.exists_norm_truncate_le hT0
      obtain ⟨K₂, h2⟩ := hb.exists_norm_truncate_le hT0
      exact ⟨max K₁ K₂, norm_gluedForm_le (fun m z => (h1 m z).trans (le_max_left _ _))
        fun m z => (h2 m z).trans (le_max_right _ _)⟩
  have hb' := hbd (hw.isRegularToward hL.isAdmissible ha) (hw'.isRegularToward hR.isAdmissible hb)
  rw [hZ] at hb' ⊢
  obtain ⟨N₀, hN₀⟩ := X.exists_structureFunction_le
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  have hP : P.CommutesWith W := fun D hD n z => by
    rcases hl.exists_apply_eq (by linarith) z with ⟨x, -, hx, rfl⟩ | ⟨x, -, hx, rfl⟩
    · exact hw.commutesWith.of_isCarriedBy hl.left L.isNeckTimeFunction h.isCarriedBy_left
        X.isTwist L.toPiece.isTwist X.isLocalFrameOn L.toPiece.isLocalFrameOn hw.isSignedField hW
        le_rfl (by linarith) hWi hx hD n
    · exact hw'.commutesWith.of_isCarriedBy hl.right R.isNeckTimeFunction h.isCarriedBy_right
        X.isTwist R.toPiece.isTwist X.isLocalFrameOn R.toPiece.isLocalFrameOn hw'.isSignedField hW
        le_rfl (by linarith) hWk hx hD n
  have hs : T / 4 < 2 * T - 1 ∧ T / 4 < 2 * T := ⟨by linarith, by linarith⟩
  have hsign : ∀ {a b c : ℍ[ℝ]}, (a = b ∨ a = -b) → (b = c ∨ b = -c) → (a = c ∨ a = -c) := by
    rintro a b c (rfl | rfl) (rfl | rfl) <;> simp
  refine (insertionSign_eq_of_isDoubleGauge X.isTwist hK₀ X.denseRange_smoothJet h.isAdmissible
    h.isAdmissible X.isComplexField h.hasCompactDomain X.isExhaustion hN₀ hZc
    (hW.isConnection X.isTwist X.isLocalFrameOn hZc) (hbd ha hb) hb' (hW.isDoubleGauge Z)
    (fun a ha n z => hP.deriv_eq hW X.isTwist X.isLocalFrameOn hZc ha n z) ?_ ?_ ?_).symm
  · rintro (n | n)
    · obtain ⟨u, hu, hwu⟩ := hw.exists_isLocalGauge n
      rw [h.isImage_left.region_eq n]
      refine ⟨_, hu.image hl.left L.isNeckTimeFunction fun x hx => (hr₁ n hx).trans_lt hs.2, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [Function.comp_apply, i.left_inv (hl.left.source_eq.superset ((hr₁ n hx).trans_lt hs.2))]
      exact hsign (hWi x ((hr₁ n hx).trans_lt hs.1)) (hwu x hx)
    · obtain ⟨u, hu, hwu⟩ := hw'.exists_isLocalGauge n
      rw [h.isImage_right.region_eq n]
      refine ⟨_, hu.image hl.right R.isNeckTimeFunction fun x hx => (hr₂ n hx).trans_lt hs.2, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [Function.comp_apply, k.left_inv (hl.right.source_eq.superset ((hr₂ n hx).trans_lt hs.2))]
      exact hsign (hWk x ((hr₂ n hx).trans_lt hs.1)) (hwu x hx)
  · rintro (n | n)
    · rw [h.isImage_left.region_eq n]
      exact ⟨_, hL.isAdmissible.domain_subset n (ha.mem_domain n),
        (congrArg i frameShift_zero).symm⟩
    · rw [h.isImage_right.region_eq n]
      exact ⟨_, hR.isAdmissible.domain_subset n (hb.mem_domain n),
        (congrArg k frameShift_zero).symm⟩
  · funext n
    rcases n with n | n
    · exact (h.isImage_left.value_eq hL.isAdmissible.isTransportWeight (fun a k => hL.runsIn a k)
        (fun z hz n => (hl.gluedForm_left hT0.le (by linarith) hfit
          ((hr₁ _ hz).trans_lt (by linarith)) n).trans (truncate_eq_left _ _ (hr₁ _ hz) n))
        (hL.isAdmissible.domain_subset n (ha.mem_domain n))
        (congrArg i frameShift_zero)).trans (congrFun ha.value_eq_zero n)
    · exact (h.isImage_right.value_eq hR.isAdmissible.isTransportWeight (fun a k => hR.runsIn a k)
        (fun z hz n => (hl.gluedForm_right hT0.le (by linarith) hfit
          ((hr₂ _ hz).trans_lt (by linarith)) n).trans (truncate_eq_left _ _ (hr₂ _ hz) n))
        (hR.isAdmissible.domain_subset n (hb.mem_domain n))
        (congrArg k frameShift_zero)).trans (congrFun hb.value_eq_zero n)

end TwistedHalf.IsDataUnion

end FurtherProofs.PropertyP
