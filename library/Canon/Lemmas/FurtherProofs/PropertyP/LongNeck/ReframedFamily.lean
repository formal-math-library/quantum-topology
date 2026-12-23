/-
Solutions on halves of twisted spaces which differ by the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.EndLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReframedData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolutionFamily

/-!
# Solutions on halves with another frame

An isometry of two halves of twisted spaces carries data in general position and their solutions
along.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsReframing.exists_isSolutionFamily`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {L' : TwistedHalf f A' c'}
  {e' : Fin 4 → (x : L.toPiece) → TangentSpace (𝓡 4) x} {φ : L.toPiece ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ L'.toPiece}
  {l : List (Place L.toPiece)} {l' : List (Place L'.toPiece)}
  (hl : List.Forall₂ (Place.IsImage φ) l l') {ϑ : Type} [Fintype ϑ]
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}

variable (e') in
/-- The image of a connection with points at the places `l`. -/
abbrev pushSolution (hl : List.Forall₂ (Place.IsImage φ) l l')
    (z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)) :
    (Fin 4 → L'.toPiece → ℍ[ℝ]) × (Fin l'.length → L'.toPiece) :=
  (pushForm L.toPiece.isLocalFrameOn e' φ z.1, fun i => φ (z.2 (finCongr hl.length_eq.symm i)))

namespace IsReframing

variable (h : L.IsReframing L' e' φ)

theorem value_push (i : Fin l'.length) : (h.insertions hl C).value pairTwist
    (pushSolution e' hl z).1 (pushSolution e' hl z).2 i =
      C.value pairTwist z.1 z.2 (finCongr hl.length_eq.symm i) :=
  congrFun (C.value_push h.toIsFrameDiffeo L.toPiece.isLocalFrameOn h.isLocalFrameOn z.1 z.2) _

include h

theorem isConnection_push {B : Fin 4 → L.toPiece → ℍ[ℝ]} (hB : IsConnection (𝓡 4) pairTwist B) :
    IsConnection (𝓡 4) pairTwist (pushForm L.toPiece.isLocalFrameOn e' φ B) :=
  h.isConnection_pushForm L.toPiece.isTwist h.isTwist h.isLocalFrameOn hB

/-- Every connection with points at the places is an image. -/
theorem exists_pushSolution_eq {z' : (Fin 4 → L'.toPiece → ℍ[ℝ]) × (Fin l'.length → L'.toPiece)}
    (hz' : IsConnection (𝓡 4) pairTwist z'.1) :
    ∃ z, IsConnection (𝓡 4) pairTwist z.1 ∧ pushSolution e' hl z = z' := by
  obtain ⟨B, hB, h1⟩ := h.exists_pushForm_eq (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
    h.isTwist h.isLocalFrameOn hz'
  exact ⟨(B, fun i => φ.symm (z'.2 (finCongr hl.length_eq i))), hB,
    Prod.ext h1 (funext fun i => φ.apply_symm_apply _)⟩

omit h in
private theorem snd_pushSolution_eq_iff
    {z' : (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)} :
    (pushSolution e' hl z).2 = (pushSolution e' hl z').2 ↔ z.2 = z'.2 :=
  ⟨fun hz => (finCongr hl.length_eq.symm).surjective.injective_comp_right
    (φ.injective.comp_left hz), fun hz => by rw [pushSolution, pushSolution, hz]⟩

theorem injective_pushSolution : Injective (pushSolution e' hl) := fun _ _ hz =>
  Prod.ext (injective_pushForm h.isLocalFrameOn (congrArg Prod.fst hz))
    ((snd_pushSolution_eq_iff hl).1 (congrArg Prod.snd hz))

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [Nonempty N]
  {hf : IsLocalFrameOn J E' ∞ f univ} {b b' : ℝ≥0}

/-- The limits of the image of a connection. -/
theorem isAsymptotic_later_push_iff {B : Fin 4 → L.toPiece → ℍ[ℝ]}
    (hB : IsConnection (𝓡 4) pairTwist B) {X : Fin 3 → N → ℍ[ℝ]} :
    IsAsymptotic pairTwist hf A' (L'.later b').neck (pushForm L.toPiece.isLocalFrameOn e' φ B) X ↔
      IsAsymptotic pairTwist hf A (L.later b).neck B X := by
  rw [isAsymptotic_later (h.isConnection_push hB), isAsymptotic_later hB,
    h.isAsymptotic_push_iff hB]

variable [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace L'.toPiece]
  [BorelSpace L'.toPiece] {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P' : Perturbation (I := 𝓡 4) L'.toPiece.frame pairTwist}
  (hP' : IsPushedTerm L.toPiece.isLocalFrameOn e' φ P P')

include hP' in
/-- **Solutions with insertions correspond.** -/
theorem pushSolution_mem_iff (hz : IsConnection (𝓡 4) pairTwist z.1) {X : Fin 3 → N → ℍ[ℝ]}
    {d : ℝ} : pushSolution e' hl z ∈ insertionsToward L'.toPiece.isLocalFrameOn P' hf A'
        (L'.later b').neck (h.insertions hl C) X d ↔
      z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A (L.later b).neck C X d := by
  have hσ := (finCongr hl.length_eq.symm).surjective
  refine and_congr (h.isSolution_pushForm_iff h.isLocalFrameOn hP' L.toPiece.isTwist h.isTwist hz)
    (and_congr (h.exists_norm_pushForm_le_iff _) (and_congr (h.isAsymptotic_later_push_iff hz)
      (and_congr (by rw [pushSolution, h.charge_pushForm h.isLocalFrameOn fun i => (hz i).1])
        (and_congr ?_ ?_))))
  · refine (forall_congr' fun i => ?_).trans (hσ.forall (p := fun i => z.2 i ∈ C.domain i)).symm
    show φ.symm (φ _) ∈ C.domain _ ↔ _
    rw [φ.symm_apply_apply]
  · simp only [funext_iff, h.value_push hl]
    exact (hσ.forall (p := fun i => C.value pairTwist z.1 z.2 i = 0)).symm

include hP' in
/-- **General position** on the other half. -/
theorem isGenericHalf {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a : ℝ}
    (hC : IsGenericHalf L.toPiece.isLocalFrameOn P hf x A (L.later b).neck C m a)
    (hC' : (h.insertions hl C).IsAdmissible P') :
    IsGenericHalf L'.toPiece.isLocalFrameOn P' hf x A' (L'.later b').neck (h.insertions hl C) m a
      where
  isAdmissible := hC'
  isCompact i := φ.symm.toHomeomorph.isCompact_preimage.2 (hC.isCompact _)
  ncard_lt y := by
    have h1 : {i | ∃ g : Fin 2 → ℤˣ, g • y ∈ (h.insertions hl C).region i} =
        finCongr hl.length_eq.symm ⁻¹' {i | ∃ g : Fin 2 → ℤˣ, g • φ.symm y ∈ C.region i} :=
      ext fun i => exists_congr fun g => by
        rw [← h.symm_smul]
        rfl
    rw [h1, ncard_preimage_of_injective_subset_range (finCongr _).injective
      fun i _ => (finCongr _).surjective i]
    exact hC.ncard_lt _
  two_mul_card_le {k B K y} hB hb hk hK := by
    obtain ⟨B, hB', rfl⟩ := h.exists_pushForm_eq (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
      h.isTwist h.isLocalFrameOn hB.isConnection
    rw [h.charge_pushForm h.isLocalFrameOn fun i => (hB' i).1,
      ← K.card_map (finCongr hl.length_eq.symm).toEmbedding]
    refine hC.two_mul_card_le (y := fun i => φ.symm (y (finCongr hl.length_eq i)))
      ((h.isSolution_pushForm_iff h.isLocalFrameOn hP' L.toPiece.isTwist h.isTwist hB').1 hB)
      ((h.exists_norm_pushForm_le_iff _).1 hb) ((h.isAsymptotic_later_push_iff hB').1 hk)
      fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    refine ⟨(hK j hj).1, (h.value_push hl (C := C)
      (z := (B, fun i => φ.symm (y (finCongr hl.length_eq i)))) j).symm.trans (Eq.trans ?_
        (hK j hj).2)⟩
    exact congrArg (fun y => (h.insertions hl C).value pairTwist _ y j)
      (funext fun i => φ.apply_symm_apply _)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [Nonempty N] in
include hP' in
/-- **Regular solutions** on the other half. -/
theorem isRegularInsertion_push_iff (hC : C.IsAdmissible P)
    (hz : IsConnection (𝓡 4) pairTwist z.1) :
    IsRegularInsertion L'.toPiece.isLocalFrameOn P' (h.insertions hl C) (pushSolution e' hl z).1
      (pushSolution e' hl z).2 ↔ IsRegularInsertion L.toPiece.isLocalFrameOn P C z.1 z.2 := by
  obtain ⟨S, hS⟩ := h.exists_pushLp L.toPiece.isTwist h.isTwist fun i j =>
    isBoundedFunction_valueTurn L.toPiece.isLocalFrameOn h.isBoundedFunction i j
  obtain ⟨T, hT⟩ := h.exists_pushJets h.isLocalFrameOn L.toPiece.isTwist h.isTwist
    L'.toPiece.isLocalFrameOn h.isBoundedFunction
  exact (isRegularInsertion_reindex _).trans (h.toIsIsometry.isRegularInsertion_push_iff
    h.isLocalFrameOn hT hS hP' L.toPiece.isTwist L'.toPiece.isTwist hC hz)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace L'.toPiece] [BorelSpace L'.toPiece] in
/-- **Exponential limits** of the image of a connection. -/
theorem hasExpLimit_push (hb : b ≤ b') {B : Fin 4 → L.toPiece → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]}
    (hB : HasExpLimit (L.later b).neckTime A (L.later b).neck B β) :
    HasExpLimit (L'.later b').neckTime A' (L'.later b').neck
      (pushForm L.toPiece.isLocalFrameOn e' φ B) β := by
  obtain ⟨δ, hδ, K, hK⟩ := hB
  have hb' : (0 : ℝ) ≤ b' - b := sub_nonneg.2 hb
  refine ⟨δ, hδ, 4 * |K|, fun y hy i => ?_⟩
  obtain ⟨u, hu⟩ := (L'.later b').isProductEnd.isNeckEnd.exists_eq y (one_pos.trans_le hy)
  obtain ⟨t, ht⟩ : ∃ t, (L'.later b').neckTime y = t := ⟨_, rfl⟩
  rw [ht] at hy hu ⊢
  have h0 : 0 < t := one_pos.trans_le hy
  obtain ⟨x, hx⟩ : ∃ x, (L.later b).neck (t + (b' - b), u) = x := ⟨_, rfl⟩
  have h1 : (L'.later b').neck.symm y = (t, u) := by
    rw [← hu]
    exact (L'.later b').neck.left_inv ((L'.later b').isProductEnd.mem_source h0)
  have h2 : (L.later b).neck.symm x = (t + (b' - b), u) := by
    rw [← hx]
    exact (L.later b).neck.left_inv ((L.later b).isProductEnd.mem_source (by positivity))
  have h3 : (L.later b).neckTime x = t + (b' - b) :=
    hx ▸ (L.later b).isProductEnd.height (t + (b' - b), u) (by positivity)
  have h4 := hK x (h3.ge.trans' (hy.trans (le_add_of_nonneg_right hb')))
  rw [h3, h2] at h4
  have h5 : frameMatrix L.toPiece.isLocalFrameOn e' x = (A' u).transpose * A u := by
    rw [← hx, later_neck]
    exact h.frameMatrix_neck (by positivity) u
  rw [h1, ← hu, ← h.apply_later_neck (b := b) h0 u, hx, pushForm_apply]
  -- the components of the limit in the frame
  have h6 (l : Fin 3) : A' u l.succ i = ∑ j, frameMatrix L.toPiece.isLocalFrameOn e' x i j *
      A u l.succ j := by
    have h7 : frameMatrix L.toPiece.isLocalFrameOn e' x * (A u).transpose = (A' u).transpose := by
      rw [h5, mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
        (Matrix.mem_specialOrthogonalGroup_iff.1 (L.isProductEnd.turn_mem u)).1, mul_one]
    exact (congrFun (congrFun h7 i) l.succ).symm
  have h7 : formIn L.toPiece.isLocalFrameOn e' B i x - ∑ l : Fin 3, A' u l.succ i • β l u =
      ∑ j, frameMatrix L.toPiece.isLocalFrameOn e' x i j •
        (B j x - ∑ l : Fin 3, A u l.succ j • β l u) := by
    simp only [formIn, h6, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
  rw [h7]
  refine (norm_sum_le_of_le (f := fun j => _) Finset.univ (n := fun _ => |K| * Real.exp (-δ * t))
    fun j _ => ?_).trans_eq (by simp [mul_assoc])
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary
    (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1 i j)).trans ((h4 j).trans ?_)
  exact mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (abs_nonneg K)

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] in
include hP' in
/-- **Limits of solutions** on the other half. -/
theorem hasRegularLimit (hb : b ≤ b') (hC : C.IsAdmissible P) {β : Fin 3 → N → ℍ[ℝ]}
    {ξ : Fin 4 → L.toPiece → ℍ[ℝ]} (hz : (L.later b).HasRegularLimit P C β ξ z.1 z.2) :
    (L'.later b').HasRegularLimit P' (h.insertions hl C) β
      (pushForm L.toPiece.isLocalFrameOn e' φ ξ) (pushSolution e' hl z).1
        (pushSolution e' hl z).2 := by
  have hB := hz.isRegularToward.isSolution.isConnection
  have hb' : (b : ℝ) ≤ b' := hb
  have ht : ∀ x, (L'.later b').neckTime (φ x) ≤ (L.later b).neckTime x := fun x =>
    monotone_lateTime (by rw [h.neckTime_eq]; linarith)
  refine ⟨⟨(h.isSolution_pushForm_iff h.isLocalFrameOn hP' L.toPiece.isTwist h.isTwist hB).2
    hz.isRegularToward.isSolution, (h.exists_norm_pushForm_le_iff _).2
      hz.isRegularToward.exists_norm_le, hz.isRegularToward.exists_hasGap.imp fun K =>
        h.hasGap_pushForm, h.hasEndLimit_pushForm L.toPiece.isTwist h.isTwist h.isLocalFrameOn hP'
          (L'.later b').isNeckTimeFunction.contMDiff.continuous ht hB
            hz.isRegularToward.hasEndLimit, fun i => ?_, ?_,
              (h.isRegularInsertion_push_iff hl hP' hC hB).2 hz.isRegularToward.isRegular⟩, ?_,
                fun t ht y => ?_⟩
  · show φ.symm (φ _) ∈ C.domain _
    rw [φ.symm_apply_apply]
    exact hz.isRegularToward.mem_domain _
  · exact funext fun i => (h.value_push hl i).trans
      (congrFun hz.isRegularToward.value_eq_zero _)
  · exact h.hasExpLimit_push hb hz.hasExpLimit
  · simp only [h.productForm_later_push (b := b) (one_pos.trans_le ht)]
    exact hz.isConstantAt _ (ht.trans (le_add_of_nonneg_right (sub_nonneg.2 hb'))) y

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  {S : SliceTerm hf pairTwist} {V : Set N} {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ}
  {a : ℝ}

include hP' in
/-- **Data in general position** on the other half. -/
theorem isRegularData (hb : b ≤ b') (hsupp : P'.support = φ '' P.support)
    (hend : P'.IsEndTerm S (L'.later b').neckTime A' (L'.later b').neck fun _ => 1)
    (hC : (L.later b).IsRegularData S V x m a l P C) :
    (L'.later b').IsRegularData S V x m a l' P' (h.insertions hl C) where
  isCountData := h.isCountData hl hP' hsupp hb hend hC.isCountData
  isGenericHalf := h.isGenericHalf hl hP' hC.isGenericHalf
    (h.isCountData hl hP' hsupp hb hend hC.isCountData).isAdmissible
  isRegularInsertion {k d z} hd hz := by
    obtain ⟨z, hz', rfl⟩ := h.exists_pushSolution_eq hl hz.1.isConnection
    exact (h.isRegularInsertion_push_iff hl hP' hC.isCountData.isAdmissible hz').2
      (hC.isRegularInsertion (hl.length_eq ▸ hd) ((h.pushSolution_mem_iff hl hP' hz').1 hz))

variable [BoundarylessManifold J N] [CompactSpace N] [T2Space N] {ht : IsTwist f pairTwist}
  {Z : Type*} [Fintype Z] {k : Z → κ} {ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]} {w : Z → N → ℍ[ℝ]}

open scoped Classical in
/-- **Solutions on the other half**: they are the images of the solutions, and they have the same
limits. -/
theorem exists_isSolutionFamily (hS : S.IsLoopSum ht V)
    {z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
    (hF : (L.later b).IsSolutionFamily S V x m a P C k z ξ w) :
    ∃ (P' : Perturbation (I := 𝓡 4) L'.toPiece.frame pairTwist) (b₀ : ℝ≥0),
      IsPushedTerm L.toPiece.isLocalFrameOn e' φ P P' ∧ P'.support = φ '' P.support ∧
        ∀ b' ≥ b₀, (L'.later b').IsSolutionFamily S V x m a P' (h.insertions hl C) k
          (fun s => pushSolution e' hl (z s))
          (fun s => pushForm L.toPiece.isLocalFrameOn e' φ (ξ s)) w := by
  obtain ⟨P', b₀, hP', hsupp, hend⟩ := h.exists_isEndTerm hS hF.isRegularData.isCountData.isEndTerm
  refine ⟨P', max b b₀, hP', hsupp, fun b' hb' => ?_⟩
  have hb : b ≤ b' := (le_max_left _ _).trans hb'
  exact
  { isRegularData := h.isRegularData hl hP' hb hsupp (hend b' ((le_max_right _ _).trans hb'))
      hF.isRegularData
    injective := fun hk hz => hF.injective hk (h.injective_pushSolution hl hz)
    isSolutionSystem := fun k' d hd => by
      have h1 := hF.isSolutionSystem k' d (by simpa [hl.length_eq] using hd)
      have h2 := fun z z' : (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece) =>
        and_congr (h.isGaugeEquivalent_pushForm_iff h.isLocalFrameOn (q := pairTwist) (A := z.1)
          (B := z'.1)) (snd_pushSolution_eq_iff hl (z := z) (z' := z') (e' := e'))
      refine ⟨fun z' hz' => ?_, fun z' hz' => ?_⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz'
        have h3 := h1.1 _ (Finset.mem_image_of_mem z hs)
        exact (h.pushSolution_mem_iff hl hP' h3.1.isConnection).2 h3
      · obtain ⟨z₀, hz₀, rfl⟩ := h.exists_pushSolution_eq hl hz'.1.isConnection
        obtain ⟨w, ⟨hw, hw'⟩, h3⟩ := h1.2 z₀ ((h.pushSolution_mem_iff hl hP' hz₀).1 hz')
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw
        refine ⟨_, ⟨Finset.mem_image_of_mem _ hs, (h2 _ _).2 hw'⟩, ?_⟩
        rintro _ ⟨hv, hv'⟩
        obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hv
        exact congrArg _ (h3 _ ⟨Finset.mem_image_of_mem z hs', (h2 _ _).1 hv'⟩)
    mem_gaugeGroup := hF.mem_gaugeGroup
    hasRegularLimit := fun s => h.hasRegularLimit hl hP' hb
      hF.isRegularData.isCountData.isAdmissible (hF.hasRegularLimit s) }

end IsReframing

end FurtherProofs.PropertyP.TwistedHalf
