/-
The signs of the unions of disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumForms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSign

/-!
# Signs of unions of disjoint unions

If two halves with solutions are disjoint unions over the same parts of the slices, then the sign of
their union is the product of the signs of the unions of the parts.

## Main results

* `FurtherProofs.PropertyP.SolvedHalf.IsSum.isRegularToward`: regular solutions.
* `FurtherProofs.PropertyP.SolvedHalf.IsSum.hasSign`: the sign.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP.SolvedHalf

variable {ϑ N E' H' : Type} [Fintype ϑ] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α : Type} [Fintype α] {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e e' : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B B' : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {L : SolvedHalf ϑ f A c} {R : SolvedHalf ϑ f' A' c} {M : ∀ a, SolvedHalf ϑ (e a) (B a) (b a)}
  {Q : ∀ a, SolvedHalf ϑ (e' a) (B' a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece} {j' : ∀ a, (Q a).toPiece → R.toPiece}
  {g : (Σ a, Fin (M a).places.length) ≃ Fin L.places.length}
  {g' : (Σ a, Fin (Q a).places.length) ≃ Fin R.places.length}

/-- **Regular solutions on a disjoint union** are families of regular solutions. -/
theorem IsSum.isRegularToward (h : L.IsSum M φ j g) (hL : L.insertions.IsAdmissible L.perturbation)
    (hM : ∀ a, (M a).insertions.IsAdmissible (M a).perturbation)
    (hr : ∀ a n k, ((M a).insertions.path n k).RunsIn ((M a).insertions.region n))
    {x D : Fin 4 → L.toPiece → ℍ[ℝ]} (hD : ∀ a, IsRegularToward (M a).toPiece.isLocalFrameOn
      (M a).perturbation (M a).insertions (M a).neckTime (fun i y => x i (j a y))
      (fun i y => D i (j a y)) (M a).point) :
    IsRegularToward L.toPiece.isLocalFrameOn L.perturbation L.insertions L.neckTime x D
      L.point := by
  have he := h.isSum.isEmbedding
  have hb := h.isSum.bijective
  have h1 := (h.perturbation.isSolution_iff he hb).2 fun a => (hD a).isSolution
  have h2 : ∀ a n, (M a).point n ∈ (M a).insertions.region n := fun a n =>
    (hM a).domain_subset n ((hD a).mem_domain n)
  refine ⟨h1, (Piece.exists_norm_le_sigma_iff hb).2 fun a => (hD a).exists_norm_le, ?_,
    (h.perturbation.hasEndLimit_iff he hb).2 fun a => ?_, fun n => ?_, funext fun n => ?_,
    isRegularInsertion_of_sigma he hb h.perturbation h.insertions hL hM h1.isConnection h2
      h.point_eq fun a => (hD a).isRegular⟩
  · choose C hC using fun a => (hD a).exists_hasGap
    refine ⟨∑ a, C a, (Piece.hasGap_sigma_iff he hb).2 fun a φ hφ => (hC a φ hφ).trans ?_⟩
    gcongr
    exact Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ a)
  · rw [funext (h.isSum.neckTime_eq a)]
    exact (hD a).hasEndLimit
  · obtain ⟨⟨a, n⟩, rfl⟩ := g.surjective n
    rw [(h.insertions.isImage a).domain_eq, h.point_eq]
    exact mem_image_of_mem _ ((hD a).mem_domain n)
  · obtain ⟨⟨a, n⟩, rfl⟩ := g.surjective n
    exact ((h.insertions.isImage a).value_eq (hM a).isTransportWeight (hr a) (fun _ _ _ => rfl)
      (h2 a n) (h.point_eq a n)).trans (congrFun (hD a).value_eq_zero n)

/-- Gauge transforms on a part. -/
private theorem gaugeTransform_part {X Y : Piece (Fin 2 → ℤˣ) pairTwist} {i : X → Y}
    (hi : Piece.IsEmbedding i) {u : Y → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 4) pairTwist) {v : X → ℍ[ℝ]}
    (huv : ∀ x, u (i x) = v x) {D : Fin 4 → Y → ℍ[ℝ]} {D' : Fin 4 → X → ℍ[ℝ]}
    (hD : ∀ k x, D k (i x) = D' k x) :
    (fun k x => gaugeTransform Y.frame u D k (i x)) = gaugeTransform X.frame v D' := by
  rw [hi.gaugeTransform_comp D hu.1, funext huv, funext fun k => funext (hD k)]

variable {u : ∀ a, (M a).toPiece → ℍ[ℝ]} {v : ∀ a, (Q a).toPiece → ℍ[ℝ]}

/-- Identifications of the limits on the parts. -/
private theorem isMatching_of_isSum (hL : L.IsSum M φ j g) (hR : R.IsSum Q φ j' g')
    (hL' : L.insertions.IsAdmissible L.perturbation)
    (hR' : R.insertions.IsAdmissible R.perturbation)
    (hM : ∀ a, (M a).insertions.IsAdmissible (M a).perturbation)
    (hQ : ∀ a, (Q a).insertions.IsAdmissible (Q a).perturbation)
    (hMr : ∀ a n k, ((M a).insertions.path n k).RunsIn ((M a).insertions.region n))
    (hQr : ∀ a n k, ((Q a).insertions.path n k).RunsIn ((Q a).insertions.region n))
    (h : ∀ a, (M a).IsMatching (Q a) (u a) (v a)) {u' : L.toPiece → ℍ[ℝ]} {v' : R.toPiece → ℍ[ℝ]}
    (hu : ∀ a x, u' (j a x) = u a x) (hv : ∀ a x, v' (j' a x) = v a x) :
    L.IsMatching R u' v' := by
  have hu' : u' ∈ gaugeGroup (𝓡 4) pairTwist :=
    (Piece.mem_gaugeGroup_sigma_iff hL.isSum.isEmbedding hL.isSum.bijective).2 fun a =>
      funext (hu a) ▸ (h a).left_mem
  have hv' : v' ∈ gaugeGroup (𝓡 4) pairTwist :=
    (Piece.mem_gaugeGroup_sigma_iff hR.isSum.isEmbedding hR.isSum.bijective).2 fun a =>
      funext (hv a) ▸ (h a).right_mem
  have h1 := fun a => gaugeTransform_part (hL.isSum.isEmbedding a) hu' (hu a) (hL.limit_eq a)
  have h2 := fun a => gaugeTransform_part (hR.isSum.isEmbedding a) hv' (hv a) (hR.limit_eq a)
  refine ⟨hu', hv', hL.isRegularToward hL' hM hMr fun a => ?_, hR.isRegularToward hR' hQ hQr
    fun a => ?_, fun k t t' z ht ht' => ?_, fun z => ?_⟩
  · rw [h1, gaugeTransform_part (hL.isSum.isEmbedding a) hu' (hu a) (hL.form_eq a)]
    exact (h a).isRegularToward_left
  · rw [h2, gaugeTransform_part (hR.isSum.isEmbedding a) hv' (hv a) (hR.form_eq a)]
    exact (h a).isRegularToward_right
  · obtain ⟨⟨a, y⟩, rfl⟩ := hL.isSum.bijective_slices.2 z
    dsimp only
    rw [hL.isSum.neck_eq a t y (by linarith), hR.isSum.neck_eq a t' y (by linarith)]
    exact (congrFun (congrFun (h1 a) k) _).trans (((h a).apply_neck k t t' y ht ht').trans
      (congrFun (congrFun (h2 a) k) _).symm)
  · obtain ⟨⟨a, y⟩, rfl⟩ := hL.isSum.bijective_slices.2 z
    obtain ⟨s, hs⟩ := (h a).exists_sign y
    refine ⟨s, fun t t' ht ht' => ?_⟩
    dsimp only
    rw [hL.isSum.neck_eq a t y (by linarith), hR.isSum.neck_eq a t' y (by linarith), hu, hv,
      hL.gauge_eq, hR.gauge_eq]
    exact hs t t' ht ht'

/-- The sign on one union, made from unions of the parts. -/
private theorem exists_union_sign_eq (hL : L.IsSum M φ j g) (hR : R.IsSum Q φ j' g') {T : ℝ}
    (hT : 4 ≤ T) {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} (hX : L.toTwistedHalf.IsUnion R.toTwistedHalf X i k T)
    (Y : ∀ a, (M a).Union (Q a) T)
    (hMr : ∀ a n k, ((M a).insertions.path n k).RunsIn ((M a).insertions.region n))
    (hQr : ∀ a n k, ((Q a).insertions.path n k).RunsIn ((Q a).insertions.region n))
    (hMi : ∀ a n, (M a).insertions.region n ⊆ {x | (M a).neckTime x < 2 * T})
    (hQi : ∀ a n, (Q a).insertions.region n ⊆ {x | (Q a).neckTime x < 2 * T})
    (hMa : ∀ a, (M a).insertions.IsAdmissible (M a).perturbation)
    (hQa : ∀ a, (Q a).insertions.IsAdmissible (Q a).perturbation)
    (h : ∀ a, (M a).IsMatching (Q a) (u a) (v a)) {u' : L.toPiece → ℍ[ℝ]} {v' : R.toPiece → ℍ[ℝ]}
    (hu : ∀ a x, u' (j a x) = u a x) (hv : ∀ a x, v' (j' a x) = v a x)
    (h' : L.IsMatching R u' v') : ∃ Z : L.Union R T,
      (∀ a, (Y a).sign (u a) (v a) ≠ 0) → Z.sign u' v' = ∏ a, (Y a).sign (u a) (v a) := by
  obtain ⟨σ, hσ⟩ := hX.exists_isLongNeck
  have hD := fun a => (Y a).isDataUnion
  obtain ⟨l, P, C, hl, hlm, hP, hC, hLR⟩ := hX.exists_isDataUnion hσ (fun a =>
    ⟨hX.one_le, ⟨_, (hD a).isLongNeck⟩, (hD a).apply_neck, (Y a).complexField_left,
      (Y a).complexField_right⟩) hD hL.isSum hR.isSum hL.perturbation hR.perturbation hL.insertions
    hR.insertions hMr hQr hMi hQi (fun a => (hMa a).domain_subset) fun a => (hQa a).domain_subset
  have h1 := fun a => gaugeTransform_part (hL.isSum.isEmbedding a) h'.left_mem (hu a)
    (hL.limit_eq a)
  have h2 := fun a => gaugeTransform_part (hL.isSum.isEmbedding a) h'.left_mem (hu a)
    (hL.form_eq a)
  have h3 := fun a => gaugeTransform_part (hR.isSum.isEmbedding a) h'.right_mem (hv a)
    (hR.limit_eq a)
  have h4 := fun a => gaugeTransform_part (hR.isSum.isEmbedding a) h'.right_mem (hv a)
    (hR.form_eq a)
  have h5 : ∀ a, (fun m z => gluedForm i k L.neckTime R.neckTime σ (T / 4)
      (gaugeTransform L.toPiece.frame u' L.limit) (gaugeTransform L.toPiece.frame u' L.form)
      (gaugeTransform R.toPiece.frame v' R.limit) (gaugeTransform R.toPiece.frame v' R.form) m
      (l a z)) = gluedForm (Y a).left (Y a).right (M a).neckTime (Q a).neckTime (Y a).time (T / 4)
        (gaugeTransform (M a).toPiece.frame (u a) (M a).limit)
        (gaugeTransform (M a).toPiece.frame (u a) (M a).form)
        (gaugeTransform (Q a).toPiece.frame (v a) (Q a).limit)
        (gaugeTransform (Q a).toPiece.frame (v a) (Q a).form) := fun a => by
    funext m z
    refine ((hlm a).gluedForm_apply (X := X.toPiece) (Y := (Y a).space.toPiece) hσ
      (hD a).isLongNeck (hL.isSum.neckTime_eq a) (hR.isSum.neckTime_eq a) (by linarith) _ _ _ _ _ m
      z).trans ?_
    rw [h1, h2, h3, h4]
    rfl
  have h6 : ∀ a n, (M a).point n ∈ (M a).insertions.region n := fun a n =>
    (hMa a).domain_subset n ((h a).isRegularToward_left.mem_domain n)
  have h7 : ∀ a n, (Q a).point n ∈ (Q a).insertions.region n := fun a n =>
    (hQa a).domain_subset n ((h a).isRegularToward_right.mem_domain n)
  have h8 := h'.isRegularToward_left
  have h9 := h'.isRegularToward_right
  obtain ⟨K₁, hK₁⟩ := h8.exists_norm_truncate_le (r := T / 4) (by linarith)
  obtain ⟨K₂, hK₂⟩ := h9.exists_norm_truncate_le (r := T / 4) (by linarith)
  refine ⟨⟨X, i, k, σ, P, C, hLR, hX.complexField_left, hX.complexField_right⟩, fun h0 =>
    (hl.insertionSign_eq hP hLR.hasCompactDomain hC hLR.isAdmissible (fun a => (hD a).isAdmissible)
      (hσ.isConnection_gluedForm (by linarith) (by linarith) (fun m z hz =>
        hLR.symm_eq_symm (fun t t' y ht ht' => h'.apply_neck m t t' y ht ht') hz)
        h8.hasEndLimit.isConnection h8.isSolution.isConnection h9.hasEndLimit.isConnection
        h9.isSolution.isConnection) ⟨max K₁ K₂, norm_gluedForm_le (fun m z => (hK₁ m z).trans
          (le_max_left _ _)) fun m z => (hK₂ m z).trans (le_max_right _ _)⟩
      (x := fun a => gluedPoints (Y a).left (Y a).right (M a).toPiece.frame (Q a).toPiece.frame
        (M a).point (Q a).point 0) (fun a n => ?_) (fun a n => ?_) fun a => ?_).trans
      (Finset.prod_congr rfl fun a _ => ?_)⟩
  · rcases n with n | n
    · rw [(hD a).isImage_left.region_eq n]
      exact ⟨_, h6 a n, congrArg (Y a).left frameShift_zero.symm⟩
    · rw [(hD a).isImage_right.region_eq n]
      exact ⟨_, h7 a n, congrArg (Y a).right frameShift_zero.symm⟩
  · refine Eq.trans ?_ ((hlm a).gluedPoints_apply (X := X.toPiece) (Y := (Y a).space.toPiece)
      (hL.point_eq a) (hR.point_eq a) (fun n => (hD a).isLongNeck.left.mem_source_iff.2
        (hMi a n (h6 a n))) (fun n => (hD a).isLongNeck.right.mem_source_iff.2
          (hQi a n (h7 a n))) n)
    rcases n with n | n <;> rfl
  · by_contra h10
    exact h0 a (dif_neg (h5 a ▸ h10))
  · exact congrArg (fun D => insertionSign (Y a).perturbation (Y a).insertions D _ _ _) (h5 a)

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [∀ a, IsManifold J ∞ (K a)] [∀ a, MeasurableSpace (K a)]
  [∀ a, BorelSpace (K a)] {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ f' univ}
  {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ} {he' : ∀ a, IsLocalFrameOn J E' ∞ (e' a) univ}
  {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist}
  {P : ∀ a, SliceTerm (he a) pairTwist} {P' : ∀ a, SliceTerm (he' a) pairTwist} {V V' : Set N}
  {W W' : ∀ a, Set (K a)}

/-- **The sign of the union of two disjoint unions** is the product of the signs of the unions of
the parts. -/
theorem IsSum.hasSign {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) (hL : L.IsSum M φ j g)
    (hR : R.IsSum Q φ j' g') (hL' : L.IsRegular S V) (hR' : R.IsRegular S' V')
    (hM : ∀ a, (M a).IsRegular (P a) (W a)) (hQ : ∀ a, (Q a).IsRegular (P' a) (W' a))
    (hLR : ∀ᶠ T in atTop, ∃ X i k, L.toTwistedHalf.IsUnion R.toTwistedHalf X i k T)
    (h : ∀ a, (M a).Glues (Q a)) {s : α → ℤ} (hs : ∀ a, HasSign U (M a) (Q a) (s a))
    (h0 : ∀ a, s a ≠ 0) : L.Glues R ∧ HasSign U L R (∏ a, s a) := by
  choose u v huv using fun a => (h a).exists_isMatching
  have hMa := fun a => (hM a).isCountData.isAdmissible
  have hQa := fun a => (hQ a).isCountData.isAdmissible
  have hu := Piece.sigmaElim_apply hL.isSum.bijective u
  have hv := Piece.sigmaElim_apply hR.isSum.bijective v
  have h1 := isMatching_of_isSum hL hR hL'.isCountData.isAdmissible hR'.isCountData.isAdmissible hMa
    hQa (fun a => (hM a).isCountData.runsIn) (fun a => (hQ a).isCountData.runsIn) huv hu hv
  choose r hr using fun a => (hM a).isCountData.exists_region_subset
  choose r' hr' using fun a => (hQ a).isCountData.exists_region_subset
  have h2 : ∀ᶠ T in atTop, ∀ Y : ∀ a, (M a).Union (Q a) T, ∃ Z : L.Union R T,
      (∀ a, (Y a).sign (u a) (v a) ≠ 0) → Z.sign (Piece.sigmaElim hL.isSum.bijective u)
        (Piece.sigmaElim hR.isSum.bijective v) = ∏ a, (Y a).sign (u a) (v a) := by
    filter_upwards [hLR, eventually_ge_atTop 4, eventually_all.2 fun a => eventually_gt_atTop (r a),
      eventually_all.2 fun a => eventually_gt_atTop (r' a)] with T ⟨X, i, k, hX⟩ hT hT' hT'' Y
    exact exists_union_sign_eq hL hR hT hX Y (fun a => (hM a).isCountData.runsIn)
      (fun a => (hQ a).isCountData.runsIn)
      (fun a n x hx => show _ < 2 * T by linarith [hT' a, show _ ≤ r a from hr a n hx])
      (fun a n x hx => show _ < 2 * T by linarith [hT'' a, show _ ≤ r' a from hr' a n hx]) hMa hQa
      huv hu hv h1
  have h3 : L.Glues R := ⟨⟨_, _, h1⟩, by
    filter_upwards [h2, eventually_all.2 fun a => (h a).eventually_nonempty] with T hT hY
    exact ⟨(hT fun a => (hY a).some).choose⟩⟩
  obtain ⟨t, t', -, -, ht⟩ := exists_hasSign (L := fun _ : Unit => L) (R := fun _ : Unit => R) hU
    (fun _ => hL') (fun _ => hR') fun _ _ => h3
  obtain ⟨T, ⟨h4, h5⟩, h6, h7⟩ := (((h2.filter_mono hU).and (ht () () _ _ h1)).and
    ((eventually_all.2 fun a => hs a _ _ (huv a)).and
      (hU (eventually_all.2 fun a => (h a).eventually_nonempty)))).exists
  obtain ⟨Z, hZ⟩ := h4 fun a => (h7 a).some
  have h8 := (h5 Z).symm.trans ((hZ fun a => (h6 a _).symm ▸ h0 a).trans
    (Finset.prod_congr rfl fun a _ => h6 a _))
  exact ⟨h3, h8 ▸ ht () ()⟩

end FurtherProofs.PropertyP.SolvedHalf
