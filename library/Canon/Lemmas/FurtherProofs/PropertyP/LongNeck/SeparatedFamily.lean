/-
The connections glued from different pairs of solutions are separated.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedCount
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedSeparation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MatchedFamily

/-!
# Separation of the members of a family

On a union of two halves with a long neck the connections which are glued from different pairs of
solutions with insertions are not near each other, or the insertions are at different points.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsGluingFamily.exists_forall_separated`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Different points** stay different on larger manifolds if they move a little. -/
theorem exists_forall_frameShift_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M] {e : Fin 4 → (x : M) → TangentSpace I x} {s : M → ℝ}
    (hs : Continuous s) {x y : M} (hxy : x ≠ y) : ∃ δ : ℝ≥0, 0 < δ ∧ ∃ r, ∀ {X : Type*}
      [TopologicalSpace X] (i : OpenPartialHomeomorph M X), {z | s z < r} ⊆ i.source →
        ∀ v w : ℍ[ℝ], ‖v‖ ≤ δ → ‖w‖ ≤ δ → i (frameShift e x v) ≠ i (frameShift e y w) := by
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  have hr := isOpen_lt hs (continuous_const (y := max (s x) (s y) + 1))
  have h1 : ∀ z, Tendsto (frameShift e z) (𝓝 0) (𝓝 z) := fun z => by
    have h := (eventually_contMDiffAt_frameShift (e := e) (x := z)).self_of_nhds.continuousAt
    rwa [ContinuousAt, frameShift_zero] at h
  have h2 : s x < max (s x) (s y) + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  have h3 : s y < max (s x) (s y) + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((h1 x).eventually ((hU.inter hr).mem_nhds ⟨hxU, h2⟩)).and
      ((h1 y).eventually ((hV.inter hr).mem_nhds ⟨hyV, h3⟩)))
  refine ⟨⟨δ, hδ.le⟩, hδ, max (s x) (s y) + 1, fun i hi v w hv hw h => ?_⟩
  obtain ⟨h3, -⟩ := h2 (mem_closedBall_zero_iff.2 hv)
  obtain ⟨-, h4⟩ := h2 (mem_closedBall_zero_iff.2 hw)
  exact hUV.ne_of_mem h3.1 h4.1 (i.injOn (hi h3.2) (hi h4.2) h)

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {κ α : Type*} {ϑ : Type} [Fintype ϑ] {ι ι' : Type*} [Fintype ι] [Fintype ι']
  {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ}

section Limit

variable {β : Fin 3 → N → ℍ[ℝ]} {ξ B : Fin 4 → L.toPiece → ℍ[ℝ]} {p : ι → L.toPiece}
  (h : L.HasRegularLimit P C β ξ B p)
include h

/-- Solutions with a limit tend to it. -/
theorem HasRegularLimit.tendsTo : L.TendsTo B β :=
  ⟨ξ, h.isRegularToward.hasEndLimit.isConnection, h.isConstantAt,
    h.isRegularToward.hasEndLimit.memLp, h.isRegularToward.hasEndLimit.exists_norm_le⟩

/-- **Solutions which are replaced by their limits** far out are near themselves. -/
theorem HasRegularLimit.exists_eLpNorm_truncate_sub_le {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ r₀, ∀ r ≥ r₀, eLpNorm (toForm (truncate L.neckTime r ξ B - B)) 2
      (frameVolume L.toPiece.frame) ≤ δ := by
  obtain ⟨r₀, h1⟩ := eventually_atTop.1 ((h.isRegularToward.hasEndLimit.tendsto_eLpNorm_indicator
    L.isNeckTimeFunction.contMDiff.continuous (.inl rfl)).eventually_lt_const
      (ENNReal.coe_pos.2 hδ))
  exact ⟨r₀, fun r hr => (eLpNorm_mono (norm_toForm_truncate_sub_le ξ B r)).trans (h1 r hr).le⟩

end Limit

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ} {S : SliceTerm hf pairTwist}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a₁ a₂ : ℝ}
  {P' : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {C' : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι' ϑ ℂ} {ξ a : α → Fin 4 → L.toPiece → ℍ[ℝ]}
  {p : α → ι → L.toPiece} {η b : α → Fin 4 → R.toPiece → ℍ[ℝ]} {p' : α → ι' → R.toPiece}

/-- **The members of a family are separated** on unions with long necks. -/
theorem IsGluingFamily.exists_forall_separated [Finite α]
    (h : L.IsGluingFamily R hf hf' x m a₁ a₂ P P' C C' ξ a p η b p') (ht : IsTwist f pairTwist)
    (hS : S.IsQuietSystem x) {k : α → κ} {w : α → N → ℍ[ℝ]}
    (hw : ∀ j, w j ∈ gaugeGroup J pairTwist)
    (ha : ∀ j, L.HasRegularLimit P C (gaugeTransform f (w j) (x (k j))) (ξ j) (a j) (p j))
    (hb : ∀ j, R.HasRegularLimit P' C' (-gaugeTransform f (w j) (x (k j))) (η j) (b j) (p' j)) :
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∃ T₀, ∀ (X : TwistedSpace) i k σ T
      (Q : Perturbation (I := 𝓡 4) X.frame pairTwist)
      (D : Insertions X.frame (Fin 2 → ℤˣ) (ι ⊕ ι') ϑ ℂ), T₀ ≤ T → L.IsUnion R X i k T →
      L.IsDataUnion R X i k σ T P P' Q C C' D → ∀ δ ≤ δ₀, ∀ j j', j ≠ j' →
        (∀ u ∈ gaugeGroup (𝓡 4) pairTwist, (2 * δ : ℝ≥0) < eLpNorm (toForm (gaugeTransform X.frame u
          (gluedForm i k L.neckTime R.neckTime σ (T / 4) (ξ j) (a j) (η j) (b j)) -
            gluedForm i k L.neckTime R.neckTime σ (T / 4) (ξ j') (a j') (η j') (b j'))) 2
              (frameVolume X.frame)) ∨
        ∀ v v', ‖v‖ ≤ δ → ‖v'‖ ≤ δ →
          gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j) v ≠
            gluedPoints i k L.toPiece.frame R.toPiece.frame (p j') (p' j') v' := by
  have hsL := L.isNeckTimeFunction.contMDiff.continuous
  have hsR := R.isNeckTimeFunction.contMDiff.continuous
  have key : ∀ q : α × α, ∃ δ₀ : Ioi (0 : ℝ≥0), ∃ T₀, q.1 ≠ q.2 → ∀ (X : TwistedSpace) i k σ T
      (Q : Perturbation (I := 𝓡 4) X.frame pairTwist)
      (D : Insertions X.frame (Fin 2 → ℤˣ) (ι ⊕ ι') ϑ ℂ), T₀ ≤ T → L.IsUnion R X i k T →
      L.IsDataUnion R X i k σ T P P' Q C C' D → ∀ δ ≤ (δ₀ : ℝ≥0),
        (∀ u ∈ gaugeGroup (𝓡 4) pairTwist, (2 * δ : ℝ≥0) < eLpNorm (toForm (gaugeTransform X.frame u
          (gluedForm i k L.neckTime R.neckTime σ (T / 4) (ξ q.1) (a q.1) (η q.1) (b q.1)) -
            gluedForm i k L.neckTime R.neckTime σ (T / 4) (ξ q.2) (a q.2) (η q.2) (b q.2))) 2
              (frameVolume X.frame)) ∨
        ∀ v v', ‖v‖ ≤ δ → ‖v'‖ ≤ δ →
          gluedPoints i k L.toPiece.frame R.toPiece.frame (p q.1) (p' q.1) v ≠
            gluedPoints i k L.toPiece.frame R.toPiece.frame (p q.2) (p' q.2) v' := by
    rintro ⟨j, j'⟩
    by_cases hjj' : j = j'
    · exact ⟨⟨1, mem_Ioi.2 one_pos⟩, 0, fun h => (h hjj').elim⟩
    by_cases hp : p j = p j'
    swap
    · obtain ⟨n, hn⟩ := Function.ne_iff.1 hp
      obtain ⟨δ, hδ, r, h1⟩ := exists_forall_frameShift_ne (e := L.toPiece.frame) hsL hn
      refine ⟨⟨δ, hδ⟩, r, fun _ X i k σ T Q D hT hU hD ε hε => .inr fun v v' hv hv' h2 => ?_⟩
      refine h1 i (fun z (hz : L.neckTime z < r) => ?_) _ _ ((norm_le_pi_norm v (.inl n)).trans
        (hv.trans hε)) ((norm_le_pi_norm v' (.inl n)).trans (hv'.trans hε)) (congrFun h2 (.inl n))
      rw [hD.isLongNeck.left.source_eq]
      exact hz.trans_le (by linarith [hU.one_le])
    by_cases hp' : p' j = p' j'
    swap
    · obtain ⟨n, hn⟩ := Function.ne_iff.1 hp'
      obtain ⟨δ, hδ, r, h1⟩ := exists_forall_frameShift_ne (e := R.toPiece.frame) hsR hn
      refine ⟨⟨δ, hδ⟩, r, fun _ X i k σ T Q D hT hU hD ε hε => .inr fun v v' hv hv' h2 => ?_⟩
      refine h1 k (fun z (hz : R.neckTime z < r) => ?_) _ _ ((norm_le_pi_norm v (.inr n)).trans
        (hv.trans hε)) ((norm_le_pi_norm v' (.inr n)).trans (hv'.trans hε)) (congrFun h2 (.inr n))
      rw [hD.isLongNeck.right.source_eq]
      exact hz.trans_le (by linarith [hU.one_le])
    obtain ⟨δ, hδ, T₁, h1⟩ := exists_lt_eLpNorm_gaugeTransform_sub hf ht (hS.isCritical (k j)).1
      (hS.isCritical (k j')).1 (fun φ h1 h2 h3 h4 =>
        hS.eq_zero (k j) φ ⟨h1, .of_compactSpace φ, h2, h3⟩ h4)
      (ha j).isRegularToward.isSolution.isConnection (ha j').isRegularToward.isSolution.isConnection
      (hb j).isRegularToward.isSolution.isConnection (hb j').isRegularToward.isSolution.isConnection
      (hw j) (hw j') (ha j).tendsTo (ha j').tendsTo (hb j).tendsTo (hb j').tendsTo
      fun g hg g' hg' h1 h2 h3 => hjj' (h.eq_of_gaugeTransform hg hg' h1 h2 hp hp' h3)
    choose r hr using fun j => (ha j).exists_eLpNorm_truncate_sub_le hδ
    choose r' hr' using fun j => (hb j).exists_eLpNorm_truncate_sub_le hδ
    refine ⟨⟨δ / 2, half_pos hδ⟩, max (max T₁ 4) (4 * max (max (r j) (r j')) (max (r' j) (r' j'))),
      fun _ X i k σ T Q D hT hU hD ε hε => .inl fun u hu => ?_⟩
    simp only [max_le_iff, mul_max_of_nonneg _ _ (Nat.ofNat_nonneg 4 : (0 : ℝ) ≤ 4)] at hT
    obtain ⟨⟨hT1, hT4⟩, ⟨h2, h3⟩, h4, h5⟩ := hT
    have hl := hD.isLongNeck
    have hT0 : 0 ≤ T / 4 := by linarith
    have hT2 : 2 * (T / 4 + 1) ≤ T := by linarith
    have hξη := fun j l z => hD.symm_eq_symm (h.apply_neck j l) (z := z)
    have hL : ∀ j, r j ≤ T / 4 → eLpNorm (toForm ((fun l y => gluedForm i k L.neckTime R.neckTime σ
        (T / 4) (ξ j) (a j) (η j) (b j) l (i y)) - a j)) 2
          ((frameVolume L.toPiece.frame).restrict {y | L.neckTime y < 3 / 2 * T}) ≤ δ := by
      intro j hj
      refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem (measurableSet_lt hsL.measurable
        measurable_const) fun y hy => ?_)).trans_le ((eLpNorm_mono_measure _
          Measure.restrict_le_self).trans (hr j _ hj))
      ext l : 1
      exact congrArg (· - a j l y) (hl.gluedForm_left hT0 hT2 (hξη j) hy l)
    have hR : ∀ j, r' j ≤ T / 4 → eLpNorm (toForm ((fun l y => gluedForm i k L.neckTime R.neckTime σ
        (T / 4) (ξ j) (a j) (η j) (b j) l (k y)) - b j)) 2
          ((frameVolume R.toPiece.frame).restrict {y | R.neckTime y < 3 / 2 * T}) ≤ δ := by
      intro j hj
      refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem (measurableSet_lt hsR.measurable
        measurable_const) fun y hy => ?_)).trans_le ((eLpNorm_mono_measure _
          Measure.restrict_le_self).trans (hr' j _ hj))
      ext l : 1
      exact congrArg (· - b j l y) (hl.gluedForm_right hT0 hT2 (hξη j) hy l)
    have hc := fun j => hl.isConnection_gluedForm hT0 hT2 (hξη j)
      (ha j).isRegularToward.hasEndLimit.isConnection (ha j).isRegularToward.isSolution.isConnection
      (hb j).isRegularToward.hasEndLimit.isConnection (hb j).isRegularToward.isSolution.isConnection
    refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) (h1 X i k T hT1 hU _ _ (hc j) (hc j')
      (hL j (by linarith)) (hL j' (by linarith)) (hR j (by linarith)) (hR j' (by linarith)) u hu)
    calc 2 * ε ≤ 2 * (δ / 2) := by gcongr
      _ = δ := mul_div_cancel₀ δ two_ne_zero
  choose δ T₀ H using key
  obtain ⟨δ₀, hδ₀⟩ := Finite.exists_ge δ
  obtain ⟨T₁, hT₁⟩ := Finite.exists_le T₀
  exact ⟨δ₀, δ₀.2, T₁, fun X i k σ T Q D hT hU hD ε hε j j' hjj' =>
    H (j, j') hjj' X i k σ T Q D ((hT₁ _).trans hT) hU hD ε (hε.trans (hδ₀ _))⟩

end TwistedHalf

end FurtherProofs.PropertyP
