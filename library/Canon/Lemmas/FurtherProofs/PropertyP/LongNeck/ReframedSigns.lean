/-
The signs of solutions on halves of twisted spaces which differ by the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.SignedList
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LetterSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ListedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReflectedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Reframing

/-!
# Signs of solutions on halves with another frame

An isometry of two halves of twisted spaces carries solutions along, with their signs.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsReframing.hasSigns`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {ϑ N E K M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [MulAction (Fin 2 → ℤˣ) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [CompactSpace M] [T2Space M] [Fintype ϑ] {g : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {A A' : M → Matrix (Fin 4) (Fin 4) ℝ} {c c' : M → ℍ[ℝ]} {L : TwistedHalf g A c}
  {L' : TwistedHalf g A' c'} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  [MeasurableSpace L'.toPiece] [BorelSpace L'.toPiece]
  {e' : Fin 4 → (x : L.toPiece) → TangentSpace (𝓡 4) x} {φ : L.toPiece ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ L'.toPiece}
  {hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ} {copy : E → N → M}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P' : Perturbation (I := 𝓡 4) L'.toPiece.frame pairTwist} {l : List (Place L.toPiece)}
  {l' : List (Place L'.toPiece)}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {Z : Type} [Fintype Z]
  {k : Z → E → K} {z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
  {ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]} {w : Z → M → ℍ[ℝ]} {ε : Z → ℤ}
  {S : SliceTerm hg pairTwist} {V : Set M} {x : (E → K) → Fin 3 → M → ℍ[ℝ]} {m : (E → K) → ℝ}
  {a : ℝ} {b : ℝ≥0}

/-- **The signs of solutions** on a half with another frame. -/
theorem IsReframing.hasSigns (h : L.IsReframing L' e' φ) (h0 : L.card = 0)
    (hL : (L.later b).IsSolutionFamily S V x m a P C k z ξ w)
    (hP' : IsPushedTerm L.toPiece.isLocalFrameOn e' φ P P') (σ : Fin l'.length ≃ Fin l.length)
    (hε : (L.netPiece hg copy P C k z ξ w).HasSigns ε) :
    (L'.netPiece hg copy P'
      ((C.push h.toIsFrameDiffeo L.toPiece.isLocalFrameOn h.isLocalFrameOn).reindex σ) k
      (fun v => (pushForm L.toPiece.isLocalFrameOn e' φ (z v).1, fun i => φ ((z v).2 (σ i))))
      (fun v => pushForm L.toPiece.isLocalFrameOn e' φ (ξ v)) w).HasSigns ε := by
  have h1 : L.IsLateEndTerm S b P := ⟨hL.isRegularData.isCountData.isEndTerm,
    fun u v huv => congrArg _ (funext fun x => huv (L.time_nonpos h0 x)), fun x _ =>
      L.time_nonpos h0 x⟩
  obtain ⟨C₁, hC₁⟩ := L.exists_isSobolevPiece_univ
  have hK₀ := L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hC₁ pairTwist
  have hd := denseRange_smoothJet (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
    L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion
  obtain ⟨N₀, hN⟩ := L.exists_structureFunction_le
  have h2 := fun v => (hL.hasRegularLimit v).isRegularToward
  have h3 := fun v => (h2 v).isSolution.isConnection
  obtain ⟨S', hS'⟩ := h.exists_pushLp L.toPiece.isTwist h.isTwist fun i j =>
    isBoundedFunction_valueTurn L.toPiece.isLocalFrameOn h.isBoundedFunction i j
  obtain ⟨T, hT⟩ := h.exists_pushJets h.isLocalFrameOn L.toPiece.isTwist h.isTwist
    L'.toPiece.isLocalFrameOn h.isBoundedFunction
  refine ⟨hε.eq_one_or, fun hv => congrArg (pushForm _ e' φ) (hε.limit_eq hv), hε.gauge_eq,
    fun {v v'} hv => (h.isNear_pushForm_iff h.isLocalFrameOn L.toPiece.isTwist h.isTwist (h3 v)
      (h3 v')).2 (hε.isNear hv), fun {v v'} D D' l l' hv h4 h5 => ?_⟩
  have h6 : HasRelativeSign L.toPiece.isLocalFrameOn P C (z v).1 (z v).2 (z v').1 (z v').2
      (ε v * ε v') := (h2 v).isRegular.hasRelativeSign (h2 v').isRegular L.toPiece.isTwist
    hL.isRegularData.isCountData.isAdmissible hK₀ hd hN (h3 v) (h3 v') (h2 v).exists_norm_le
    (h2 v').exists_norm_le (fun hD hD' => h1.sub_mem_approximable h0 hK₀ hd (h3 v) (h3 v')
      (h2 v).exists_norm_le (h2 v').exists_norm_le (hε.isNear hv).symm hD hD') (hε.relSign_eq hv)
  exact (((h.hasRelativeSign_push h.isLocalFrameOn L.toPiece.isTwist L'.toPiece.isTwist hT hS' hP'
    hL.isRegularData.isCountData.isAdmissible (h3 v) (h3 v') h6).reindex σ) h4 h5).2.2.2

end FurtherProofs.PropertyP.TwistedHalf
