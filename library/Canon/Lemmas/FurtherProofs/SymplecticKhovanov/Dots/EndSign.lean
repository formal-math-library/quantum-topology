/-
The direction of the discs with a condition at an end that breaks off a rigid disc.
-/
import Canon.Lemmas.FloerApplications.Signs.EndPairs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrbitSetting
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Gluing
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.PieceDirection

/-!
# The signs of the ends

The discs of index three with a condition on the centre are oriented by the positive coordinates.  A
half line of them that breaks into a rigid disc and a disc with the condition runs far out in the
direction of the product of their signs, and against it if the disc with the condition comes first.

## Main results

* `SeidelSmith.PointCondition.dotSign_eq_familySign`: the sign of a disc with the condition in a
  chart family.
* `SeidelSmith.PointCondition.eventually_isDirectedAt_disc_member`,
  `SeidelSmith.PointCondition.eventually_isDirectedAt_member_disc`: the directions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (equation memberRep)
open FarFloer.Signs (IsOrbitSetting)

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {h : PointCondition d X} {c : ℂ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' a'' : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : ℝ}

/-- **The sign of a disc with the condition in a chart family** is that of the border of the
condition for the joining constant in time. -/
theorem dotSign_eq_familySign {φ : WhitneyClass Tα Tβ (a : X) a'}
    (hI : Orientation.complexPath d X ∈ 𝒥) (hS : IsOrbitSetting p F J S φ) (hJm : J ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ v)
    (hb : Function.Bijective fun w : StripSections d p => (fderiv ℝ (equation (p := p) Φ fun _ => J)
      ξ w, h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) centre (CR.rep w centre))) :
    h.dotSign o J φ v =
      Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
        (complexBorder centre (h.inFrame (memberRep Φ (fun _ => J) (CR.rep ξ)) centre)) := by
  have hf := hS.isDecayingSection hc hv hξ
  have hr : (memberRep Φ (fun _ => J) (CR.rep ξ)).IsOver φ := hS.isOver_chartRep hc hv hξ
  have hfr := isFraming_memberRep_complexBorder hS.straight hS.two_lt hS.ne_top hS.extendsLocally hc
    hv.2.1 hf hξ.2 centre_mem_strip hb
  rw [Orientation.fieldOperator_familyLead_const] at hfr
  rw [Orientation.familySign_const hI hS.extendsLocally (hS.straight.tamed 0) hJm hs hr hfr]
  exact HasDotSign.dotSign_eq hS.isPath ⟨hJm, _, Orientation.isSmoothlyOver_of_isOver hr,
    fun q hq => (hξ.2 q hq).symm, hS.isLinearization_chartRep hc hv hξ, hfr, rfl⟩

section Pieces

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {h : PointCondition d X} {c : ℂ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ} {u : C(closedBall (0 : ℂ) 1, X)} {K : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {L : (Fin d → ℂ) →L[ℝ] ℂ}
  {ξ : StripSections d p}

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ)
  (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
  (hu : IsDiscBetween Tα Tβ J a a' u)
  (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip K)
  (hD : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
  (hb : ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4)
include hp hp' hT hJ hF h𝒥 hu hD hξ hb

/-- **The piece of a rigid disc with its sign.** -/
theorem exists_signedPiece (hne : ∃ a b, u a ≠ u b)
    (hru : IsRegularOfIndex p Tα Tβ J a a' u 1) :
    ∃ P : GLUA.Piece hW, GLUB.IsClampedChart P.coeff Φ J R (ρ / 2) ∧
      (∀ δ > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        R' ≤ |q.2| → ‖CR.jet P.sol q‖ ≤ δ) ∧ IsSectionOf Φ ρ P.sol u ∧
      ∃ p₀ ∈ HeegaardFloer.strip, ∃ (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (v : ℝ), 0 < v ∧
        HasDerivAt (fun h => FarFloer.Signs.coordinate Ψ p₀ ℓ h u) v 0 ∧
        (Function.Bijective fun w : StripSections d p =>
          (fderiv ℝ (equation (p := p) Φ fun _ => J) P.sol w, ℓ (CR.rep w p₀))) ∧
        o.diskSign J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) {w | IsTranslate u w} =
          Orientation.familySign o (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)
            (memberRep Φ (fun _ => J) (CR.rep P.sol)) (fun _ => J)
            (Continuation.evalBorder p₀ ℓ) := by
  have hsc : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥 := fun c hc =>
    h𝒥 _ (hJ.scaled hc)
  have hmem : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'
      (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) := (mem_moduliSpace_iff hJ.1 a.2 a'.2).2 ⟨hu, rfl⟩
  have hρ := hD.radius_pos
  have hn := fun q hq => Continuation.mem_and_norm_le_of_isSectionOf hD hξ hb (q := q) hq
  obtain ⟨hsm, hends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨P, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, X))) hp hp' hD (half_pos hρ) (half_lt_self hρ)
    hJ.1 hu.isWhitneyDisk hu.isHolomorphicDisk hsm hends hne hn
    (hT.surjective_and_finrank_ker_deriv hJ hp hp' hru hD hW (half_lt_self hρ) hn)
  have hsec := FarFloer.Signs.isSectionOf_of_eqOn hD hξ hP.rep_sol
  obtain ⟨hsur, -, hker⟩ := hru _ _ _ _ _ _ hD P.sol hsec
  rw [← hT.fderiv_equation hJ hp hp' hD hsec] at hsur hker
  obtain ⟨p₀, hp₀, ℓ, s, hs₀, hder, hb, hsign⟩ := FarFloer.Signs.exists_diskSign_eq_familySign
    (o := o) (a := a) (b := a')
    (Orientation.scaledPath_zero (d := d) (X := X) J ▸ hsc 0 (left_mem_Icc.2 zero_le_one)) hF hp hp'
    (hT.isStraightJoining hJ 0) (h𝒥 J hJ) hsc hD (half_lt_self hρ) hmem hsm hends
    (by
      obtain ⟨z, z', hz⟩ := hne
      by_contra! hne'
      exact hz (by rw [hne' z, hne' z']))
    ⟨_, hmem, rfl⟩ (IsTranslate.refl _) P
    (Continuation.isFamilyCoefficients_of_isClampedChart hD (half_lt_self hρ) hP.isClamped) hsec
    hsur hker
  exact ⟨P, hP.isClamped, hP.small, hsec, p₀, ⟨Ioo_subset_Icc_self hp₀.1, hp₀.2⟩, ℓ, s, hs₀, hder,
    hb, hsign⟩

/-- **The piece of a disc with the condition with its sign.** -/
theorem IsRegularAt.exists_signedPiece (hreg : h.IsRegularAt p Tα Tβ J a a' u)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hru : IsRegularOfIndex p Tα Tβ J a a' u 2)
    (hL : h.IsStraightenedAt c Φ ρ centre L) :
    ∃ P : GLUA.Piece hW, GLUB.IsClampedChart P.coeff Φ J R (ρ / 2) ∧
      (∀ δ > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        R' ≤ |q.2| → ‖CR.jet P.sol q‖ ≤ δ) ∧ IsSectionOf Φ ρ P.sol u ∧
      (∃ e : (Fin P.rank → ℝ) ≃L[ℝ] ℂ, ∀ η, e (P.functional η) = L (CR.rep η centre)) ∧
      h.dotSign o J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) u =
        Orientation.familySign o (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)
          (memberRep Φ (fun _ => J) (CR.rep P.sol)) (fun _ => J) (complexBorder centre L) := by
  have hsc : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥 := fun c hc =>
    h𝒥 _ (hJ.scaled hc)
  have hρ := hD.radius_pos
  obtain ⟨P, hc, hsol, hsmall, hfun⟩ := hreg.exists_piece hp hp' hT hJ hru hu hW hD hL
    (half_pos hρ) (half_lt_self hρ)
    fun q hq => Continuation.mem_and_norm_le_of_isSectionOf hD hξ hb (q := q) hq
  have hsec := FarFloer.Signs.isSectionOf_of_eqOn hD hξ hsol
  have hbij := hreg.bijective_linearisation hru hD hL hsec
  have hin := hL.inFrame_eq hD centre_mem_strip (hsec.mem_ball _) fun _ => J
  have hdot := dotSign_eq_familySign (h := h) (o := o)
    (Orientation.scaledPath_zero (d := d) (X := X) J ▸ hsc 0 (left_mem_Icc.2 zero_le_one))
    (hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 _) (h𝒥 J hJ) hsc hD
    ((mem_moduliSpace_iff hJ.1 a.2 a'.2).2 ⟨hu, rfl⟩) hsec
    (by rwa [hin, hT.fderiv_equation hJ hp hp' hD hsec])
  rw [hin] at hdot
  exact ⟨P, hc, hsmall, hsec, exists_equiv_of_functional P hfun fun z =>
    (hbij.2 (0, z)).imp fun _ h => congrArg Prod.snd h, hdot⟩

end Pieces

section Ends

variable [T2Space X] {u v : C(closedBall (0 : ℂ) 1, X)} (h)
  (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
  (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
  {E : Type*} [MetricSpace E] {e : X → E} (he : Topology.IsEmbedding e)
  {χ : WhitneyClass Tα Tβ (a : X) a''}
  (hC : GLUB.IsOrientingFamily (h.positiveCoordinates o p J c χ))
  (hu : IsDiscBetween Tα Tβ J a a' u) (hv : IsDiscBetween Tα Tβ J a' a'' v)
  (hχ : χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
  {γ : ℝ → h.members J c χ} {T₀ : ℝ} (hγ : ContinuousOn γ (Ioi 0)) (hi : InjOn γ (Ioi 0))
include hp hp' hα hβ hT hJ hF h𝒥 he hC hχ hγ hi

/-- **A rigid disc and a disc with the condition.**  A half line that breaks into them runs in the
direction of the product of their signs. -/
theorem eventually_isDirectedAt_disc_member (hne : ∃ a b, u a ≠ u b)
    (hru : IsRegularOfIndex p Tα Tβ J a a' u 1) (hrv : IsRegularOfIndex p Tα Tβ J a' a'' v 2)
    (hc : stripForm v centre ∈ h.fibre c) (hreg : h.IsRegularAt p Tα Tβ J a' a'' v)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε
      (-(T₀ + l)) 0 (GLUB.stripCurve e (γ l).1)) :
    ∀ᶠ l in atTop, GLUB.IsDirectedAt (h.positiveCoordinates o p J c χ) γ
      (o.diskSign (x := a) (y := a') J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) {w | IsTranslate u w} *
        h.dotSign (x := a') (y := a'') o J (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) v) l := by
  have hI : Orientation.complexPath d X ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := d) (X := X) J ▸ h𝒥 _ (hJ.scaled (left_mem_Icc.2 zero_le_one))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h₀, -, _, hξ₀, -⟩ := hT.exists_joinedChart hJ p hu hv
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, L, hj, hL, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    exists_joinedChart_snd h p hT hJ hu hv hc (hreg.surjective_form h₀.snd hξ₀)
  have hr := half_lt_self hj.fst.radius_pos
  obtain ⟨K, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  let : MetricSpace X := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨P₁, hc₁, hsm₁, hsec₁, p₀, hp₀, ℓ, s, hs, hder, hb, hsign⟩ :=
    exists_signedPiece (o := o) hp hp' hT hJ hF h𝒥 hu hW hj.fst hξ₁ hb₁ hne hru
  obtain ⟨P₂, hc₂, hsm₂, hsec₂, ⟨e₂, he₂⟩, hdot⟩ :=
    hreg.exists_signedPiece (o := o) hp hp' hT hJ hF h𝒥 hv hW hj.snd hξ₂ hb₂ hα hβ hrv hL
  obtain ⟨husm, huends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨hvsm, hvends⟩ := hT.smooth_of_isDiscBetween hJ hv
  refine (eventually_gt_atTop 0).mono fun l hl => ?_
  rw [hsign, hdot]
  exact forall_isDirectedAt_disc_member (u₁ := ⟨u, hu.isWhitneyDisk⟩) (u₂ := ⟨v, hv.isWhitneyDisk⟩)
    hI (hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a''.2 χ) hC hj hr
    (GLUB.isJoined_of_isJoinedChart hj hr hc₁ hc₂ hsm₁ hsm₂)
    (Continuation.isFamilyCoefficients_of_isClampedChart hj.fst hr hc₁)
    (Continuation.isFamilyCoefficients_of_isClampedChart hj.snd hr hc₂)
    (Continuation.isDecayingSection_rep hj.fst husm huends hsec₁)
    (Continuation.isDecayingSection_rep hj.snd hvsm hvends hsec₂) hsec₁.2 hsec₂.2 rfl rfl hχ.symm
    hp₀ hs hγ hi hL he₂ hb hder
    (fun ε hε => (hsp ε hε).mono fun _ hl => (GLUA.isSplicedAt_comp_isometry hisom).1 hl) hl

/-- **A disc with the condition and a rigid disc.**  A half line that breaks into them runs against
the product of their signs. -/
theorem eventually_isDirectedAt_member_disc (hne : ∃ a b, v a ≠ v b)
    (hru : IsRegularOfIndex p Tα Tβ J a a' u 2) (hrv : IsRegularOfIndex p Tα Tβ J a' a'' v 1)
    (hc : stripForm u centre ∈ h.fibre c) (hreg : h.IsRegularAt p Tα Tβ J a a' u)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, GLUB.IsSplicedAt (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε
      0 (T₀ + l) (GLUB.stripCurve e (γ l).1)) :
    ∀ᶠ l in atTop, GLUB.IsDirectedAt (h.positiveCoordinates o p J c χ) γ
      (-(h.dotSign (x := a) (y := a') o J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) u *
        o.diskSign (x := a') (y := a'') J (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩)
          {w | IsTranslate v w})) l := by
  have hI : Orientation.complexPath d X ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := d) (X := X) J ▸ h𝒥 _ (hJ.scaled (left_mem_Icc.2 zero_le_one))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h₀, ⟨_, hξ₀, -⟩, -⟩ := hT.exists_joinedChart hJ p hu hv
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, L, hj, hL, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    exists_joinedChart_fst h p hT hJ hu hv hc (hreg.surjective_form h₀.fst hξ₀)
  have hr := half_lt_self hj.fst.radius_pos
  obtain ⟨K, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  let : MetricSpace X := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨P₁, hc₁, hsm₁, hsec₁, ⟨e₁, he₁⟩, hdot⟩ :=
    hreg.exists_signedPiece (o := o) hp hp' hT hJ hF h𝒥 hu hW hj.fst hξ₁ hb₁ hα hβ hru hL
  obtain ⟨P₂, hc₂, hsm₂, hsec₂, p₀, hp₀, ℓ, s, hs, hder, hb, hsign⟩ :=
    exists_signedPiece (o := o) hp hp' hT hJ hF h𝒥 hv hW hj.snd hξ₂ hb₂ hne hrv
  obtain ⟨husm, huends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨hvsm, hvends⟩ := hT.smooth_of_isDiscBetween hJ hv
  refine (eventually_gt_atTop 0).mono fun l hl => ?_
  rw [hdot, hsign]
  exact forall_isDirectedAt_member_disc (u₁ := ⟨u, hu.isWhitneyDisk⟩) (u₂ := ⟨v, hv.isWhitneyDisk⟩)
    hI (hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a''.2 χ) hC hj hr
    (GLUB.isJoined_of_isJoinedChart hj hr hc₁ hc₂ hsm₁ hsm₂)
    (Continuation.isFamilyCoefficients_of_isClampedChart hj.fst hr hc₁)
    (Continuation.isFamilyCoefficients_of_isClampedChart hj.snd hr hc₂)
    (Continuation.isDecayingSection_rep hj.fst husm huends hsec₁)
    (Continuation.isDecayingSection_rep hj.snd hvsm hvends hsec₂) hsec₁.2 hsec₂.2 rfl rfl hχ.symm
    hp₀ hs hγ hi hL he₁ hb hder
    (fun ε hε => (hsp ε hε).mono fun _ hl => (GLUA.isSplicedAt_comp_isometry hisom).1 hl) hl

end Ends

end SeidelSmith.PointCondition
