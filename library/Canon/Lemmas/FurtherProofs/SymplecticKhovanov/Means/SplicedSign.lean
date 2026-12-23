/-
The sign of conditions on means at a disc near two spliced discs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.PieceDirection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.MovedSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignedPiece
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SplicedKernel
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SplicedSlope

/-!
# The sign of conditions near two spliced discs

Two consecutive discs are given, each regular and with as many conditions on means as its index.  At
a disc near the two discs moved far apart the conditions of the first disc followed by those of the
second one have the product of the two signs.

## Main results

* `SeidelSmith.gluedBorder_pointBorder`: forms at points moved apart.
* `SeidelSmith.exists_hasFieldSign_splice`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (IsTamedPath FramedTori evalForm gluedBorder glueJoining)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.Continuation (equation memberRep IsFamilyCoefficients)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt)

noncomputable section

namespace SeidelSmith

variable {d k l : ℕ}

/-- Points moved back and points moved on. -/
def movedPoints (q₁ : Fin k → ℝ × ℝ) (q₂ : Fin l → ℝ × ℝ) (T : ℝ) : Fin (k + l) → ℝ × ℝ :=
  Fin.append (fun i => ((q₁ i).1, (q₁ i).2 - T)) fun i => ((q₂ i).1, (q₂ i).2 + T)

/-- The border glued from forms at points is that of the forms at the points moved apart. -/
theorem gluedBorder_pointBorder (q₁ : Fin k → ℝ × ℝ) (ℓ₁ : Fin k → (Fin d → ℂ) →L[ℝ] ℝ)
    (q₂ : Fin l → ℝ × ℝ) (ℓ₂ : Fin l → (Fin d → ℂ) →L[ℝ] ℝ) (T : ℝ) :
    gluedBorder (pointBorder q₁ ℓ₁) (pointBorder q₂ ℓ₂) T =
      pointBorder (movedPoints q₁ q₂ T) (Fin.append ℓ₁ ℓ₂) := by
  refine FarFloer.Signs.border_ext (n := k + l) (funext fun ξ => ?_)
  change Fin.append (fun i => ℓ₁ i (stripShift T ξ (q₁ i)))
      (fun i => ℓ₂ i (stripShift (-T) ξ (q₂ i))) =
    fun i => Fin.append ℓ₁ ℓ₂ i (ξ (movedPoints q₁ q₂ T i))
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [movedPoints, stripShift]

/-- The derivative of the equation in a controlled ball. -/
theorem fderiv_equation_of_mem_ball {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {K r δ m M : ℝ}
    {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip K}
    {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ℓ : StripSections d p →L[ℝ] G}
    {c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}
    {ξ ζ : StripSections d p} (hco : IsFamilyCoefficients c Φ L r)
    (hb : GLUA.IsControlledBall hW.jets c ℓ ξ δ m M) (hζ : ζ ∈ ball ξ δ) :
    fderiv ℝ (equation (p := p) Φ L) ζ =
      c.deriv hW.jets (hb.inBall ζ (ball_subset_closedBall hζ)) := by
  refine HasFDerivAt.fderiv (f := equation (p := p) Φ L)
    ((hb.hasFDerivAt ζ (ball_subset_closedBall hζ)).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ball.mem_nhds hζ] with η hη
  exact (hco.op_eq_equation (hb.inBall η (ball_subset_closedBall hη))).symm

/-- Points moved apart lie in the strip. -/
theorem movedPoints_mem {q₁ : Fin k → ℝ × ℝ} {q₂ : Fin l → ℝ × ℝ}
    (hq₁ : ∀ i, q₁ i ∈ HeegaardFloer.strip) (hq₂ : ∀ i, q₂ i ∈ HeegaardFloer.strip) (T : ℝ)
    (i : Fin (k + l)) : movedPoints q₁ q₂ T i ∈ HeegaardFloer.strip := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [movedPoints, Fin.append_left]
    exact ⟨(hq₁ i).1, mem_univ _⟩
  · rw [movedPoints, Fin.append_right]
    exact ⟨(hq₂ i).1, mem_univ _⟩

/-- Forms at points on the shifted sections are those at the points moved apart. -/
theorem append_apply_shift {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ}
    (hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip K)
    {q₁ : Fin k → ℝ × ℝ} {q₂ : Fin l → ℝ × ℝ} (ℓ₁ : Fin k → (Fin d → ℂ) →L[ℝ] ℝ)
    (ℓ₂ : Fin l → (Fin d → ℂ) →L[ℝ] ℝ) (hq₁ : ∀ i, q₁ i ∈ HeegaardFloer.strip)
    (hq₂ : ∀ i, q₂ i ∈ HeegaardFloer.strip) (T : ℝ) (κ : StripSections d p) :
    Fin.append (fun i => ℓ₁ i (CR.rep (hW.shift (-T) κ) (q₁ i)))
        (fun i => ℓ₂ i (CR.rep (hW.shift T κ) (q₂ i))) =
      fun i => Fin.append ℓ₁ ℓ₂ i (CR.rep κ (movedPoints q₁ q₂ T i)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Fin.append_left, movedPoints, Fin.append_left]
    exact congrArg (ℓ₁ i) (FarFloer.Signs.rep_shift hW (-T) κ (hq₁ i))
  · rw [Fin.append_right, Fin.append_right, movedPoints, Fin.append_right]
    exact congrArg (ℓ₂ i) (FarFloer.Signs.rep_shift hW T κ (hq₂ i))

section Pieces

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' a'' : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : C(closedBall (0 : ℂ) 1, X)} {K : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip K} {P₁ P₂ : GLUA.Piece hW}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}
  {q₁ : Fin k → ℝ × ℝ} {q₂ : Fin l → ℝ × ℝ} {ℓ₁ : Fin k → (Fin d → ℂ) →L[ℝ] ℝ}
  {ℓ₂ : Fin l → (Fin d → ℂ) →L[ℝ] ℝ}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
  (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hu : IsDiscBetween Tα Tβ J a a' u)
  (hv : IsDiscBetween Tα Tβ J a' a'' v)
  (hj : GLUB.IsJoinedChart Tα Tβ (a : X) a' a'' Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
  (hjoin : GLUA.IsJoined P₁ P₂ R')
  (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ (fun _ => J) (ρ / 2))
  (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ (fun _ => J) (ρ / 2))
  (hξ₁ : IsSectionOf Φ₁ ρ P₁.sol u) (hξ₂ : IsSectionOf Φ₂ ρ P₂.sol v)
  (hq₁ : ∀ i, q₁ i ∈ HeegaardFloer.strip) (hq₂ : ∀ i, q₂ i ∈ HeegaardFloer.strip)
  (hQ₁ : Function.Bijective fun v : StripSections d p =>
    (P₁.coeff.deriv hW.jets P₁.inBall v, fun i => ℓ₁ i (CR.rep v (q₁ i))))
  (hQ₂ : Function.Bijective fun v : StripSections d p =>
    (P₂.coeff.deriv hW.jets P₂.inBall v, fun i => ℓ₂ i (CR.rep v (q₂ i))))
include hp hp' hα hβ hT hJ hF h𝒥 hu hv hj hjoin hc₁ hc₂ hξ₁ hξ₂ hq₁ hq₂ hQ₁ hQ₂

/-- **Forms at points near two spliced discs.**  The discs near the two discs moved far apart are
small sections of the glued chart family, and the forms at the points moved apart frame the equation
there with the product of the two signs. -/
theorem exists_section_pointBorder {χ : WhitneyClass Tα Tβ (a : X) a''}
    (hχ : χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
    {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
      (∀ s t, dist (stripCurve id w s t)
        (GLUB.splice (stripCurve id u) (stripCurve id v) (-T) T s t) ≤ ε) →
      ∃ η ∈ ball (GLUA.splicedSection P₁ P₂ T) δ', IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ η w ∧
        (∃ h : (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T).InBall
          hW.jets η, fderiv ℝ (equation (p := p) (GLUB.glueTime T Φ₁ Φ₂) fun _ => J) η =
            (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T).deriv
              hW.jets h) ∧
        (Function.Bijective fun κ : StripSections d p =>
          (fderiv ℝ (equation (p := p) (GLUB.glueTime T Φ₁ Φ₂) fun _ => J) η κ,
            fun i => Fin.append ℓ₁ ℓ₂ i (CR.rep κ (movedPoints q₁ q₂ T i)))) ∧
        Orientation.familySign o χ (memberRep (GLUB.glueTime T Φ₁ Φ₂) (fun _ => J) (CR.rep η))
            (fun _ => J) (pointBorder (movedPoints q₁ q₂ T) (Fin.append ℓ₁ ℓ₂)) =
          Orientation.familySign o (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)
              (memberRep Φ₁ (fun _ => J) (CR.rep P₁.sol)) (fun _ => J) (pointBorder q₁ ℓ₁) *
            Orientation.familySign o (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩)
              (memberRep Φ₂ (fun _ => J) (CR.rep P₂.sol)) (fun _ => J) (pointBorder q₂ ℓ₂) := by
  subst hχ
  have hr := half_lt_self hj.fst.radius_pos
  obtain ⟨husm, huends⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨hvsm, hvends⟩ := hT.smooth_of_isDiscBetween hJ hv
  have hd₁ := Continuation.isDecayingSection_rep hj.fst husm huends hξ₁
  have hd₂ := Continuation.isDecayingSection_rep hj.snd hvsm hvends hξ₂
  have hK := hT.isStraightJoining hJ 0
  have hI : Orientation.complexPath d X ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := d) (X := X) J ▸ h𝒥 _ (hJ.scaled (left_mem_Icc.2 zero_le_one))
  have hS := fun {a a' : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (a : X) a') =>
    hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  -- the pieces normalised by forms at points
  let f₁ : StripSections d p →L[ℝ] Fin k → ℝ :=
    ContinuousLinearMap.pi fun i => evalForm hp hp' ⟨q₁ i, hq₁ i⟩ (ℓ₁ i)
  let f₂ : StripSections d p →L[ℝ] Fin l → ℝ :=
    ContinuousLinearMap.pi fun i => evalForm hp hp' ⟨q₂ i, hq₂ i⟩ (ℓ₂ i)
  have hf₁ : IsWindowForm f₁ := .pi fun i => isWindowForm_evalForm hp hp' _ _
  have hf₂ : IsWindowForm f₂ := .pi fun i => isWindowForm_evalForm hp hp' _ _
  let Q₁ := windowPiece P₁ hf₁ hQ₁
  let Q₂ := windowPiece P₂ hf₂ hQ₂
  have hjQ : GLUA.IsJoined Q₁ Q₂ R' := hjoin.congr rfl rfl rfl rfl
  have hpts := movedPoints_mem hq₁ hq₂
  have hpf : ∀ T (κ : StripSections d p), Fin.append (f₁ (hW.shift (-T) κ)) (f₂ (hW.shift T κ)) =
      fun i => Fin.append ℓ₁ ℓ₂ i (CR.rep κ (movedPoints q₁ q₂ T i)) :=
    append_apply_shift hW ℓ₁ ℓ₂ hq₁ hq₂
  have hbT : ∀ {T δ m M : ℝ} {ζ : StripSections d p}, R < T → GLUA.IsControlledBall hW.jets
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T)
      (GLUA.splicedFunctional Q₁ Q₂ T) (GLUA.splicedSection P₁ P₂ T) δ m M →
      ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ → Function.Bijective fun κ : StripSections d p =>
        (fderiv ℝ (equation (p := p) (GLUB.glueTime T Φ₁ Φ₂) fun _ => J) ζ κ,
          fun i => Fin.append ℓ₁ ℓ₂ i (CR.rep κ (movedPoints q₁ q₂ T i))) := fun hT hb hζ => by
    have h := FarFloer.Signs.bijective_fderiv_equation_of_mem_ball
      (PointCondition.isFamilyCoefficients_glue_const hj hT hr hc₁ hc₂) hb hζ
    simp only [← hpf]
    exact (Function.bijective_id.prodMap (Fin.appendEquiv k l).bijective).comp h
  obtain ⟨δ, hδ, m, hm, M, hball⟩ := FarFloer.Signs.exists_familySign_splicedSection (o := o)
    (P₁ := Q₁) (P₂ := Q₂) (b₁ := pointBorder q₁ ℓ₁) (b₂ := pointBorder q₂ ℓ₂) hI hF hp' hK hK rfl
    hj hjQ hd₁ hd₂ ⟨u, hu.isWhitneyDisk⟩ ⟨v, hv.isWhitneyDisk⟩ hξ₁.2 hξ₂.2 rfl rfl rfl rfl
    (fun ξ ξ' hξ => funext fun i => congrArg (ℓ₁ i) (hξ (hq₁ i)))
    (fun ξ ξ' hξ => funext fun i => congrArg (ℓ₂ i) (hξ (hq₂ i)))
    (fun hb hζ hd => isFraming_pointBorder hq₁ (hS (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)) hj.fst hd
      (FarFloer.Signs.bijective_fderiv_equation_of_mem_ball hc₁ hb hζ))
    (fun hb hζ hd => isFraming_pointBorder hq₂ (hS (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩)) hj.snd hd
      (FarFloer.Signs.bijective_fderiv_equation_of_mem_ball hc₂ hb hζ))
    (fun {T} _ _ _ _ hTR _ hb hζ hd => by
      rw [PointCondition.glueJoining_const, gluedBorder_pointBorder]
      exact isFraming_pointBorder (hpts T)
        (hS (juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩)))
        (hj.isDiscChart_glue hTR) hd (hbT hTR hb hζ))
  obtain ⟨R₁, C₁, hC₁⟩ := hf₁
  obtain ⟨R₂, C₂, hC₂⟩ := hf₂
  obtain ⟨ε, hε, hsec⟩ := FarFloer.Signs.exists_section_near_splicedSection (P₁ := Q₁) (P₂ := Q₂)
    (M := M) (C := max C₁ C₂) hp' hK hK rfl hj hr hc₁ hc₂ hjQ hd₁ hd₂ hξ₁.2 hξ₂.2 (lt_min hδ hδ') hm
    (hball.mono fun T hT => isControlledBall_mono hT.1 (min_le_left _ _)) fun T m' w hw => by
      have hm' : 0 ≤ m' := (norm_nonneg _).trans (hw (0, 0) ⟨by simp, mem_univ _⟩)
      refine norm_prod_le_iff.2 ⟨(hC₁ _ m' hm' fun q hq _ => ?_).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hm'), (hC₂ _ m' hm' fun q hq _ => ?_).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hm')⟩
      all_goals
        exact (congrArg norm (FarFloer.Signs.rep_shift hW _ _ hq)).trans_le
          (hw _ ⟨hq.1, mem_univ _⟩)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hball, hsec, eventually_gt_atTop R] with T hball hsec hTR w hw hdist
  obtain ⟨hwb, -⟩ := (mem_moduliSpace_iff hJ.1 a.2 a''.2).1 hw
  obtain ⟨hwsm, hwends⟩ := hT.smooth_of_isDiscBetween hJ hwb
  obtain ⟨η, hη, hηw⟩ := hsec w (by
    rw [PointCondition.glueJoining_const]
    exact ⟨(Continuation.isPathJoining_const hJ.1).isAlmostComplexFamily, hw.2⟩) hwsm hwends hdist
  have hηδ := ball_subset_ball (min_le_left δ δ') hη
  refine ⟨η, ball_subset_ball (min_le_right δ δ') hη, hηw, ⟨_, fderiv_equation_of_mem_ball
    (PointCondition.isFamilyCoefficients_glue_const hj hTR hr hc₁ hc₂) hball.1 hηδ⟩,
    hbT hTR hball.1 hηδ, ?_⟩
  have h := hball.2 η hηδ ((hS _).isDecayingSection (hj.isDiscChart_glue hTR) hw hηw)
  rwa [PointCondition.glueJoining_const, gluedBorder_pointBorder] at h

/-- **The sign near two pieces.**  Conditions on means whose derivatives at the two pieces are
matrices times forms at points have, near the two discs moved far apart, the product of the two
signs. -/
theorem exists_eventually_hasFieldSign_splice {χ : WhitneyClass Tα Tβ (a : X) a''}
    (hχ : χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
    {h₁ : MeanCondition d X k} {h₂ : MeanCondition d X l}
    (hL₁ : h₁.IsStraightenedAlong Φ₁ ρ (stripForm u))
    (hL₂ : h₂.IsStraightenedAlong Φ₂ ρ (stripForm v))
    {Λ₁ : StripSections d p →L[ℝ] Fin k → ℝ} {Λ₂ : StripSections d p →L[ℝ] Fin l → ℝ}
    (hΛ₁ : IsWindowForm Λ₁) (hΛ₂ : IsWindowForm Λ₂)
    (he₁ : ∀ κ, Λ₁ κ = h₁.slope (stripForm u)
      fun q => GLUB.fibreDeriv Φ₁ (q, CR.rep P₁.sol q) (CR.rep κ q))
    (he₂ : ∀ κ, Λ₂ κ = h₂.slope (stripForm v)
      fun q => GLUB.fibreDeriv Φ₂ (q, CR.rep P₂.sol q) (CR.rep κ q))
    (hb₁ : Function.Bijective fun v => (P₁.coeff.deriv hW.jets P₁.inBall v, Λ₁ v))
    (hb₂ : Function.Bijective fun v => (P₂.coeff.deriv hW.jets P₂.inBall v, Λ₂ v))
    {A₁ : Matrix (Fin k) (Fin k) ℝ} {A₂ : Matrix (Fin l) (Fin l) ℝ}
    (hA₁ : ∀ v, P₁.coeff.deriv hW.jets P₁.inBall v = 0 →
      Λ₁ v = A₁.mulVec fun i => ℓ₁ i (CR.rep v (q₁ i)))
    (hA₂ : ∀ v, P₂.coeff.deriv hW.jets P₂.inBall v = 0 →
      Λ₂ v = A₂.mulVec fun i => ℓ₂ i (CR.rep v (q₂ i))) :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
      (∀ s t, dist (stripCurve id w s t)
        (GLUB.splice (stripCurve id u) (stripCurve id v) (-T) T s t) ≤ ε) →
      HasFieldSign o J χ w (fun f => Fin.append ((h₁.moved (-T)).slope (stripForm w) f)
          ((h₂.moved T).slope (stripForm w) f))
        (Orientation.familySign o (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)
            (memberRep Φ₁ (fun _ => J) (CR.rep P₁.sol)) (fun _ => J) (pointBorder q₁ ℓ₁) *
              (SignType.sign A₁.det : ℤ) *
          (Orientation.familySign o (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩)
            (memberRep Φ₂ (fun _ => J) (CR.rep P₂.sol)) (fun _ => J) (pointBorder q₂ ℓ₂) *
              (SignType.sign A₂.det : ℤ))) := by
  let f₁ : StripSections d p →L[ℝ] Fin k → ℝ :=
    ContinuousLinearMap.pi fun i => evalForm hp hp' ⟨q₁ i, hq₁ i⟩ (ℓ₁ i)
  let f₂ : StripSections d p →L[ℝ] Fin l → ℝ :=
    ContinuousLinearMap.pi fun i => evalForm hp hp' ⟨q₂ i, hq₂ i⟩ (ℓ₂ i)
  have hf₁ : IsWindowForm f₁ := .pi fun i => isWindowForm_evalForm hp hp' _ _
  have hf₂ : IsWindowForm f₂ := .pi fun i => isWindowForm_evalForm hp hp' _ _
  obtain ⟨δ', hδ', hzero⟩ := exists_forall_eq_zero_of_isJoined hp' hjoin hΛ₁
    (hf₁.comp (Matrix.toLin' A₁).toContinuousLinearMap) hΛ₂
    (hf₂.comp (Matrix.toLin' A₂).toContinuousLinearMap) hb₁ hb₂ (fun v hv => (hA₁ v hv).symm)
    fun v hv => (hA₂ v hv).symm
  obtain ⟨ε, hε, hsec⟩ := exists_section_pointBorder (o := o) hp hp' hα hβ hT hJ hF h𝒥 hu hv hj
    hjoin hc₁ hc₂ hξ₁ hξ₂ hq₁ hq₂ hQ₁ hQ₂ hχ hδ'
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hzero, hsec, eventually_gt_atTop R,
    MeanCondition.exists_slope_fst (hW := hW) hj hL₁ hξ₁,
    MeanCondition.exists_slope_snd (hW := hW) hj hL₂ hξ₂] with T hzero hsec hTR hs₁ hs₂ w hw hdist
  obtain ⟨η, hη, hηw, ⟨h, hder⟩, hb, hsign⟩ := hsec w hw hdist
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a''.2 χ
  have happ := fun κ : StripSections d p => append_apply_shift hW ℓ₁ ℓ₂ hq₁ hq₂ T κ
  obtain ⟨B, hB, hBs⟩ := exists_matrix_append_eq
    (D := (fderiv ℝ (equation (p := p) (GLUB.glueTime T Φ₁ Φ₂) fun _ => J) η).toLinearMap)
    (f₁ := f₁.toLinearMap.comp (hW.shift (-T)).toLinearMap)
    (g₁ := Λ₁.toLinearMap.comp (hW.shift (-T)).toLinearMap)
    (f₂ := f₂.toLinearMap.comp (hW.shift T).toLinearMap)
    (g₂ := Λ₂.toLinearMap.comp (hW.shift T).toLinearMap) (A₁ := A₁) (A₂ := A₂)
    (by simp only [← happ] at hb; exact hb) fun s hs κ hκ h₁ h₂ =>
      hzero s hs η hη h κ (by rw [← hder]; exact hκ) h₁ h₂
  convert hasFieldSign_of_pointForms (movedPoints_mem hq₁ hq₂ T) hS (hj.isDiscChart_glue hTR) h𝒥 hJ
    hw hηw hb (A := B) fun κ hκ => ?_ using 1
  · rw [hsign, hBs, sign_mul]
    push_cast
    ring
  · rw [hs₁ w η hηw κ, hs₂ w η hηw κ, ← he₁, ← he₂, ← happ κ]
    exact hB κ hκ

end Pieces

/-- A disc translated back. -/
theorem translate_neg_translate {X : Type*} [TopologicalSpace X] (c : ℝ)
    (w : C(closedBall (0 : ℂ) 1, X)) :
    FloerAnalysis.translate (-c) (FloerAnalysis.translate c w) = w := by
  rw [translate_eq_comp_diskShift, translate_eq_comp_diskShift, ContinuousMap.comp_assoc,
    ← diskShift_add, add_neg_cancel, diskShift_zero, ContinuousMap.comp_id]

/-- The sign near two discs moved symmetrically. -/
theorem exists_eventually_hasFieldSign_near {X : Type*} [MetricSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
    {a a' a'' : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u v : C(closedBall (0 : ℂ) 1, X)} (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hu : IsDiscBetween Tα Tβ J a a' u) (hv : IsDiscBetween Tα Tβ J a' a'' v)
    {χ : WhitneyClass Tα Tβ (a : X) a''}
    (hχ : χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
    (hru : IsRegularOfIndex p Tα Tβ J a a' u k) (hrv : IsRegularOfIndex p Tα Tβ J a' a'' v l)
    {h₁ : MeanCondition d X k} {h₂ : MeanCondition d X l} (h₁u : h₁.IsDefinedAt (stripForm u))
    (h₂v : h₂.IsDefinedAt (stripForm v)) {ε₁ ε₂ : ℤ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0)
    (hs₁ : HasFieldSign o J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) u (h₁.slope (stripForm u)) ε₁)
    (hs₂ : HasFieldSign o J (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) v (h₂.slope (stripForm v)) ε₂) :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
      (∀ s t, dist (stripCurve id w s t)
        (GLUB.splice (stripCurve id u) (stripCurve id v) (-T) T s t) ≤ ε) →
      HasFieldSign o J χ w (fun f => Fin.append ((h₁.moved (-T)).slope (stripForm w) f)
        ((h₂.moved T).slope (stripForm w) f)) (ε₁ * ε₂) := by
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, hL₁, hL₂, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    MeanCondition.exists_joinedChart p h₁ h₂ hT hJ hu hv h₁u h₂v
  obtain ⟨K, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  obtain ⟨P₁, Λ₁, q₁, ℓ₁, A₁, hc₁, rfl, hsm₁, hΛ₁, he₁, hbij₁, hq₁, hQ₁, hA₁, hsg₁⟩ :=
    exists_signedPiece hp hp' hα hβ hT hJ hF h𝒥 hu hW hj.fst hξ₁ hb₁ hru h₁u hε₁ hs₁
  obtain ⟨P₂, Λ₂, q₂, ℓ₂, A₂, hc₂, rfl, hsm₂, hΛ₂, he₂, hbij₂, hq₂, hQ₂, hA₂, hsg₂⟩ :=
    exists_signedPiece hp hp' hα hβ hT hJ hF h𝒥 hv hW hj.snd hξ₂ hb₂ hrv h₂v hε₂ hs₂
  have hr := half_lt_self hj.fst.radius_pos
  rw [← hsg₁, ← hsg₂]
  exact exists_eventually_hasFieldSign_splice hp hp' hα hβ hT hJ hF h𝒥 hu hv hj
    (GLUB.isJoined_of_isJoinedChart hj hr hc₁ hc₂ hsm₁ hsm₂)
    (Continuation.isFamilyCoefficients_of_isClampedChart hj.fst hr hc₁)
    (Continuation.isFamilyCoefficients_of_isClampedChart hj.snd hr hc₂) hξ₁ hξ₂ hq₁ hq₂ hQ₁ hQ₂ hχ
    hL₁ hL₂ hΛ₁ hΛ₂ he₁ he₂ hbij₁ hbij₂ hA₁ hA₂

/-- **The sign near two spliced discs.**  Two consecutive regular discs carry as many conditions on
means as their indices.  At a disc near the two discs put at the ends of a long neck the conditions
of the first one followed by those of the second one have the product of the two signs. -/
theorem exists_hasFieldSign_splice {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {o : CoherentOrientation 𝒥 Tα Tβ} {a a' a'' : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : C(closedBall (0 : ℂ) 1, X)} {E : Type*} [MetricSpace E]
    {e : X → E} (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hu : IsDiscBetween Tα Tβ J a a' u) (hv : IsDiscBetween Tα Tβ J a' a'' v)
    {χ : WhitneyClass Tα Tβ (a : X) a''}
    (hχ : χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
    (hru : IsRegularOfIndex p Tα Tβ J a a' u k) (hrv : IsRegularOfIndex p Tα Tβ J a' a'' v l)
    {h₁ : MeanCondition d X k} {h₂ : MeanCondition d X l} (h₁u : h₁.IsDefinedAt (stripForm u))
    (h₂v : h₂.IsDefinedAt (stripForm v)) {ε₁ ε₂ : ℤ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0)
    (hs₁ : HasFieldSign o J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) u (h₁.slope (stripForm u)) ε₁)
    (hs₂ : HasFieldSign o J (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) v (h₂.slope (stripForm v)) ε₂) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ c₁ c₂, T₀ < c₂ - c₁ →
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
        IsSplicedAt (stripCurve e u) (stripCurve e v) ε c₁ c₂ (stripCurve e w) →
        HasFieldSign o J χ w (fun f => Fin.append ((h₁.moved c₁).slope (stripForm w) f)
          ((h₂.moved c₂).slope (stripForm w) f)) (ε₁ * ε₂) := by
  let : MetricSpace X := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨ε, hε, hT₀⟩ := exists_eventually_hasFieldSign_near hp hp' hα hβ hT hJ hF h𝒥 hu hv hχ
    hru hrv h₁u h₂v hε₁ hε₂ hs₁ hs₂
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hT₀
  refine ⟨ε, hε, 2 * T₀, fun c₁ c₂ hc w hw hsp => ?_⟩
  have hb₁ : -((c₂ - c₁) / 2) + (c₁ + c₂) / 2 = c₁ := by ring
  have hb₂ : (c₂ - c₁) / 2 + (c₁ + c₂) / 2 = c₂ := by ring
  have hw' := translate_mem_moduliSpace hw ((c₁ + c₂) / 2)
  have h := hT₀ ((c₂ - c₁) / 2) (by linarith) _ hw' (by
    refine Continuation.dist_splice_translate_iff.2 ?_
    rw [hb₁, hb₂]
    exact ((GLUA.isSplicedAt_comp_isometry hisom).1 hsp).2)
  rw [← translate_neg_translate ((c₁ + c₂) / 2) w]
  refine HasFieldSign.translate_slopes hp hp' hα hβ hT hJ hF hw' (c := -((c₁ + c₂) / 2)) ?_
  rwa [show c₁ + -((c₁ + c₂) / 2) = -((c₂ - c₁) / 2) by ring,
    show c₂ + -((c₁ + c₂) / 2) = (c₂ - c₁) / 2 by ring]

end SeidelSmith
