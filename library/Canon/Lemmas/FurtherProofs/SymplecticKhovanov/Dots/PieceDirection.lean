/-
The direction of the discs with a condition at an end that breaks off a rigid disc, from pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.EvalPiece
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.GluedBorders
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.SpliceGrowth
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.SplicedDirection

/-!
# The direction at the ends, from pieces

An injective half line of discs with a condition on the centre breaks into a rigid disc and a disc
with the condition.  Far out it runs in the direction of the product of the orientation of the rigid
disc by a form that grows along it and that of the other one by the condition, and against it if the
rigid disc comes second.

## Main results

* `SeidelSmith.PointCondition.forall_isDirectedAt_disc_member`: the rigid disc first.
* `SeidelSmith.PointCondition.forall_isDirectedAt_member_disc`: the rigid disc second.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (glueJoining gluedBorder)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (equation memberRep evalBorder IsDecayingSection
  IsFamilyCoefficients IsStraightJoining)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt)
open FarFloer.Signs (coordinate IsOrbitSetting)

noncomputable section

namespace SeidelSmith.PointCondition

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {h : PointCondition d X} {c : ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r S : ℝ}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' a'' : ↥(Tα ∩ Tβ)} {φ₁ : WhitneyClass Tα Tβ (a : X) a'}
  {φ₂ : WhitneyClass Tα Tβ (a' : X) a''} {χ : WhitneyClass Tα Tβ (a : X) a''}
  {P₁ P₂ : GLUA.Piece hW}
  {u₁ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ (a : X) a' u}}
  {u₂ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ (a' : X) a'' u}}
  {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {L : (Fin d → ℂ) →L[ℝ] ℂ} {v T₀ : ℝ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The sections of the glued chart family lie over the juxtaposed class. -/
theorem isOver_glue (hK : IsStraightJoining Tα Tβ (fun _ => J) S)
    (hj : GLUB.IsJoinedChart Tα Tβ (a : X) a' a'' Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
    {f₁ f₂ g : ℝ × ℝ → Fin d → ℂ} (hf₁ : IsDecayingSection ρ f₁) (hf₂ : IsDecayingSection ρ f₂)
    (hu₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁.1 q = Φ₁ (q, f₁ q))
    (hu₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂.1 q = Φ₂ (q, f₂ q))
    (hφ₁ : Quot.mk _ u₁ = φ₁) (hφ₂ : Quot.mk _ u₂ = φ₂) {T : ℝ} (hT : R < T)
    (hg : IsDecayingSection ρ g) :
    (memberRep (GLUB.glueTime T Φ₁ Φ₂) (fun _ => J) g).IsOver (juxtapose φ₁ φ₂) := by
  obtain ⟨w, hw, hwg⟩ :=
    GLUB.exists_whitneyDisk_of_isBallSection (hj.isDiscChart_glue hT) a.2 a''.2 hg.isBallSection
  rw [← hφ₁, ← hφ₂, ← hj.mk_eq_juxtapose hT a.2 a'.2 a''.2 hf₁.isBallSection hf₂.isBallSection
    hg.isBallSection (w := ⟨w, hw⟩) hu₁ hu₂ hwg]
  exact hK.isOver (hj.isDiscChart_glue hT) hg hw hwg

variable (hI : Orientation.complexPath d X ∈ 𝒥) (hS : IsOrbitSetting p F J S χ)
  (hC : GLUB.IsOrientingFamily (h.positiveCoordinates o p J c χ))
  (hj : GLUB.IsJoinedChart Tα Tβ (a : X) a' a'' Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
  (hP : GLUA.IsJoined P₁ P₂ R')
  (hc₁ : IsFamilyCoefficients P₁.coeff Φ₁ (fun _ => J) r)
  (hc₂ : IsFamilyCoefficients P₂.coeff Φ₂ (fun _ => J) r)
  (hf₁ : IsDecayingSection ρ (CR.rep P₁.sol)) (hf₂ : IsDecayingSection ρ (CR.rep P₂.sol))
  (hu₁ : ∀ q ∈ HeegaardFloer.strip, stripForm u₁.1 q = Φ₁ (q, CR.rep P₁.sol q))
  (hu₂ : ∀ q ∈ HeegaardFloer.strip, stripForm u₂.1 q = Φ₂ (q, CR.rep P₂.sol q))
  (hφ₁ : Quot.mk _ u₁ = φ₁) (hφ₂ : Quot.mk _ u₂ = φ₂) (hχ : juxtapose φ₁ φ₂ = χ)
  (hp₀ : p₀ ∈ HeegaardFloer.strip) (hv : 0 < v)
  {γ : ℝ → h.members J c χ} {l₀ : ℝ} (hc : ContinuousOn γ (Ioi l₀)) (hi : InjOn γ (Ioi l₀))
include hI hS hC hj hr hP hc₁ hc₂ hf₁ hf₂ hu₁ hu₂ hφ₁ hφ₂ hχ hp₀ hv hc hi

/-- **The rigid disc first.** -/
theorem forall_isDirectedAt_disc_member (hL : h.IsStraightenedAt c Φ₂ ρ centre L)
    {e₂ : (Fin P₂.rank → ℝ) ≃L[ℝ] ℂ} (he₂ : ∀ η, e₂ (P₂.functional η) = L (CR.rep η centre))
    (hb : Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ₁ fun _ => J) P₁.sol w, ℓ (CR.rep w p₀)))
    (hder : HasDerivAt (fun h => coordinate Ψ₁ p₀ ℓ h u₁.1) v 0)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε
      (-(T₀ + l)) 0 (stripCurve id (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (h.positiveCoordinates o p J c χ) γ
      (Orientation.familySign o φ₁ (memberRep Φ₁ (fun _ => J) (CR.rep P₁.sol)) (fun _ => J)
          (evalBorder p₀ ℓ) *
        Orientation.familySign o φ₂ (memberRep Φ₂ (fun _ => J) (CR.rep P₂.sol)) (fun _ => J)
          (complexBorder centre L)) l := by
  subst hχ
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hF := hS.extendsLocally
  have hK := hS.straight.of_path ⟨0, rfl⟩ 0
  obtain ⟨Q, hQc, hQs, e, he, hQe⟩ := FarFloer.Signs.exists_evalPiece hp hp' P₁ hp₀ ℓ
    (by rw [← FarFloer.Signs.fderiv_equation_sol P₁ hc₁]; exact hb)
  rw [← hQs] at hf₁ hu₁ ⊢
  rw [← hQc] at hc₁
  have hP' : GLUA.IsJoined Q P₂ R' := hP.congr hQc rfl hQs rfl
  have hcen : ∀ T : ℝ, centre - (0, -T) = (centre.1, centre.2 + T) := fun T =>
    Prod.ext (by simp) (by simp)
  have hq₀ : ∀ T : ℝ, (p₀.1, p₀.2 - T) ∈ HeegaardFloer.strip := fun T => ⟨hp₀.1, mem_univ _⟩
  have he' : Function.Bijective fun z : (Fin Q.rank → ℝ) × (Fin P₂.rank → ℝ) => (e₂ z.2, e z.1) :=
    (e₂.bijective.prodMap he).comp Prod.swap_bijective
  have heℓ : ∀ T w, (fun z : (Fin Q.rank → ℝ) × (Fin P₂.rank → ℝ) => (e₂ z.2, e z.1))
      (GLUA.splicedFunctional Q P₂ T w) =
        (L (CR.rep w (centre - (0, -T))), ℓ (CR.rep w (p₀.1, p₀.2 - T))) := fun T w => by
    refine Prod.ext (?_ : e₂ (P₂.functional (hW.shift T w)) = L (CR.rep w _))
      (?_ : e (Q.functional (hW.shift (-T) w)) = ℓ (CR.rep w _))
    · rw [he₂, FarFloer.Signs.rep_shift hW _ _ centre_mem_strip, hcen]
    · rw [(hQe _).1, FarFloer.Signs.rep_shift hW _ _ hp₀, sub_eq_add_neg]
  have hfun : ∀ (T m' : ℝ) (w : StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m') → ‖GLUA.splicedFunctional Q P₂ T w‖ ≤
        (‖ℓ‖ + ‖(e₂.symm : ℂ →L[ℝ] Fin P₂.rank → ℝ)‖ * ‖L‖) * m' := fun T m' w hw => by
    have hm : 0 ≤ m' := (norm_nonneg _).trans (hw p₀ hp₀)
    rw [add_mul, mul_assoc]
    exact norm_prod_le_iff.2 ⟨((hQe (hW.shift (-T) w)).2.trans
      (norm_apply_rep_shift_le ℓ hp₀ (-T) hw)).trans (le_add_of_nonneg_right (by positivity)),
      (norm_functional_shift_le he₂ centre_mem_strip T hw).trans
        (le_add_of_nonneg_left (by positivity))⟩
  have hLT : ∀ T > 0, h.IsStraightenedAt c (GLUB.glueTime T Φ₁ Φ₂) ρ (centre - (0, -T)) L :=
    fun T hT w hw => by
      have : GLUB.glueTime T Φ₁ Φ₂ (centre - (0, -T), w) = Φ₂ (centre, w) := by
        simp [GLUB.glueTime, centre, not_le.2 hT]
      rw [this]
      exact hL w hw
  have hover := fun {T g} hT hg =>
    isOver_glue (T := T) (g := g) hK hj hf₁ hf₂ hu₁ hu₂ hφ₁ hφ₂ hT hg
  have hco := fun {T} hT => isFamilyCoefficients_glue_const (T := T) hj hT hr hc₁ hc₂
  obtain ⟨δ, hδ, m, hm, M, hball⟩ := FarFloer.Signs.exists_familySign_splicedSection (o := o)
    (P₁ := Q) (P₂ := P₂) (b₁ := evalBorder p₀ ℓ) (b₂ := complexBorder centre L) hI hF hp' hK hK rfl
    hj hP' hf₁ hf₂ u₁ u₂ hu₁ hu₂ hφ₁ hφ₂ rfl rfl
    (fun ξ ξ' hξ => funext fun _ => congrArg ℓ (hξ hp₀))
    (fun ξ ξ' hξ => congrArg (fun v => ![(L v).re, (L v).im]) (hξ centre_mem_strip))
    (fun hb' hζ hd => FarFloer.Signs.isFraming_eval_of_mem_ball hF hK hp hp' hj.fst hc₁ hb' hp₀ he
      (fun w => (hQe w).1) hζ hd)
    (fun hb' hζ hd => isFraming_complexBorder_of_mem_ball hF hK hp hp' hj.snd hc₂ hb'
      centre_mem_strip e₂.bijective he₂ hζ hd)
    (fun {T} _ _ _ _ hTR _ hb' hζ hd => by
      rw [glueJoining_const, gluedBorder_evalBorder_complexBorder, ← hcen]
      exact (isFraming_append_and_relSign_eq_one hF hK.toIsTamedJoining (hover hTR hd)
        (isFraming_dotBorder_of_mem_ball hF hK hp hp' (hj.isDiscChart_glue hTR) (hco hTR) hb'
          (centre_sub_mem (-T)) (hq₀ T) he' (heℓ T) hζ hd)).1)
  obtain ⟨δ₁, hδ₁, m₁, -, M₁, hb₁⟩ := Q.exists_isControlledBall_sol
  obtain ⟨δ₂, hδ₂, m₂, -, M₂, hb₂⟩ := P₂.exists_isControlledBall_sol
  have h₁ := Orientation.familySign_eq_one_or (o := o) hI hF hK.toIsTamedJoining
    (hφ₁ ▸ hK.isOver hj.fst hf₁ u₁.2 hu₁)
    (FarFloer.Signs.isFraming_eval_of_mem_ball hF hK hp hp' hj.fst hc₁ hb₁ hp₀ he
      (fun w => (hQe w).1) (mem_ball_self hδ₁) hf₁)
  have h₂ := Orientation.familySign_eq_one_or (o := o) hI hF hK.toIsTamedJoining
    (hφ₂ ▸ hK.isOver hj.snd hf₂ u₂.2 hu₂)
    (isFraming_complexBorder_of_mem_ball hF hK hp hp' hj.snd hc₂ hb₂ centre_mem_strip e₂.bijective
      he₂ (mem_ball_self hδ₂) hf₂)
  rw [← one_mul (Orientation.familySign o φ₁ _ _ _ * _)]
  refine forall_isDirectedAt_of_splices (τ := fun T => -T) hI hS hC hj hr hc₁ hc₂ hP' hf₁ hf₂ hu₁
    hu₂ ((eventually_gt_atTop 0).mono hLT) (q₀ := fun T => (p₀.1, p₀.2 - T))
    hq₀ he' heℓ hfun ?_ ⟨δ, hδ, m, hm, M, ?_⟩ hc hi (.inl rfl) ?_ hl
  · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] <;> simp
  · filter_upwards [hball, eventually_gt_atTop R] with T hT hTR
    refine ⟨hT.1, fun ζ hζ hd => ?_⟩
    have := hT.2 ζ hζ hd
    rw [glueJoining_const, gluedBorder_evalBorder_complexBorder, ← hcen,
      familySign_append hF hK.toIsTamedJoining (hover hTR hd)
        (isFraming_dotBorder_of_mem_ball hF hK hp hp' (hj.isDiscChart_glue hTR) (hco hTR) hT.1
          (centre_sub_mem (-T)) (hq₀ T) he' (heℓ T) hζ hd) hI] at this
    exact this
  · refine fun ε hε => (eventually_exists_increase_fst (Ψ₂ := Ψ₂) hj.fst hp₀ ?_ hv
      hder hsp l₀ hε).mono fun T ⟨l₁, hl₁, l₂, hl₂, hnear, hlt⟩ =>
        ⟨l₁, hl₁, l₂, hl₂, hnear, by simpa using hlt⟩
    rw [hu₁ p₀ hp₀]
    exact (hj.fst.left_inv _ (hj.fst.subset_source
      (mk_mem_prod hp₀ (mem_ball_zero_iff.2 (hf₁.norm_lt hp₀))))).1

/-- **The rigid disc second.** -/
theorem forall_isDirectedAt_member_disc (hL : h.IsStraightenedAt c Φ₁ ρ centre L)
    {e₁ : (Fin P₁.rank → ℝ) ≃L[ℝ] ℂ} (he₁ : ∀ η, e₁ (P₁.functional η) = L (CR.rep η centre))
    (hb : Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ₂ fun _ => J) P₂.sol w, ℓ (CR.rep w p₀)))
    (hder : HasDerivAt (fun h => coordinate Ψ₂ p₀ ℓ h u₂.1) v 0)
    (hsp : ∀ ε > 0, ∀ᶠ l in atTop, IsSplicedAt (stripCurve id u₁.1) (stripCurve id u₂.1) ε
      0 (T₀ + l) (stripCurve id (γ l).1))
    {l : ℝ} (hl : l₀ < l) :
    GLUB.IsDirectedAt (h.positiveCoordinates o p J c χ) γ
      (-(Orientation.familySign o φ₁ (memberRep Φ₁ (fun _ => J) (CR.rep P₁.sol)) (fun _ => J)
          (complexBorder centre L) *
        Orientation.familySign o φ₂ (memberRep Φ₂ (fun _ => J) (CR.rep P₂.sol)) (fun _ => J)
          (evalBorder p₀ ℓ))) l := by
  subst hχ
  have hp := hS.two_lt
  have hp' := hS.ne_top
  have hF := hS.extendsLocally
  have hK := hS.straight.of_path ⟨0, rfl⟩ 0
  obtain ⟨Q, hQc, hQs, e, he, hQe⟩ := FarFloer.Signs.exists_evalPiece hp hp' P₂ hp₀ ℓ
    (by rw [← FarFloer.Signs.fderiv_equation_sol P₂ hc₂]; exact hb)
  rw [← hQs] at hf₂ hu₂ ⊢
  rw [← hQc] at hc₂
  have hP' : GLUA.IsJoined P₁ Q R' := hP.congr rfl hQc rfl hQs
  have hcen : ∀ T : ℝ, centre - (0, T) = (centre.1, centre.2 - T) := fun T =>
    Prod.ext (by simp) (by simp)
  have hq₀ : ∀ T : ℝ, (p₀.1, p₀.2 + T) ∈ HeegaardFloer.strip := fun T => ⟨hp₀.1, mem_univ _⟩
  have he' : Function.Bijective fun z : (Fin P₁.rank → ℝ) × (Fin Q.rank → ℝ) => (e₁ z.1, e z.2) :=
    e₁.bijective.prodMap he
  have heℓ : ∀ T w, (fun z : (Fin P₁.rank → ℝ) × (Fin Q.rank → ℝ) => (e₁ z.1, e z.2))
      (GLUA.splicedFunctional P₁ Q T w) =
        (L (CR.rep w (centre - (0, T))), ℓ (CR.rep w (p₀.1, p₀.2 + T))) := fun T w => by
    refine Prod.ext (?_ : e₁ (P₁.functional (hW.shift (-T) w)) = L (CR.rep w _))
      (?_ : e (Q.functional (hW.shift T w)) = ℓ (CR.rep w _))
    · rw [he₁, FarFloer.Signs.rep_shift hW _ _ centre_mem_strip, hcen, sub_eq_add_neg]
    · rw [(hQe _).1, FarFloer.Signs.rep_shift hW _ _ hp₀]
  have hfun : ∀ (T m' : ℝ) (w : StripSections d p),
      (∀ q ∈ HeegaardFloer.strip, ‖CR.rep w q‖ ≤ m') → ‖GLUA.splicedFunctional P₁ Q T w‖ ≤
        (‖(e₁.symm : ℂ →L[ℝ] Fin P₁.rank → ℝ)‖ * ‖L‖ + ‖ℓ‖) * m' := fun T m' w hw => by
    have hm : 0 ≤ m' := (norm_nonneg _).trans (hw p₀ hp₀)
    rw [add_mul, mul_assoc]
    exact norm_prod_le_iff.2 ⟨(norm_functional_shift_le he₁ centre_mem_strip (-T) hw).trans
      (le_add_of_nonneg_right (by positivity)), ((hQe (hW.shift T w)).2.trans
      (norm_apply_rep_shift_le ℓ hp₀ T hw)).trans (le_add_of_nonneg_left (by positivity))⟩
  have hLT : ∀ T ≥ 0, h.IsStraightenedAt c (GLUB.glueTime T Φ₁ Φ₂) ρ (centre - (0, T)) L :=
    fun T hT w hw => by
      have : GLUB.glueTime T Φ₁ Φ₂ (centre - (0, T), w) = Φ₁ (centre, w) := by
        simp [GLUB.glueTime, centre, show (0 : ℝ) ≤ T from hT]
      rw [this]
      exact hL w hw
  have hover := fun {T g} hT hg =>
    isOver_glue (T := T) (g := g) hK hj hf₁ hf₂ hu₁ hu₂ hφ₁ hφ₂ hT hg
  have hco := fun {T} hT => isFamilyCoefficients_glue_const (T := T) hj hT hr hc₁ hc₂
  obtain ⟨δ, hδ, m, hm, M, hball⟩ := FarFloer.Signs.exists_familySign_splicedSection (o := o)
    (P₁ := P₁) (P₂ := Q) (b₁ := complexBorder centre L) (b₂ := evalBorder p₀ ℓ) hI hF hp' hK hK rfl
    hj hP' hf₁ hf₂ u₁ u₂ hu₁ hu₂ hφ₁ hφ₂ rfl rfl
    (fun ξ ξ' hξ => congrArg (fun v => ![(L v).re, (L v).im]) (hξ centre_mem_strip))
    (fun ξ ξ' hξ => funext fun _ => congrArg ℓ (hξ hp₀))
    (fun hb' hζ hd => isFraming_complexBorder_of_mem_ball hF hK hp hp' hj.fst hc₁ hb'
      centre_mem_strip e₁.bijective he₁ hζ hd)
    (fun hb' hζ hd => FarFloer.Signs.isFraming_eval_of_mem_ball hF hK hp hp' hj.snd hc₂ hb' hp₀ he
      (fun w => (hQe w).1) hζ hd)
    (fun {T} _ _ _ _ hTR _ hb' hζ hd => by
      rw [glueJoining_const, gluedBorder_complexBorder_evalBorder, ← hcen]
      exact isFraming_dotBorder_of_mem_ball hF hK hp hp' (hj.isDiscChart_glue hTR) (hco hTR) hb'
        (centre_sub_mem T) (hq₀ T) he' (heℓ T) hζ hd)
  obtain ⟨δ₁, hδ₁, m₁, -, M₁, hb₁⟩ := P₁.exists_isControlledBall_sol
  obtain ⟨δ₂, hδ₂, m₂, -, M₂, hb₂⟩ := Q.exists_isControlledBall_sol
  have h₁ := Orientation.familySign_eq_one_or (o := o) hI hF hK.toIsTamedJoining
    (hφ₁ ▸ hK.isOver hj.fst hf₁ u₁.2 hu₁)
    (isFraming_complexBorder_of_mem_ball hF hK hp hp' hj.fst hc₁ hb₁ centre_mem_strip e₁.bijective
      he₁ (mem_ball_self hδ₁) hf₁)
  have h₂ := Orientation.familySign_eq_one_or (o := o) hI hF hK.toIsTamedJoining
    (hφ₂ ▸ hK.isOver hj.snd hf₂ u₂.2 hu₂)
    (FarFloer.Signs.isFraming_eval_of_mem_ball hF hK hp hp' hj.snd hc₂ hb₂ hp₀ he
      (fun w => (hQe w).1) (mem_ball_self hδ₂) hf₂)
  rw [← neg_one_mul (Orientation.familySign o φ₁ _ _ _ * _)]
  refine forall_isDirectedAt_of_splices (τ := fun T => T) hI hS hC hj hr hc₁ hc₂ hP' hf₁ hf₂ hu₁
    hu₂ ((eventually_ge_atTop 0).mono hLT) (q₀ := fun T => (p₀.1, p₀.2 + T)) hq₀ he' heℓ hfun ?_
    ⟨δ, hδ, m, hm, M, ?_⟩ hc hi (.inr rfl) ?_ hl
  · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] <;> simp
  · refine hball.mono fun T hT => ⟨hT.1, fun ζ hζ hd => ?_⟩
    have := hT.2 ζ hζ hd
    rwa [glueJoining_const, gluedBorder_complexBorder_evalBorder, ← hcen] at this
  · refine fun ε hε => (eventually_exists_decrease_snd (Ψ₁ := Ψ₁) hj.snd hp₀ ?_ hv
      hder hsp l₀ hε).mono fun T ⟨l₁, hl₁, l₂, hl₂, hnear, hlt⟩ =>
        ⟨l₁, hl₁, l₂, hl₂, hnear, by simpa using hlt⟩
    rw [hu₂ p₀ hp₀]
    exact (hj.snd.left_inv _ (hj.snd.subset_source
      (mk_mem_prod hp₀ (mem_ball_zero_iff.2 (hf₂.norm_lt hp₀))))).1

end SeidelSmith.PointCondition
