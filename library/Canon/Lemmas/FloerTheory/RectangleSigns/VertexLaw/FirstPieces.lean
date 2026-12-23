/-
The gauges of the cut pieces at the first end and of their gluing, with the fields.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.CutSections
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedEndFields
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.LastGauge
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.TurnedPiece
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexParameter

/-!
# The gauged pieces at the first end

Sections of a rectangle and of a disc joined at the first end that vanish late have gauges that
glue: that of the rectangle is exact at the ends and is followed by the turns of the disc.  For
long necks the glued gauge is a gauged reading of the glued section, and its fields are those of
the rectangle after a long window and tend to those of the disc before it (Ozsváth and Szabó,
proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_first_pieces`: the gauges, the reading and the fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) (hij : i ≠ j)
  {x y z v w : SymmetricProductSpace D.Surface D.d}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {h c₀ ρ R : ℝ} {hh : 1 / 5 ≤ h} (hc₀ : |c₀| < bandRadius h) (hH : 1 / 5 ≤ h + c₀)
  {Φ : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  (hJo : IsJoinedRectangleVertex true (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v w Φ Ψ V W ρ R)
  {S : ℝ} (hL : Continuation.IsStraightJoining (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (fun _ => P 0) S)
  {η₁ : RectangleW D.d hh} {f₂ : ℝ × ℝ → Fin D.d → ℂ} (hη₁ : IsDecayingSection hh ρ η₁)
  (hf₂ : Continuation.IsDecayingSection ρ f₂) {R₀ R' : ℝ}
  (h₁z : ∀ q : ℝ × ℝ, R₀ ≤ |q.2| → Punctured.rep η₁ q = 0)
  (h₂z : ∀ q : ℝ × ℝ, R₀ ≤ |q.2| → f₂ q = 0)
  {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) w x}
  (hover : (Continuation.memberRep (Φ false) (fun _ => P 0) f₂).IsOver φ)
  (h₀ : R₀ < R') (hR : R + 1 ≤ R')

include Δ hP hJ hij hF hc₀ hH hJo hL hη₁ hf₂ h₁z h₂z hover h₀ hR in
/-- **The gauged pieces at the first end**, their gluing and its fields. -/
theorem exists_first_pieces :
    ∃ (k k₂ : ℤ) (G G₂ : ℝ × ℝ → RealLinearMaps D.d) (M : ℝ),
      IsGaugedReading F x y z v hh (Φ true) c₀ η₁ k G ∧
      IsGauge (shiftAngle F.abc.ab 0)
        (stillRep (Continuation.memberRep (Φ false) (fun _ => P 0) f₂) R') w x k₂ G₂ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| →
        G₂ (s, t) = G₂ (s, t')) ∧
      0 ≤ M ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M →
        G₂ (s, t) = G (s, t') * rotationField D.d (-k₂) (s, t')) ∧
      (∀ᶠ T in atTop, ∀ ξT : RectangleW D.d hh, IsDecayingSection hh ρ ξT →
        Punctured.rep ξT = glueStart T (Punctured.rep η₁) f₂ →
        IsGaugedReading F w y z v hh (glueVertex true T Φ) c₀ ξT (k + k₂)
          (glueStart T (fun p => G p * rotationField D.d (-k₂) p) G₂)) ∧
      ∀ e > 0, ∀ᶠ T in atTop, ∀ ξT : RectangleW D.d hh,
        Punctured.rep ξT = glueStart T (Punctured.rep η₁) f₂ →
        IsEndGlued (-1) T e
          (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) (glueVertex true T Φ))
            (Punctured.rep ξT ∘ movePoint (bandBack h c₀))
            (glueStart T (fun p => G p * rotationField D.d (-k₂) p) G₂))
          (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) (Φ true))
            (Punctured.rep η₁ ∘ movePoint (bandBack h c₀))
            (fun p => G p * rotationField D.d (-k₂) p))
          (fun q => lead (gaugedRep
              (stillRep (Continuation.memberRep (Φ false) (fun _ => P 0) f₂) R') (P 0) G₂)
            (Scaling.scaledPath (fun _ _ => q.1) (P 0)) q.2)
          (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) (glueVertex true T Φ))
            (Punctured.rep ξT ∘ movePoint (bandBack h c₀))
            (glueStart T (fun p => G p * rotationField D.d (-k₂) p) G₂))
          (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) (Φ true))
            (Punctured.rep η₁ ∘ movePoint (bandBack h c₀))
            (fun p => G p * rotationField D.d (-k₂) p))
          (gaugedRep (stillRep (Continuation.memberRep (Φ false) (fun _ => P 0) f₂) R') (P 0)
            G₂).potential := by
  have hc₁ : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v (Φ true) (Ψ true) (V true)
      (W true) ρ R := hJo.rectangle
  have hc₂ : TR.IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) w x (Φ false)
      (Ψ false) (V false) (W false) ρ R := hJo.disc
  have hh0 : 0 < h := by linarith
  obtain ⟨r₁, hr₁, hle₁⟩ := hη₁.norm_le
  obtain ⟨r₂, hr₂, hle₂⟩ := hf₂.small
  have hg := isHeightMove_bandBack hh hc₀
  obtain ⟨k, G, M₁, hG, hN₁, hR₁, h₃, hHM, hex, -⟩ :=
    exists_exact_gaugedReading Δ hP hJ hF hc₀ hH hc₁ hη₁ h₁z
  obtain ⟨k₂, G₂, M₂, hG₂, hst, hM₂, hsm, hu, he₀, he₁, hend, hend'⟩ :=
    exists_discPiece_start (y := y) (z := z) (v := v) (k := k) hc₂ hL hover
      (fun q _ hq => h₂z q hq) h₀ hR hF
  set M := max M₁ M₂ with hM
  have hM1 : 1 ≤ M := le_trans (by linarith) (le_max_left M₁ M₂)
  have hRM : R ≤ M := hR₁.le.trans (le_max_left _ _)
  have hR₀M : R₀ ≤ M := hN₁.trans (le_max_left _ _)
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M →
      f₂ (s, t) = Punctured.rep η₁ (s, t') := fun s _ t t' ht ht' => by
    rw [h₂z (s, t) (le_trans (by linarith) (le_abs_self t)),
      h₁z (s, t') (le_trans (by linarith) (neg_le_abs t'))]
  have hball₁ : ∀ p ∈ rectangleStrip h,
      (p, Punctured.rep η₁ p) ∈ V true ∧ (p, (0 : Fin D.d → ℂ)) ∈ V true := fun p hp =>
    ⟨hc₁.subset_source ⟨hp, mem_ball_zero_iff.2 ((hle₁ p).trans_lt hr₁)⟩,
      hc₁.subset_source ⟨hp, mem_ball_self hc₁.radius_pos⟩⟩
  have hball₂ : ∀ p ∈ strip, (p, f₂ p) ∈ V false ∧ (p, (0 : Fin D.d → ℂ)) ∈ V false := fun p hp =>
    ⟨hc₂.subset_source ⟨hp, mem_ball_zero_iff.2 ((hle₂ p hp).trans_lt hr₂)⟩,
      hc₂.subset_source ⟨hp, mem_ball_self hc₂.radius_pos⟩⟩
  have hover₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M →
      G₂ (s, t) = G (s, t') * rotationField D.d (-k₂) (s, t') := by
    refine eqOn_turned_gauge_overlap (Φ₁ := Φ true) (Φ₂ := Φ false) (lt_of_lt_of_le one_pos hM1)
      (fun s hs t t' ht ht' => ?_) (fun p hp => hc₁.isInvertible _ (hball₁ p hp).2) hh0
      (fun p hp ht => hex p hp.1 (le_trans ht (neg_le_neg (le_max_left _ _))))
      fun p hp ht => hend p hp ((le_max_right _ _).trans ht)
    refine fibreDeriv_eq_of_agree hJo.agree hc₂.isOpen_source hc₁.isOpen_source hc₁.contMDiffOn
      (hR₁.trans_le ((le_max_left _ _).trans ht)) (ht'.trans_lt (neg_lt_neg ?_))
      (hball₁ _ ⟨⟨hs, mem_univ _⟩, fun hne => ?_⟩).2
    · exact hR₁.trans_le (le_max_left _ _)
    · rcases hne with e | e <;> have := congrArg Prod.snd e <;> simp at this <;> linarith
  have hG₁ : IsGaugedReading (F.shifted k₂) x y z v hh (Φ true) c₀ η₁ (k + k₂)
      (fun p => G p * rotationField D.d (-k₂) p) := by
    have e := hG.mul_turns Δ hP hJ hF hc₁ hη₁ (-k₂)
    rwa [neg_neg, sub_neg_eq_add] at e
  refine ⟨k, k₂, G, G₂, M, hG, hG₂,
    fun s hs t t' ht h₁ h₂ => hst s hs t t' ht ((le_max_right _ _).trans h₁)
      ((le_max_right _ _).trans h₂), by linarith, hover₁, ?_, fun e he => ?_⟩
  · filter_upwards [eventually_ge_atTop (|h| + R + 1), eventually_gt_atTop M] with T hT hMT ξT hξ
      hrep
    exact exists_gaugedReading_glueStart Δ hP hJ hc₀ hH hF (hJo.isRectangleChart_glue hT) hξ hrep
      (isGluedChart_first hJo T) hc₁.time_nonneg hRM hM1 hMT hf hball₁ hball₂ hG₁.gauge hover₁
      hsm hu he₀ he₁ fun p hp ht => (hend' p hp (le_trans ht (neg_le_neg (le_max_right _ _)))).trans
        (by simp [FramedQuadruple.angles])
  obtain ⟨ηe, Me, Le, σe, -, hendp⟩ := hJ.exists_hasEndPath (by linarith : 0 < h + c₀) true
  have hI : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have key := eventually_isEndGlued_glueStart Δ hJ hendp (δ := c₀)
    (by rw [sub_self, abs_zero]; exact hendp.radius_pos.le) (by linarith) hc₂
    (Δ.isStripCoeff_movedPath hij true (hP 0) hc₂) hI (fun s hs => movedPath_zero true _ hs)
    (hP 0) hL hover hf₂.contDiffOn (fun q _ hq => h₂z q hq) hle₂ hr₂ h₀ hR hG₂ hu
    (fun s hs t t' ht h₁ h₂ => hst s hs t t' ht ((le_max_right M₁ M₂).trans h₁)
      ((le_max_right _ _).trans h₂)) hRM
    (Φ := fun T => moveChart (bandBack h c₀) (glueVertex true T Φ))
    (Φ₁ := moveChart (bandBack h c₀) (Φ true))
    (f₁ := Punctured.rep η₁ ∘ movePoint (bandBack h c₀))
    (G₁ := fun p => G p * rotationField D.d (-k₂) p)
    (V₁ := (fun q => (movePoint (bandBack h c₀) q.1, q.2)) ⁻¹' V true)
    ((eventually_ge_atTop R).mono fun T hT =>
      (isGluedChart_first hJo T).moveBand_start hh hc₀ hc₁.time_nonneg hT)
    (fun p hp => (hball₁ _ (hg.mapsTo_rectangleStrip
      (openStrip_subset_rectangleStrip _ (Punctured.interior_strip_eq_openStrip ▸ hp)))).1)
    (fun s hs t t' ht ht' => (hf s hs t t' ht ht').trans (by
      simp [movePoint, bandBack_of_le hh hc₀ (show t' ≤ 1 / 20 by linarith)]))
    hover₁ he
  filter_upwards [key, eventually_ge_atTop (0 : ℝ)] with T hT h0 ξT hrep
  rw [hrep, glueStart_comp_band hh hc₀ h0]
  exact hT

end FloerTheory.RectangleSigns

end
