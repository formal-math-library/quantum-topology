/-
The gauges of the cut pieces at the last end and of their gluing, with the fields.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.CutSections
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedEndFields
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.LastGauge
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexParameter

/-!
# The gauged pieces at the last end

Sections of a rectangle and of a disc joined at the last end that vanish late have gauges that
glue: that of the rectangle is exact at the ends and that of the disc starts from its angle.  For
long necks the glued gauge is a gauged reading of the glued section, and its fields are those of
the rectangle before a long window and tend to those of the disc after it (Ozsváth and Szabó,
proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_last_pieces`: the gauges, the reading and the fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A chart family along a disc that is static beyond a time is so beyond every later one. -/
theorem isDiscChart_mono {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R R₁ : ℝ} (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hR : R ≤ R₁) :
    TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R₁ where
  radius_pos := h.radius_pos
  time_nonneg := h.time_nonneg.trans hR
  isOpen_source := h.isOpen_source
  isOpen_target := h.isOpen_target
  subset_source := h.subset_source
  contMDiffOn := h.contMDiffOn
  isInvertible := h.isInvertible
  contMDiffOn_inverse := h.contMDiffOn_inverse
  left_inv := h.left_inv
  right_inv := h.right_inv
  static_pos q t hq ht ht' := h.static_pos q t hq (hR.trans_lt ht) (hR.trans_lt ht')
  static_neg q t hq ht ht' :=
    h.static_neg q t hq (ht.trans_le (neg_le_neg hR)) (ht'.trans_le (neg_le_neg hR))
  zero_pos p hp ht := h.zero_pos p hp (hR.trans_lt ht)
  zero_neg p hp ht := h.zero_neg p hp (ht.trans_le (neg_le_neg hR))
  edge_zero := h.edge_zero
  edge_one := h.edge_one

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) (hio : i ≠ o)
  {x y z v w : SymmetricProductSpace D.Surface D.d}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {h c₀ ρ R : ℝ} {hh : 1 / 5 ≤ h} (hc₀ : |c₀| < bandRadius h) (hH : 1 / 5 ≤ h + c₀)
  {Φ : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  (hJo : IsJoinedRectangleVertex false (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v w Φ Ψ V W ρ R)
  {S : ℝ} (hL : Continuation.IsStraightJoining (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve o)) (fun _ => P 3) S)
  {η₁ : RectangleW D.d hh} {f₂ : ℝ × ℝ → Fin D.d → ℂ} (hη₁ : IsDecayingSection hh ρ η₁)
  (hf₂ : Continuation.IsDecayingSection ρ f₂) {R₀ R' : ℝ}
  (h₁z : ∀ q : ℝ × ℝ, R₀ ≤ |q.2| → Punctured.rep η₁ q = 0)
  (h₂z : ∀ q : ℝ × ℝ, R₀ ≤ |q.2| → f₂ q = 0)
  {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o)) v w}
  (hover : (Continuation.memberRep (Φ true) (fun _ => P 3) f₂).IsOver φ)
  (h₀ : R₀ < R') (hR : max R (3 * h) + 1 ≤ R')

include Δ hP hJ hio hF hc₀ hH hJo hL hη₁ hf₂ h₁z h₂z hover h₀ hR in
/-- **The gauged pieces at the last end**, their gluing and its fields. -/
theorem exists_last_pieces :
    ∃ (k k₂ : ℤ) (G G₂ : ℝ × ℝ → RealLinearMaps D.d) (M : ℝ),
      IsGaugedReading F x y z v hh (Φ false) c₀ η₁ k G ∧
      IsGauge (shiftAngle F.acd.ac k)
        (stillRep (Continuation.memberRep (Φ true) (fun _ => P 3) f₂) R') v w k₂ G₂ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| →
        G₂ (s, t) = G₂ (s, t')) ∧
      0 ≤ M ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G (s, t) = G₂ (s, t')) ∧
      (∀ᶠ T in atTop, ∀ ξT : RectangleW D.d hh, IsDecayingSection hh ρ ξT →
        Punctured.rep ξT = glueEnd T (Punctured.rep η₁) f₂ →
        IsGaugedReading F x y z w hh (glueVertex false T Φ) c₀ ξT (k + k₂) (glueEnd T G G₂)) ∧
      ∀ e > 0, ∀ᶠ T in atTop, ∀ ξT : RectangleW D.d hh,
        Punctured.rep ξT = glueEnd T (Punctured.rep η₁) f₂ →
        IsEndGlued 1 T e
          (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) (glueVertex false T Φ))
            (Punctured.rep ξT ∘ movePoint (bandBack h c₀)) (glueEnd T G G₂))
          (gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) (Φ false))
            (Punctured.rep η₁ ∘ movePoint (bandBack h c₀)) G)
          (fun q => lead (gaugedRep
              (stillRep (Continuation.memberRep (Φ true) (fun _ => P 3) f₂) R') (P 3) G₂)
            (Scaling.scaledPath (fun _ _ => q.1) (P 3)) q.2)
          (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) (glueVertex false T Φ))
            (Punctured.rep ξT ∘ movePoint (bandBack h c₀)) (glueEnd T G G₂))
          (gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) (Φ false))
            (Punctured.rep η₁ ∘ movePoint (bandBack h c₀)) G)
          (gaugedRep (stillRep (Continuation.memberRep (Φ true) (fun _ => P 3) f₂) R') (P 3)
            G₂).potential := by
  have hc₁ : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v (Φ false) (Ψ false)
      (V false) (W false) ρ R := hJo.rectangle
  have hc₂ : TR.IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o)) v w (Φ true)
      (Ψ true) (V true) (W true) ρ R := hJo.disc
  obtain ⟨r₁, hr₁, hle₁⟩ := hη₁.norm_le
  obtain ⟨r₂, hr₂, hle₂⟩ := hf₂.small
  have hg := isHeightMove_bandBack hh hc₀
  have hRR : R + 1 ≤ R' := le_trans (by linarith [le_max_left R (3 * h)]) hR
  obtain ⟨k, G, M₁, hG, hN₁, hR₁, h₃, hHM, -, hex⟩ :=
    exists_exact_gaugedReading Δ hP hJ hF hc₀ hH hc₁ hη₁ h₁z
  obtain ⟨k₂, G₂, M₂, hG₂, hst, hM₂, hsm, hu, he₀, he₁, hend, hend'⟩ :=
    exists_discPiece (x := x) (y := y) (z := z) hc₂ hL hover (fun q _ hq => h₂z q hq) h₀ hRR hF k
  set M := max M₁ M₂
  have hhM : 3 * h ≤ M := h₃.le.trans (le_max_left _ _)
  have hRM : R ≤ M := hR₁.le.trans (le_max_left _ _)
  have hR₀M : R₀ ≤ M := hN₁.trans (le_max_left _ _)
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M →
      Punctured.rep η₁ (s, t) = f₂ (s, t') := fun s _ t t' ht ht' => by
    rw [h₁z (s, t) (le_trans (by linarith) (le_abs_self t)),
      h₂z (s, t') (le_trans (by linarith) (neg_le_abs t'))]
  have hball₁ : ∀ p ∈ rectangleStrip h,
      (p, Punctured.rep η₁ p) ∈ V false ∧ (p, (0 : Fin D.d → ℂ)) ∈ V false := fun p hp =>
    ⟨hc₁.subset_source ⟨hp, mem_ball_zero_iff.2 ((hle₁ p).trans_lt hr₁)⟩,
      hc₁.subset_source ⟨hp, mem_ball_self hc₁.radius_pos⟩⟩
  have hball₂ : ∀ p ∈ strip, (p, f₂ p) ∈ V true ∧ (p, (0 : Fin D.d → ℂ)) ∈ V true := fun p hp =>
    ⟨hc₂.subset_source ⟨hp, mem_ball_zero_iff.2 ((hle₂ p hp).trans_lt hr₂)⟩,
      hc₂.subset_source ⟨hp, mem_ball_self hc₂.radius_pos⟩⟩
  have hover₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G (s, t) = G₂ (s, t') :=
    fun s hs t t' ht ht' => by
      have hp : ((s, t') : ℝ × ℝ) ∈ strip := ⟨hs, mem_univ _⟩
      exact eq_gauge_overlap
        (fibreDeriv_eq_of_agree hJo.agree hc₁.isOpen_source hc₂.isOpen_source hc₂.contMDiffOn
          (hR₁.trans_le ((le_max_left _ _).trans ht))
          (ht'.trans_lt (neg_lt_neg (hR₁.trans_le (le_max_left _ _)))) (hball₂ _ hp).2)
        (hc₂.isInvertible _ (hball₂ _ hp).2)
        (hex (s, t) ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht))
        (hend' (s, t') hp (le_trans ht' (neg_le_neg (le_max_right _ _))))
  refine ⟨k, k₂, G, G₂, M, hG, hG₂,
    fun s hs t t' ht h₁ h₂ => hst s hs t t' ht ((le_max_right _ _).trans h₁)
      ((le_max_right _ _).trans h₂), by linarith, hover₁, ?_, fun e he => ?_⟩
  · filter_upwards [eventually_ge_atTop (|h| + R + 1), eventually_gt_atTop M] with T hT hMT ξT hξ
      hrep
    exact exists_gaugedReading_glueEnd Δ hP hJ hF hc₀ hH (hJo.isRectangleChart_glue hT)
      (isGluedChart_last hJo T) hξ hrep hRM hhM (hHM.trans (le_max_left _ _)) hMT hf hball₁ hball₂
      hG hover₁ hsm hu he₀ he₁ fun p hp ht => hend p hp ((le_max_right _ _).trans ht)
  obtain ⟨ηe, Me, Le, σe, -, hendp⟩ := hJ.exists_hasEndPath (by linarith : 0 < h + c₀) false
  have hI : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hc₂' := isDiscChart_mono hc₂ (le_max_left R (3 * h))
  have key := eventually_isEndGlued_glueEnd Δ hJ hendp (δ := c₀)
    (by rw [sub_self, abs_zero]; exact hendp.radius_pos.le) (by linarith) hc₂'
    (Δ.isStripCoeff_movedPath hio false (hP 3) hc₂') hI (fun s hs => movedPath_zero false _ hs)
    (hP 3) hL hover hf₂.contDiffOn (fun q _ hq => h₂z q hq) hle₂ hr₂ h₀ hR hG₂ hu
    (fun s hs t t' ht h₁ h₂ => hst s hs t t' ht ((le_max_right M₁ M₂).trans h₁)
      ((le_max_right _ _).trans h₂)) (max_le hRM hhM)
    (Φ := fun T => moveChart (bandBack h c₀) (glueVertex false T Φ))
    (Φ₁ := moveChart (bandBack h c₀) (Φ false))
    (f₁ := Punctured.rep η₁ ∘ movePoint (bandBack h c₀)) (G₁ := G)
    (V₁ := (fun q => (movePoint (bandBack h c₀) q.1, q.2)) ⁻¹' V false)
    ((eventually_ge_atTop (max R (3 * h))).mono fun T hT =>
      ((isGluedChart_last hJo T).mono (le_max_left R (3 * h))).moveBand hh hc₀
        (le_max_right _ _) hT)
    (fun p hp => (hball₁ _ (hg.mapsTo_rectangleStrip
      (openStrip_subset_rectangleStrip _ (Punctured.interior_strip_eq_openStrip ▸ hp)))).1)
    (fun s hs t t' ht ht' => Eq.trans (by
      simp [movePoint, bandBack_of_ge hh hc₀ (show 3 * h ≤ t by linarith)]) (hf s hs t t' ht ht'))
    hover₁ he
  filter_upwards [key, eventually_ge_atTop (3 * h)] with T hT h0 ξT hrep
  rw [hrep, glueEnd_comp_band hh hc₀ h0]
  exact hT

end FloerTheory.RectangleSigns

end
