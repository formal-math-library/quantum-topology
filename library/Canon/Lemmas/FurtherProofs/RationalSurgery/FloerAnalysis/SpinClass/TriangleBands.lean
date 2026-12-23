/-
The fields of two tuples joined by a triangle, from bands about the three systems of circles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.FieldIndependence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.MovedLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TransitionFactors
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TurnLogThree

/-!
# Bands for a triangle

Two gradient-like fields have one lower handlebody with the circles `α` and upper circles `β`,
respectively `γ`, as for the two diagrams of a short step.  Bands about the circles, discs about
the base point and rectangles about the points of a tuple of each diagram and about common
points of `β` and `γ` are so placed that lifts of one field are carried to the other without
changing their turns along the edges.  When an integer function jumps across the circles as the
domain of a triangle through the three tuples does, the two tuples have one class.

## Main definitions

* `FloerAnalysis.SpinClass.TriangleBands`: the bands, discs and rectangles.

## Main results

* `FloerAnalysis.SpinClass.TriangleBands.mk_eq_mk`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

namespace LowerFlow.Bands

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)

/-- The level less an open set and rectangles is compact. -/
theorem isCompact_level_sdiff [CompactSpace M] {O : Set M}
    (hO : ∃ U, IsOpen U ∧ O = U ∩ F.level) {η : ℝ} (hη0 : 0 < η) (hη : η < π) (θ : Fin g → ℝ) :
    IsCompact (F.level \ (O ∪ ⋃ i, B.openRect i (θ i) η)) := by
  choose U hU hUe using fun i => (B.band_spec i (θ := θ i) hη0 hη).2.2.1
  obtain ⟨W, hW, rfl⟩ := hO
  rw [show F.level \ ((W ∩ F.level) ∪ ⋃ i, B.openRect i (θ i) η) = F.level \ (W ∪ ⋃ i, U i) by
    ext q
    constructor <;> rintro ⟨hq, h⟩ <;> refine ⟨hq, ?_⟩ <;> simpa [hUe, hq] using h]
  exact (F.isClosed_level.sdiff (hW.union (isOpen_iUnion hU))).isCompact

omit [T2Space M] in
/-- The edges of a band lie on the level, off every open band and off sets missing the band. -/
theorem param_edge {O : Set M} (hOb : ∀ i, Disjoint O (B.band i)) {i : Fin g} {δ : ℝ}
    (hδ : |δ| = B.ε i) (θ : ℝ) :
    B.param i (δ, θ) ∈ F.level ∧ B.param i (δ, θ) ∉ O ∧
      ∀ j, B.param i (δ, θ) ∉ F.openBand j (B.R j) (B.ε j) := by
  have hs : ((δ, θ) : ℝ × ℝ) ∈ B.strip i := ⟨abs_le.1 hδ.le, mem_univ _⟩
  refine ⟨F.exit_mem_level (B.crossing i δ θ hδ.le),
    fun h => disjoint_left.1 (hOb i) h (mem_image_of_mem _ hs), fun j hj => ?_⟩
  obtain ⟨⟨δ', θ'⟩, ⟨hδ', -⟩, e⟩ := hj
  have hs' : ((δ', θ') : ℝ × ℝ) ∈ B.strip j := ⟨⟨hδ'.1.le, hδ'.2.le⟩, mem_univ _⟩
  obtain rfl : j = i := not_ne_iff.1 fun hne =>
    disjoint_left.1 (B.disjoint hne) (mem_image_of_mem _ hs') (e ▸ mem_image_of_mem _ hs)
  obtain ⟨e1, -⟩ := B.eq_of_param j hs' hs e
  exact (abs_lt.2 hδ').ne (by simp only at e1; rw [e1, hδ])

omit [T2Space M] in
/-- Rectangles of lower bands with the same parametrisation lie in the open bands. -/
theorem openRect_subset_openBand {B₀ : Bands F L} (hR : B₀.R = B.R) {j : Fin g}
    (hε : B₀.ε j ≤ B.ε j) (θ η : ℝ) : B₀.openRect j θ η ⊆ F.openBand j (B.R j) (B.ε j) := by
  rw [openRect, hR]
  exact image_mono (Set.prod_mono (Ioo_subset_Ioo (neg_le_neg hε) hε) (subset_univ _))

omit [T2Space M] in
/-- Rectangles shrink with the width. -/
theorem openRect_mono (i : Fin g) (θ : ℝ) {η η' : ℝ} (h : η ≤ η') :
    B.openRect i θ η ⊆ B.openRect i θ η' :=
  image_mono (Set.prod_mono le_rfl (Ioo_subset_Ioo (by linarith) (by linarith)))

end LowerFlow.Bands

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- Bands, discs and rectangles for a triangle: the flows `F`, `F'` have the first system of
circles, `G` the second and `G'` the third.  The bands `B₁₀`, `B'₀` are low parts of `B₁`, `B'`;
their rectangles are about the second tuple and about the common points. -/
structure TriangleBands (F : LowerFlow w g) (F' : LowerFlow w' g)
    (G : LowerFlow (fun q => -w q) g) (G' : LowerFlow (fun q => -w' q) g)
    (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) where
  /-- The disc of the first system. -/
  O₁ : Set M
  /-- The disc of the second system. -/
  O₂ : Set M
  /-- The disc of the third system. -/
  O₃ : Set M
  /-- The closed disc of the third system. -/
  D₃ : Set M
  /-- Bands about the first system, for the first field. -/
  B : LowerFlow.Bands F L
  /-- Bands about the first system, for the second field. -/
  B₁ : LowerFlow.Bands F' L
  /-- Their low parts. -/
  B₁₀ : LowerFlow.Bands F' L
  /-- Bands about the second system. -/
  B' : LowerFlow.Bands G fun q => -L q
  /-- Their low parts. -/
  B'₀ : LowerFlow.Bands G fun q => -L q
  /-- Bands about the third system. -/
  B'' : LowerFlow.Bands G' fun q => -L q
  /-- The first tuple on the first system. -/
  θx : Fin g → ℝ
  /-- The second tuple on the first system. -/
  θy : Fin g → ℝ
  /-- The second tuple in the bands of the second field. -/
  θy₁ : Fin g → ℝ
  /-- The first tuple on the second system. -/
  θx' : Fin g → ℝ
  /-- The common points on the second system. -/
  θq' : Fin g → ℝ
  /-- The common points on the third system. -/
  θq'' : Fin g → ℝ
  /-- The second tuple on the third system. -/
  θy'' : Fin g → ℝ
  /-- The width on the first system. -/
  η : ℝ
  /-- The width on the second system. -/
  η' : ℝ
  /-- The width on the third system. -/
  η'' : ℝ
  /-- The small width. -/
  η₀ : ℝ
  /-- The function of the triangle on the level. -/
  N : M → ℤ
  /-- The sign of the level. -/
  c : ℤ
  η_mem : η ∈ Ioo 0 π
  η'_mem : η' ∈ Ioo 0 π
  η''_mem : η'' ∈ Ioo 0 π
  η₀_mem : η₀ ∈ Ioo 0 π
  isOpen_O₁ : ∃ U, IsOpen U ∧ O₁ = U ∩ F.level
  isOpen_O₂ : ∃ U, IsOpen U ∧ O₂ = U ∩ G.level
  isOpen_O₃ : ∃ U, IsOpen U ∧ O₃ = U ∩ G'.level
  O₁_subset : O₁ ⊆ O₂
  O₂_subset : O₂ ⊆ O₃
  O₃_subset : O₃ ⊆ D₃
  isCompact_D₃ : IsCompact D₃
  D₃_subset : D₃ ⊆ G'.level
  isPreconnected_rim : IsPreconnected (D₃ \ O₃)
  nonempty_rim : (D₃ \ O₃).Nonempty
  exists_log : ∀ f : M → ℂ, ContinuousOn f D₃ → (∀ p ∈ D₃, f p ≠ 0) →
    ∃ l : M → ℂ, ContinuousOn l D₃ ∧ ∀ p ∈ D₃, Complex.exp (l p) = f p
  ext₁ : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
    ContinuousOn q (F.level \ O₁) → (∀ p ∈ F.level \ O₁, q p ≠ 0) →
    (∀ p ∈ (F.level \ O₁) ∩ W, q p = 1) →
    ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
      ∀ p ∈ F.level \ O₁, A p = q p
  ext₂ : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ j, G.circle j ⊆ W) →
    ContinuousOn q (G.level \ O₂) → (∀ p ∈ G.level \ O₂, q p ≠ 0) →
    (∀ p ∈ (G.level \ O₂) ∩ W, q p = 1) →
    ∃ A : M → ℂ, ContinuousOn A G.below ∧ (∀ p ∈ G.below, A p ≠ 0) ∧
      ∀ p ∈ G.level \ O₂, A p = q p
  ext₃ : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ k, G'.circle k ⊆ W) →
    ContinuousOn q (G'.level \ O₃) → (∀ p ∈ G'.level \ O₃, q p ≠ 0) →
    (∀ p ∈ (G'.level \ O₃) ∩ W, q p = 1) →
    ∃ A : M → ℂ, ContinuousOn A G'.below ∧ (∀ p ∈ G'.below, A p ≠ 0) ∧
      ∀ p ∈ G'.level \ O₃, A p = q p
  disjoint_B : ∀ i, Disjoint D₃ (B.band i)
  disjoint_B₁ : ∀ i, Disjoint D₃ (B₁.band i)
  disjoint_B' : ∀ j, Disjoint D₃ (B'.band j)
  disjoint_B'' : ∀ k, Disjoint D₃ (B''.band k)
  B₁₀_R : B₁₀.R = B₁.R
  B₁₀_lt : ∀ i, B₁₀.ε i < B₁.ε i
  B'₀_R : B'₀.R = B'.R
  B'₀_lt : ∀ j, B'₀.ε j < B'.ε j
  rect_x : ∀ i, B.openRect i (θx i) η ⊆ ⋃ j, B'.openRect j (θx' j) η'
  rect_y : ∀ i, B.openRect i (θy i) η ⊆ ⋃ k, B''.openRect k (θy'' k) η''
  rect_y₁ : ∀ i, B₁₀.openRect i (θy₁ i) η₀ ⊆ B.openRect i (θy i) η
  rect_q₀ : ∀ j, B'₀.openRect j (θq' j) η₀ ⊆ B'.openRect j (θq' j) η'
  rect_q : ∀ j, B'.openRect j (θq' j) η' ⊆ B''.openRect j (θq'' j) η''
  disjoint_x : ∀ j k, Disjoint (G.rect j (B'.R j) (B'.ε j) (θx' j) η') (B''.band k)
  disjoint_q_y : ∀ k, Disjoint (G'.rect k (B''.R k) (B''.ε k) (θq'' k) η'')
    (G'.rect k (B''.R k) (B''.ε k) (θy'' k) η'')
  locallyConstant_N :
    ∀ x ∈ F.level \ ((⋃ i, F.circle i) ∪ ((⋃ j, G.circle j) ∪ ⋃ k, G'.circle k)),
      ∀ᶠ y in 𝓝[F.level] x, N y = N x
  jump : ∀ i θ, ¬IsAngle (θx i) θ → ¬IsAngle (θy i) θ → (∀ j, B.param i (0, θ) ∉ G.circle j) →
    (∀ k, B.param i (0, θ) ∉ G'.circle k) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B.param i (δ, θ)) - N (B.param i (-δ, θ))) =
      B.o i * crossCount θ (θx i) (θy i)
  jump' : ∀ j θ, ¬IsAngle (θx' j) θ → ¬IsAngle (θq' j) θ →
    (∀ i, B'.param j (0, θ) ∉ F.circle i) → (∀ k, B'.param j (0, θ) ∉ G'.circle k) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B'.param j (δ, θ)) - N (B'.param j (-δ, θ))) =
      -(B'.o j * crossCount θ (θx' j) (θq' j))
  jump'' : ∀ k θ, ¬IsAngle (θq'' k) θ → ¬IsAngle (θy'' k) θ →
    (∀ i, B''.param k (0, θ) ∉ F.circle i) → (∀ j, B''.param k (0, θ) ∉ G.circle j) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * (N (B''.param k (δ, θ)) - N (B''.param k (-δ, θ))) =
      -(B''.o k * crossCount θ (θq'' k) (θy'' k))
  turns_lower : ∀ T : ℝ × M → ℂ × ℂ,
    ContinuousOn T (Icc 0 1 ×ˢ (F'.level \ (O₁ ∪ ⋃ i, B₁₀.openRect i (θy₁ i) η₀))) →
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ F'.level \ (O₁ ∪ ⋃ i, B₁₀.openRect i (θy₁ i) η₀),
      IsSpinor (segmentAt τ (L q (w q)) (L q (w' q))) (T (τ, q)) ∧ T (τ, q) ≠ 0) →
    (∀ i, B₁.HasEdgeTurns i fun q => T (1, q)) → ∀ i, B.HasEdgeTurns i fun q => T (0, q)
  turns_upper : ∀ R : ℝ × M → ℂ × ℂ,
    ContinuousOn R (Icc 0 1 ×ˢ (G.level \ (O₂ ∪ ⋃ j, B'₀.openRect j (θq' j) η₀))) →
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ G.level \ (O₂ ∪ ⋃ j, B'₀.openRect j (θq' j) η₀),
      IsSpinor (segmentAt τ (L q (w q)) (L q (w' q))) (R (τ, q)) ∧ R (τ, q) ≠ 0) →
    (∀ j, B'.HasEdgeTurns j fun q => R (0, q)) → ∀ j, B''.HasEdgeTurns j fun q => R (1, q)

namespace TriangleBands

variable {F : LowerFlow w g} {F' : LowerFlow w' g} {G : LowerFlow (fun q => -w q) g}
  {G' : LowerFlow (fun q => -w' q) g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  (T : TriangleBands F F' G G' L)

/-- The set over which the first field is lifted. -/
def liftX : Set M :=
  ((⋃ i, T.B.caps i) ∪ F.level \ (T.O₁ ∪ ⋃ i, T.B.openRect i (T.θx i) T.η)) ∪
    (((⋃ j, T.B'.caps j) ∪ G.level \ (T.O₂ ∪ ⋃ j, T.B'.openRect j (T.θx' j) T.η')) ∪
      ((⋃ j, T.B'₀.caps j) ∪ G.level \ (T.O₂ ∪ ⋃ j, T.B'₀.openRect j (T.θx' j) T.η₀)))

/-- The set over which the second field is lifted. -/
def liftY : Set M :=
  (((⋃ i, T.B₁.caps i) ∪ F'.level \ (T.O₁ ∪ ⋃ i, T.B₁.openRect i (T.θy₁ i) T.η₀)) ∪
    ((⋃ i, T.B₁₀.caps i) ∪ F'.level \ (T.O₁ ∪ ⋃ i, T.B₁₀.openRect i (T.θy₁ i) T.η₀))) ∪
    ((⋃ k, T.B''.caps k) ∪ G'.level \ (T.O₃ ∪ ⋃ k, T.B''.openRect k (T.θy'' k) T.η''))

/-- The level off the discs and rectangles over which the factors are glued. -/
def outer : Set M :=
  F.level \ ⋃ k : Option (Fin g ⊕ Fin g × Bool), k.elim T.O₃ (Sum.elim
    (fun j => T.B'.openRect j (T.θx' j) T.η')
    fun k => T.B''.openRect k.1 (bif k.2 then T.θy'' k.1 else T.θq'' k.1) T.η'')

variable [CompactSpace M] (hlev : G.level = F.level) (hlF : F'.level = F.level)
  (hlev' : G'.level = F.level) (hbF : F'.below = F.below) (hbG : G'.below = G.below)
  (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
  (hC₁ : ∀ i, IsCompact (F'.circle i)) (hne₁ : ∀ i, (F'.circle i).Nonempty)
  (hC' : ∀ j, IsCompact (G.circle j)) (hne' : ∀ j, (G.circle j).Nonempty)
  (hC'' : ∀ k, IsCompact (G'.circle k)) (hne'' : ∀ k, (G'.circle k).Nonempty)
  (hfin : ∀ i j, (F.circle i ∩ G.circle j).Finite)
  (hfin' : ∀ i k, (F.circle i ∩ G'.circle k).Finite)
  (hfin'' : ∀ j k, (G.circle j ∩ G'.circle k).Finite)
  (hno : ∀ i j k, ∀ x ∈ F.circle i, x ∈ G.circle j → x ∉ G'.circle k)

include hlev hlF hlev' hbF hbG hC hne hC₁ hne₁ hC' hne' hC'' hne'' hfin hfin' hfin'' hno

/-- **The discrepancy.**  Lifts over the two sides of two fields that are the given ones over the
sets of lifts have transition factors which differ by functions of the sides times an
exponential. -/
theorem exists_factors (hwc : Continuous fun q => L q (w q)) (hwc' : Continuous fun q => L q (w' q))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {n n' : M → ℝ × ℂ} (hn0 : ∀ q, n q ≠ 0) (hn0' : ∀ q, n' q ≠ 0)
    (hn : ∀ q ∈ T.liftX, n q = L q (w q)) (hn' : ∀ q ∈ T.liftY, n' q = L q (w' q))
    {s₁ s₂ t₁ t₂ : M → ℂ × ℂ} (hs₁ : ContinuousOn s₁ F.below)
    (hs₁p : ∀ q ∈ F.below, IsSpinor (n q) (s₁ q) ∧ s₁ q ≠ 0) (hs₂ : ContinuousOn s₂ G.below)
    (hs₂p : ∀ q ∈ G.below, IsSpinor (n q) (s₂ q) ∧ s₂ q ≠ 0) (ht₁ : ContinuousOn t₁ F.below)
    (ht₁p : ∀ q ∈ F.below, IsSpinor (n' q) (t₁ q) ∧ t₁ q ≠ 0) (ht₂ : ContinuousOn t₂ G.below)
    (ht₂p : ∀ q ∈ G.below, IsSpinor (n' q) (t₂ q) ∧ t₂ q ≠ 0) :
    ∃ A₁ A₂ h : M → ℂ, ContinuousOn A₁ F.below ∧ (∀ q ∈ F.below, A₁ q ≠ 0) ∧
      ContinuousOn A₂ G.below ∧ (∀ q ∈ G.below, A₂ q ≠ 0) ∧ ContinuousOn h T.outer ∧
      ∀ q ∈ T.outer, Complex.exp (h q) =
        spinorFactor (t₁ q) (t₂ q) / spinorFactor (s₁ q) (s₂ q) * (A₁ q / A₂ q) := by
  classical
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  have hLi₂ : ∀ q, Injective ((-L q : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)) := fun q =>
    neg_injective.comp (hLi q)
  have hL₂ : ∀ q (a : TangentSpace (𝓡 3) q), (-L q) (-a) = L q a := fun q a => by simp
  obtain ⟨hη0, hη⟩ := T.η_mem
  obtain ⟨hη'0, hη'⟩ := T.η'_mem
  obtain ⟨hη''0, hη''⟩ := T.η''_mem
  obtain ⟨hη₀0, hη₀⟩ := T.η₀_mem
  have hO₃b : T.O₂ ⊆ T.D₃ := T.O₂_subset.trans T.O₃_subset
  have hFlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  have hGlb : F.level ⊆ G.below := fun q hq => G.mem_below_of_level (hlev.ge hq)
  -- the turns of the lifts over the caps
  have hs₁e : ∀ i, T.B.HasEdgeTurns i s₁ := fun i =>
    T.B.hasEdgeTurns_of_caps i hLc hLi
      (hs₁.mono fun q hq => ((T.B.caps_spec i (hC i) (hne i)).2 q hq).1) fun q hq =>
      hn q (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩))) ▸
        hs₁p q ((T.B.caps_spec i (hC i) (hne i)).2 q hq).1
  have hs₂e : ∀ j, T.B'.HasEdgeTurns j s₂ := fun j =>
    T.B'.hasEdgeTurns_of_caps j hLc.neg hLi₂
      (hs₂.mono fun q hq => ((T.B'.caps_spec j (hC' j) (hne' j)).2 q hq).1) fun q hq => by
        rw [hL₂]
        exact hn q (Or.inr (Or.inl (Or.inl (mem_iUnion.2 ⟨j, hq⟩)))) ▸
          hs₂p q ((T.B'.caps_spec j (hC' j) (hne' j)).2 q hq).1
  have ht₁e : ∀ i, T.B₁.HasEdgeTurns i t₁ := fun i => by
    have hb : ∀ q ∈ T.B₁.caps i, q ∈ F.below := fun q hq =>
      hbF ▸ ((T.B₁.caps_spec i (hC₁ i) (hne₁ i)).2 q hq).1
    exact T.B₁.hasEdgeTurns_of_caps i hLc hLi (ht₁.mono hb) fun q hq =>
      hn' q (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩)))) ▸ ht₁p q (hb q hq)
  have ht₂e : ∀ k, T.B''.HasEdgeTurns k t₂ := fun k => by
    have hb : ∀ q ∈ T.B''.caps k, q ∈ G.below := fun q hq =>
      hbG ▸ ((T.B''.caps_spec k (hC'' k) (hne'' k)).2 q hq).1
    refine T.B''.hasEdgeTurns_of_caps k hLc.neg hLi₂ (ht₂.mono hb) fun q hq => ?_
    rw [hL₂]
    exact hn' q (Or.inr (Or.inl (mem_iUnion.2 ⟨k, hq⟩))) ▸ ht₂p q (hb q hq)
  -- the lift moved to the common points
  set K₁ := F'.level \ (T.O₁ ∪ ⋃ i, T.B₁₀.openRect i (T.θy₁ i) T.η₀)
  set K₂ := G.level \ (T.O₂ ∪ ⋃ j, T.B'₀.openRect j (T.θq' j) T.η₀)
  have hrect₀ : ∀ (θ : Fin g → ℝ) j, T.B'₀.openRect j (θ j) T.η₀ =
      G.openRect j (T.B'.R j) (T.B'₀.ε j) (θ j) T.η₀ := fun θ j => by
    rw [LowerFlow.Bands.openRect, T.B'₀_R]
  obtain ⟨r, hr, hrp, hrs⟩ := T.B'.exists_moved_lift
    (hwc.congr fun q => (hL₂ q (w q)).symm) hLi₂ T.isOpen_O₂
    (fun j => (T.disjoint_B' j).mono_left hO₃b) (ε₀ := T.B'₀.ε) (fun j => T.B'₀.ε_pos j)
    T.B'₀_lt hη₀0 hη₀ T.θx' T.θq' (s := s₂)
    (hs₂.mono fun q hq => hGlb (hlev.le hq.1)) fun q hq => by
      rw [hL₂]
      refine hn q (Or.inr (Or.inr (Or.inr ?_))) ▸ hs₂p q (hGlb (hlev.le hq.1))
      rwa [iUnion_congr (hrect₀ T.θx')]
  rw [← iUnion_congr (hrect₀ T.θq')] at hr hrp hrs
  have hre : ∀ j, T.B'.HasEdgeTurns j r := fun j => LowerFlow.Bands.HasEdgeTurns.congr _ _ (hs₂e j)
    fun δ hδ θ => by
    obtain ⟨hl, hO, hb⟩ := T.B'.param_edge (fun j => (T.disjoint_B' j).mono_left hO₃b) hδ θ
    refine hrs _ ⟨hl, fun h => h.elim hO fun h => ?_⟩ hb
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hb i (T.B'.openRect_subset_openBand T.B'₀_R (T.B'₀_lt i).le _ _ hi)
  -- transport
  have hK₁c : IsCompact K₁ := T.B₁₀.isCompact_level_sdiff (hlF ▸ T.isOpen_O₁) hη₀0 hη₀ T.θy₁
  have hK₂c : IsCompact K₂ := T.B'₀.isCompact_level_sdiff T.isOpen_O₂ hη₀0 hη₀ T.θq'
  obtain ⟨S, R, ℓ, hS, hSp, hS1, hR, hRp, hR0, hℓ, hℓe⟩ := exists_segment_transport
    (hK₁c.inter hK₂c) hK₁c hK₂c inter_subset_left inter_subset_right
    hwc hwc'
    (fun τ hτ q hq => F.segmentAt_ne_zero F' L hbF.symm hlF.symm hLi hτ
      (hq.elim (fun h => hlF.le h.1) fun h => hlev.le h.1))
    (t := t₁) (r := r) (ht₁.mono fun q hq => hFlb (hlF.le hq.1))
    (fun q hq => hn' q (Or.inl (Or.inr (Or.inr hq))) ▸ ht₁p q (hFlb (hlF.le hq.1)))
    hr (fun q hq => hL₂ q (w q) ▸ hrp q hq)
  have hSe : ∀ i, T.B.HasEdgeTurns i fun q => S (0, q) :=
    T.turns_lower S hS hSp fun i => LowerFlow.Bands.HasEdgeTurns.congr _ _ (ht₁e i) fun δ hδ θ => by
      obtain ⟨hl, hO, hb⟩ := T.B₁.param_edge
        (fun i => (T.disjoint_B₁ i).mono_left (T.O₁_subset.trans hO₃b)) hδ θ
      refine hS1 _ ⟨hl, fun h => h.elim hO fun h => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hb j (T.B₁.openRect_subset_openBand T.B₁₀_R (T.B₁₀_lt j).le _ _ hj)
  have hRe : ∀ j, T.B''.HasEdgeTurns j fun q => R (1, q) :=
    T.turns_upper R hR hRp fun j => LowerFlow.Bands.HasEdgeTurns.congr _ _ (hre j) fun δ hδ θ => by
      obtain ⟨hl, hO, hb⟩ := T.B'.param_edge (fun j => (T.disjoint_B' j).mono_left hO₃b) hδ θ
      refine hR0 _ ⟨hl, fun h => h.elim hO fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hb i (T.B'.openRect_subset_openBand T.B'₀_R (T.B'₀_lt i).le _ _ hi)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hS0p : ∀ q ∈ K₁, IsSpinor (L q (w q)) (S (0, q)) ∧ S (0, q) ≠ 0 := fun q hq => by
    simpa [segmentAt] using hSp 0 h0I q hq
  have hR1p : ∀ q ∈ K₂, IsSpinor (L q (w' q)) (R (1, q)) ∧ R (1, q) ≠ 0 := fun q hq => by
    simpa [segmentAt] using hRp 1 h1I q hq
  -- one side at a time
  have hsub₁ : F.level \ (T.O₁ ∪ ⋃ i, T.B.openRect i (T.θy i) T.η) ⊆ K₁ := fun q hq =>
    ⟨hlF.ge hq.1, fun h => hq.2 (h.imp id fun h => iUnion_mono T.rect_y₁ h)⟩
  have hsub₂ : G.level \ (T.O₂ ∪ ⋃ j, T.B'.openRect j (T.θq' j) T.η') ⊆ K₂ := fun q hq =>
    ⟨hq.1, fun h => hq.2 (h.imp id fun h => iUnion_mono T.rect_q₀ h)⟩
  have hsub₃ : G'.level \ (T.O₃ ∪ ⋃ k, T.B''.openRect k (T.θq'' k) T.η'') ⊆ K₂ := fun q hq =>
    ⟨hlev.ge (hlev'.le hq.1), fun h => hq.2 (h.imp (fun h => T.O₂_subset h) fun h =>
      iUnion_mono (fun j => (T.rect_q₀ j).trans (T.rect_q j)) h)⟩
  obtain ⟨A₁, h₁, hA₁, hA₁0, hh₁, he₁⟩ := T.B.exists_twist_extension hLc hLi hC hne T.isOpen_O₁
    (fun i => (T.disjoint_B i).mono_left (T.O₁_subset.trans hO₃b)) T.ext₁ hη0 hη T.θx T.θy
    (s := s₁) (t := fun q => S (0, q)) (hs₁.mono fun q hq => hFlb hq.1)
    ((hS.comp (f := fun q => ((0 : ℝ), q)) (by fun_prop) fun q hq => ⟨h0I, hq⟩).mono hsub₁)
    (fun q hq => hn q (Or.inl (Or.inr hq)) ▸ hs₁p q (hFlb hq.1))
    (fun q hq => hS0p q (hsub₁ hq)) hs₁e hSe
  obtain ⟨A₂, h₂, hA₂, hA₂0, hh₂, he₂⟩ := T.B'.exists_twist_extension hLc.neg hLi₂ hC' hne'
    T.isOpen_O₂ (fun j => (T.disjoint_B' j).mono_left hO₃b) T.ext₂ hη'0 hη' T.θx' T.θq'
    (s := s₂) (t := r) (hs₂.mono fun q hq => hGlb (hlev.le hq.1)) (hr.mono hsub₂)
    (fun q hq => by
      rw [hL₂]
      exact hn q (Or.inr (Or.inl (Or.inr hq))) ▸ hs₂p q (hGlb (hlev.le hq.1)))
    (fun q hq => hrp q (hsub₂ hq)) hs₂e hre
  obtain ⟨A₃, h₃, hA₃, hA₃0, hh₃, he₃⟩ := T.B''.exists_twist_extension hLc.neg hLi₂ hC'' hne''
    T.isOpen_O₃ (fun k => (T.disjoint_B'' k).mono_left T.O₃_subset) T.ext₃ hη''0 hη''
    T.θq'' T.θy'' (s := fun q => R (1, q)) (t := t₂)
    ((hR.comp (f := fun q => ((1 : ℝ), q)) (by fun_prop) fun q hq => ⟨h1I, hq⟩).mono hsub₃)
    (ht₂.mono fun q hq => hGlb (hlev'.le hq.1))
    (fun q hq => by rw [hL₂]; exact hR1p q (hsub₃ hq))
    (fun q hq => by
      rw [hL₂]
      exact hn' q (Or.inr (Or.inr hq)) ▸ ht₂p q (hGlb (hlev'.le hq.1)))
    hRe ht₂e
  rw [hbG] at hA₃ hA₃0
  -- where all the factors are read
  set P := T.outer
  have hPO₃ : ∀ q ∈ P, q ∉ T.O₃ := fun q hq h => hq.2 (mem_iUnion.2 ⟨none, h⟩)
  have hPO₂ : ∀ q ∈ P, q ∉ T.O₂ := fun q hq h => hPO₃ q hq (T.O₂_subset h)
  have hPO₁ : ∀ q ∈ P, q ∉ T.O₁ := fun q hq h => hPO₂ q hq (T.O₁_subset h)
  have hPx' : ∀ q ∈ P, ∀ j, q ∉ T.B'.openRect j (T.θx' j) T.η' := fun q hq j h =>
    hq.2 (mem_iUnion.2 ⟨some (Sum.inl j), h⟩)
  have hPq'' : ∀ q ∈ P, ∀ k, q ∉ T.B''.openRect k (T.θq'' k) T.η'' := fun q hq k h =>
    hq.2 (mem_iUnion.2 ⟨some (Sum.inr (k, false)), h⟩)
  have hPy'' : ∀ q ∈ P, ∀ k, q ∉ T.B''.openRect k (T.θy'' k) T.η'' := fun q hq k h =>
    hq.2 (mem_iUnion.2 ⟨some (Sum.inr (k, true)), h⟩)
  have hPq' : ∀ q ∈ P, ∀ j, q ∉ T.B'.openRect j (T.θq' j) T.η' := fun q hq j h =>
    hPq'' q hq j (T.rect_q j h)
  have hPx : ∀ q ∈ P, ∀ i, q ∉ T.B.openRect i (T.θx i) T.η := fun q hq i h =>
    (mem_iUnion.1 (T.rect_x i h)).elim (hPx' q hq)
  have hPy : ∀ q ∈ P, ∀ i, q ∉ T.B.openRect i (T.θy i) T.η := fun q hq i h =>
    (mem_iUnion.1 (T.rect_y i h)).elim (hPy'' q hq)
  have hP₁ : P ⊆ F.level \ (T.O₁ ∪ ⋃ i, (T.B.openRect i (T.θx i) T.η ∪
      T.B.openRect i (T.θy i) T.η)) := fun q hq => ⟨hq.1, fun h => h.elim (hPO₁ q hq) fun h =>
    (mem_iUnion.1 h).elim fun i hi => hi.elim (hPx q hq i) (hPy q hq i)⟩
  have hP₂ : P ⊆ G.level \ (T.O₂ ∪ ⋃ j, (T.B'.openRect j (T.θx' j) T.η' ∪
      T.B'.openRect j (T.θq' j) T.η')) := fun q hq => ⟨hlev.ge hq.1, fun h => h.elim (hPO₂ q hq)
    fun h => (mem_iUnion.1 h).elim fun j hj => hj.elim (hPx' q hq j) (hPq' q hq j)⟩
  have hP₃ : P ⊆ G'.level \ (T.O₃ ∪ ⋃ k, (T.B''.openRect k (T.θq'' k) T.η'' ∪
      T.B''.openRect k (T.θy'' k) T.η'')) := fun q hq => ⟨hlev'.ge hq.1, fun h =>
    h.elim (hPO₃ q hq) fun h => (mem_iUnion.1 h).elim fun k hk =>
      hk.elim (hPq'' q hq k) (hPy'' q hq k)⟩
  have hPK₁ : P ⊆ K₁ := fun q hq => hsub₁ ⟨hq.1, fun h =>
    h.elim (hPO₁ q hq) fun h => (mem_iUnion.1 h).elim (hPy q hq)⟩
  have hPK₂ : P ⊆ K₂ := fun q hq => hsub₂ ⟨hlev.ge hq.1, fun h =>
    h.elim (hPO₂ q hq) fun h => (mem_iUnion.1 h).elim (hPq' q hq)⟩
  -- the turning functions agree
  set ηm := min T.η (min T.η' T.η'')
  have hm₁ : ηm ≤ T.η := min_le_left _ _
  have hm₂ : ηm ≤ T.η' := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : ηm ≤ T.η'' := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Λ₀, hΛ₀, hΛ₀e⟩ := T.B.exists_log_turns_three T.B' T.B'' hlev hlev' hC hne hC' hne' hC''
    hne'' hfin hfin' hfin'' hno T.θx T.θy T.θx' T.θq' T.θq'' T.θy'' T.locallyConstant_N T.jump
    T.jump' T.jump'' (lt_min hη0 (lt_min hη'0 hη''0)) (hm₁.trans_lt hη) (P := P) (fun q hq => hq.1)
    (fun q hq i => ⟨fun h => hPx q hq i (T.B.openRect_mono i _ hm₁ h),
      fun h => hPy q hq i (T.B.openRect_mono i _ hm₁ h)⟩)
    (fun q hq j => ⟨fun h => hPx' q hq j (T.B'.openRect_mono j _ hm₂ h),
      fun h => hPq' q hq j (T.B'.openRect_mono j _ hm₂ h)⟩)
    (fun q hq k => ⟨fun h => hPq'' q hq k (T.B''.openRect_mono k _ hm₃ h),
      fun h => hPy'' q hq k (T.B''.openRect_mono k _ hm₃ h)⟩)
  -- the discrepancy has a logarithm
  set φ : M → ℂ := fun q => spinorFactor (s₁ q) (s₂ q)
  set φ' : M → ℂ := fun q => spinorFactor (t₁ q) (t₂ q)
  have hφ0 : ∀ q ∈ F.level, φ q ≠ 0 := fun q hq => spinorFactor_ne_zero (hn0 q)
    (hs₁p q (hFlb hq)).1 (hs₁p q (hFlb hq)).2 (hs₂p q (hGlb hq)).1 (hs₂p q (hGlb hq)).2
  have hφ0' : ∀ q ∈ F.level, φ' q ≠ 0 := fun q hq => spinorFactor_ne_zero (hn0' q)
    (ht₁p q (hFlb hq)).1 (ht₁p q (hFlb hq)).2 (ht₂p q (hGlb hq)).1 (ht₂p q (hGlb hq)).2
  have hA0 : ∀ q ∈ F.level, A₂ q * A₃ q ≠ 0 := fun q hq =>
    mul_ne_zero (hA₂0 q (hGlb hq)) (hA₃0 q (hGlb hq))
  refine ⟨A₁, fun q => A₂ q * A₃ q, fun q => h₂ q + h₃ q - h₁ q + ℓ q - Λ₀ q, hA₁, hA₁0,
    hA₂.mul hA₃, fun q hq => mul_ne_zero (hA₂0 q hq) (hA₃0 q hq),
    ((((hh₂.mono hP₂).add (hh₃.mono hP₃)).sub (hh₁.mono hP₁)).add
      (hℓ.mono fun q hq => ⟨hPK₁ hq, hPK₂ hq⟩)).sub hΛ₀, fun q hq => ?_⟩
  have hl := hq.1
  have hx : q ∈ T.liftX := Or.inl (Or.inr ⟨hl, fun h => h.elim (hPO₁ q hq) fun h =>
    (mem_iUnion.1 h).elim (hPx q hq)⟩)
  have hy : q ∈ T.liftY := Or.inl (Or.inr (Or.inr (hPK₁ hq)))
  have hv : L q (w q) ≠ 0 := hn q hx ▸ hn0 q
  have hv' : L q (w' q) ≠ 0 := hn' q hy ▸ hn0' q
  have a₁ := hn q hx ▸ hs₁p q (hFlb hl)
  have a₂ := hn q hx ▸ hs₂p q (hGlb hl)
  have b₁ := hn' q hy ▸ ht₁p q (hFlb hl)
  have b₂ := hn' q hy ▸ ht₂p q (hGlb hl)
  have a₃ := hS0p q (hPK₁ hq)
  have a₄ : IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0 := hL₂ q (w q) ▸ hrp q (hPK₂ hq)
  have b₃ := hR1p q (hPK₂ hq)
  have e₁ : spinorFactor (s₁ q) (S (0, q)) * spinorFactor (S (0, q)) (r q) =
      φ q * spinorFactor (s₂ q) (r q) :=
    (spinorFactor_trans hv a₁.1 a₁.2 a₃.1 a₃.2 a₄.1).trans
      (spinorFactor_trans hv a₁.1 a₁.2 a₂.1 a₂.2 a₄.1).symm
  have e₂ : φ' q = spinorFactor (t₁ q) (R (1, q)) * spinorFactor (R (1, q)) (t₂ q) :=
    (spinorFactor_trans hv' b₁.1 b₁.2 b₃.1 b₃.2 b₂.1).symm
  rw [show spinorFactor (s₁ q) (S (0, q)) = _ from he₁ q (hP₁ hq), he₂ q (hP₂ hq)] at e₁
  rw [show spinorFactor (R (1, q)) (t₂ q) = _ from he₃ q (hP₃ hq),
    hℓe q ⟨hPK₁ hq, hPK₂ hq⟩] at e₂
  rw [Complex.exp_sub, Complex.exp_add, Complex.exp_sub, Complex.exp_add, hΛ₀e q hq]
  have := hφ0 q hl
  have := hA₂0 q (hGlb hl)
  have := hA₃0 q (hGlb hl)
  have := Complex.exp_ne_zero (h₁ q)
  have := Complex.exp_ne_zero (2 * π * Complex.I * T.B.turn T.θx T.θy q)
  have := Complex.exp_ne_zero (2 * π * Complex.I * T.B'.turn T.θx' T.θq' q)
  have := Complex.exp_ne_zero (2 * π * Complex.I * T.B''.turn T.θq'' T.θy'' q)
  show _ = φ' q / φ q * (A₁ q / (A₂ q * A₃ q))
  rw [e₂]
  field_simp
  linear_combination -e₁

/-- **One class.**  Fields that are the given ones over the sets of lifts have one class. -/
theorem mk_eq_mk {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hL : L = frameMap he)
    (hwc : Continuous fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M))
    (hwc' : Continuous fun x => (⟨x, w' x⟩ : TangentBundle (𝓡 3) M))
    (hU : F.below ∪ G.below = univ) (hI : F.below ∩ G.below = F.level)
    {u u' : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
    (huK : ∀ q ∈ T.liftX, u q = w q) (huK' : ∀ q ∈ T.liftY, u' q = w' q) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk u' hu' := by
  classical
  subst hL
  obtain ⟨hη'0, hη'⟩ := T.η'_mem
  obtain ⟨hη''0, hη''⟩ := T.η''_mem
  set n : M → ℝ × ℂ := fun q => frameCoord he q (u q)
  set n' : M → ℝ × ℂ := fun q => frameCoord he q (u' q)
  have hn0 : ∀ q, n q ≠ 0 := fun q => frameCoord_ne_zero he (hu.2.1 q)
  have hn0' : ∀ q, n' q ≠ 0 := fun q => frameCoord_ne_zero he (hu'.2.1 q)
  obtain ⟨s₁, hs₁, hs₁p⟩ := F.exists_lift_below (continuous_frameCoord he hu.1) hn0
  obtain ⟨s₂, hs₂, hs₂p⟩ := G.exists_lift_below (continuous_frameCoord he hu.1) hn0
  obtain ⟨t₁, ht₁, ht₁p⟩ := F.exists_lift_below (continuous_frameCoord he hu'.1) hn0'
  obtain ⟨t₂, ht₂, ht₂p⟩ := G.exists_lift_below (continuous_frameCoord he hu'.1) hn0'
  obtain ⟨A₁, A₂, h, hA₁, hA₁0, hA₂, hA₂0, hh, hhe⟩ := T.exists_factors hlev hlF hlev' hbF hbG hC
    hne hC₁ hne₁ hC' hne' hC'' hne'' hfin hfin' hfin'' hno
    (continuous_frame (continuous_frameMap he) hwc)
    (continuous_frame (continuous_frameMap he) hwc') (continuous_frameMap he)
    (injective_frameMap he) hn0 hn0' (n := n) (n' := n')
    (fun q hq => by
      show frameCoord he q (u q) = _
      rw [huK q hq]
      exact (frameMap_apply he q _).symm)
    (fun q hq => by
      show frameCoord he q (u' q) = _
      rw [huK' q hq]
      exact (frameMap_apply he q _).symm)
    hs₁ hs₁p hs₂ hs₂p ht₁ ht₁p ht₂ ht₂p
  have hFlb : F.level ⊆ F.below := fun q hq => F.mem_below_of_level hq
  have hGlb : F.level ⊆ G.below := fun q hq => G.mem_below_of_level (hlev.ge hq)
  set φ : M → ℂ := fun q => spinorFactor (s₁ q) (s₂ q)
  set φ' : M → ℂ := fun q => spinorFactor (t₁ q) (t₂ q)
  have hφ0 : ∀ q ∈ F.level, φ q ≠ 0 := fun q hq => spinorFactor_ne_zero (hn0 q)
    (hs₁p q (hFlb hq)).1 (hs₁p q (hFlb hq)).2 (hs₂p q (hGlb hq)).1 (hs₂p q (hGlb hq)).2
  have hφ0' : ∀ q ∈ F.level, φ' q ≠ 0 := fun q hq => spinorFactor_ne_zero (hn0' q)
    (ht₁p q (hFlb hq)).1 (ht₁p q (hFlb hq)).2 (ht₂p q (hGlb hq)).1 (ht₂p q (hGlb hq)).2
  set ρ : M → ℂ := fun q => φ' q / φ q * (A₁ q / A₂ q)
  have hρc : ContinuousOn ρ F.level :=
    ((continuousOn_spinorFactor (ht₁.mono hFlb) (ht₂.mono hGlb) fun q hq =>
        (ht₁p q (hFlb hq)).2).div
      (continuousOn_spinorFactor (hs₁.mono hFlb) (hs₂.mono hGlb) fun q hq =>
        (hs₁p q (hFlb hq)).2) hφ0).mul
      ((hA₁.mono hFlb).div (hA₂.mono hGlb) fun q hq => hA₂0 q (hGlb hq))
  have hρ0 : ∀ q ∈ F.level, ρ q ≠ 0 := fun q hq => mul_ne_zero
    (div_ne_zero (hφ0' q hq) (hφ0 q hq)) (div_ne_zero (hA₁0 q (hFlb hq)) (hA₂0 q (hGlb hq)))
  -- glue over the discs
  set D : Option (Fin g ⊕ Fin g × Bool) → Set M := fun k => k.elim T.D₃ (Sum.elim
    (fun j => G.rect j (T.B'.R j) (T.B'.ε j) (T.θx' j) T.η')
    fun k => G'.rect k.1 (T.B''.R k.1) (T.B''.ε k.1) (bif k.2 then T.θy'' k.1 else T.θq'' k.1)
      T.η'')
  choose hbc' hbl' _ _ _ hUo' hrect' _ _ _ using fun j => G.exists_band_disc j (T.B'.isRadius j)
    (T.B'.ε_pos j) (T.B'.ε_le j) (T.B'.crossing j) (T.B'.inj j) (θ₀ := T.θx' j) hη'0 hη'
  choose hbc'' hbl'' _ _ _ hUo'' hrect'' _ _ _ using fun k : Fin g × Bool =>
    G'.exists_band_disc k.1 (T.B''.isRadius k.1) (T.B''.ε_pos k.1) (T.B''.ε_le k.1)
      (T.B''.crossing k.1) (T.B''.inj k.1) (θ₀ := bif k.2 then T.θy'' k.1 else T.θq'' k.1)
      hη''0 hη''
  have hDd : Pairwise fun j k => Disjoint (D j) (D k) := by
    rintro (_ | j | k) (_ | j' | k') hne
    · exact absurd rfl hne
    · exact (T.disjoint_B' j').mono_right (hrect' j').2.1
    · exact (T.disjoint_B'' k'.1).mono_right (hrect'' k').2.1
    · exact ((T.disjoint_B' j).mono_right (hrect' j).2.1).symm
    · exact (T.B'.disjoint fun h => hne (by rw [h])).mono (hrect' j).2.1 (hrect' j').2.1
    · exact (T.disjoint_x j k'.1).mono_right (hrect'' k').2.1
    · exact ((T.disjoint_B'' k.1).mono_right (hrect'' k).2.1).symm
    · exact ((T.disjoint_x j' k.1).mono_right (hrect'' k).2.1).symm
    · by_cases e : k.1 = k'.1
      · obtain ⟨i, b⟩ := k
        obtain ⟨i', b'⟩ := k'
        obtain rfl : i = i' := e
        cases b <;> cases b'
        · exact absurd rfl hne
        · exact T.disjoint_q_y i
        · exact (T.disjoint_q_y i).symm
        · exact absurd rfl hne
      · exact (T.B''.disjoint e).mono (hrect'' k).2.1 (hrect'' k').2.1
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_log_glue F.isClosed_level (D := D)
    (fun k => by
      rcases k with _ | j | k
      exacts [T.O₃_subset, image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self),
        image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)])
    (fun k => by
      rcases k with _ | j | k
      exacts [T.D₃_subset.trans hlev'.le, ((hrect' j).2.1.trans (hbl' j)).trans hlev.le,
        ((hrect'' k).2.1.trans (hbl'' k)).trans hlev'.le])
    (fun k => by rcases k with _ | j | k; exacts [T.isCompact_D₃, (hrect' j).1, (hrect'' k).1])
    (fun k => by
      rcases k with _ | j | k
      exacts [hlev' ▸ T.isOpen_O₃, hlev ▸ hUo' j, hlev' ▸ hUo'' k])
    (fun k => by
      rcases k with _ | j | k
      exacts [T.isPreconnected_rim, (hrect' j).2.2.1, (hrect'' k).2.2.1])
    (fun k => by
      rcases k with _ | j | k
      exacts [T.nonempty_rim, (hrect' j).2.2.2.1, (hrect'' k).2.2.2.1]) hDd
    (fun k => by
      rcases k with _ | j | k
      exacts [T.exists_log, (hrect' j).2.2.2.2, (hrect'' k).2.2.2.2]) hρc hρ0
    (h := h) hh hhe
  refine mk_eq_mk_of_factor he hu hu' F.isClosed_below G.isClosed_below hU hs₁ hs₂ ht₁ ht₂
    hs₁p hs₂p ht₁p ht₂p (c₁ := fun q => A₁ q * Complex.exp (-Λ q)) (c₂ := A₂)
    (hA₁.mul (Complex.continuous_exp.comp hΛ.neg).continuousOn)
    (fun q hq => mul_ne_zero (hA₁0 q hq) (Complex.exp_ne_zero _)) hA₂ hA₂0 fun q hq => ?_
  have hl : q ∈ F.level := hI ▸ hq
  show A₂ q * φ q = A₁ q * Complex.exp (-Λ q) * φ' q
  have := hA₁0 q hq.1
  have := hφ0 q hl
  have := hφ0' q hl
  have := hA₂0 q hq.2
  simp only [Complex.exp_neg, hΛe q hl, ρ]
  field_simp

end TriangleBands

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
