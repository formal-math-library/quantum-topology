/-
Bands about the lower circles and functions given in their parameters.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.BandRects
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideComparison

/-!
# Bands about the lower circles

Disjoint bands about the circles of the level, each parametrised by the height at its saddle and
the angle, with the orientation of the frame there.  A periodic function of the parameters is a
function on the band, continuous on the closed sets where it is continuous in the parameters.

## Main definitions

* `FloerAnalysis.SpinClass.LowerFlow.Bands`: the data.
* `FloerAnalysis.SpinClass.LowerFlow.Bands.descend`: a function of the parameters on the band.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.exists_bands`: bands in given open sets about the circles.
* `FloerAnalysis.SpinClass.LowerFlow.Bands.continuousOn_descend`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow

open _root_.FloerAnalysis.SpinClass _root_.FloerAnalysis.SpinClass.LowerFlow
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- Disjoint bands about the circles of the level, with the orientations of the trivialisation
read at the saddles. -/
structure Bands (F : LowerFlow w g) (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) where
  /-- The radii at the saddles. -/
  R : Fin g → ℝ
  /-- The heights of the bands. -/
  ε : Fin g → ℝ
  /-- The orientations. -/
  o : Fin g → ℤ
  /-- The radii are radii. -/
  isRadius : ∀ i, F.IsRadius i (R i)
  /-- The heights are positive. -/
  ε_pos : ∀ i, 0 < ε i
  /-- The heights are small. -/
  ε_le : ∀ i, ε i ≤ R i / 2
  /-- The cylinders reach the level. -/
  crossing : ∀ i δ θ, |δ| ≤ ε i → F.cyl i (R i) (δ, θ) ∈ F.crossing
  /-- The annuli are embedded. -/
  inj : ∀ i δ θ δ' θ', |δ| ≤ ε i → |δ'| ≤ ε i →
    F.annulus i (R i) (δ, θ) = F.annulus i (R i) (δ', θ') →
      cylPoint (R i) δ θ = cylPoint (R i) δ' θ'
  /-- The orientations are signs. -/
  o_eq : ∀ i, o i = 1 ∨ o i = -1
  /-- They are those of the trivialisation. -/
  det_pos : ∀ i (Y : ℝ × ℂ), |Y.1| ≤ ε i → ‖Y.2‖ ≤ R i →
    0 < (o i : ℝ) * LinearMap.det (F.reading i L Y).toLinearMap
  /-- The bands are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (F.band i (R i) (ε i)) (F.band j (R j) (ε j))

/-- Bands inside given disjoint open sets about the circles. -/
theorem exists_bands [CompactSpace M] (F : LowerFlow w g)
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty) {V : Fin g → Set M}
    (hV : ∀ i, IsOpen (V i)) (hCV : ∀ i, F.circle i ⊆ V i)
    (hVd : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∃ B : Bands F L, ∀ i, F.band i (B.R i) (B.ε i) ⊆ V i := by
  choose R hR using fun i => F.exists_isRadius i
  choose ε₁ h1 h2 h3 h4 using fun i => exists_annulus (hR i) (hC i) (hne i)
  choose ε hε0 hε hV' using fun i =>
    F.exists_band_subset i (h1 i) (hR i) (hC i) (hne i) (hV i) (hCV i)
  choose o ho hdet using fun i => F.exists_orientation i L hLc hLi
    (C := Icc (-ε i) (ε i) ×ˢ Metric.closedBall (0 : ℂ) (R i))
    ((convex_Icc _ _).prod (convex_closedBall _ _)).isPreconnected fun Y hY =>
      (mem_target_of_small (hR i) ((abs_le.2 hY.1).trans ((hε i).trans (h2 i)))
        (mem_closedBall_zero_iff.1 hY.2)).2.1
  have hsub : ∀ i, F.band i (R i) (ε i) ⊆ V i := by
    rintro i _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
    exact hV' i δ θ (abs_le.2 hδ)
  exact ⟨⟨R, ε, o, hR, hε0, fun i => (hε i).trans (h2 i),
    fun i δ θ h => h3 i δ θ (h.trans (hε i)),
    fun i δ θ δ' θ' h h' => h4 i δ θ δ' θ' (h.trans (hε i)) (h'.trans (hε i)), ho,
    fun i Y a b => hdet i Y ⟨abs_le.1 a, mem_closedBall_zero_iff.2 b⟩,
    fun i j hij => (hVd hij).mono (hsub i) (hsub j)⟩, hsub⟩

namespace Bands

variable {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)
  (i : Fin g)

/-- The parametrisation of a band. -/
def param : ℝ × ℝ → M := F.annulus i (B.R i)

/-- The parameters of a band. -/
def strip : Set (ℝ × ℝ) := Icc (-B.ε i) (B.ε i) ×ˢ univ

/-- The band. -/
def band : Set M := F.band i (B.R i) (B.ε i)

omit [T2Space M] in
/-- The parametrisation repeats itself after a turn. -/
theorem param_add_int (δ θ : ℝ) (n : ℤ) :
    B.param i (δ, θ + n * (2 * π)) = B.param i (δ, θ) := F.annulus_add_int i δ θ n

omit [T2Space M] in
/-- Only then. -/
theorem eq_of_param {p p' : ℝ × ℝ} (hp : p ∈ B.strip i) (hp' : p' ∈ B.strip i)
    (h : B.param i p = B.param i p') : p.1 = p'.1 ∧ ∃ n : ℤ, p'.2 = p.2 + n * (2 * π) :=
  cylPoint_eq_iff (B.isRadius i).1.ne'
    (B.inj i _ _ _ _ (abs_le.2 hp.1) (abs_le.2 hp'.1) h)

/-- The parametrisation is continuous. -/
theorem continuousOn_param : ContinuousOn (B.param i) (B.strip i) := fun p hp =>
  ((F.continuousAt_exit (B.crossing i p.1 p.2 (abs_le.2 hp.1))).comp
    (f := F.cyl i (B.R i)) (x := p) (continuousAt_cyl (B.isRadius i)
      (by linarith [abs_le.2 hp.1, B.ε_le i, (B.isRadius i).1]))).continuousWithinAt

/-- A periodic function of the parameters, on the band. -/
def descend {Y : Type*} [Nonempty Y] (G : ℝ × ℝ → Y) (q : M) : Y :=
  open scoped Classical in
    if h : ∃ p ∈ B.strip i, B.param i p = q then G h.choose else Classical.arbitrary Y

omit [T2Space M] in
/-- Its values. -/
theorem descend_param {Y : Type*} [Nonempty Y] {G : ℝ × ℝ → Y}
    (hG : ∀ δ, Periodic (fun θ => G (δ, θ)) (2 * π)) {p : ℝ × ℝ} (hp : p ∈ B.strip i) :
    B.descend i G (B.param i p) = G p := by
  have h : ∃ p' ∈ B.strip i, B.param i p' = B.param i p := ⟨p, hp, rfl⟩
  rw [descend, dif_pos h]
  obtain ⟨e₁, n, hn⟩ := B.eq_of_param i h.choose_spec.1 hp h.choose_spec.2
  have hper := (hG h.choose.1).int_mul n h.choose.2
  conv_rhs => rw [show p = (h.choose.1, h.choose.2 + n * (2 * π)) from Prod.ext e₁.symm hn]
  exact hper.symm

omit [T2Space M] in
/-- Every point of a band is a point of given angle window. -/
theorem exists_param_Ico {q : M} (hq : q ∈ B.band i) (a : ℝ) :
    ∃ p ∈ B.strip i, p.2 ∈ Ico a (a + 2 * π) ∧ B.param i p = q := by
  obtain ⟨⟨δ, θ⟩, hp, rfl⟩ := hq
  refine ⟨(δ, toIcoMod Real.two_pi_pos a θ), ⟨hp.1, mem_univ _⟩,
    toIcoMod_mem_Ico Real.two_pi_pos a θ, ?_⟩
  show B.param i (δ, toIcoMod Real.two_pi_pos a θ) = B.param i (δ, θ)
  conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a θ, zsmul_eq_mul]
  exact (B.param_add_int i δ _ _).symm

/-- **Continuity on the band.**  A periodic function continuous in the parameters over a closed
set is continuous there. -/
theorem continuousOn_descend {Y : Type*} [TopologicalSpace Y] [Nonempty Y] {G : ℝ × ℝ → Y}
    (hG : ∀ δ, Periodic (fun θ => G (δ, θ)) (2 * π)) {X : Set M} (hX : IsClosed X)
    (hXb : X ⊆ B.band i) (hc : ContinuousOn G (B.strip i ∩ B.param i ⁻¹' X)) :
    ContinuousOn (B.descend i G) X := by
  set K := Icc (-B.ε i) (B.ε i) ×ˢ Icc (0 : ℝ) (2 * π)
  have hK : K ⊆ B.strip i := prod_mono le_rfl (subset_univ _)
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  obtain ⟨C', hC', e⟩ := continuousOn_iff_isClosed.1
    (hc.mono (inter_subset_inter_left _ hK)) C hC
  have hcl : IsClosed (K ∩ B.param i ⁻¹' X) :=
    ((B.continuousOn_param i).mono hK).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_Icc) hX
  have hKc : IsCompact (K ∩ B.param i ⁻¹' X) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl inter_subset_left
  refine ⟨B.param i '' (C' ∩ (K ∩ B.param i ⁻¹' X)), ((hKc.inter_left hC').image_of_continuousOn
    ((B.continuousOn_param i).mono (inter_subset_right.trans
      (inter_subset_left.trans hK)))).isClosed,
    ?_⟩
  ext q
  constructor
  · rintro ⟨hq, hqX⟩
    obtain ⟨p, hp, hp2, rfl⟩ := B.exists_param_Ico i (hXb hqX) 0
    rw [mem_preimage, B.descend_param i hG hp] at hq
    refine ⟨⟨p, ?_, rfl⟩, hqX⟩
    rw [← e]
    exact ⟨hq, ⟨hp.1, hp2.1, by linarith [hp2.2]⟩, hqX⟩
  · rintro ⟨⟨p, hp, rfl⟩, hqX⟩
    rw [← e] at hp
    exact ⟨by rw [mem_preimage, B.descend_param i hG (hK hp.2.1)]; exact hp.1, hqX⟩

end Bands

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow
