/-
Sections of converging discs of tamed paths, and the persistence of regularity.
-/
import Canon.Lemmas.FloerAnalysis.TR.RegularityOpen
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity

/-!
# Sections of converging discs

Let tamed paths converge to `J₀` and their discs to a disc of `J₀` that is a section of a chart
family with Fredholm linearised equation.  Then the discs are eventually sections of the same
chart family, these sections converge in the Sobolev norm, and if the disc of `J₀` is regular, so
are the others.

## Main definitions and results

* `SeidelSmith.HasFredholmDiscs p Tα Tβ J`: the linearised equations at the discs are Fredholm.
* `SeidelSmith.IsStraightPair.tendsto_section`: convergence of the sections.
* `SeidelSmith.IsStraightPair.eventually_exists_section_mem`: the same with neighbourhoods.
* `SeidelSmith.IsStraightPair.eventually_isRegularDisc`: regularity persists.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf stripMap chartLead chartZero
  linearisation IsRegularDisc)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The linearised equation at every disc of the path is Fredholm in every chart family. -/
def HasFredholmDiscs (p : ℝ≥0∞) [Fact (1 ≤ p)] (Tα Tβ : Set X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ x y u, IsDiscBetween Tα Tβ J x y u → ∀ Φ Ψ V W ρ R, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R →
    ∀ ξ : StripSections d p, IsSectionOf Φ ρ ξ u → (linearisation Φ J ξ).IsFredholm

/-- Discs near a given one between finitely many common points have its end points. -/
theorem eventually_ends_eq [T2Space X] {Tα Tβ : Set X} (hfin : (Tα ∩ Tβ).Finite) {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) :
    ∀ᶠ v in 𝓝 u, ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x' y' : X),
      IsDiscBetween Tα Tβ J x' y' v → x' = x ∧ y' = y := by
  have key : ∀ (g : X) (z : closedBall (0 : ℂ) 1), u z = g →
      ∀ᶠ v : C(closedBall (0 : ℂ) 1, X) in 𝓝 u, ∀ g' ∈ Tα ∩ Tβ, v z = g' → g' = g := by
    intro g z hz
    have hS : IsClosed ((Tα ∩ Tβ) \ {g}) := hfin.sdiff.isClosed
    refine ((continuous_eval_const z).continuousAt.eventually_mem
      (hS.isOpen_compl.mem_nhds (x := u z) fun h => h.2 hz)).mono fun v hv g' hg hg' => ?_
    by_contra hne
    exact hv ⟨hg' ▸ hg, fun h => hne (hg'.symm.trans h)⟩
  filter_upwards [key x ⟨-Complex.I, by simp⟩ (hu.1 _ rfl),
    key y ⟨Complex.I, by simp⟩ (hu.2.1 _ rfl)] with v h₁ h₂ J x' y' hv
  exact ⟨h₁ x' hv.left_mem (hv.isWhitneyDisk.1 _ rfl),
    h₂ y' hv.right_mem (hv.isWhitneyDisk.2.1 _ rfl)⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A section of a disc of an almost complex path is a zero of the equation at that path. -/
theorem IsDiscBetween.stripMap_eq_zero (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {c : P}
    (hF : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (F c)) {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : IsDiscBetween Tα Tβ (F c) x y v) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ v) :
    stripMap (chartLead Φ F) (chartZero Φ F) (c, ξ) = 0 :=
  TR.stripMap_eq_zero_of_isSectionOf h hF.1 hv.isHolomorphicDisk hξ

namespace IsStraightPair

variable (hT : IsStraightPair (d := d) Tα Tβ) {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (hJ₀ : IsTamedPath Tα Tβ J₀) (hfred : HasFredholmDiscs p Tα Tβ J₀)

include hT hJ₀ hfred

/-- **Convergence in the Sobolev norm.**  When tamed paths converge to `J₀` and their discs to a
disc of `J₀`, the sections converge to its section. -/
theorem tendsto_section (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J₀ x y u) {ξ₀ : StripSections d p}
    (hξ₀ : IsSectionOf Φ ρ ξ₀ u) {ι : Type*} {l : Filter ι}
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJt : ∀ i, IsTamedPath Tα Tβ (J i))
    (hJ : Tendsto J l (𝓝 J₀)) {v : ι → C(closedBall (0 : ℂ) 1, X)} (hv : Tendsto v l (𝓝 u))
    (hvd : ∀ᶠ i in l, IsDiscBetween Tα Tβ (J i) x y (v i)) {ξ : ι → StripSections d p}
    (hξ : ∀ᶠ i in l, IsSectionOf Φ ρ (ξ i) (v i)) : Tendsto ξ l (𝓝 ξ₀) := by
  set E₀ := EuclideanSpace ℝ (Fin 0)
  obtain ⟨r, hr, hle⟩ := hξ₀.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hle 0)
  set r' := (r + ρ) / 2 with hr'
  have hr'ρ : r' < ρ := by rw [hr']; linarith
  have hr₀ : 0 < (ρ - r) / 2 := by linarith
  have hsc : ∀ {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}, IsTamedPath Tα Tβ J' →
      TR.IsStripCoeff (univ : Set E₀) ρ (R + 1) (chartLead Φ fun _ => J')
        (chartZero Φ fun _ => J') := fun hJ' => hT.isStripCoeff_const hJ' h E₀
  obtain ⟨Jt, -, hJjet⟩ := TR.exists_stripJets (d := d) hp hp'
  obtain ⟨C, hCr, hCa, hCb, -⟩ :=
    TR.exists_coefficients_of_isStripCoeff p (hsc hJ₀) (mem_univ (0 : E₀))
      (show 0 < r' by rw [hr']; linarith) hr'ρ
  have hmargin : ∀ᵐ q ∂volume.restrict strip, ‖Jt.val ξ₀ q‖ + (ρ - r) / 2 ≤ C.radius := by
    filter_upwards [hJjet ξ₀, CR.rep_ae_eq ξ₀] with q hq hq'
    rw [hq.1, hq', hCr, hr']
    linarith [hle q]
  have hin : C.InBall Jt ξ₀ := hmargin.mono fun q hq => by
    rw [mem_closedBall_zero_iff]; linarith
  have hlin := TR.linearisation_eq_fderiv Φ J₀ ξ₀
    (TR.fderiv_stripMap_slice Jt hJjet hCa hCb hin hr₀ hmargin).differentiableAt
  have hfr := hfred x y u hu Φ Ψ V W ρ R h ξ₀ hξ₀
  rw [hlin] at hfr
  have := hfr.finite_ker
  refine TR.tendsto_section_of_stripMap_eq_zero (c := (0 : E₀)) hp hp' (hsc hJ₀)
    (fun i => hsc (hJt i)) (mem_univ _) hr'ρ hr₀ (fun q _ => by rw [hr']; linarith [hle q])
    (IsDiscBetween.stripMap_eq_zero (F := fun _ : E₀ => J₀) h hJ₀.1 hu hξ₀) hfr.isClosed_range
    (fun ε hε => ?_) (fun m hm => ?_) ?_
  · exact h.eventually_chart_close (0 : E₀) (fun i => (hJt i).1) hJ₀.1 hJ
      (by rw [hr']; linarith) hr'ρ hε
  · filter_upwards [hv.eventually
      (TR.eventually_norm_repBounded_sub_le h hp hp' hu.isWhitneyDisk hξ₀ hm), hξ]
      with i hi hi' q hq
    refine le_trans ?_ (hi (ξ i) hi')
    simpa only [BoundedContinuousFunction.sub_apply, TR.repBounded_apply] using
      (TR.repBounded hp hp' (ξ i) - TR.repBounded hp hp' ξ₀).norm_coe_le_norm ⟨q, hq⟩
  · filter_upwards [hvd, hξ] with i hi hi'
    exact IsDiscBetween.stripMap_eq_zero (F := fun _ : E₀ => J i) h (hJt i).1 hi hi'

/-- **The neighbourhood statement.**  Discs near `u` of tamed paths near `J₀` have sections, and
all of these lie in a given neighbourhood of the section of `u`. -/
theorem eventually_exists_section_mem (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J₀ x y u)
    {ξ₀ : StripSections d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u) {O : Set (StripSections d p)}
    (hO : O ∈ 𝓝 ξ₀) :
    ∀ᶠ i : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X × C(closedBall (0 : ℂ) 1, X) in 𝓝 (J₀, u),
      IsTamedPath Tα Tβ i.1 → IsDiscBetween Tα Tβ i.1 x y i.2 →
        (∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ i.2) ∧ ∀ ξ : StripSections d p,
          IsSectionOf Φ ρ ξ i.2 → ξ ∈ O := by
  have hsec : ∀ᶠ i : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X × C(closedBall (0 : ℂ) 1, X)
      in 𝓝 (J₀, u), IsTamedPath Tα Tβ i.1 → IsDiscBetween Tα Tβ i.1 x y i.2 →
        ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ i.2 :=
    ((continuous_snd.tendsto (J₀, u)).eventually
      (TR.eventually_exists_section h hp hp' hu.isWhitneyDisk hξ₀)).mono fun i hi ht hd => by
        obtain ⟨hsm, hends⟩ :=
          hT.smooth_disc ht hd.left_mem hd.right_mem hd.isWhitneyDisk hd.isHolomorphicDisk
        exact (hi hd.isWhitneyDisk hsm hends).imp fun ξ hξ => hξ.1
  have hall : ∀ᶠ i : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X × C(closedBall (0 : ℂ) 1, X)
      in 𝓝 (J₀, u), IsTamedPath Tα Tβ i.1 → IsDiscBetween Tα Tβ i.1 x y i.2 →
        ∀ ξ : StripSections d p, IsSectionOf Φ ρ ξ i.2 → ξ ∈ O := by
    by_contra hcon
    rw [not_eventually] at hcon
    set s := {i : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X × C(closedBall (0 : ℂ) 1, X) |
      ¬(IsTamedPath Tα Tβ i.1 → IsDiscBetween Tα Tβ i.1 x y i.2 →
        ∀ ξ : StripSections d p, IsSectionOf Φ ρ ξ i.2 → ξ ∈ O)} with hsdef
    have hs : ∀ i : s, IsTamedPath Tα Tβ i.1.1 ∧ IsDiscBetween Tα Tβ i.1.1 x y i.1.2 ∧
        ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ i.1.2 ∧ ξ ∉ O := by
      rintro ⟨i, hi⟩
      simpa [s] using hi
    choose ht hd η hη hηO using hs
    have : NeBot (comap ((↑) : s → _) (𝓝 (J₀, u))) :=
      comap_neBot_iff_frequently.2 (by rw [Subtype.range_coe]; exact hcon)
    have hval : Tendsto ((↑) : s → _) (comap ((↑) : s → _) (𝓝 (J₀, u))) (𝓝 (J₀, u)) :=
      tendsto_comap
    have hlim := hT.tendsto_section hJ₀ hfred h hp hp' hu hξ₀ (J := fun i : s => i.1.1) ht
      ((continuous_fst.tendsto (J₀, u)).comp hval) ((continuous_snd.tendsto (J₀, u)).comp hval)
      (Eventually.of_forall hd) (Eventually.of_forall hη)
    obtain ⟨i, hi⟩ := (hlim.eventually hO).exists
    exact hηO i hi
  filter_upwards [hsec, hall] with i h₁ h₂ ht hd using ⟨h₁ ht hd, h₂ ht hd⟩

/-- **Regularity persists near a regular disc**, along converging tamed paths. -/
theorem eventually_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤) {ι : Type*} {l : Filter ι}
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJt : ∀ i, IsTamedPath Tα Tβ (J i))
    (hJ : Tendsto J l (𝓝 J₀)) {u : ι → C(closedBall (0 : ℂ) 1, X)} {u₀ : C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ᶠ i in l, IsDiscBetween Tα Tβ (J i) x y (u i)) (h₀ : IsDiscBetween Tα Tβ J₀ x y u₀)
    (hlim : Tendsto u l (𝓝 u₀)) (hreg : IsRegularDisc p J₀ Tα Tβ x y u₀) :
    ∀ᶠ i in l, IsRegularDisc p (J i) Tα Tβ x y (u i) := by
  classical
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ₀, hξ₀, -, hsurj⟩ := hreg
  have hex : ∀ᶠ i in l, ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ (u i) := by
    filter_upwards [(hJ.prodMk_nhds hlim).eventually
      (hT.eventually_exists_section_mem hJ₀ hfred hΦ hp hp' h₀ hξ₀ univ_mem), hu] with i hi hd
    exact (hi (hJt i) hd).1
  set ξ : ι → StripSections d p := fun i =>
    if h : ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ (u i) then h.choose else ξ₀
  have hξ : ∀ᶠ i in l, IsSectionOf Φ ρ (ξ i) (u i) := hex.mono fun i h => by
    simp only [ξ, dif_pos h]
    exact h.choose_spec
  have ht := hT.tendsto_section hJ₀ hfred hΦ hp hp' h₀ hξ₀ hJt hJ hlim hu hξ
  filter_upwards [hu, hξ, TR.eventually_surjective_linearisation hp hp' hΦ (fun i => (hJt i).1)
    hJ₀.1 (fun i => hT.isStripCoeff_const (hJt i) hΦ _) (hT.isStripCoeff_const hJ₀ hΦ _) hJ hξ₀.1
    ht (hfred x y u₀ h₀ Φ Ψ V W ρ R hΦ ξ₀ hξ₀) hsurj] with i hd hs hsurj'
  exact ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ i, hs, IsDiscBetween.stripMap_eq_zero
    (F := fun _ : EuclideanSpace ℝ (Fin 0) => J i) hΦ (hJt i).1 hd hs, hsurj'⟩

end IsStraightPair

end SeidelSmith
