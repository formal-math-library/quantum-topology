/-
The zero sections of the line bundles of the dots of a foam.
-/
import Canon.Lemmas.FurtherTheorems.DottedFoams.DotRegion
import Canon.FurtherTheorems.DottedFoams.DotSection

/-!
# Zero sections

The line bundle of every dot of a foam has the zero section, read at times as close to that of the
dot as one likes.  So on a cobordism without instantons dots at different times have sections that
cut down the moduli spaces.

## Main results

* `FurtherTheorems.DottedFoams.exists_zeroSection`: the zero section of a dot.
* `FurtherTheorems.DottedFoams.exists_zeroCut`: zero sections for dots at different times.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {ρ : ℝ → ℝ} {r₀ r₁ : ℝ}

/-- **The zero section of a dot**, read at times close to its own. -/
theorem exists_zeroSection (hρ : IsBallPath F r₀ r₁ ρ)
    (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace (foamSharpSet F ρ)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) {q : SpaceTime} (h0 : a < q.1) (h1 : q.1 < b)
    (hq : HasLocalModel F.carrier q facetModel) :
    ∃ s : DotSection A (markedTube ρ) (hopfBand ρ) (q.1, toSphere q.2),
      (∀ p ∈ closure s.region, a < p.1 ∧ p.1 < b) ∧ (∀ p ∈ s.ball, a < p.1 ∧ p.1 < b) ∧
        ∀ c N, s.value c N = 0 := by
  obtain ⟨B, hB, hBi, h, hc, hS⟩ := exists_dotBall hρ ha hb h0 h1 hq
  obtain ⟨R, hR, hRc, hRk, hRS, hRi, hm, hd⟩ :=
    exists_dotRegion hρ (h0.trans h1) A hB hBi h hS
  exact ⟨{
    ball := B
    isDotBall := ⟨hB, h, hc, hS⟩
    region := R
    isOpen_region := hR
    isConnected_region := hRc
    isCompact_closure := hRk
    disjoint_closure := hRS
    determines_marking := hm
    determines_ball := hd
    value := fun _ _ => 0
    value_neg := fun _ _ _ _ => neg_zero.symm
    value_eq := fun _ _ _ _ _ _ _ => rfl
    contDiff_value := fun _ _ _ _ _ _ => contDiff_const }, hRi, hBi, fun _ _ => rfl⟩

variable {S U w S' U' w' : Set ThreeSphere} {A₃ : BifoldAtlas 3 (𝓡 3) ThreeSphere S}
  {A₃' : BifoldAtlas 3 (𝓡 3) ThreeSphere S'} {g₀ : BifoldMetric A₃} {π₀ : Perturbation A₃ U w}
  {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'} {ι : Type} [Finite ι]

/-- **Zero sections for dots at different times.**  On a cobordism of a foam without instantons dots
at different times have sections that cut down the moduli spaces, all of them zero, with balls at
times as close to those of the dots as one likes. -/
theorem exists_zeroCut (hρ : IsBallPath F r₀ r₁ ρ)
    (X : CylinderCobordism g₀ π₀ g₁ π₁ (foamSharpSet F ρ) (markedTube ρ) (hopfBand ρ))
    (hX : ∀ T, ¬ X.IsInstanton T) {δ : ι → SpaceTime} (hδ : Function.Injective fun i => (δ i).1)
    (hF : ∀ i, 0 < (δ i).1 ∧ (δ i).1 < 1 ∧ HasLocalModel F.carrier (δ i) facetModel) {η : ℝ}
    (hη : 0 < η) :
    ∃ D : DotCut X fun i => ((δ i).1, toSphere (δ i).2),
      (∀ i, ∀ p ∈ (D.dotSection i).ball, |p.1 - (δ i).1| < η) ∧
        ∀ i c N, (D.dotSection i).value c N = 0 := by
  -- intervals of time around the dots that do not meet
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < η ∧ (∀ i, ε < (δ i).1 ∧ ε < 1 - (δ i).1) ∧
      ∀ i j, i ≠ j → 2 * ε < |(δ i).1 - (δ j).1| := by
    have h : ∀ c : ℝ, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c := fun c hc =>
      (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds
    refine (h _ hη).and <| (eventually_all.2 fun i => (h _ (hF i).1).and
      (h _ (sub_pos.2 (hF i).2.1))).and (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h' => absurd hij h'
    · filter_upwards [h _ (half_pos (abs_pos.2 (sub_ne_zero.2 (hδ.ne hij))))] with ε hε _
      linarith
  obtain ⟨ε, ⟨hεη, h1, h2⟩, hε⟩ := (hε.and self_mem_nhdsWithin).exists
  choose s hs hsb hs0 using fun i => exists_zeroSection hρ X.atlas (a := (δ i).1 - ε)
    (b := (δ i).1 + ε) (by linarith [(h1 i).1]) (by linarith [(h1 i).2]) (by linarith)
    (by linarith) (hF i).2.2
  refine ⟨{
    dotSection := s
    region_inner := fun i p hp => ⟨?_, ?_⟩
    disjoint_region := fun i j hij => disjoint_left.2 fun p hp hp' => ?_
    isTransverseAt := fun T hT => absurd hT (hX T) }, fun i p hp => abs_lt.2 ⟨?_, ?_⟩, hs0⟩
  · linarith [(hs i p hp).1, (h1 i).1]
  · linarith [(hs i p hp).2, (h1 i).2]
  · have h3 := hs i p hp
    have h4 := hs j p hp'
    refine (h2 i j hij).not_gt (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [h3.1, h3.2, h4.1, h4.2]
  all_goals linarith [(hsb i p hp).1, (hsb i p hp).2]

end FurtherTheorems.DottedFoams
