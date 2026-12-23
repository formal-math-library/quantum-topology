/-
Along a sequence of long necks with bounds some disc is confined.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.ChainCount
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.CrossingInside
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.CrossingOutside
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.NeckTurns

/-!
# The discs along a sequence of long necks

Along necks of parameters tending to zero, with discs of bounded area and squares and energies
tending to zero, the outer parts tend in windows to one disc of the diagram of index one, which
takes up all crossings near the point.  So small squares about its crossings of the divisor of the
point contain the crossings of the discs, and the discs lie in the image of `Θ` outside and inside
these squares.

## Main results

* `FloerAnalysis.Stab.StabSetup.exists_crossing_near`: crossings are near those of the limit.
* `FloerAnalysis.Stab.StabSetup.exists_crossing_squares`: the squares and the radius.
* `FloerAnalysis.Stab.StabSetup.exists_confined_neckDisc_of_chain`: some disc of a sequence with
  an index chain is confined.
* `FloerAnalysis.Stab.StabSetup.exists_confined_neckDisc`: the same with rigid gradings.
* `FloerAnalysis.Stab.StabSetup.exists_confined_neckDisc_of_index`: the same with one basepoint,
  without gradings.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open FloerAnalysis.GLUB (stripBot stripTop)

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- The tuples whose points are outside the closed disc of radius `r` form an open set. -/
theorem StabSetup.isOpen_setOf_forall_lt (S : StabSetup D A J) {r : ℝ} (hr : r < 4) :
    IsOpen {v : SymmetricProductSpace D.Surface D.d |
      ∀ a ∈ points v, a ∈ (S.coord.coord 0).source → r < ‖S.coord.coord 0 a‖} := by
  have h : {v : SymmetricProductSpace D.Surface D.d |
      ∀ a ∈ points v, a ∈ (S.coord.coord 0).source → r < ‖S.coord.coord 0 a‖} =
      {v | ∀ a ∈ points v,
        a ∈ ((S.coord.coord 0).source ∩ S.coord.coord 0 ⁻¹' closedBall 0 r)ᶜ} := by
    ext v
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage,
      mem_closedBall_zero_iff, not_and, not_le]
  rw [h]
  exact SymmetricProductSpace.isOpen_setOf_forall_mem (S.isClosed_closedDisc hr).isOpen_compl

/-- The generators have no point in the disc. -/
theorem StabSetup.notMem_source_of_generator (S : StabSetup D A J) (g : D.Generator)
    {a : D.Surface} (ha : a ∈ points g.1) : a ∉ (S.coord.coord 0).source := fun hs => by
  obtain ⟨p, hp, hpx⟩ := g.2.1
  rw [← hpx] at ha
  obtain ⟨j, rfl⟩ := mem_points_mk.1 ha
  obtain ⟨s, hs'⟩ := hp j
  exact disjoint_left.1 S.disjoint hs (Or.inl (Or.inl (mem_iUnion.2 ⟨j, s, hs'⟩)))

/-- The points of the strip far in time lie in a given neighbourhood of the limits. -/
theorem exists_forall_abs_mem {X : Type*} [TopologicalSpace X] {f : ℝ × ℝ → X} {a b : X}
    {U : Set X} (hbot : Tendsto f stripBot (𝓝 a)) (htop : Tendsto f stripTop (𝓝 b))
    (hU : IsOpen U) (ha : a ∈ U) (hb : b ∈ U) :
    ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |z.2| → f z ∈ U := by
  have h₁ := hbot (hU.mem_nhds ha)
  have h₂ := htop (hU.mem_nhds hb)
  rw [mem_map, GLUB.stripBot, mem_inf_principal, mem_comap] at h₁
  rw [mem_map, GLUB.stripTop, mem_inf_principal, mem_comap] at h₂
  obtain ⟨s₁, hs₁, hsub₁⟩ := h₁
  obtain ⟨s₂, hs₂, hsub₂⟩ := h₂
  obtain ⟨R₁, hR₁⟩ := mem_atBot_sets.1 hs₁
  obtain ⟨R₂, hR₂⟩ := mem_atTop_sets.1 hs₂
  refine ⟨max (-R₁) R₂, fun z hz hR => ?_⟩
  rcases le_total 0 z.2 with h | h
  · rw [abs_of_nonneg h] at hR
    exact hsub₂ (hR₂ _ ((le_max_right _ _).trans hR)) hz
  · rw [abs_of_nonpos h] at hR
    exact hsub₁ (hR₁ _ (by linarith [(le_max_left (-R₁) R₂).trans hR])) hz

/-- Powers of parameters tending to zero get below every positive number. -/
theorem eventually_pow_lt {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) {m : ℕ} (hm : m ≠ 0) {a : ℝ}
    (ha : 0 < a) : ∀ᶠ n in atTop, t n ^ m < a :=
  (ht.pow m).eventually_lt_const (by rwa [zero_pow hm])

section Sequence

variable {S : StabSetup D A J} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {x y : D.Generator} {k : Fin D.k → ℕ} {M : ℕ}
  {t δ ε : ℕ → ℝ} (U : ∀ n, NeckDisc S B K χ O x y k M (t n) (δ n) (ε n))
  (ht : Tendsto t atTop (𝓝 0))

include ht

/-- Where the discs have at most `N` crossings at an old point, so do eventually the outer parts
off the squares. -/
theorem eventually_finite_and_ncard_outer_le (hδ0 : ∀ n, 0 < δ n) {q : D.Surface} {N : ℕ}
    (hlo : q ∈ (S.coord.coord 0).source → 0 < ‖S.coord.coord 0 q‖)
    (hcount : ∀ᶠ n in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          oldMap (U n).c q ∈ points (stripForm (U n).disc z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          oldMap (U n).c q ∈ points (stripForm (U n).disc z)}.ncard ≤ N) :
    ∀ᶠ n in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall ((U n).centre i) (2 * δ n) ∧ q ∈ points ((U n).outer z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall ((U n).centre i) (2 * δ n) ∧ q ∈ points ((U n).outer z)}.ncard ≤
            N := by
  have h3 : ∀ᶠ n in atTop, q ∈ (S.coord.coord 0).source → t n ^ 3 < ‖S.coord.coord 0 q‖ := by
    by_cases hq : q ∈ (S.coord.coord 0).source
    · exact (eventually_pow_lt ht three_ne_zero (hlo hq)).mono fun n h _ => h
    · exact Eventually.of_forall fun n h => absurd h hq
  filter_upwards [h3, hcount] with n h3 ⟨hfin, hle⟩
  have hsub : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
      z ∉ ⋃ i, closedBall ((U n).centre i) (2 * δ n) ∧ q ∈ points ((U n).outer z)} ⊆
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        oldMap (U n).c q ∈ points (stripForm (U n).disc z)} := by
    rintro z ⟨hz, hfree, hzq⟩
    refine ⟨hz, ((U n).mem_points_outer_iff ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩
      (fun i => lt_of_lt_of_le (by linarith [hδ0 n] : δ n < 2 * δ n) ?_) h3).2 hzq⟩
    exact (not_le.1 fun h => hfree (mem_iUnion.2 ⟨i, mem_closedBall.2 h⟩)).le
  exact ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hle⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

/-- **The crossings are near those of the limit.**  When the outer parts tend to the strip form of
a disc of index one and multiplicity `k`, each open set of the punctured disc has a point at which
all crossings of the discs are close to the translated crossings of the limit. -/
theorem StabSetup.exists_crossing_near (hadm : D.IsAdmissible)
    (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1)
    (hδ0 : ∀ n, 0 < δ n) (he : Topology.IsInducing e)
    {W₀ : Set D.Surface} (hW₀ : IsOpen W₀) (hW₀ne : W₀.Nonempty)
    (hW₀s : ∀ q ∈ W₀, q ∈ (S.coord.coord 0).source ∧ 0 < ‖S.coord.coord 0 q‖ ∧
      ‖S.coord.coord 0 q‖ < 2)
    {c : ℕ → ℝ} {B' : Set (ℝ × ℝ)} {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hw : IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) univ w)
    (hlim : IsPuncturedLimit (fun n z => e ((U n).outer (z.1, z.2 + c n))) 0 B' (e ∘ w))
    (havoid : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B', ∃ r > 0, ∀ᶠ n in atTop, ∀ i, Disjoint
      (closedBall z r) (closedBall (((U n).centre i).1, ((U n).centre i).2 - c n) (2 * δ n)))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ)
    (hug : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = w z)
    (hψ : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) ψ (k S.index)) :
    ∃ q ∈ W₀, ∀ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      oldMap (U n).c q ∈ points (stripForm (U n).disc z) →
      ∃ z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        q ∈ points (w z₀) ∧ dist (z.1, z.2 - c n) z₀ ≤ ρ := by
  obtain ⟨-, q, hqW, -, hfull⟩ := PointedDiagram.exists_point_crossings S.good.1 he
    (p₀ := D.w S.index)
    hW₀ hW₀ne (fun q hq => S.source_subset (hW₀s q hq).1)
    (fun q hq s ⟨j, hj⟩ => S.mem_nearDiagonal _ ⟨q, mem_points_mk.2 ⟨j, hj⟩, (hW₀s q hq).1⟩)
    (Z := fun n => (U n).centre) (δ := fun n => 2 * δ n) (O := fun n => (U n).offSquares)
    (v := fun n => (U n).outer)
    (fun n z hz i => lt_of_lt_of_le (by linarith [hδ0 n] : δ n < 2 * δ n)
      (not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩)))
    (fun n => (U n).isStripSolution_outer hχ) (k := k S.index)
    (fun q hq => eventually_finite_and_ncard_outer_le U ht hδ0 (fun _ => (hW₀s q hq).2.1)
      ((eventually_pow_lt ht four_ne_zero (hW₀s q hq).2.1).mono fun n h4 =>
        (U n).finite_and_ncard_le hadm (hW₀s q hq).1 h4 (hW₀s q hq).2.2))
    (m := 1) (c := fun n _ => c n) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (B := fun _ => B') (w := fun _ => w) (fun _ => ⟨hw, hlim, havoid⟩) (a := fun _ => x)
    (b := fun _ => y) (u := fun _ => u) (ψ := fun _ => ψ) (fun _ => hu) (fun _ => hug)
    (N := fun _ => (k S.index : ℤ)) fun _ => hψ
  obtain ⟨hqs, hlo, hhi⟩ := hW₀s q hqW
  refine ⟨q, hqW, fun ρ hρ => ?_⟩
  filter_upwards [hfull (by simp) ρ hρ, eventually_pow_lt ht four_ne_zero hlo,
    eventually_pow_lt ht three_ne_zero hlo] with n ⟨hn, hnear⟩ h4 h3 z hz hzq
  obtain ⟨hfin, hle⟩ := (U n).finite_and_ncard_le hadm hqs h4 hhi
  set T := {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
    z ∉ ⋃ i, closedBall ((U n).centre i) (2 * δ n) ∧ q ∈ points ((U n).outer z)}
  set T' := {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
    oldMap (U n).c q ∈ points (stripForm (U n).disc z)}
  have hsub : T ⊆ T' := by
    rintro z ⟨hz, hfree, hzq⟩
    refine ⟨hz, ((U n).mem_points_outer_iff ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩
      (fun i => lt_of_lt_of_le (by linarith [hδ0 n] : δ n < 2 * δ n) ?_) fun _ => h3).2 hzq⟩
    exact (not_le.1 fun h => hfree (mem_iUnion.2 ⟨i, mem_closedBall.2 h⟩)).le
  have hTT : T = T' := eq_of_subset_of_ncard_le hsub (hle.trans hn.ge) hfin
  obtain ⟨-, hzK, hzo⟩ : z ∈ T := hTT ▸ (⟨hz, hzq⟩ : z ∈ T')
  obtain ⟨-, h⟩ := hnear z hz hzK hzo
  exact h

end Sequence

/-- **The squares.**  The crossings of a disc of index one with the divisor of the point are in
small squares inside the strip, apart, free of the points of concentration but at their centres,
each with a region of its crossing tuple, and off the squares of half the size the points of the
disc are outside some radius. -/
theorem StabSetup.exists_crossing_squares (S : StabSetup D A J)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O) {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ)
    (hne : ∃ z z', u z ≠ u z')
    (hlev : ∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) ψ n →
      (n : WithTop ℤ) ≤ S.level)
    {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hw : IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) univ w)
    (hug : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = w z)
    {B' : Set (ℝ × ℝ)} (hB' : B'.Finite) :
    ∃ (C : Finset (ℝ × ℝ)) (ρ : ℝ) (r : ℝ)
      (W : ℝ × ℝ → Set (SymmetricProductSpace D.Surface D.d))
      (L : ℝ × ℝ → Set D.Surface),
      0 < ρ ∧ 0 < r ∧ r ≤ 1 / 4 ∧
      (∀ a ∈ C, ∀ b ∈ C, a.2 ≠ b.2 → 4 * ρ < |a.2 - b.2|) ∧
      (∀ a ∈ C, closedBall a (2 * ρ) ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
        (∀ z ∈ sphere a ρ, z ∉ B' ∧ ∀ b ∈ C, ρ / 2 ≤ dist z b) ∧
        (∀ z ∈ closedBall a (2 * ρ), w z ∈ W a) ∧
        IsOpen (W a) ∧ IsPreconnected (L a) ∧
        (∀ b ∈ L a, ¬ (b ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 b‖ ≤ 1)) ∧
        (∃ b ∈ L a, b ∈ (S.coord.coord 0).source ∧ 1 < ‖S.coord.coord 0 b‖ ∧
          ‖S.coord.coord 0 b‖ < 3 / 2) ∧
        (open scoped Classical in
          ∀ v ∈ W a, (points v).countP (· ∈ coordDisc S.coord 1) = 1 ∧
            ∀ b ∈ points v, (b ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 b‖ < 1 / 4) ∨
              (b ∉ L a ∧ ¬ (b ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 b‖ ≤ 3))) ∧
        ∀ (T : Set (ℝ × ℝ)) (G : ℝ × ℝ → SymmetricProductSpace D.Surface (D.d + 1)),
          IsPreconnected T → ContinuousOn G T →
          (∀ z ∈ T, ∀ b ∈ points (G z), b = S.coord.point 0 ∨
            (b ∉ L a ∧ b ∉ coordDisc S.coord (3 / 2))) →
          ∀ z₀ ∈ T, (∃ v ∈ W a, G z₀ =
            appendPoint (SymmetricProductSpace.map (collapseDisc S.coord 1) v, S.coord.point 0)) →
          ∀ z ∈ T, G z ∈ (fun v => appendPoint (v, S.coord.point 0)) '' O) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ C, ρ / 2 ≤ dist z a) →
        ∀ b ∈ points (w z), b ∈ (S.coord.coord 0).source → r < ‖S.coord.coord 0 b‖ := by
  classical
  set p := S.coord.point 0 with hp
  have hps : p ∈ (S.coord.coord 0).source := S.coord.point_mem 0
  have hwc : ContinuousOn w (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hw.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩
  obtain ⟨-, hW, hcls, -⟩ := id hu
  obtain ⟨-, ⟨-, -, hV, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hoff := notMem_of_mem_offCurves (connectedComponentIn_subset _ _ (S.source_subset hps))
  obtain ⟨n₀, hn₀⟩ := CLS.exists_hasClassMultiplicity hoff.1 hoff.2 ψ
  have hfin := (Bubble.finite_and_ncard_preimage_le hV hoff.1 hoff.2
    (fun s ⟨j, hj⟩ => S.mem_nearDiagonal _ ⟨p, mem_points_mk.2 ⟨j, hj⟩, hps⟩) hn₀ hW hcls
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace (fun s hs => S.good.1.2.1 s hs) hu)).1
  set C := hfin.toFinset with hC
  have hCmem : ∀ a, a ∈ C ↔ a ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ p ∈ points (w a) := fun a => by
    rw [hC, hfin.mem_toFinset, mem_ofPred_eq]
    exact and_congr_right fun ha => by rw [hug a ⟨Ioo_subset_Icc_self ha.1, mem_univ _⟩]
  have hCξ : ∀ a ∈ C, w a ∈ S.crossings := fun a ha => by
    obtain ⟨haΩ, hap⟩ := (hCmem a).1 ha
    have haT : a ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨Ioo_subset_Icc_self haΩ.1, mem_univ _⟩
    rw [← hug a haT] at hap ⊢
    exact S.mem_crossings x y ψ 1 hψ le_rfl hlev u hu hne a haT hap
  choose! W L hWo hWm hL hL₁ hL₂ hWp hcont using fun a (ha : a ∈ C) =>
    S.exists_crossingRegion hO (hCξ a ha) (hξ _ (hCξ a ha))
  -- a small side of the squares
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ C,
      closedBall a (2 * ρ) ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
      (∀ z ∈ closedBall a (2 * ρ), w z ∈ W a) ∧
      closedBall a (2 * ρ) ∩ B' ⊆ {a} ∧
      ∀ b ∈ C, b ≠ a → 4 * ρ < dist a b ∧ (a.2 ≠ b.2 → 4 * ρ < |a.2 - b.2|) := by
    have key : ∀ a ∈ C, ∀ᶠ ρ : ℝ in 𝓝 0,
        closedBall a (2 * ρ) ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
        (∀ z ∈ closedBall a (2 * ρ), w z ∈ W a) ∧
        closedBall a (2 * ρ) ∩ B' ⊆ {a} ∧
        ∀ b ∈ C, b ≠ a → 4 * ρ < dist a b ∧ (a.2 ≠ b.2 → 4 * ρ < |a.2 - b.2|) := by
      intro a ha
      have haΩ := ((hCmem a).1 ha).1
      have hTn : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 a :=
        mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds haΩ)
          (prod_mono Ioo_subset_Icc_self Subset.rfl)
      have hnbhd : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ w ⁻¹' W a ∩ (B' \ {a})ᶜ ∈ 𝓝 a :=
        inter_mem (inter_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds haΩ)
          ((hwc.continuousAt hTn).preimage_mem_nhds ((hWo a ha).mem_nhds (hWm a ha))))
          ((hB'.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
      obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hnbhd
      have hlt : ∀ {f : ℝ}, 0 < f → ∀ {m : ℝ}, ∀ᶠ ρ : ℝ in 𝓝 0, m * ρ < f := fun hf m =>
        ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually_lt_const hf
      have hsep : ∀ᶠ ρ : ℝ in 𝓝 0,
          ∀ b ∈ C, b ≠ a → 4 * ρ < dist a b ∧ (a.2 ≠ b.2 → 4 * ρ < |a.2 - b.2|) := by
        refine (Finset.eventually_all C).2 fun b hb => ?_
        by_cases hba : b = a
        · exact Eventually.of_forall fun ρ h => absurd hba h
        refine ((hlt (dist_pos.2 (Ne.symm hba)) (m := 4)).and ?_).mono fun ρ h _ => ⟨h.1, h.2⟩
        by_cases h2 : a.2 = b.2
        · exact Eventually.of_forall fun ρ h => absurd h2 h
        · exact (hlt (abs_pos.2 (sub_ne_zero.2 h2)) (m := 4)).mono fun ρ h _ => h
      exact (((hlt hs (m := 2)).mono fun ρ h =>
        (closedBall_subset_closedBall h.le).trans hsub).and hsep).mono fun ρ ⟨h, h'⟩ =>
          ⟨fun z hz => (h hz).1.1, fun z hz => (h hz).1.2,
            fun z hz => by_contra fun hza => (h hz.1).2 ⟨hz.2, hza⟩, h'⟩
    obtain ⟨ρ, hρ, h⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioi (0 : ℝ)).and
      (eventually_nhdsWithin_of_eventually_nhds ((Finset.eventually_all C).2 key))).exists
    exact ⟨ρ, hρ, h⟩
  -- the radius
  obtain ⟨hoffl, hoffu, -⟩ := notMem_coord_source D S.coord S.disjoint
  have hedge : ∀ {v : SymmetricProductSpace D.Surface D.d},
      v ∈ torus (range ∘ D.upper) ∪ torus (range ∘ D.lower) → ∀ b ∈ points v, b ≠ p := by
    rintro v hv b hb rfl
    rcases hv with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> obtain ⟨j, hj⟩ := mem_points_mk.1 hb <;>
      obtain ⟨s, hs⟩ := hq j
    · exact hoffu j s (by rw [hs, hj]; exact hps)
    · exact hoffl j s (by rw [hs, hj]; exact hps)
  set U₀ : ℝ → Set (SymmetricProductSpace D.Surface D.d) := fun r =>
    {v | ∀ b ∈ points v, b ∈ (S.coord.coord 0).source → r < ‖S.coord.coord 0 b‖} with hU
  obtain ⟨R, hR⟩ := exists_forall_abs_mem (f := w) (a := x.1) (b := y.1) (U := U₀ 3)
    ((GLUB.tendsto_stripForm_atBot hW).congr' (eventually_of_mem
      (mem_inf_of_right (mem_principal_self _)) fun z hz => hug z hz))
    ((GLUB.tendsto_stripForm_atTop hW).congr' (eventually_of_mem
      (mem_inf_of_right (mem_principal_self _)) fun z hz => hug z hz))
    (S.isOpen_setOf_forall_lt (by norm_num))
    (fun b hb hbs => absurd hbs (S.notMem_source_of_generator x hb))
    (fun b hb hbs => absurd hbs (S.notMem_source_of_generator y hb))
  set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R \ ⋃ a ∈ C, ball a (ρ / 2) with hQ
  have hQc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).diff
    (isOpen_biUnion fun a _ => isOpen_ball)
  have hpQ : ∀ z ∈ Q, ∀ b ∈ points (w z), b ≠ p := by
    intro z hz b hb hbp
    subst hbp
    by_cases hzΩ : z.1 ∈ Ioo (0 : ℝ) 1
    · exact hz.2 (mem_iUnion₂.2 ⟨z, (hCmem z).2 ⟨⟨hzΩ, mem_univ _⟩, hb⟩,
        mem_ball_self (by linarith)⟩)
    · obtain ⟨s, τ⟩ := z
      rcases hz.1.1.1.eq_or_lt with h | h
      · simp only at h; subst h
        exact hedge (Or.inl (hw.edge_zero τ (mem_univ _))) _ hb rfl
      · have h1 : s = 1 := le_antisymm hz.1.1.2 (not_lt.1 fun h' => hzΩ ⟨h, h'⟩)
        subst h1
        exact hedge (Or.inr (hw.edge_one τ (mem_univ _))) _ hb rfl
  obtain ⟨r, hr, hr4, hrQ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∀ z ∈ Q, w z ∈ U₀ r := by
    have hmem : ∀ z ∈ Q, ∃ m : ℕ, w z ∈ U₀ (1 / (m + 4)) := fun z hz => by
      have hev : ∀ᶠ m : ℕ in atTop, ∀ b ∈ (points (w z)).toFinset,
          b ∈ (S.coord.coord 0).source → 1 / ((m : ℝ) + 4) < ‖S.coord.coord 0 b‖ := by
        refine (Finset.eventually_all _).2 fun b hb => ?_
        by_cases hbs : b ∈ (S.coord.coord 0).source
        · have hpos : 0 < ‖S.coord.coord 0 b‖ := norm_pos_iff.2 fun h0 =>
            hpQ z hz b (Multiset.mem_toFinset.1 hb) ((S.coord.coord 0).injOn hbs hps
              (h0.trans (S.coord.coord_point 0).symm))
          have : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 4)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
          exact (this.eventually_lt_const hpos).mono fun m h _ => h
        · exact Eventually.of_forall fun m h => absurd h hbs
      obtain ⟨m, hm⟩ := hev.exists
      exact ⟨m, fun b hb => hm b (Multiset.mem_toFinset.2 hb)⟩
    have hQT : Q ⊆ Icc (0 : ℝ) 1 ×ˢ univ := fun z hz => ⟨hz.1.1, mem_univ _⟩
    have hanti : ∀ m m' : ℕ, m ≤ m' → U₀ (1 / (m + 4)) ⊆ U₀ (1 / (m' + 4)) :=
      fun m m' h v hv b hb hbs =>
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) (hv b hb hbs)
    obtain ⟨s, hs⟩ := (hQc.image_of_continuousOn (hwc.mono hQT)).elim_finite_subcover
      (fun m : ℕ => U₀ (1 / (m + 4))) (fun m => S.isOpen_setOf_forall_lt (by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]))
      (image_subset_iff.2 fun z hz => mem_iUnion.2 (hmem z hz))
    refine ⟨1 / ((s.sup id : ℕ) + 4), by positivity, ?_, fun z hz => ?_⟩
    · gcongr
      linarith [((s.sup id).cast_nonneg : (0 : ℝ) ≤ (s.sup id : ℕ))]
    · obtain ⟨m, hm, hwm⟩ := mem_iUnion₂.1 (hs (mem_image_of_mem w hz))
      exact hanti m _ (Finset.le_sup (f := id) hm) hwm
  refine ⟨C, ρ, r, W, L, hρ, hr, hr4, fun a ha b hb hab => ?_, fun a ha => ?_, fun z hz hfree => ?_⟩
  · exact ((hρC a ha).2.2.2 b hb fun h => hab (h ▸ rfl)).2 hab
  · obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := hρC a ha
    refine ⟨hb₁, fun z hz => ?_, hb₂, hWo a ha, hL a ha, hL₁ a ha, hL₂ a ha, hWp a ha,
      hcont a ha⟩
    rw [mem_sphere] at hz
    refine ⟨fun hzB => ?_, fun b hb => ?_⟩
    · obtain rfl : z = a := hb₃ ⟨mem_closedBall.2 (by linarith), hzB⟩
      rw [dist_self] at hz
      linarith
    · by_cases hba : b = a
      · subst hba; linarith
      · linarith [(hb₄ b hb hba).1, dist_triangle a z b, dist_comm a z]
  · by_cases hzR : |z.2| ≤ R
    · exact hrQ z ⟨⟨hz.1, abs_le.1 hzR⟩, fun h => by
        obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h
        exact (hfree a ha).not_gt (mem_ball.1 hza)⟩
    · exact fun b hb hbs => lt_of_lt_of_le (by linarith) (hR z hz (le_of_not_ge hzR) b hb hbs).le

/-- **Some disc of a sequence with an index chain is confined.**  If the outer parts tend in
windows to a chain of non-constant solutions whose discs have `ν - 2 Σ N` summing to at most
`1 - 2 Σ k` and the parameters, squares and Dirichlet integrals tend to zero, some disc lies in the
image of `Θ`. -/
theorem StabSetup.exists_confined_neckDisc_of_chain (S : StabSetup D A J) (hadm : D.IsAdmissible)
    {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
    (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) (hO : IsOpen O) (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O)
    {x y : D.Generator} {k : Fin D.k → ℕ} {M : ℕ} (hk : 1 ≤ k S.index)
    (hlev : ((k S.index : ℤ) : WithTop ℤ) ≤ S.level) {t δ ε : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hδ0 : ∀ n, 0 < δ n) (hε : Tendsto ε atTop (𝓝 0))
    (U : ∀ n, NeckDisc S B K χ O x y k M (t n) (δ n) (ε n)) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsInducing e) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {m : ℕ} {c : ℕ → Fin m → ℝ}
    {B' : Fin m → Set (ℝ × ℝ)} {w : Fin m → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    {p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop)
    (hwin : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
        (fun z => J z.1) univ (w j) ∧
      IsPuncturedLimit (fun n z => e ((U (ψ n)).outer (z.1, z.2 + c n j))) 0 (B' j) (e ∘ w j) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B' j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i, Disjoint (closedBall z r)
        (closedBall (((U (ψ n)).centre i).1, ((U (ψ n)).centre i).2 - c n j) (2 * δ (ψ n))))
    (hp : ∀ i, p i ∈ torus (range ∘ D.upper) ∩ torus (range ∘ D.lower))
    (hp0 : p 0 = x.1) (hp1 : p (Fin.last m) = y.1)
    (hchain : ∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
        dist (e (w i z)) (e (p i.castSucc)) < ε) ∧
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
        dist (e (w i z)) (e (p i.succ)) < ε) ∧
      ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc)
    (hdeg : ∀ (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (φ : ∀ j : Fin m, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p j.castSucc) (p j.succ)) (ν : Fin m → ℤ) (N : Fin m → Fin D.k → ℤ),
      (∀ j, u j ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (p j.castSucc) (p j.succ) (φ j)) →
      (∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u j) z = w j z) →
      (∀ j, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ j) (ν j)) →
      (∀ j i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) (φ j) (N j i)) →
      ∑ j, ν j - 2 * ∑ i, ∑ j, N j i ≤ 1 - 2 * ∑ i, (k i : ℤ)) :
    ∃ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      stripForm (U n).disc z ∈ (U n).Θ.target := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hdom : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball ((U n).centre i) (2 * δ n)) ⊆
      (U n).offSquares := fun n z hz i => lt_of_lt_of_le (by linarith [hδ0 n] : δ n < 2 * δ n)
    (not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩))
  have ht' : Tendsto (t ∘ ψ) atTop (𝓝 0) := ht.comp hψ.tendsto_atTop
  have hε' : Tendsto (ε ∘ ψ) atTop (𝓝 0) := hε.comp hψ.tendsto_atTop
  have hδ0' : ∀ n, 0 < δ (ψ n) := fun n => hδ0 _
  set U' : ∀ n, NeckDisc S B K χ O x y k M ((t ∘ ψ) n) ((δ ∘ ψ) n) ((ε ∘ ψ) n) := fun n => U (ψ n)
  have hopen : ∀ a b : ℝ, IsOpen ((S.coord.coord 0).source ∩
      S.coord.coord 0 ⁻¹' {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b}) := fun a b =>
    (S.coord.coord 0).isOpen_inter_preimage
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
  have hnonempty : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 4 → ((S.coord.coord 0).source ∩
      S.coord.coord 0 ⁻¹' {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b}).Nonempty := fun a b ha hab hb => by
    have hζ : (((a + b) / 2 : ℝ) : ℂ) ∈ (S.coord.coord 0).target := by
      rw [S.target, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    refine ⟨_, (S.coord.coord 0).map_target hζ, ?_⟩
    rw [mem_preimage, (S.coord.coord 0).right_inv hζ, mem_ofPred_eq, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith
  have := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hoffo : IsOpen (offCurves (range ∘ D.lower) (range ∘ D.upper)) :=
    isOpen_offCurves (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
  obtain ⟨-, hpos, hfull⟩ := PointedDiagram.chain_count_of_index
    S.good.1 S.good.2 he
    (W₀ := fun i => S.guard ∩
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))
    (fun i => S.isOpen_guard.inter hoffo.connectedComponentIn)
    (fun i => ⟨D.w i, S.range_w_subset_guard (mem_range_self i),
      mem_connectedComponentIn (D.w_notMem i)⟩)
    (fun i => inter_subset_right)
    (fun i q hq s ⟨j, hj⟩ =>
      S.guard_nearDiagonal _ ⟨q, mem_points_mk.2 ⟨j, hj⟩, hq.1⟩)
    (Z := fun n => (U' n).centre) (δ := fun n => 2 * δ (ψ n)) (O := fun n => (U' n).offSquares)
    (v := fun n => (U' n).outer) (fun n => hdom (ψ n))
    (fun n => (U' n).isStripSolution_outer hχ) (k := k)
    (fun i q hq => eventually_finite_and_ncard_outer_le U' ht' hδ0'
      (fun h => absurd h (disjoint_left.1 S.disjoint_guard (subset_closure hq.1)))
      (Eventually.of_forall fun n => (U' n).finite_and_ncard_le_of_mem_guard hadm hq.1 hq.2))
    hgap hwin hp hp0 hp1 hchain hdeg
  obtain rfl := hpos (hk.trans (Finset.single_le_sum (fun i _ => Nat.zero_le (k i))
    (Finset.mem_univ S.index)))
  obtain ⟨u, φ, hu, hne, hug, hφ, hφk⟩ := (hfull 0).1
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hφlev : ∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) φ n →
      (n : WithTop ℤ) ≤ S.level := fun n hn => by
    rw [(hf _ (D.w_notMem _) n).1 hn, ← (hf _ (D.w_notMem _) _).1 (hφk S.index)]
    exact hlev
  set g := w 0 with hg
  set cc : ℕ → ℝ := fun n => c n 0
  have hlim := (hwin 0).2.1
  have havoid := (hwin 0).2.2
  have hgc : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (hwin 0).1.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩
  obtain ⟨C, ρ, r, Wc, L, hρ, hr, hr4, hCgap, hCprop, hCfar⟩ :=
    S.exists_crossing_squares hO hξ hφ hu hne hφlev (hwin 0).1 hug hlim.finite
  obtain ⟨q₁, hq₁, hnear₁⟩ := StabSetup.exists_crossing_near U' ht' hadm hχ hδ0' he (hopen 0 r)
    (hnonempty 0 r le_rfl hr (by linarith))
    (fun q hq => ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩) (hwin 0).1 hlim havoid hu hug
    (hφk S.index)
  obtain ⟨q₂, hq₂, hnear₂⟩ := StabSetup.exists_crossing_near U' ht' hadm hχ hδ0' he
    (hopen (1 / 2) (3 / 2)) (hnonempty (1 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩) (hwin 0).1 hlim havoid hu hug
    (hφk S.index)
  -- on the spheres the outer parts follow the limit
  have hsphere : ∀ᶠ n in atTop, ∀ a ∈ C, ∀ z ∈ sphere a ρ,
      (z.1, z.2 + cc n) ∈ (U' n).offSquares ∧ (U' n).outer (z.1, z.2 + cc n) ∈ Wc a ∧
      ∀ b ∈ points ((U' n).outer (z.1, z.2 + cc n)), b ∈ (S.coord.coord 0).source →
        r < ‖S.coord.coord 0 b‖ := by
    refine (Finset.eventually_all C).2 fun a ha => ?_
    obtain ⟨hball, hsph, hW, hWo, -⟩ := hCprop a ha
    have hsT : sphere a ρ ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B' 0 := fun z hz =>
      ⟨prod_mono Ioo_subset_Icc_self Subset.rfl (hball (mem_closedBall.2 (by
        rw [mem_sphere] at hz; linarith))), (hsph z hz).1⟩
    suffices key : ∀ z ∈ sphere a ρ, ∀ᶠ v : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝 z,
        (v.2.1, v.2.2 + cc v.1) ∈ (U' v.1).offSquares ∧
          (U' v.1).outer (v.2.1, v.2.2 + cc v.1) ∈ Wc a ∧
          ∀ b ∈ points ((U' v.1).outer (v.2.1, v.2.2 + cc v.1)),
            b ∈ (S.coord.coord 0).source → r < ‖S.coord.coord 0 b‖ by
      refine (isCompact_sphere a ρ).induction_on (p := fun s => ∀ᶠ n in atTop, ∀ z ∈ s,
          (z.1, z.2 + cc n) ∈ (U' n).offSquares ∧ (U' n).outer (z.1, z.2 + cc n) ∈ Wc a ∧
          ∀ b ∈ points ((U' n).outer (z.1, z.2 + cc n)), b ∈ (S.coord.coord 0).source →
            r < ‖S.coord.coord 0 b‖)
        (Eventually.of_forall fun n z hz => hz.elim)
        (fun s s' hss h => h.mono fun n hn z hz => hn z (hss hz))
        (fun s s' h h' => (h.and h').mono fun n hn z hz => hz.elim (hn.1 z) (hn.2 z))
        fun z hz => ?_
      obtain ⟨pn, hpn, pz, hpz, hpp⟩ := eventually_prod_iff.1 (key z hz)
      exact ⟨{v | pz v}, mem_nhdsWithin_of_mem_nhds hpz, hpn.mono fun n hn v hv => hpp hn hv⟩
    intro z hz
    have hzT := hsT hz
    obtain ⟨s, hs, hfar⟩ := havoid z hzT
    have hUo := (hWo.inter (S.isOpen_setOf_forall_lt (r := r) (by linarith)))
    have hgz : g z ∈ Wc a ∩ {v | ∀ b ∈ points v, b ∈ (S.coord.coord 0).source →
        r < ‖S.coord.coord 0 b‖} :=
      ⟨hW z (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz),
        hCfar z hzT.1 fun b hb => (hsph z hz).2 b hb⟩
    have hlimz := Bubble.tendsto_of_tendstoLocallyUniformlyOn he hlim.tendsto
      (hgc.mono sdiff_subset) hzT
    have hTn : Icc (0 : ℝ) 1 ×ˢ univ \ B' 0 ∈ 𝓝 z :=
      mem_of_superset (inter_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (hball (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz)))
          (hlim.finite.isClosed.isOpen_compl.mem_nhds hzT.2))
        fun v hv => ⟨prod_mono Ioo_subset_Icc_self Subset.rfl hv.1, hv.2⟩
    rw [nhdsWithin_eq_nhds.2 hTn] at hlimz
    filter_upwards [hlimz.eventually (hUo.mem_nhds hgz),
      hfar.prod_mk (closedBall_mem_nhds z hs)] with v hv ⟨hsq, hvs⟩
    refine ⟨fun i => ?_, hv.1, hv.2⟩
    by_contra hle
    refine disjoint_left.1 (hsq i) hvs (mem_closedBall.2 ?_)
    have hd : dist v.2 (((U' v.1).centre i).1, ((U' v.1).centre i).2 - cc v.1) =
        dist (v.2.1, v.2.2 + cc v.1) ((U' v.1).centre i) := by
      simp only [Prod.dist_eq, Real.dist_eq]
      ring_nf
    refine hd.trans_le ((not_lt.1 hle).trans ?_)
    simp only [Function.comp_apply]
    linarith [hδ0' v.1]
  have hlo₁ : 0 < ‖S.coord.coord 0 q₁‖ := hq₁.2.1
  have hεπ : ∀ᶠ n in atTop, ε (ψ n) < Real.pi / 4 :=
    hε'.eventually_lt_const (by positivity)
  obtain ⟨n, hsph, h₁, h₂, hεn, htr, htq⟩ := (hsphere.and ((hnear₁ (ρ / 4) (by linarith)).and
    ((hnear₂ (ρ / 4) (by linarith)).and (hεπ.and ((eventually_pow_lt ht' three_ne_zero hr).and
      (eventually_pow_lt ht' four_ne_zero hlo₁)))))).exists
  refine ⟨ψ n, ?_⟩
  have hM := (U' n).isNeckModel
  have hu' := (U' n).mem_moduliSpace
  have harea : ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength (U' n).lift z) <
      ENNReal.ofReal (Real.pi / 4) :=
    (U' n).dirichlet_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hεn)
  set Cn : Set (ℝ × ℝ) := (fun a : ℝ × ℝ => (a.1, a.2 + cc n)) '' C with hCn
  have hdist : ∀ z a : ℝ × ℝ, dist z (a.1, a.2 + cc n) = dist (z.1, z.2 - cc n) a := fun z a => by
    simp only [Prod.dist_eq, Real.dist_eq]
    ring_nf
  have hcirc : ∀ a ∈ C, ∀ z, dist (z.1, z.2 - cc n) a = ρ →
      IsOuterTuple (U' n).c S.coord (U' n).β ((t ∘ ψ) n) r (stripForm (U' n).disc z) ∧
        (U' n).outer z ∈ Wc a := fun a ha z hza => by
    obtain ⟨hoffz, hWz, hrz⟩ := hsph a ha (z.1, z.2 - cc n) (mem_sphere.2 hza)
    simp only [sub_add_cancel, Prod.mk.eta] at hoffz hWz hrz
    have hzT : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      ⟨Ioo_subset_Icc_self ((hCprop a ha).1 (mem_closedBall.2 (by linarith) :
        (z.1, z.2 - cc n) ∈ closedBall a (2 * ρ))).1, mem_univ _⟩
    exact ⟨(U' n).isOuterTuple hzT hoffz fun b hb hbs => (hrz b hb hbs).le, hWz⟩
  -- far in time the tuples are outer
  obtain ⟨R, hR⟩ := exists_forall_abs_mem (U' n).tendsto_outer.1 (U' n).tendsto_outer.2
    (S.isOpen_setOf_forall_lt (r := 3) (by norm_num))
    (fun b hb hbs => absurd hbs (S.notMem_source_of_generator x hb))
    (fun b hb hbs => absurd hbs (S.notMem_source_of_generator y hb))
  obtain ⟨R', hR'⟩ := (finite_range fun i => |((U' n).centre i).2| + (δ ∘ ψ) n).bddAbove
  have hbd : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ Cn, ρ ≤ dist z a) →
      ((∃ a ∈ Cn, dist z a = ρ) ∨ max R (R' + 1) ≤ |z.2|) →
      IsOuterTuple (U' n).c S.coord (U' n).β ((t ∘ ψ) n) r (stripForm (U' n).disc z) := by
    rintro z hz - (⟨_, ⟨a, ha, rfl⟩, hza⟩ | hfarz)
    · exact (hcirc a ha z (by rw [← hdist]; exact hza)).1
    · refine (U' n).isOuterTuple hz (fun i => ?_) fun b hb hbs => le_trans (by linarith)
        (hR z hz ((le_max_left _ _).trans hfarz) b hb hbs).le
      refine lt_of_lt_of_le ?_ ((Real.dist_eq _ _).symm.le.trans (le_max_right _ _))
      have h1 := hR' (mem_range_self i)
      have h2 := abs_sub_abs_le_abs_sub z.2 ((U' n).centre i).2
      linarith [(le_max_right R (R' + 1)).trans hfarz]
  have hr3 : (t ∘ ψ) n ^ 3 < r := htr
  have hq₁band : oldMap (U' n).c q₁ ∈ neckBand (U' n).c S.coord ((t ∘ ψ) n ^ 4) r := by
    refine (oldMap_mem_neckBand_iff (hM.shrunk.mem_oldMap_source fun h => ?_)).2
      ⟨hq₁.1, htq, hq₁.2.2⟩
    linarith [h.2, hM.radii.2.2.1, hM.four_mul_le, pow_pos hM.pos 5, pow_pos hM.pos 20]
  have hnone : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ Cn, ρ ≤ dist z a) →
      oldMap (U' n).c q₁ ∉ points (stripForm (U' n).disc z) := by
    intro z hz hfree hzq
    by_cases hzΩ : z.1 ∈ Ioo (0 : ℝ) 1
    · obtain ⟨z₀, hz₀, hzq₀, hd⟩ := h₁ z ⟨hzΩ, mem_univ _⟩ hzq
      have : ∃ a ∈ C, dist z₀ a < ρ / 2 := by
        by_contra h
        push Not at h
        linarith [hCfar z₀ ⟨Ioo_subset_Icc_self hz₀.1, mem_univ _⟩ h q₁ hzq₀ hq₁.1, hq₁.2.2]
      obtain ⟨a, ha, hza⟩ := this
      have := hfree _ ⟨a, ha, rfl⟩
      rw [hdist] at this
      linarith [dist_triangle (z.1, z.2 - cc n) z₀ a]
    · have h01 : z.1 = 0 ∨ z.1 = 1 := by
        rcases hz.1.1.eq_or_lt with h | h
        exacts [Or.inl h.symm, Or.inr (le_antisymm hz.1.2 (not_lt.1 fun h' => hzΩ ⟨h, h'⟩))]
      exact (hM.isOuterTuple_edge hu' (r := r) h01).notMem _ hzq hq₁band
  intro z hz
  by_cases hfree : ∀ a ∈ Cn, ρ ≤ dist z a
  · refine hM.mem_target_outside hu' (U' n).continuousOn_lift (U' n).proj_lift harea hr3
      (by linarith) (C.finite_toSet.image _) hρ ?_ hbd hq₁band hnone hz hfree
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have := hCgap a ha b hb fun h => hab (by simp [h])
    simpa using this
  push Not at hfree
  obtain ⟨_, ⟨a, ha, rfl⟩, hza⟩ := hfree
  obtain ⟨hball, -, hW, -, hL, hL₁, hL₂, hWp, hcont⟩ := hCprop a ha
  set b : ℝ × ℝ := (a.1, a.2 + cc n) with hb
  have hball' : closedBall b ρ ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun v hv => by
    rw [mem_closedBall, hb, hdist] at hv
    exact ⟨(hball (mem_closedBall.2 (by linarith) :
      (v.1, v.2 - cc n) ∈ closedBall a (2 * ρ))).1, mem_univ _⟩
  have hq₂band : oldMap (U' n).c q₂ ∈ neckBand (U' n).c S.coord (1 / 2) (3 / 2) := by
    refine (oldMap_mem_neckBand_iff (hM.shrunk.mem_oldMap_source fun h => ?_)).2
      ⟨hq₂.1, hq₂.2.1, hq₂.2.2⟩
    linarith [h.2, hq₂.2.1, hM.four_mul_le, pow_pos hM.pos 20,
      hM.radii.2.2.1, pow_lt_one₀ hM.pos.le (by linarith [hM.lt_half]) (by norm_num : (5 : ℕ) ≠ 0)]
  refine hM.mem_target_inside hu' hρ hball'
    (fun v hv => hcirc a ha v (by rw [← hdist]; exact mem_sphere.1 hv)) hWp hq₂band
    (fun v hv hvq => ?_) hL hL₁ hL₂ hcont (U' n).continuousOn_lift (U' n).proj_lift harea
    (mem_closedBall.2 hza.le)
  obtain ⟨z₀, -, hzq₀, hd⟩ := h₂ v (hball' hv) hvq
  rw [mem_closedBall, hb, hdist] at hv
  have hwz := hW z₀ (mem_closedBall.2 (by
    linarith [dist_triangle z₀ (v.1, v.2 - cc n) a, dist_comm z₀ (v.1, v.2 - cc n)]))
  rcases (hWp _ hwz).2 q₂ hzq₀ with ⟨-, h⟩ | ⟨-, h⟩
  · linarith [hq₂.2.1]
  · exact h ⟨hq₂.1, by linarith [hq₂.2.2]⟩

/-- **Some disc of the sequence is confined.**  When rigid gradings relate the indices and the
multiplicities, along necks with parameters, squares and Dirichlet integrals tending to zero the
discs of index at most one and positive multiplicity eventually lie in the image of `Θ`. -/
theorem StabSetup.exists_confined_neckDisc (S : StabSetup D A J) (hadm : D.IsAdmissible)
    {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
    (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) (hO : IsOpen O) (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O)
    {G : D.Generator → ℤ}
    (hG : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (n : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (n i)) →
      G x - G y = μ - 2 * ∑ i, n i)
    {x y : D.Generator} {k : Fin D.k → ℕ} {M : ℕ} (hk : 1 ≤ k S.index)
    (hlev : ((k S.index : ℤ) : WithTop ℤ) ≤ S.level) {μ : ℤ} (hμ : μ ≤ 1)
    (hxy : G x - G y = μ - 2 * ∑ i, (k i : ℤ)) {t δ ε : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hδ0 : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (U : ∀ n, NeckDisc S B K χ O x y k M (t n) (δ n) (ε n)) :
    ∃ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      stripForm (U n).disc z ∈ (U n).Θ.target := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  have he : Topology.IsInducing e := T.isClosedEmbedding.isEmbedding.isInducing
  obtain ⟨C₀, hC₀⟩ := exists_lintegral_outer_le S T.contMDiff
  have hdom : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball ((U n).centre i) (2 * δ n)) ⊆
      (U n).offSquares := fun n z hz i => lt_of_lt_of_le (by linarith [hδ0 n] : δ n < 2 * δ n)
    (not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩))
  obtain ⟨ψ, m, c, B', w, p, hψ, hgap, hwin, hp, hp0, hp1, hchain⟩ :=
    T.exists_chain_on_domains (A.isStructureFamily_const S.good.1 Unit)
      (fun i a => ⟨(), by funext z; simp⟩)
      (fun r => ⟨id, (), strictMono_id, fun q z hz z' hz' =>
        A.tendsto_chartCoeff S.good.1 q hz hz'⟩)
      (Z := fun n => (U n).centre) (δ := fun n => 2 * δ n) (by simpa using hδ.const_mul 2)
      (r := fun _ => ()) (D := fun n => (U n).offSquares) (v := fun n => (U n).outer) hdom
      (fun n => (U n).isStripSolution_outer hχ) (A := (C₀ : ℝ) * ((K : ℝ) * M))
      (fun n => hC₀ hχ (hδ0 n) (U n))
      (x := fun _ => x.1) (y := fun _ => y.1) (fun _ => ⟨x.2.2, x.2.1⟩) (fun _ => ⟨y.2.2, y.2.1⟩)
      (fun n => (exists_forall_dist_lt he.continuous (U n).tendsto_outer.1
        (U n).tendsto_outer.2).1)
      (fun n => (exists_forall_dist_lt he.continuous (U n).tendsto_outer.1
        (U n).tendsto_outer.2).2)
  refine S.exists_confined_neckDisc_of_chain hadm hχ hO hξ hk hlev ht hδ0 hε U he hψ hgap
    (fun j => ⟨(hwin j).1.choose_spec, (hwin j).2.2.1, (hwin j).2.2.2⟩) hp (hp0 0) (hp1 0) hchain
    fun u φ ν n hu hug hν hn => ?_
  rw [PointedDiagram.sum_index_sub_eq_of_grading hG hp (hp0 0) (hp1 0) hν hn, hxy]
  linarith

/-- **Some disc of a sequence with one basepoint is confined.**  Along necks with parameters,
squares and Dirichlet integrals tending to zero the discs of index at most one and positive
multiplicity eventually lie in the image of `Θ`; no grading is used. -/
theorem StabSetup.exists_confined_neckDisc_of_index (S : StabSetup D A J) (hk1 : D.k = 1)
    (hadm : D.IsAdmissible) {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1)
    (hO : IsOpen O) (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O) {x y : D.Generator} {k : Fin D.k → ℕ}
    {M : ℕ} (hk : 1 ≤ k S.index) (hlev : ((k S.index : ℤ) : WithTop ℤ) ≤ S.level) {t δ ε : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hδ0 : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0)) (U : ∀ n, NeckDisc S B K χ O x y k M (t n) (δ n) (ε n))
    (μ : ℕ → ℤ) (hμ1 : ∀ n, μ n ≤ 1)
    (hμ : ∀ n, IsMaslovIndex (range ∘ (modelDiagram D (U n).c (U n).target (U n).disjoint).lower)
      (range ∘ (modelDiagram D (U n).c (U n).target (U n).disjoint).upper) (U n).class' (μ n)) :
    ∃ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      stripForm (U n).disc z ∈ (U n).Θ.target := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk1.le
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨ψ, m, c, B', w, p, hψ, hgap, hwin, hp, hp0, hp1, hchain, hindex⟩ :=
    S.exists_index_chain hk1 hχ T hδ0 hδ U μ hμ
  refine S.exists_confined_neckDisc_of_chain hadm hχ hO hξ hk hlev ht hδ0 hε U
    T.isClosedEmbedding.isEmbedding.isInducing hψ hgap hwin hp hp0 hp1 hchain
    fun u φ ν n hu hug hν hn => ?_
  choose hW hcls using fun j => (⟨(hu j).2.1, (hu j).2.2.1⟩ :
    ∃ hW, Quot.mk _ ⟨u j, hW⟩ = φ j)
  obtain ⟨i, hi⟩ := (hindex u hW ν (fun j => n j S.index) hug (fun j => (hcls j).symm ▸ hν j)
    fun j => (hcls j).symm ▸ hn j S.index).exists
  rw [Fintype.sum_subsingleton _ S.index, Fintype.sum_subsingleton _ S.index]
  linarith [hμ1 (ψ i)]

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
