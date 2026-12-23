/-
The turns along the discs over the bigon in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SimpleHits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalFormula
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TurnHeights

/-!
# Turns in the total space

In the total space of the discs with poles the discs over the bigon without pole lie over the
manifold, and so they are regular.  If a function has simple zeros along them, then almost every
height of the segment is regular for its turns, for all phases of the pole at once.

## Main results

* `SymplecticKhovanov.IsPoleTarget.mem_plainSections_iff`: the discs over the bigon without pole.
* `SymplecticKhovanov.IsPoleTarget.deriv_ne_zero_of_hasSimpleHits`: simple zeros along them.
* `SymplecticKhovanov.IsPoleTarget.ae_hasRegularTurns`: **almost every height is regular**.
-/

open Set Function MeasureTheory HeegaardFloer FloerAnalysis EmbeddedKahler SeidelSmith
open FurtherProofs.SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open Metric (closedBall)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SeidelSmith

/-- The regularity of the turns depends on the poles only. -/
theorem HasRegularTurns.congr {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
    {Tα Tβ : Set (X × PlanePair)} {o : CoherentOrientation 𝒥 Tα Tβ}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {deg : X × PlanePair → ℤ}
    {O : Set X} {f g : X → ℂ} {E : X × PlanePair → ℂ} {s₀ s₁ τ : ℝ} {b b' : ℂ}
    (h : HasRegularTurns p o A deg O f E s₀ s₁ τ b b') (hg : ∀ x, g x = 0 ↔ f x = 0) :
    HasRegularTurns p o A deg O g E s₀ s₁ τ b b' := by
  have hP : plainSections O g = plainSections O f := by simp only [plainSections, hg]
  exact {
    exists_index := fun hw hwP => h.exists_index hw (hP ▸ hwP)
    re_pos := fun hw hwP => h.re_pos hw (hP ▸ hwP)
    ne_zero := fun hw hwP => h.ne_zero hw (hP ▸ hwP)
    exists_hasHitSign := fun hxy w hw => h.exists_hasHitSign hxy w (hP ▸ hw)
    exists_index_corner := fun hv hb hz => h.exists_index_corner hv hb (by simpa only [hg] using hz)
    notMem_zeros := fun hv hxy hr => by simpa only [hg] using h.notMem_zeros hv hxy hr }

variable {X : Type*} [TopologicalSpace X] (E : X → ℂ) (u : C(closedBall (0 : ℂ) 1, X)) (t : ℝ)
  {z : ℂ}

/-- The values of a function along a translate of a disc. -/
theorem planeForm_translate (hz : z.re ∈ Icc (0 : ℝ) 1) :
    SymplecticKhovanov.planeForm E (stripForm (translate t u)) z =
      SymplecticKhovanov.planeForm E (stripForm u) (z + t * Complex.I) :=
  congrArg E ((NICE.stripForm_translate t u (q := Complex.equivRealProdCLM z)
    ⟨hz, mem_univ _⟩).trans (congrArg _ (Prod.ext (by simp) (by simp))))

theorem deriv_planeForm_translate (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    deriv (SymplecticKhovanov.planeForm E (stripForm (translate t u))) z =
      deriv (SymplecticKhovanov.planeForm E (stripForm u)) (z + t * Complex.I) := by
  rw [← deriv_comp_add_const]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz] with w hw
    using planeForm_translate E u t (Ioo_subset_Icc_self hw)

end SeidelSmith

namespace SymplecticKhovanov

/-- The resultant of the first row is smooth on the total space. -/
theorem IsFirstRow.contMDiff_coeffResultant {n N : ℕ} {M P X : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin (2 * n) → ℂ) M] [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P]
    [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n}
    {j : M → X} {i : P → X} {r : X → Fin 2 → Fin n → ℂ} (hr : IsFirstRow ι κ j i r) (hn : n ≠ 0) :
    ContMDiff 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞
      fun p : (X × (Fin N → ℂ)) × PlanePair => coeffResultant (r p.1.1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ((contDiff_coeffResultant.restrict_scalars ℝ).of_le
    (by exact_mod_cast le_top)).contMDiff.comp (hr.contMDiff.comp
      ((contMDiff_fst.comp contMDiff_ofJoined).comp (contMDiff_fst.comp contMDiff_ofJoined)))

namespace IsPoleTarget

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
  (hZ : range κ = poleSet n (fibrePolynomial μ)) {f : X × (Fin N → ℂ) → ℂ}
  (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) {K : Set M}
  {U : Set (X × (Fin N → ℂ))} (hU : U = {p | p.1 ∈ range i \ j '' K}) {c : ℂ} (hc : c ≠ 0)
include h hn hY hZ hf hU hc

/-- The discs over the bigon without pole are those over the manifold. -/
theorem mem_plainSections_iff {u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)} :
    u ∈ plainSections U (c • f) ↔ IsOverBigon 0 u ∧ ∀ z, (u z).1.1 ∈ range j :=
  and_congr_right fun _ => forall_congr' fun _ =>
    (h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU hc _).not_left

variable [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [Nonempty M] {hι : IsKahlerEmbedding (d := 2 * n) ι}
  (hκ : IsKahlerEmbedding (d := 2 * n) κ) {s : ℝ} (hK : IsClosed (j '' K))
  {C : Set (M × (Fin N → ℂ))} (hCK : ∀ p ∈ C, p.1 ∈ K)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
  (hJ : ∀ r, IsTamedStructure (planesEmbedding s N ι) C (J r))
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)} (hO : ∀ p ∈ O, p.1 ∈ Prod.map j id '' C)
  [T2Space X] {hs : 0 < s} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
  {deg : M × (Fin N → ℂ) → ℤ} (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg)
  (hμ : Injective μ) {D : (X × (Fin N → ℂ)) × PlanePair → ℤ}
  (hD : D = extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
  {Tα Tβ : Set ((X × (Fin N → ℂ)) × PlanePair)}
  (hα : Tα = restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
  (hβ : Tβ = movingSet (fun _ => id) (Prod.map j id '' V))
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  (hA : IsSuspension (fun r => (isChartExtension_prodMap (B := Fin N → ℂ)
    h.isChartExtension).extendPath (J r)) O A)
  (hAC : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
    (restrictPath (Prod.map (Prod.map j id) id) A))
include hκ hK hCK hJ hO hP hμ hD hα hβ hA hAC

omit hK hCK hO hμ in
/-- The zeros of a function along the discs over the bigon without pole are simple near the middle
line, if those along all discs are so. -/
theorem deriv_ne_zero_of_hasSimpleHits {E : (X × (Fin N → ℂ)) × PlanePair → ℂ}
    (hH : HasSimpleHits (d := 2 * n + N) A Tα Tβ (hitRegion N j) E)
    {x y : (X × (Fin N → ℂ)) × PlanePair}
    {w : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)} (hw : IsDiscBetween Tα Tβ A x y w)
    (hwP : w ∈ plainSections U (c • f)) (hxy : D x - D y ≤ 2) {q : ℂ} (hq : q.re ∈ Ioo (0 : ℝ) 1)
    (hqM : q ∈ middleStrip) (h0 : planeForm E (stripForm w) q = 0) :
    deriv (planeForm E (stripForm w)) q ≠ 0 := by
  have hq' := Ioo_subset_Icc_self hq
  have ht := hw.translate hA.isAlmostComplexPath q.im
  have hb := hwP.1.translate q.im
  obtain ⟨m, hm, hr, -⟩ := h.exists_index_of_forall_notMem hn hY hZ hf hU hκ hJ hP hD hα hβ hA ht hc
    hAC fun z => hwP.2 _
  have h1 := hH.deriv_ne_zero ht hb.exists_notMem_restRegion m (by omega) hr q.re hq ⟨?_, hq, ?_⟩ ?_
  · rwa [deriv_planeForm_translate _ _ _ (by simpa using hq), Complex.re_add_im] at h1
  · rw [NICE.stripForm_translate _ _ ⟨hq', mem_univ _⟩,
      ← StripPath.stripArc_eq_stripForm w _ ⟨q.re, hq'⟩]
    exact ((h.mem_plainSections_iff hn hY hZ hf hU hc).1 hwP).2 _
  · simpa [hb (q.re, 0) ⟨hq', mem_univ _⟩] using
      planeBigon_mem_middleRegion (q := (q.re, q.im)) ⟨hq', mem_univ _⟩ (by simpa using hqM)
  · rwa [planeForm_translate _ _ _ (by simpa using hq'), Complex.re_add_im]

variable [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω X] [SecondCountableTopology X]

omit hc in
/-- **Almost every height of the segment is regular** for the turns of a function along the discs
over the bigon without pole, for all phases of the pole at once, if the zeros of the function along
the discs are simple. -/
theorem ae_hasRegularTurns {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ)
      ((X × (Fin N → ℂ)) × PlanePair))}
    (h𝒥 : ∀ B, IsTamedPath Tα Tβ B → B ∈ 𝒥) {o : CoherentOrientation 𝒥 Tα Tβ}
    {E : (X × (Fin N → ℂ)) × PlanePair → ℂ}
    (hE : ContMDiff 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞ E)
    (hH : HasSimpleHits (d := 2 * n + N) A Tα Tβ (hitRegion N j) E) {s₀ s₁ : ℝ} (h0 : 0 < s₀)
    (h1 : s₁ < 1) {b b' : ℂ} :
    ∀ᵐ τ : ℝ, (∀ s ∈ Icc s₀ s₁, s + τ * Complex.I ∈ middleStrip) → ∀ c : ℂ, c ≠ 0 →
      (∀ x y w, IsDiscBetween Tα Tβ A x y w → w ∈ plainSections U (c • f) → D x - D y ≤ 2 →
        0 < (planeForm E (stripForm w) ⟨s₀, τ⟩ / b).re ∧
          0 < (planeForm E (stripForm w) ⟨s₁, τ⟩ / b').re) →
      HasRegularTurns 4 o A D U (c • f) E s₀ s₁ τ b b' := by
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hT := isStraightPair_planes (hjN.isStraightPair_image hP.isStraightPair)
  have hAt := hP.isTamedPath h.isChartExtension (fun ζ => hJ (bend ζ)) hA
  have h2 : (1 : ℂ) ≠ 0 := one_ne_zero
  obtain ⟨hcl, hcl'⟩ := hP.isClosed_image h.isChartExtension.isOpenEmbedding
  obtain ⟨F, hF⟩ := hP.exists_framedTori_image h.isChartExtension
  obtain ⟨hpf, hUO⟩ := h.isPoleFunction_and_disjoint hn hY hZ hf hU hκ hK hCK hJ hO
  have hindex := fun {x y u} (hu : IsDiscBetween Tα Tβ A x y u) =>
    h.exists_index_of_forall_notMem hn hY hZ hf hU hκ hJ hP hD hα hβ hA hu h2 hAC
  have hrigid := fun {x y u} (hu : IsDiscBetween Tα Tβ A x y u) =>
    h.notMem_zeros_of_isRegularOfIndex hn hY hZ hf hU hκ hK hCK hJ hO hP hμ hD hα hβ hA hu h2
  have hsimple := fun {x y w} (hw : IsDiscBetween Tα Tβ A x y w) hwP hxy {q} =>
    h.deriv_ne_zero_of_hasSimpleHits hn hY hZ hf hU h2 hκ hJ hP hD hα hβ hA hAC hH hw hwP hxy
      (q := q)
  subst hα hβ
  have : Finite ↥(restingSet (Prod.map j (id : (Fin N → ℂ) → _) '' (L₀ ×ˢ antidiagonal N)) ∩
      movingSet (fun _ => id) (Prod.map j id '' V)) := by
    have := hP.finite_inter.to_subtype
    refine .of_surjective (fun q : (Bool × Bool) × ↥((L₀ ×ˢ antidiagonal N) ∩ V) =>
      cornerPoint _ _ V q.1 q.2) fun p => ?_
    obtain ⟨b, x, rfl⟩ := exists_cornerPoint hjN.isOpenEmbedding.injective p
    exact ⟨(b, x), rfl⟩
  refine (SeidelSmith.ae_hasRegularTurns (o := o) (deg := D) (b := b) (b' := b') (p := 4) hA
    (fun r => (hpf r).const_smul h2) hUO (h.notMem_zeros_of_mem_union hn hY hZ hf hU h2)
    (by norm_num) (by norm_num) (isClosed_restingSet hcl) (movingSet_id ▸ hcl'.prod
      (isClosed_unitCircle.prod isClosed_unitCircle)) hT hAt hF h𝒥 hE h0 h1 (fun hw hwP => ?_)
    (fun hv _ hz hne => ?_) (fun hv hxy hr => hrigid hv hxy hr)
    (I := {τ | ∀ s ∈ Icc s₀ s₁, s + τ * Complex.I ∈ middleStrip}) fun hw hwP hxy q hq hqI =>
      hsimple hw hwP hxy ⟨h0.trans_le hq.1, hq.2.trans_lt h1⟩ (by simpa using hqI _ hq)).mono
    fun τ hτ hI c hc hpos => (hτ hI fun hw hwP => hpos _ _ _ hw ?_).congr fun x => by simp [hc]
  · obtain ⟨m, hm, hr, -⟩ := hindex hw hwP.2
    exact ⟨m, hm, hr⟩
  · obtain ⟨m, hm, hr, hpos⟩ := hindex hv hz
    have := hpos hne
    exact ⟨by omega, m, hm, hr⟩
  · rwa [h.mem_plainSections_iff hn hY hZ hf hU hc, ← h.mem_plainSections_iff hn hY hZ hf hU h2]

end IsPoleTarget

end SymplecticKhovanov
