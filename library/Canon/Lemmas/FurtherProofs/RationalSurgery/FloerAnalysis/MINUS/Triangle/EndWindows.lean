/-
The windows with discs at one vertex of a sequence of triangles.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Concentration
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.EndChain
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Meets
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.EndTurns

/-!
# Windows at a vertex

Near a vertex triangles whose energy is bounded have windows in which they converge, off points
of concentration, to discs of the path at the vertex, some of which join the corner of the limit
triangle to the corner of the triangles, and the angles of given maps to the circle increase
towards the vertex as along these discs.  If centres of concentration move into the vertex, one of
the windows has a point of concentration.

## Main definitions

* `FloerAnalysis.MultiDiagram.IsDiscChain`: discs among the windows that join two generators.

## Main results

* `FloerAnalysis.IsPuncturedLimit.mem_of_eventually`: where energy stays there is concentration.
* `FloerAnalysis.exists_halfLine_dist_lt_of_vertex`: the limit at a vertex.
* `FloerAnalysis.MultiAnalyticData.exists_windows_of_limits`: windows from ordered limits.
* `FloerAnalysis.MultiAnalyticData.exists_endWindows`: the windows.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- A point at which every square eventually carries more than a fixed amount is a point of
concentration of a punctured limit that is differentiable with continuity. -/
theorem IsPuncturedLimit.mem_of_eventually {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℕ → ℝ × ℝ → W} {q : ℝ} {B : Set (ℝ × ℝ)} {w : ℝ × ℝ → W}
    (h : IsPuncturedLimit f q B w) (hw : ContDiffOn ℝ 1 w (Icc (0 : ℝ) 1 ×ˢ univ)) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {η : ℝ} (hη : 0 < η)
    (hbig : ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal η < squareIntegral (f n) z r) : z ∈ B := by
  by_contra hzB
  obtain ⟨r, hr, hsmall⟩ := exists_eventually_squareIntegral_le
    (s := Icc (0 : ℝ) 1 ×ˢ univ \ B) ⟨hz, hzB⟩
    (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (h.finite.isClosed.isOpen_compl.mem_nhds hzB)))
    h.tendsto_fderiv
    (((hw.continuousOn_fderivWithin uniqueDiffOn_Icc_prod_univ le_rfl).norm z hz).mono
      sdiff_subset) hη
  obtain ⟨n, hn, hn'⟩ := (hsmall.and (hbig r hr)).exists
  exact hn'.not_ge hn

/-- In a turned chart a map of the disc tends at an end of the strip, in a continuous map `e`, to
its value at the vertex there. -/
theorem exists_halfLine_dist_lt_of_vertex {X W : Type*} [TopologicalSpace X] [PseudoMetricSpace W]
    {e : X → W} (he : Continuous e) (u : C(closedBall (0 : ℂ) 1, X)) {r : ℂ} (hr : ‖r‖ = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : X}
    (hx : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = r * (σ * I) → u z = x) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R,
      dist (e (cornerForm r (diskExtension u) z)) (e x) < ε := by
  have hmem : r * (σ * I) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, hr]
    rcases hσ with rfl | rfl <;> simp
  have hc : ContinuousWithinAt (fun w => e (diskExtension u w)) (closedBall 0 1) (r * (σ * I)) :=
    he.continuousAt.comp_continuousWithinAt (StripDisc.continuousOn_diskExtension _ hmem)
  have hval : diskExtension u (r * (σ * I)) = x := by
    rw [diskExtension, dif_pos hmem]
    exact hx ⟨_, hmem⟩ rfl
  rw [ContinuousWithinAt, hval, Metric.tendsto_nhds] at hc
  have hev := eventually_nhdsWithin_iff.1 (hc ε hε)
  have key : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → discChart r w ∈ closedBall (0 : ℂ) 1 :=
    fun w hw => mem_closedBall_zero_iff.2 (norm_discChart_le hr hw)
  rcases hσ with rfl | rfl
  · have hlim := tendsto_discChart_atTop r
    rw [show r * ((1 : ℝ) * I) = r * I by push_cast; ring] at hev
    obtain ⟨s, hs, hsub⟩ := mem_comap.1 (hlim hev)
    obtain ⟨R, hR⟩ := mem_atTop_sets.1 hs
    refine ⟨R, fun z hz =>
      hsub (a := (z.1 : ℂ) + z.2 * I) ?_ (key _ (re_coord_mem ⟨hz.1, mem_univ _⟩))⟩
    have : R ≤ 1 * z.2 := hz.2
    exact hR _ (by rw [im_coord]; linarith)
  · have hlim := tendsto_discChart_atBot r
    rw [show r * ((-1 : ℝ) * I) = r * -I by push_cast; ring] at hev
    obtain ⟨s, hs, hsub⟩ := mem_comap.1 (hlim hev)
    obtain ⟨R, hR⟩ := mem_atBot_sets.1 hs
    refine ⟨-R, fun z hz =>
      hsub (a := (z.1 : ℂ) + z.2 * I) ?_ (key _ (re_coord_mem ⟨hz.1, mem_univ _⟩))⟩
    have : -R ≤ -1 * z.2 := hz.2
    exact hR _ (by rw [im_coord]; linarith)

/-- Among the discs `w` those at the indices `ι i` are non-constant discs of the path `P` that
join `x₀` to `x₁` through the generators `p`. -/
structure MultiDiagram.IsDiscChain {N : ℕ} (D : MultiDiagram N) {a b : Fin N}
    (P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (x₀ x₁ : D.Generator a b) {m : ℕ} (x y : Fin m → SymmetricProductSpace D.Surface D.d)
    (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) {l : ℕ}
    (ι : Fin l → Fin m) (p : Fin (l + 1) → D.Generator a b) : Prop where
  /-- No disc is used twice. -/
  injective : Function.Injective ι
  /-- The chain starts at `x₀`. -/
  first : p 0 = x₀
  /-- It ends at `x₁`. -/
  last : p (Fin.last l) = x₁
  /-- The discs start at the generators of the chain. -/
  source : ∀ i, x (ι i) = (p i.castSucc).1
  /-- They end at the next ones. -/
  target : ∀ i, y (ι i) = (p i.succ).1
  /-- They are non-constant discs of the path. -/
  mem : ∀ i, ∃ hw : IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (p i.castSucc).1 (p i.succ).1 (w (ι i)),
    w (ι i) ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve a))
        (torus (range ∘ D.curve b)) (p i.castSucc).1 (p i.succ).1 (Quot.mk _ ⟨w (ι i), hw⟩) ∧
      ∃ z, w (ι i) z ≠ (p i.succ).1

namespace MultiAnalyticData

open FloerAnalysis.FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- **Windows from limits.**  Let maps converge, in windows drifting apart, off points of
concentration to solutions of the path `P` that run through the points `pX`.  These are discs,
near each point of concentration a subsequence meets the region of a basepoint, and the
non-constant ones form a chain with the same increases of the angles of given maps. -/
theorem exists_windows_of_limits {a b : Fin N} (hne : a ≠ b)
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {κ : Type*} (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)) {r : ℂ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {O : ℕ → Set (ℝ × ℝ)} {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (F n) (O n)
      (cornerForm r (diskExtension (u n))))
    {C : ℝ} (hC : 0 < C)
    (hgood : ∀ n, ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ w)).Nodup)
    {q : ℝ} (hq : 0 < q) {m : ℕ} {c : ℕ → Fin m → ℝ} {B : Fin m → Set (ℝ × ℝ)}
    {g : Fin m → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    {pX : Fin (m + 1) → SymmetricProductSpace D.Surface D.d}
    (hsol : ∀ i, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
        (fun z => P z.1) univ (g i) ∧
      IsPuncturedLimit (fun n z => e (cornerForm r (diskExtension (u n)) (z.1, z.2 + c n i))) q
        (B i) (e ∘ g i))
    (hpQ : ∀ j, pX j ∈ torus (range ∘ D.curve b) ∩ torus (range ∘ D.curve a))
    (hpends : ∀ i, (∀ ε > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R'),
        dist (e (g i z)) (e (pX i.castSucc)) < ε) ∧
      ∀ ε > 0, ∃ R' : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R', dist (e (g i z)) (e (pX i.succ)) < ε)
    (hball : ∀ i, ∀ z ∈ B i, ∀ᶠ n in atTop,
      closedBall z 1 ⊆ (fun w : ℝ × ℝ => w + ((0 : ℝ), c n i)) ⁻¹' O n) :
    ∃ (χ : ℕ → ℕ) (d : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (l : ℕ) (ι : Fin l → Fin m) (p : Fin (l + 1) → D.Generator a b) (f : Fin m → κ → ℝ),
      StrictMono χ ∧
      (∀ i, IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
          (pX i.castSucc) (pX i.succ) (d i) ∧
        Bubble.IsHolomorphicIn Δ.nearDiagonal (d i) ∧
        TendstoLocallyUniformlyOn
          (fun n z => e (Bubble.shiftTime (cornerForm r (diskExtension (u n))) (c n i) z))
          (fun z => e (stripForm (d i) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B i)) ∧
      (∀ i, ∀ z ∈ B i, ∃ w₀ ∈ range D.w, Δ.MeetsNear w₀
        (fun n => Bubble.shiftTime (cornerForm r (diskExtension (u (χ n)))) (c (χ n) i)) z) ∧
      D.IsDiscChain P ⟨pX 0, (hpQ 0).2, (hpQ 0).1⟩
        ⟨pX (Fin.last m), (hpQ _).2, (hpQ _).1⟩ (fun i => pX i.castSucc) (fun i => pX i.succ)
        d ι p ∧
      (∀ i k (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h k (d i z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint = f i k) ∧
      ∑ x, f (ι x) = ∑ i, f i := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set T₀ := torus (range ∘ D.curve b)
  set T₁ := torus (range ∘ D.curve a)
  -- the limits are discs
  have hdisc : ∀ i, ∃ (d : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (hd : IsWhitneyDisk T₁ T₀ (pX i.castSucc) (pX i.succ) d),
      d ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P T₁ T₀ (pX i.castSucc) (pX i.succ)
          (Quot.mk _ ⟨d, hd⟩) ∧ ∀ z ∈ S, stripForm d z = g i z := by
    intro i
    have hcm := (hsol i).1.contMDiffOn
    rw [univ_inter] at hcm
    obtain ⟨d, hd, hds⟩ := exists_whitneyDisk_of_strip Tg.isClosedEmbedding.isInducing
      ⟨(hpQ _).2, (hpQ _).1⟩ ⟨(hpQ _).2, (hpQ _).1⟩ hcm.continuousOn
      (fun t => (hsol i).1.edge_zero t trivial) (fun t => (hsol i).1.edge_one t trivial)
      (hpends i).1 (hpends i).2
    exact ⟨d, hd, ⟨hP.1, hd, rfl, isHolomorphicDisk_of_strip hP.1.1 hds
      (hcm.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      fun z hz => (hsol i).1.equation z ⟨mem_univ _, hz⟩⟩, hds⟩
  choose d hdW hdmem hdeq using hdisc
  have hlim : ∀ i, TendstoLocallyUniformlyOn
      (fun n z => e (Bubble.shiftTime (cornerForm r (diskExtension (u n))) (c n i) z))
      (fun z => e (stripForm (d i) z)) atTop (S \ B i) := fun i =>
    (hsol i).2.tendsto.congr_right fun z hz => by simp only [Function.comp_apply, hdeq i z hz.1]
  -- a subsequence that labels the points of concentration by basepoints
  have hlab : ∀ i, ∀ z ∈ B i, ∀ χ : ℕ → ℕ, StrictMono χ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∃ w₀ ∈ range D.w, Δ.MeetsNear w₀ (fun n => Bubble.shiftTime
        (cornerForm r (diskExtension (u (χ (θ n))))) (c (χ (θ n)) i)) z := by
    intro i z hz χ hχ
    have hsol' : ∀ k, IsStripSolution T₀ T₁ (fun z => F (χ k) (z + (0, c (χ k) i)))
        ((fun z : ℝ × ℝ => z + ((0 : ℝ), c (χ k) i)) ⁻¹' O (χ k))
        (Bubble.shiftTime (cornerForm r (diskExtension (u (χ k)))) (c (χ k) i)) := fun k => by
      have h := (hv (χ k)).translate_preimage (c (χ k) i)
      have hfun : (fun p : ℝ × ℝ => cornerForm r (diskExtension (u (χ k))) (p + (0, c (χ k) i))) =
          Bubble.shiftTime (cornerForm r (diskExtension (u (χ k)))) (c (χ k) i) :=
        funext fun p =>
          congrArg (cornerForm r (diskExtension (u (χ k)))) (Prod.ext (by simp) rfl)
      rw [hfun] at h
      exact h
    obtain ⟨θ, hθ, w₀, hw₀⟩ := Δ.exists_subseq_meetsNear_of_concentration hne Tg.contMDiff
      hsol' hC (fun k y hy => hgood _ _ y hy) ((hsol i).2.subset hz) one_pos
      (hχ.tendsto_atTop.eventually (hball i z hz)) hq
      fun s hs => hχ.tendsto_atTop.eventually ((hsol i).2.concentrates z hz s hs)
    exact ⟨θ, hθ, _, mem_range_self w₀, hw₀⟩
  obtain ⟨χ, hχ, hmeets⟩ := Δ.exists_subseq_forall_meetsNear (fun i => (hsol i).2.finite)
    (h := fun i n => Bubble.shiftTime (cornerForm r (diskExtension (u n))) (c n i)) hlab
  -- the non-constant discs form a chain
  choose f hf using fun (i : Fin m) (k : κ) =>
    Bubble.exists_forall_turn_eq ((h k).comp (d i))
  obtain ⟨l, ι, p, hι, hp0', hp1', hιp, hsum⟩ := Bubble.exists_subchain
    (fun i => (⟨pX i, (hpQ i).2, (hpQ i).1⟩ : D.Generator a b))
    (fun i => ∃ z z', d i z ≠ d i z') f fun i hi => by
    push Not at hi
    refine ⟨Subtype.ext (((hdW i).1 StripPath.bottomPoint rfl).symm.trans
      ((hi _ StripPath.topPoint).trans ((hdW i).2.1 _ rfl))), funext fun k => ?_⟩
    rw [← hf i k (ContinuousMap.const _ (Complex.arg (h k (d i StripPath.bottomPoint))))
      fun z => by simp [hi z StripPath.bottomPoint]]
    simp
  refine ⟨χ, d, l, ι, p, f, hχ, fun i => ⟨hdW i, Bubble.IsHolomorphicIn.of_mem_moduliSpace
      (fun s hs y hy => hP.2.1 s hs y hy) (hdmem i), hlim i⟩, hmeets,
    ⟨hι, hp0', hp1', fun i => congrArg Subtype.val (hιp i).2.1.symm,
      fun i => congrArg Subtype.val (hιp i).2.2.symm, fun i => ?_⟩, fun i k Θ hΘ => hf i k Θ hΘ,
    hsum⟩
  rw [(hιp i).2.1, (hιp i).2.2]
  refine ⟨hdW (ι i), hdmem (ι i), ?_⟩
  obtain ⟨z, z', hzz⟩ := (hιp i).1
  by_contra hno
  push Not at hno
  exact hzz ((hno z).trans (hno z').symm)

/-- **The windows at a vertex.**  Maps of the disc whose forms in the chart turned by `r` solve
the equation on `O`, follow the path `P` far out, have bounded Dirichlet integral and the corner
`x` and converge beyond `R` to a map with the corner `x'` have a subsequence with windows at the
vertex.  The non-constant limit discs join the two corners in the order of time, and angles of
given maps to the circle increase towards the vertex as along them.  If centres of concentration
move into the vertex, some window has a point of concentration. -/
theorem exists_endWindows {a b : Fin N} (hne : a ≠ b)
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {κ : Type*} [Finite κ] (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {r : ℂ} (hr : ‖r‖ = 1) {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) {O : Set (ℝ × ℝ)}
    (hwin : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → closedBall z 1 ⊆ O)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (F n) O
      (cornerForm r (diskExtension (u n))))
    (hF : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * z.2 → F n z = P z.1)
    {C : ℝ} (hC : 0 < C)
    (hgood : ∀ n, ∀ τ : ℝ, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      IsTamedAt Δ.metric C (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ) z ∧
        ∀ᶠ w in 𝓝[≠] z, (SymmetricProductSpace.points
          (Bubble.shiftTime (cornerForm r (diskExtension (u n))) τ w)).Nodup)
    {A : ℝ} (hA : ∀ n,
      dirichletIntegral (e ∘ cornerForm r (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hval : TendstoLocallyUniformlyOn (fun n => e ∘ cornerForm r (diskExtension (u n))) (e ∘ g)
      atTop ({z | R < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    {x x' x₀ x₁ : D.Generator a b}
    (hx : ∀ n, ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → u n V = x.1)
    (hgend : ∀ ε > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R', dist (e (g z)) (e x'.1) < ε)
    (hord : σ = 1 ∧ x₀ = x' ∧ x₁ = x ∨ σ = -1 ∧ x₀ = x ∧ x₁ = x')
    (zc : ℕ → ℝ × ℝ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (xs ys : Fin m → SymmetricProductSpace D.Surface D.d)
      (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (l : ℕ) (ι : Fin l → Fin m) (p : Fin (l + 1) → D.Generator a b), StrictMono φ ∧
      Δ.IsEndWindows (range D.w) e a b r σ (fun k => u (φ k)) c B xs ys w ∧
      D.IsDiscChain P x₀ x₁ xs ys w ι p ∧
      Bubble.HasEndTurns h r σ (fun k => u (φ k)) (w ∘ ι) ∧
      ((Tendsto (fun n => σ * (zc n).2) atTop atTop ∧ ∀ n, zc n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
          ENNReal.ofReal η <
            squareIntegral (e ∘ cornerForm r (diskExtension (u n))) (zc n) (ρ n)) →
        ∃ i, (B i).Nonempty) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set T₀ := torus (range ∘ D.curve b)
  set T₁ := torus (range ∘ D.curve a)
  set v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d :=
    fun n => cornerForm r (diskExtension (u n)) with hvdef
  have hPf : IsStructureFamily T₀ T₁ fun (_ : Unit) (z : ℝ × ℝ) => P z.1 :=
    (Δ.pairData a b hne).toNearlySymmetricData.isStructureFamily_const hP Unit
  obtain ⟨q, hq, hbd⟩ := exists_quantum_deriv_bound_on Tg hPf
  obtain ⟨ε, hε, hturns⟩ := Bubble.exists_radius_end_turns Tg.isClosedEmbedding.isEmbedding h
  obtain ⟨ψ, m, c, B, g', pX, R₁, hψ, hdrift, hmoves, hsol, hpQ, hp0, hp1, hpends, hgaps,
      hquiet⟩ :=
    Tg.exists_end_chain hPf hσ hwin hv hF hA hq hbd hval ⟨x.2.2, x.2.1⟩ ⟨x'.2.2, x'.2.1⟩
      (fun n ε hε => exists_halfLine_dist_lt_of_vertex Tg.isClosedEmbedding.continuous _ hr hσ
        (hx n) hε) hgend (a := x₀.1) (b := x₁.1)
      (hord.imp (fun h => ⟨h.1, congrArg Subtype.val h.2.1, congrArg Subtype.val h.2.2⟩)
        fun h => ⟨h.1, congrArg Subtype.val h.2.1, congrArg Subtype.val h.2.2⟩) hε hη
  -- windows with discs
  have hball : ∀ i, ∀ z ∈ B i, ∀ᶠ n in atTop,
      closedBall z 1 ⊆ (fun w : ℝ × ℝ => w + ((0 : ℝ), c n i)) ⁻¹' O := by
    intro i z hz
    filter_upwards [eventually_forall_le_mul_add hσ (hmoves i) z 1 R] with k hk y hy
    refine hwin (z.1, z.2 + c k i) ⟨((hsol i).2.2.subset hz).1, mem_univ _⟩
      (hk z (mem_closedBall_self zero_le_one)) ?_
    rw [mem_closedBall] at hy ⊢
    simpa [Prod.dist_eq] using hy
  obtain ⟨χ, d, l, ι, p, f, hχ, hd, hmeets, hchain, hf, hsum⟩ :=
    Δ.exists_windows_of_limits hne hP Tg h (u := fun n => u (ψ n)) (O := fun _ => O)
      (fun n => hv (ψ n)) hC (fun n => hgood (ψ n)) hq (fun i => ⟨(hsol i).1, (hsol i).2.2⟩)
      hpQ hpends hball
  -- the turns towards the vertex
  have hturn : Bubble.HasEndTurns h r σ (fun n => u (ψ n)) d := hturns (p := pX) hσ hr hdrift
    hmoves (fun i => (hsol i).2.2.finite) (fun i => (hd i).2.2)
    (fun n V hV => hord.imp (fun h => ⟨h.1, by rw [hx _ V hV, hp1, h.2.2]⟩)
      fun h => ⟨h.1, by rw [hx _ V hV, hp0, h.2.1]⟩)
    (fun i => ⟨(hd i).1.1 _ rfl, (hd i).1.2.1 _ rfl⟩) hgaps
  -- where centres that move to the vertex sit
  have hnonempty : (Tendsto (fun n => σ * (zc n).2) atTop atTop ∧ ∀ n, zc n ∈ S ∧
      ENNReal.ofReal η < squareIntegral (e ∘ v n) (zc n) (ρ n)) → ∃ i, (B i).Nonempty := by
    rintro ⟨hfar, hbig⟩
    obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ n in atTop, |(zc (ψ n)).2 - c n i| ≤ R₁ := by
      by_contra hno
      push Not at hno
      obtain ⟨n, hall, hq', hRn, hρn⟩ := ((eventually_all.2 hno).and (hquiet.and
        (((hfar.comp hψ.tendsto_atTop).eventually_ge_atTop R₁).and
          ((hρ.comp hψ.tendsto_atTop).eventually_lt_const zero_lt_one)))).exists
      simp only [Function.comp_apply] at hρn
      refine absurd (hbig (ψ n)).2 (not_lt.2 (le_trans ?_ (hq' _ hRn fun i => (hall i).le)))
      exact (squareIntegral_le_dirichletIntegral _ (a := (zc (ψ n)).2 - 1)
        (b := (zc (ψ n)).2 + 1) (by linarith) (by linarith)).trans (lintegral_mono_set
          (prod_mono subset_rfl fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    obtain ⟨χ, hχ, hbound⟩ := extraction_of_frequently_atTop hi
    obtain ⟨z', hz', θ, hθ, hz⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R₁) R₁)).tendsto_subseq
      (x := fun k => ((zc (ψ (χ k))).1, (zc (ψ (χ k))).2 - c (χ k) i))
      fun k => ⟨(hbig _).1.1, abs_le.1 (hbound k)⟩
    refine ⟨i, z', IsPuncturedLimit.mem_of_eventually ((hsol i).2.2.of_eventually_eq
        (f' := fun k z => e (v (ψ (χ (θ k))) (z.1, z.2 + c (χ (θ k)) i)))
        (hχ.comp hθ).tendsto_atTop (Eventually.of_forall fun k => rfl))
      (((hsol i).1.contDiffOn_embedding Tg.contMDiff).mono (fun z hz => ⟨hz, mem_univ _⟩) |>.of_le
        (WithTop.coe_le_coe.2 le_top)) ⟨hz'.1, mem_univ _⟩ hη fun s hs =>
      eventually_lt_squareIntegral_of_tendsto (hρ.comp (hψ.comp (hχ.comp hθ)).tendsto_atTop) hz
        (fun k => ?_) hs⟩
    rw [show (fun z : ℝ × ℝ => e (v (ψ (χ (θ k))) (z.1, z.2 + c (χ (θ k)) i))) =
      fun z => (e ∘ v (ψ (χ (θ k)))) (z.1, z.2 + c (χ (θ k)) i) from rfl, squareIntegral_shift]
    simpa using (hbig (ψ (χ (θ k)))).2
  refine ⟨fun n => ψ (χ n), m, fun n => c (χ n), B, fun i => pX i.castSucc, fun i => pX i.succ, d,
    l, ι, p, hψ.comp hχ,
    ⟨fun i j hij => ?_, fun i => (hmoves i).comp hχ.tendsto_atTop, fun i => (hd i).1,
      fun i => (hd i).2.1,
      fun i => (hsol i).2.2.finite, fun i => (hsol i).2.2.subset,
      fun i U hU z hz => ((hd i).2.2 U hU z hz).imp fun _ ht =>
        ⟨ht.1, hχ.tendsto_atTop.eventually ht.2⟩, hmeets⟩,
    { hchain with
      first := hchain.first.trans (Subtype.ext hp0)
      last := hchain.last.trans (Subtype.ext hp1) },
    (hturn.comp_tendsto hχ.tendsto_atTop).of_subfamily ι hf hsum, hnonempty⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact ((tendsto_abs_atTop_atTop.comp (hdrift i j h)).comp hχ.tendsto_atTop).congr
      fun n => abs_sub_comm _ _
  · exact (tendsto_abs_atTop_atTop.comp (hdrift j i h)).comp hχ.tendsto_atTop

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis
