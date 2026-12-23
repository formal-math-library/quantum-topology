/-
The index count on chains of solutions without small squares.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Concentration
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DeficitDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Joining
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TRI.EndTranslates
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.Proofs.RegularCounts

/-!
# The index count on chains

At a regular path let solutions on the strip without small squares converge, in windows of time
drifting apart, to a chain of non-constant solutions between two generators.  Suppose that outside
the squares they meet the divisor of each point of open sets in the components of the basepoints
at most `k i` times.  Crossings of the limits persist, so the multiplicities of the chain sum to at
most `k i`.  When the index of the chain is at most `1 - 2 ∑ k`, for instance when gradings rigid
along classes differ by `μ - 2 ∑ k` with `μ` at most one, as each link has positive index the chain
has at most one link, and if some `k i` is positive exactly one, which carries all crossings.

## Main results

* `FloerAnalysis.Bubble.eventually_exists_crossing`: crossings outside the squares persist.
* `FloerAnalysis.PointedDiagram.exists_disc_of_strip`: the discs of the links.
* `FloerAnalysis.PointedDiagram.exists_point_crossings`: the crossings near one point.
* `FloerAnalysis.PointedDiagram.chain_count_of_index`: the count from the index of the chain.
* `FloerAnalysis.PointedDiagram.sum_index_sub_eq_of_grading`: the index of a chain under a rigid
  grading.
-/

open Set Filter Metric HeegaardFloer
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

namespace Bubble

open _root_.FloerAnalysis.Bubble

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- **Crossings persist.**  Where solutions outside small squares converge in a window, an
isolated crossing of the limit with a divisor is approached by crossings outside the squares. -/
theorem eventually_exists_crossing {W : Type*} [UniformSpace W]
    {e : SymmetricProductSpace S d → W} (he : Topology.IsInducing e)
    {T₀ T₁ V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ ξ : Fin d → ℂ, J s x ξ = Complex.I • ξ)
    {ι : Type*} {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} {O : ℕ → Set (ℝ × ℝ)}
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace S d}
    (hO : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ O n)
    (hv : ∀ n, IsStripSolution T₀ T₁ (fun z => J z.1) (O n) (v n))
    {c : ℕ → ℝ} {B : Set (ℝ × ℝ)} (hB : B.Finite) {g : ℝ × ℝ → SymmetricProductSpace S d}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (v n (z.1, z.2 + c n))) (fun z => e (g z))
      atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B))
    (havoid : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B, ∃ r > 0, ∀ᶠ n in atTop, ∀ i,
      Disjoint (closedBall z r) (closedBall ((Z n i).1, (Z n i).2 - c n) (δ n)))
    {q : S} (hA : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (g z)}.Finite)
    {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hzB : z ∉ B)
    (hqz : q ∈ points (g z)) (hgV : g z ∈ V) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ y ∈ closedBall z r,
      (y.1, y.2 + c n) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
      (y.1, y.2 + c n) ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n (y.1, y.2 + c n)) := by
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  set Φ := Complex.equivRealProdCLM with hΦ
  have hΩT : Ω ⊆ Icc (0 : ℝ) 1 ×ˢ univ := prod_mono Ioo_subset_Icc_self subset_rfl
  obtain ⟨s, hs, hfar⟩ := havoid z ⟨hΩT hz, hzB⟩
  obtain ⟨ρ, hρ, hρsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    (closedBall_mem_nhds z (lt_min hr hs)) (inter_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
      (((hA.subset (sdiff_subset (t := {z}))).union hB).isClosed.isOpen_compl.mem_nhds
        (x := z) (by simp [hzB]))))
  have hsub : ∀ w ∈ closedBall (Φ.symm z) ρ, Φ w ∈ closedBall z ρ := fun w hw => by
    simpa [hΦ] using equivRealProd_mem_closedBall hw
  have hoff : ∀ w ∈ closedBall (Φ.symm z) ρ, Φ w ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B := fun w hw =>
    ⟨hΩT (hρsub (hsub w hw)).2.1, fun h => (hρsub (hsub w hw)).2.2 (Or.inr h)⟩
  have hsquare : ∀ᶠ n in atTop, ∀ y ∈ closedBall z ρ,
      (y.1, y.2 + c n) ∉ ⋃ i, closedBall (Z n i) (δ n) := by
    filter_upwards [hfar] with n hn y hy h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    refine disjoint_left.1 (hn i)
      (closedBall_subset_closedBall (min_le_right r s) (hρsub hy).1) ?_
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hi ⊢
    rwa [show y.2 - ((Z n i).2 - c n) = y.2 + c n - (Z n i).2 by ring]
  have hzz : g (Φ (Φ.symm z)) = g z := by rw [Φ.apply_symm_apply]
  have key := eventually_exists_mem_points (l := atTop)
    (f := fun n => shiftTime (v n) (c n) ∘ Φ) (g := g ∘ Φ) (q := fun _ => q) hV hρ
    (p := q) (z₀ := Φ.symm z) (by rw [Function.comp_apply, hzz]; exact hgV)
    (by rw [Function.comp_apply, hzz]; exact hqz)
    (fun w hw hqw => by
      by_contra hne
      refine (hρsub (hsub w hw)).2.2 (Or.inl ⟨⟨(hρsub (hsub w hw)).2.1, hqw⟩, fun h => hne ?_⟩)
      rw [mem_singleton_iff] at h
      rw [← h, Φ.symm_apply_apply])
    ((hg.mono sdiff_subset).comp Φ.continuous.continuousOn hoff)
    (fun w hw => (tendsto_of_tendstoLocallyUniformlyOn he hlim (hg.mono sdiff_subset)
      (hoff w hw)).comp (tendsto_fst.prodMk
        ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ (Φ.continuous.continuousWithinAt) (eventually_nhdsWithin_of_forall hoff)).comp
          tendsto_snd)))
    tendsto_const_nhds
    (hsquare.mono fun n hn w hw => by
      have hw' := hsub w (ball_subset_closedBall hw)
      have hmem : Φ w ∈ (fun p : ℝ × ℝ => p + ((0 : ℝ), c n)) ⁻¹' O n ∩
          Ioo (0 : ℝ) 1 ×ˢ univ := by
        refine ⟨hO n ⟨⟨?_, mem_univ _⟩, fun h => hn (Φ w) hw' ?_⟩, (hρsub hw').2.1⟩
        · simpa using (hΩT (hρsub hw').2.1).1
        · refine iUnion_mono (fun i => ball_subset_closedBall) (Set.mem_of_eq_of_mem ?_ h)
          exact Prod.ext (by simp) rfl
      obtain ⟨hd, hCR⟩ :=
        mdifferentiableAt_comp_equivRealProd ((hv n).translate_preimage (c n)) hmem
      have hfun : (fun p => v n (p + ((0 : ℝ), c n))) = shiftTime (v n) (c n) :=
        funext fun p => congrArg (v n) (Prod.ext (by simp) rfl)
      rw [hfun] at hd hCR
      exact ⟨hd, fun hwV => hCR fun ξ => hJ _ (by simpa [hΦ] using (hΩT (hρsub hw').2.1).1) _
        (Set.mem_of_eq_of_mem (congrFun hfun (Φ w)) hwV) ξ⟩)
  filter_upwards [key, hsquare] with n ⟨w, hw, hqw⟩ hn
  have hw' := hsub w (ball_subset_closedBall hw)
  exact ⟨Φ w, closedBall_subset_closedBall (min_le_left r s) (hρsub hw').1,
    ⟨(hρsub hw').2.1.1, mem_univ _⟩, hn _ hw', hqw⟩

/-- **Translated balls separate.**  Small balls about finitely many points, translated in time by
amounts that drift apart, are eventually disjoint. -/
theorem exists_eventually_translate_inj {m : ℕ} {c : ℕ → Fin m → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop)
    (s : Fin m → Finset (ℝ × ℝ)) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ i ∈ Finset.univ.sigma s, ∀ i' ∈ Finset.univ.sigma s,
      ∀ y ∈ closedBall i.2 r, ∀ y' ∈ closedBall i'.2 r,
        (y.1, y.2 + c n i.1) = (y'.1, y'.2 + c n i'.1) → i = i' := by
  set I : Finset (Σ _ : Fin m, ℝ × ℝ) := Finset.univ.sigma s
  obtain ⟨r, hr, hsep⟩ : ∃ r : ℝ, 0 < r ∧
      ∀ i ∈ I, ∀ i' ∈ I, i.2 ≠ i'.2 → 2 * r < dist i.2 i'.2 := by
    have h : ∀ᶠ r : ℝ in 𝓝 0, ∀ i ∈ I, ∀ i' ∈ I, i.2 ≠ i'.2 → 2 * r < dist i.2 i'.2 :=
      (Finset.eventually_all _).2 fun i _ => (Finset.eventually_all _).2 fun i' _ =>
        eventually_imp_distrib_left.2 fun hne =>
          (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
            (by simpa using hne)
    obtain ⟨r, hr, hrI⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds h).and
        (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)).exists
    exact ⟨r, hrI, hr⟩
  refine ⟨r, hr, (Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 fun i' hi' =>
    ?_⟩
  by_cases hfst : i.1 = i'.1
  · refine Eventually.of_forall fun n y hy y' hy' h => ?_
    simp only [Prod.mk.injEq, hfst, add_left_inj] at h
    obtain rfl : y = y' := Prod.ext h.1 h.2
    refine Sigma.ext hfst (heq_of_eq (not_not.1 fun hne => (hsep i hi i' hi' hne).not_ge ?_))
    linarith [dist_triangle_left i.2 i'.2 y, mem_closedBall.1 hy, mem_closedBall.1 hy']
  · refine ((hgap _ _ hfst).eventually_gt_atTop (2 * r + dist i.2 i'.2)).mono
      fun n hn y hy y' hy' h => absurd hn ?_
    have hd : |c n i.1 - c n i'.1| ≤ dist y' y := by
      rw [show c n i.1 - c n i'.1 = y'.2 - y.2 by linarith [(Prod.ext_iff.1 h).2],
        ← Real.dist_eq, Prod.dist_eq]
      exact le_max_right _ _
    have := dist_triangle4 y' i'.2 i.2 y
    rw [mem_closedBall, dist_comm] at hy
    rw [mem_closedBall] at hy'
    linarith [dist_comm i.2 i'.2]

end Bubble

namespace PointedDiagram

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D} {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}

omit [NormedSpace ℝ W] in
/-- **The discs of the links.**  At a regular path a non-constant solution on the strip with ends
at generators is the strip form of a disc of the moduli space, of positive index. -/
theorem exists_disc_of_strip (hJ : A.IsPath J) [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hr : D.IsMinusRegular 3 J) (he : Topology.IsInducing e)
    {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hg : IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) univ g) {a b : D.Generator}
    (hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (g z)) (e a.1) < ε)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (g z)) (e b.1) < ε)
    (hne : ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), g z ≠ a.1) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1) (μ : ℤ)
      (n : Fin D.k → ℤ),
      u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) a.1 b.1 φ ∧
      (∃ z z', u z ≠ u z') ∧ (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = g z) ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧ 1 ≤ μ ∧
      ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (n i) := by
  obtain ⟨u, hu, hug⟩ := exists_whitneyDisk_of_strip he a.2 b.2
    (hg.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩)
    (fun t => hg.edge_zero t (mem_univ _)) (fun t => hg.edge_one t (mem_univ _)) hbot htop
  have hM : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) a.1 b.1 (Quot.mk _ ⟨u, hu⟩) :=
    ⟨hJ.1, hu, rfl, isHolomorphicDisk_of_strip (A.sq_apply_of_isPath hJ) hug
      (hg.contMDiffOn.mono fun z hz => ⟨mem_univ z, prod_mono Ioo_subset_Icc_self subset_rfl hz⟩)
      fun z hz => hg.equation z ⟨mem_univ _, hz⟩⟩
  have hnc : ∃ z z', u z ≠ u z' := by
    obtain ⟨z, hz, hza⟩ := hne
    refine ⟨StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩), StripPath.bottomPoint, ?_⟩
    rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm,
      hu.1 StripPath.bottomPoint rfl]
    exact (hug z hz).trans_ne hza
  obtain ⟨μ, hμ, hempty, -⟩ := AnalyticData.moduli_of_isMinusRegular (by norm_num) (by norm_num)
    (TR.hasDiscIndex_of_smooth (by norm_num) (by norm_num) (TR.hasSmoothDiscs A)) hJ hr a b
    (Quot.mk _ ⟨u, hu⟩)
  choose n hn using fun i => CLS.exists_hasClassMultiplicity
    (fun l => (D.w_notMem_circle i l).1) (fun l => (D.w_notMem_circle i l).2)
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      a.1 b.1)
  refine ⟨u, _, μ, n, hM, hnc, hug, (hμ μ).2 rfl, ?_, hn⟩
  by_contra hlt
  exact (hempty (by omega)).subset ⟨hM, hnc⟩

/-- **The crossings near one point.**  Near a point of a region at which the solutions outside the
squares cross at most `k` times, the multiplicities of the discs of the chain sum to at most `k`,
and at a point where all their crossings are counted the solutions eventually have exactly `k`
crossings, all near the translated crossings of the discs, when the sum is `k`. -/
theorem exists_point_crossings (hJ : A.IsPath J) (he : Topology.IsInducing e) {p₀ : D.Surface}
    {W₀ : Set D.Surface} (hW₀ : IsOpen W₀) (hW₀ne : W₀.Nonempty)
    (hW₀w : W₀ ⊆ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p₀)
    (hW₀V : ∀ q ∈ W₀, ∀ t : Fin D.d → D.Surface, (∃ i, t i = q) →
      SymmetricProductSpace.mk t ∈ A.nearDiagonal)
    {ι : Type*} {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} {O : ℕ → Set (ℝ × ℝ)}
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hO : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ O n)
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) (O n) (v n)) {k : ℕ}
    (hpre : ∀ q ∈ W₀, ∀ᶠ n in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n z)}.ncard ≤ k)
    {m : ℕ} {c : ℕ → Fin m → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop)
    {B : Fin m → Set (ℝ × ℝ)} {w : Fin m → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hwin : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
        (fun z => J z.1) univ (w j) ∧
      IsPuncturedLimit (fun n z => e (v n (z.1, z.2 + c n j))) 0 (B j) (e ∘ w j) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i,
        Disjoint (closedBall z r) (closedBall ((Z n i).1, (Z n i).2 - c n j) (δ n)))
    {a b : Fin m → D.Generator}
    {u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {ψ : ∀ j, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j).1 (b j).1}
    (huM : ∀ j, u j ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (a j).1 (b j).1 (ψ j))
    (hug : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u j) z = w j z)
    {N : Fin m → ℤ}
    (hN : ∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p₀ (ψ j) (N j)) :
    ∑ j, N j ≤ (k : ℤ) ∧ ∃ q ∈ W₀,
      (∀ j, ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (w j z)}.ncard : ℤ) = N j ∧
        ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ points (w j z) → z ∉ B j) ∧
      (∑ j, N j = (k : ℤ) → ∀ ρ > 0, ∀ᶠ n in atTop,
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n z)}.ncard = k ∧
        ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          z ∉ ⋃ i, closedBall (Z n i) (δ n) → q ∈ points (v n z) →
          ∃ j, ∃ z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
            q ∈ points (w j z₀) ∧ dist (z.1, z.2 - c n j) z₀ ≤ ρ) := by
  classical
  obtain ⟨-, ⟨-, -, hV, hdiag, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hhol : ∀ j, Bubble.IsHolomorphicIn A.nearDiagonal (u j) := fun j =>
    .of_mem_moduliSpace (fun s hs => hJ.2.1 s hs) (huM j)
  choose hwd hcls _ using fun j => (huM j).2
  -- the regular point
  have hoff : ∀ q ∈ W₀, (∀ i, q ∉ (range ∘ D.lower) i) ∧ ∀ i, q ∉ (range ∘ D.upper) i :=
    fun q hq => notMem_of_mem_offCurves (connectedComponentIn_subset _ _ (hW₀w hq))
  have hmult : ∀ q ∈ W₀, ∀ j, HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) q (ψ j) (N j) := fun q hq j => by
    have hq' := hW₀w hq
    have hw : p₀ ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
      connectedComponentIn_nonempty_iff.1 ⟨q, hq'⟩
    rw [offCurves, curveUnion, curveUnion, ← iUnion_union_distrib] at hq' hw
    exact CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hw hq' (hN j)
  obtain ⟨Q, hQo, hQne, -, hQ⟩ := Bubble.exists_isPreconnected_closure_avoid hW₀ hW₀ne
    (finite_iUnion fun j : Fin m => (hwin j).2.1.finite.biUnion
      (t := fun z => {q | q ∈ points (w j z)}) fun z _ => Multiset.finite_toSet _)
  have hQW : ∀ q ∈ Q, q ∈ W₀ := fun q hq => (hQ (subset_closure hq)).1
  obtain ⟨q, hqQ, hreg⟩ := Bubble.exists_mem_forall_le_ncard_preimage hV hdiag
    (A.disjoint_closure.mono_left subset_closure) hQo hQne
    (fun q hq k => ⟨(hoff q (hQW q hq)).1 k, (hoff q (hQW q hq)).2 k⟩) hwd hcls hhol
  have hqW := hQW q hqQ
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hΩT : Ω ⊆ Icc (0 : ℝ) 1 ×ˢ univ := prod_mono Ioo_subset_Icc_self subset_rfl
  have hforms : ∀ j, {z ∈ Ω | q ∈ points (stripForm (u j) z)} = {z ∈ Ω | q ∈ points (w j z)} :=
    fun j => Set.ext fun z => and_congr_right fun hz => by rw [hug j z (hΩT hz)]
  have hcross : ∀ j, {z ∈ Ω | q ∈ points (w j z)}.Finite ∧
      ({z ∈ Ω | q ∈ points (w j z)}.ncard : ℤ) = N j := fun j => by
    obtain ⟨hfin, hle⟩ := Bubble.finite_and_ncard_preimage_le hV (hoff q hqW).1 (hoff q hqW).2
      (hW₀V q hqW) (hmult q hqW j) (hwd j) (hcls j) (hhol j)
    rw [← hforms]
    exact ⟨hfin, hle.antisymm (hreg j _ (hmult q hqW j))⟩
  have hqB : ∀ j, ∀ z ∈ Ω, q ∈ points (w j z) → z ∉ B j := fun j z _ hz hzB =>
    (hQ (subset_closure hqQ)).2 (mem_iUnion.2 ⟨j, mem_biUnion hzB hz⟩)
  -- the crossings of the solutions near those of the chain
  set s : Fin m → Finset (ℝ × ℝ) := fun j => (hcross j).1.toFinset
  set I : Finset (Σ _ : Fin m, ℝ × ℝ) := Finset.univ.sigma s with hI
  have hIcard : (I.card : ℤ) = ∑ j, N j := by
    rw [hI, Finset.card_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← (hcross j).2, ncard_eq_toFinset_card _ (hcross j).1]
  obtain ⟨r, hr, hsep⟩ := Bubble.exists_eventually_translate_inj
    (c := c) (fun i j hij => hgap i j hij) s
  set C : ℕ → Set (ℝ × ℝ) := fun n =>
    {z ∈ Ω | z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n z)}
  have hcount : ∀ ρ > 0, ∀ᶠ n in atTop, (C n).Finite ∧ (C n).ncard ≤ k ∧ I.card ≤ (C n).ncard ∧
      (k ≤ I.card → ∀ z ∈ C n, ∃ i ∈ I, dist (z.1, z.2 - c n i.1) i.2 ≤ ρ) := by
    intro ρ hρ
    have hev : ∀ᶠ n in atTop, ∀ i ∈ I, ∃ y ∈ closedBall i.2 (min ρ r),
        (y.1, y.2 + c n i.1) ∈ C n :=
      (Finset.eventually_all _).2 fun i hi => by
        have hi2 := (hcross i.1).1.mem_toFinset.1 (Finset.mem_sigma.1 hi).2
        refine (Bubble.eventually_exists_crossing he hV (fun s hs => hJ.2.1 s hs) hO hv
          (hwin i.1).2.1.finite
          ((hwin i.1).1.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩)
          (hwin i.1).2.1.tendsto (hwin i.1).2.2 (hcross i.1).1 hi2.1 (hqB i.1 i.2 hi2.1 hi2.2)
          hi2.2 ?_ (lt_min hρ hr)).mono fun n ⟨y, hy, h1, h2, h3⟩ => ⟨y, hy, h1, h2, h3⟩
        obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (w i.1 i.2)
        rw [← ht]
        exact hW₀V q hqW t (SymmetricProductSpace.mem_points_mk.1 (ht.symm ▸ hi2.2))
    filter_upwards [hev, hsep, hpre q hqW] with n hn hn' ⟨hfin, hle⟩
    choose! y hy hyC using hn
    set Y : (Σ _ : Fin m, ℝ × ℝ) → ℝ × ℝ := fun i => ((y i).1, (y i).2 + c n i.1)
    have hball : ∀ i : Σ _ : Fin m, ℝ × ℝ, closedBall i.2 (min ρ r) ⊆ closedBall i.2 r := fun i =>
      closedBall_subset_closedBall (min_le_right ρ r)
    have hinj : InjOn Y I := fun i hi i' hi' h =>
      hn' i hi i' hi' _ (hball i (hy i hi)) _ (hball i' (hy i' hi')) h
    have hcard : (Y '' I).ncard = I.card := by rw [hinj.ncard_image, ncard_coe_finset]
    have hmaps : Y '' I ⊆ C n := image_subset_iff.2 fun i hi => hyC i hi
    refine ⟨hfin, hle, hcard ▸ ncard_le_ncard hmaps hfin, fun hkI z hz => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (eq_of_subset_of_ncard_le hmaps (by rw [hcard]; exact hle.trans hkI)
      hfin).symm.subset hz
    refine ⟨i, hi, ?_⟩
    simp only [Y, add_sub_cancel_right, Prod.mk.eta]
    exact (mem_closedBall.1 (hy i hi)).trans (min_le_left ρ r)
  obtain ⟨n₀, -, hn₁, hn₂, -⟩ := (hcount 1 one_pos).exists
  refine ⟨hIcard ▸ by exact_mod_cast hn₂.trans hn₁, q, hqW,
    fun j => ⟨(hcross j).2, hqB j⟩, fun hsum ρ hρ => ?_⟩
  have hIeq : I.card = k := by exact_mod_cast hIcard.trans hsum
  filter_upwards [hcount ρ hρ] with n ⟨hfin, hle, hge, hnear⟩
  refine ⟨le_antisymm hle (hIeq ▸ hge), fun z hz hzK hzq => ?_⟩
  obtain ⟨⟨j, z₀⟩, hi, hd⟩ := hnear hIeq.ge z ⟨hz, hzK, hzq⟩
  exact ⟨j, z₀, ((hcross j).1.mem_toFinset.1 (Finset.mem_sigma.1 hi).2).1,
    ((hcross j).1.mem_toFinset.1 (Finset.mem_sigma.1 hi).2).2, hd⟩

/-- **The count from the index of the chain.**  At a regular path, if near every basepoint the
solutions cross at most `k` times, and `ν - 2 ∑ N` sums to at most `1 - 2 ∑ k` over the discs of
the links, the chain has at most one link, exactly one when some `k` is positive,
and the link is a disc of index one with the multiplicities `k`, which takes up all crossings. -/
theorem chain_count_of_index (hJ : A.IsPath J) [Fact (1 ≤ (3 : ℝ≥0∞))] (hr : D.IsMinusRegular 3 J)
    (he : Topology.IsInducing e)
    {W₀ : Fin D.k → Set D.Surface} (hW₀ : ∀ i, IsOpen (W₀ i)) (hW₀ne : ∀ i, (W₀ i).Nonempty)
    (hW₀w : ∀ i, W₀ i ⊆
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))
    (hW₀V : ∀ i, ∀ q ∈ W₀ i, ∀ t : Fin D.d → D.Surface, (∃ i, t i = q) →
      SymmetricProductSpace.mk t ∈ A.nearDiagonal)
    {ι : Type*} {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} {O : ℕ → Set (ℝ × ℝ)}
    {v : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hO : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ O n)
    (hv : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) (O n) (v n))
    {x y : D.Generator} {k : Fin D.k → ℕ}
    (hpre : ∀ i, ∀ q ∈ W₀ i, ∀ᶠ n in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n z)}.ncard ≤ k i)
    {m : ℕ} {c : ℕ → Fin m → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop)
    {B : Fin m → Set (ℝ × ℝ)} {w : Fin m → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hwin : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
        (fun z => J z.1) univ (w j) ∧
      IsPuncturedLimit (fun n z => e (v n (z.1, z.2 + c n j))) 0 (B j) (e ∘ w j) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i,
        Disjoint (closedBall z r) (closedBall ((Z n i).1, (Z n i).2 - c n j) (δ n)))
    {p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d}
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
    m ≤ 1 ∧ (1 ≤ ∑ i, k i → m = 1) ∧ ∀ j,
      (∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ ∧
        (∃ z z', u z ≠ u z') ∧ (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = w j z) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 ∧
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ (k i)) ∧
      ∀ i, ∃ q ∈ W₀ i, {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (w j z)}.ncard = k i ∧
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ points (w j z) → z ∉ B j) ∧
        ∀ ρ > 0, ∀ᶠ n in atTop,
          {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
            z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ q ∈ points (v n z)}.ncard = k i ∧
          ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
            z ∉ ⋃ i, closedBall (Z n i) (δ n) → q ∈ points (v n z) →
            ∃ z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
              q ∈ points (w j z₀) ∧ dist (z.1, z.2 - c n j) z₀ ≤ ρ := by
  classical
  set g : Fin (m + 1) → D.Generator := fun i => ⟨p i, (hp i).2, (hp i).1⟩
  choose u ψ ν N huM hnc hug hν hν1 hN using fun j => exists_disc_of_strip hJ hr he (hwin j).1
    (a := g j.castSucc) (b := g j.succ) (hchain j).1 (hchain j).2.1 (hchain j).2.2
  choose hle q hqW hq hfull using fun i => exists_point_crossings hJ he (hW₀ i) (hW₀ne i)
    (hW₀w i) (hW₀V i) hO hv (hpre i) hgap hwin huM hug (N := fun j => N j i) fun j => hN j i
  -- the index
  have hlen : (m : ℤ) ≤ ∑ j, ν j := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hν1 j
  have hdeg := hdeg u ψ ν N huM hug hν hN
  have hsum : ∑ i, ∑ j, N j i ≤ ∑ i, (k i : ℤ) := Finset.sum_le_sum fun i _ => hle i
  refine ⟨by omega, fun hk1 => ?_, fun j => ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero] at hdeg
      have : (1 : ℤ) ≤ ∑ i, (k i : ℤ) := by exact_mod_cast hk1
      omega
    · omega
  obtain rfl : m = 1 := by
    have := j.isLt
    omega
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [Fin.sum_univ_one] at hle hlen hdeg hsum hfull
  have hν0 : ν 0 = 1 := by have := hν1 0; omega
  have hN0 : ∀ i, N 0 i = (k i : ℤ) := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 (by omega) i (Finset.mem_univ i)
  refine ⟨?_, fun i => ⟨q i, hqW i, ?_, (hq i 0).2, fun ρ hρ => ?_⟩⟩
  · have h : ∀ {a b : D.Generator}
        (ψ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1),
        a = x → b = y → u 0 ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) a.1 b.1 ψ' →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ' 1 →
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ' (k i)) →
        ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
          (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
          u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 ψ ∧
          (∃ z z', u z ≠ u z') ∧ (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = w 0 z) ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 ∧
          ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ (k i) := by
      rintro a b ψ' rfl rfl h1 h2 h3
      exact ⟨u 0, ψ', h1, hnc 0, hug 0, h2, h3⟩
    exact h (ψ 0) (Subtype.ext hp0) (Subtype.ext hp1) (huM 0) (hν0 ▸ hν 0)
      fun i => hN0 i ▸ hN 0 i
  · exact_mod_cast (hq i 0).1.trans (hN0 i)
  · filter_upwards [hfull i (hN0 i) ρ hρ] with n ⟨hcard, hnear⟩
    refine ⟨hcard, fun z hz hzK hzq => ?_⟩
    obtain ⟨j, h⟩ := hnear z hz hzK hzq
    rwa [Subsingleton.elim j 0] at h

/-- **The index of a chain under a rigid grading.**  When a grading gives the differences
`ν - 2 Σ n` of the classes between generators, those of the links of a chain sum to the difference
of the grades of its ends. -/
theorem sum_index_sub_eq_of_grading {M : D.Generator → ℤ}
    (hM : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (n : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (n i)) →
      M x - M y = μ - 2 * ∑ i, n i)
    {x y : D.Generator} {m : ℕ} {p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d}
    (hp : ∀ i, p i ∈ torus (range ∘ D.upper) ∩ torus (range ∘ D.lower))
    (hp0 : p 0 = x.1) (hp1 : p (Fin.last m) = y.1)
    {φ : ∀ j : Fin m, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p j.castSucc) (p j.succ)} {ν : Fin m → ℤ} {N : Fin m → Fin D.k → ℤ}
    (hν : ∀ j, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ j) (ν j))
    (hN : ∀ j i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) (φ j) (N j i)) :
    ∑ j, ν j - 2 * ∑ i, ∑ j, N j i = M x - M y := by
  set g : Fin (m + 1) → D.Generator := fun i => ⟨p i, (hp i).2, (hp i).1⟩
  have htel : ∑ j : Fin m, (M (g j.castSucc) - M (g j.succ)) = M x - M y := by
    rw [← show g 0 = x from Subtype.ext hp0, ← show g (Fin.last m) = y from Subtype.ext hp1]
    have h := (Fin.sum_univ_castSucc fun j => M (g j)).symm.trans
      (Fin.sum_univ_succ fun j => M (g j))
    rw [Finset.sum_sub_distrib]
    linarith
  rw [← htel, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    (hM (g j.castSucc) (g j.succ) _ _ _ (hν j) (hN j)).symm

end PointedDiagram

end FurtherProofs.RationalSurgery.FloerAnalysis
