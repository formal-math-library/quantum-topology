/-
The index count on chains of maps to the symmetric products of moving surfaces.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ChainCount
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.MovingCrossings

/-!
# The count over moving surfaces

Maps of the strip to the symmetric products of surfaces that are marked by the surface of a diagram
may converge, in windows of time that drift apart, to a chain of discs of the diagram.  When outside
small squares they meet the divisor of each point of a small open set at most `k` times, the
multiplicities of the chain there sum to at most `k`.

## Main result

* `FurtherProofs.FloerNaturality.sum_multiplicity_le_of_markings`: the count.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A map of the strip that satisfies the Cauchy–Riemann equation, read on the plane and moved in
time. -/
theorem planeDeriv_comp_strip {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R]
    [RiemannSurface R] [Nonempty R] {d : ℕ} {v : ℝ × ℝ → SymmetricProductSpace R d} {c : ℝ} {w : ℂ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (w.re, w.im + c)) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun w : ℂ => v (w.re, w.im + c)) w ∧
      ((show Fin d → ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (w.re, w.im + c) (1, 0)) +
          Complex.I • (show Fin d → ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (w.re, w.im + c) (0, 1)) = 0 →
        planeDeriv (fun w : ℂ => v (w.re, w.im + c)) w Complex.I =
          Complex.I • planeDeriv (fun w : ℂ => v (w.re, w.im + c)) w 1) := by
  have hφ : HasFDerivAt (fun w : ℂ => (w.re, w.im + c))
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) w := by
    simpa using (Complex.equivRealProdCLM.hasFDerivAt (x := w)).add_const ((0 : ℝ), c)
  have hφ' := hφ.differentiableAt.mdifferentiableAt
  have hd : ∀ a : ℂ, planeDeriv (fun w : ℂ => v (w.re, w.im + c)) w a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (w.re, w.im + c) (Complex.equivRealProdCLM a) :=
    fun a => by
      have h := mfderiv_comp w hv hφ'
      rw [mfderiv_eq_fderiv, hφ.fderiv] at h
      exact DFunLike.congr_fun h a
  have hI : ∀ A B : Fin d → ℂ, A + Complex.I • B = 0 → B = Complex.I • A := fun A B h => by
    rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
      neg_neg]
  refine ⟨hv.comp w hφ', fun h => ?_⟩
  have h1 : Complex.equivRealProdCLM 1 = ((1 : ℝ), (0 : ℝ)) := by simp
  have h2 : Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hd, hd, h1, h2]
  exact hI _ _ h

/-- **Crossings persist** over moving surfaces, outside small squares. -/
theorem eventually_exists_crossing_of_markings {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {W : Type*} [UniformSpace W]
    {e : SymmetricProductSpace S d → W} (he : Topology.IsInducing e) {W₀ : Set S}
    (hW₀ : IsOpen W₀) {T : ℕ → Type*} [∀ n, TopologicalSpace (T n)] [∀ n, ChartedSpace ℂ (T n)]
    [∀ n, RiemannSurface (T n)] [∀ n, Nonempty (T n)] (h : ∀ n, S ≃ₜ T n)
    (hh : ∀ᶠ n in atTop, ∀ a ∈ W₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h n).symm (h n a))
    {ι : Type*} {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} {v : ∀ n, ℝ × ℝ → SymmetricProductSpace (T n) d}
    (hv : ∀ᶠ n in atTop, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      z ∉ ⋃ i, closedBall (Z n i) (δ n) →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (v n) z ∧
      ((∃ a ∈ points (v n z), a ∈ h n '' W₀) →
        (show Fin d → ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (v n) z (1, 0)) +
          Complex.I • (show Fin d → ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (v n) z (0, 1)) = 0))
    {c : ℕ → ℝ} {B : Set (ℝ × ℝ)} (hB : B.Finite) {g : ℝ × ℝ → SymmetricProductSpace S d}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : TendstoLocallyUniformlyOn
      (fun n z => e (SymmetricProductSpace.map (h n).symm (v n (z.1, z.2 + c n))))
      (fun z => e (g z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B))
    (havoid : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B, ∃ r > 0, ∀ᶠ n in atTop, ∀ i,
      Disjoint (closedBall z r) (closedBall ((Z n i).1, (Z n i).2 - c n) (δ n)))
    {q : S} (hqW : q ∈ W₀)
    (hA : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (g z)}.Finite)
    {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hzB : z ∉ B)
    (hqz : q ∈ points (g z)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ y ∈ closedBall z r,
      (y.1, y.2 + c n) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
      (y.1, y.2 + c n) ∉ ⋃ i, closedBall (Z n i) (δ n) ∧
        h n q ∈ points (v n (y.1, y.2 + c n)) := by
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  set Φ := Complex.equivRealProdCLM with hΦ
  have hΩT : Ω ⊆ Icc (0 : ℝ) 1 ×ˢ univ := prod_mono Ioo_subset_Icc_self subset_rfl
  obtain ⟨s, hs, hfar⟩ := havoid z ⟨hΩT hz, hzB⟩
  obtain ⟨ρ, hρ, hρsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    (closedBall_mem_nhds z (lt_min hr hs)) (inter_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
      (((hA.subset (sdiff_subset (t := {z}))).union hB).isClosed.isOpen_compl.mem_nhds
        (x := z) (by simp [hzB]))))
  have hsub : ∀ w ∈ closedBall (Φ.symm z) ρ, Φ w ∈ closedBall z ρ := fun w hw => by
    simpa [hΦ] using Bubble.equivRealProd_mem_closedBall hw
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
  have key := eventually_exists_mem_points_of_markings (l := atTop) h hW₀ hh
    (v := fun n w => v n (w.re, w.im + c n)) (g := g ∘ Φ) (p := q) (z₀ := Φ.symm z) hqW hρ
    (by rw [Function.comp_apply, hzz]; exact hqz)
    (fun w hw hqw => by
      by_contra hne
      refine (hρsub (hsub w hw)).2.2 (Or.inl ⟨⟨(hρsub (hsub w hw)).2.1, hqw⟩, fun h => hne ?_⟩)
      rw [mem_singleton_iff] at h
      rw [← h, Φ.symm_apply_apply])
    ((hg.mono sdiff_subset).comp Φ.continuous.continuousOn hoff)
    (fun w hw => (Bubble.tendsto_of_tendstoLocallyUniformlyOn he hlim (hg.mono sdiff_subset)
      (hoff w hw)).comp (tendsto_fst.prodMk
        ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ (Φ.continuous.continuousWithinAt) (eventually_nhdsWithin_of_forall hoff)).comp
          tendsto_snd)))
    (by
      filter_upwards [hsquare, hv] with n hn hvn w hw
      have hw' := hsub w (ball_subset_closedBall hw)
      obtain ⟨hd, hCR⟩ := hvn (w.re, w.im + c n) ⟨(hρsub hw').2.1.1, mem_univ _⟩ (hn _ hw')
      exact ⟨(planeDeriv_comp_strip hd).1, fun ha => (planeDeriv_comp_strip hd).2 (hCR ha)⟩)
  filter_upwards [key, hsquare] with n ⟨w, hw, hqw⟩ hn
  have hw' := hsub w (ball_subset_closedBall hw)
  exact ⟨Φ w, closedBall_subset_closedBall (min_le_left r s) (hρsub hw').1,
    ⟨(hρsub hw').2.1.1, mem_univ _⟩, hn _ hw', hqw⟩

/-- **The count over moving surfaces.** -/
theorem sum_multiplicity_le_of_markings {D : PointedDiagram} {A : AnalyticData D}
    {J : MinusContinuation.DiagramPath D} (hJ : A.IsPath J) {W : Type*} [UniformSpace W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsInducing e) {p₀ : D.Surface}
    {W₀ : Set D.Surface} (hW₀ : IsOpen W₀) (hW₀ne : W₀.Nonempty)
    (hW₀w : W₀ ⊆ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p₀)
    (hW₀V : ∀ q ∈ W₀, ∀ t : Fin D.d → D.Surface, (∃ i, t i = q) →
      SymmetricProductSpace.mk t ∈ A.nearDiagonal)
    {T : ℕ → Type*} [∀ n, TopologicalSpace (T n)] [∀ n, ChartedSpace ℂ (T n)]
    [∀ n, RiemannSurface (T n)] [∀ n, Nonempty (T n)] (h : ∀ n, D.Surface ≃ₜ T n)
    (hh : ∀ᶠ n in atTop, ∀ a ∈ W₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h n).symm (h n a))
    {ι : Type*} {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ}
    {v : ∀ n, ℝ × ℝ → SymmetricProductSpace (T n) D.d}
    (hv : ∀ᶠ n in atTop, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      z ∉ ⋃ i, closedBall (Z n i) (δ n) →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (v n) z ∧
      ((∃ a ∈ points (v n z), a ∈ h n '' W₀) →
        (show Fin D.d → ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (v n) z (1, 0)) +
          Complex.I • (show Fin D.d → ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (v n) z (0, 1)) = 0)) {k : ℕ}
    (hpre : ∀ q ∈ W₀, ∀ᶠ n in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ h n q ∈ points (v n z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ h n q ∈ points (v n z)}.ncard ≤ k)
    {m : ℕ} {c : ℕ → Fin m → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop)
    {B : Fin m → Set (ℝ × ℝ)} (hB : ∀ j, (B j).Finite)
    {a b : Fin m → D.Generator}
    {u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {ψ : ∀ j, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j).1 (b j).1}
    (huM : ∀ j, u j ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (a j).1 (b j).1 (ψ j))
    (hlim : ∀ j, TendstoLocallyUniformlyOn
      (fun n z => e (SymmetricProductSpace.map (h n).symm (v n (z.1, z.2 + c n j))))
      (fun z => e (stripForm (u j) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B j))
    (havoid : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i,
      Disjoint (closedBall z r) (closedBall ((Z n i).1, (Z n i).2 - c n j) (δ n)))
    {N : Fin m → ℤ}
    (hN : ∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p₀ (ψ j) (N j)) :
    ∑ j, N j ≤ (k : ℤ) := by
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
    (finite_iUnion fun j : Fin m => (hB j).biUnion
      (t := fun z => {q | q ∈ points (stripForm (u j) z)}) fun z _ => Multiset.finite_toSet _)
  have hQW : ∀ q ∈ Q, q ∈ W₀ := fun q hq => (hQ (subset_closure hq)).1
  obtain ⟨q, hqQ, hreg⟩ := Bubble.exists_mem_forall_le_ncard_preimage hV hdiag
    (A.disjoint_closure.mono_left subset_closure) hQo hQne
    (fun q hq k => ⟨(hoff q (hQW q hq)).1 k, (hoff q (hQW q hq)).2 k⟩) hwd hcls hhol
  have hqW := hQW q hqQ
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hcross : ∀ j, {z ∈ Ω | q ∈ points (stripForm (u j) z)}.Finite ∧
      ({z ∈ Ω | q ∈ points (stripForm (u j) z)}.ncard : ℤ) = N j := fun j => by
    obtain ⟨hfin, hle⟩ := Bubble.finite_and_ncard_preimage_le hV (hoff q hqW).1 (hoff q hqW).2
      (hW₀V q hqW) (hmult q hqW j) (hwd j) (hcls j) (hhol j)
    exact ⟨hfin, hle.antisymm (hreg j _ (hmult q hqW j))⟩
  have hqB : ∀ j, ∀ z ∈ Ω, q ∈ points (stripForm (u j) z) → z ∉ B j := fun j z _ hz hzB =>
    (hQ (subset_closure hqQ)).2 (mem_iUnion.2 ⟨j, mem_biUnion hzB hz⟩)
  -- the crossings of the maps near those of the chain
  set s : Fin m → Finset (ℝ × ℝ) := fun j => (hcross j).1.toFinset
  set I : Finset (Σ _ : Fin m, ℝ × ℝ) := Finset.univ.sigma s with hI
  have hIcard : (I.card : ℤ) = ∑ j, N j := by
    rw [hI, Finset.card_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← (hcross j).2, ncard_eq_toFinset_card _ (hcross j).1]
  obtain ⟨r, hr, hsep⟩ := Bubble.exists_eventually_translate_inj
    (c := c) (fun i j hij => hgap i j hij) s
  have hev : ∀ᶠ n in atTop, ∀ i ∈ I, ∃ y ∈ closedBall i.2 r, (y.1, y.2 + c n i.1) ∈
      {z ∈ Ω | z ∉ ⋃ i, closedBall (Z n i) (δ n) ∧ h n q ∈ points (v n z)} :=
    (Finset.eventually_all _).2 fun i hi => by
      have hi2 := (hcross i.1).1.mem_toFinset.1 (Finset.mem_sigma.1 hi).2
      exact eventually_exists_crossing_of_markings he hW₀ h hh hv (hB i.1)
        (StripDisc.continuousOn_stripForm (u i.1)) (hlim i.1) (havoid i.1) hqW (hcross i.1).1 hi2.1
        (hqB i.1 i.2 hi2.1 hi2.2) hi2.2 hr
  obtain ⟨n, hn, hn', hfin, hle⟩ := (hev.and (hsep.and (hpre q hqW))).exists
  choose! y hy hyC using hn
  have hinj : InjOn (fun i : Σ _ : Fin m, ℝ × ℝ => ((y i).1, (y i).2 + c n i.1)) I :=
    fun i hi i' hi' h => hn' i hi i' hi' _ (hy i hi) _ (hy i' hi') h
  rw [← hIcard, ← ncard_coe_finset, ← hinj.ncard_image, Nat.cast_le]
  refine (ncard_le_ncard ?_ hfin).trans hle
  rintro _ ⟨i, hi, rfl⟩
  exact hyC i hi

end FurtherProofs.FloerNaturality
