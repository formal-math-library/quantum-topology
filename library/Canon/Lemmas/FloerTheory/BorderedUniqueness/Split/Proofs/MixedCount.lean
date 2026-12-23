/-
The crossings of a chain are at most those of the solutions outside small squares.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ChainCount

/-!
# The multiplicities of a chain in a based diagram

Let solutions on the strip without small squares converge, in windows of time drifting apart, to
the discs of a chain, and let `W₀` be an open set in a region of a based diagram such that the
structures are the complex one at all tuples with a point in it.  The crossings of the discs at a
regular point of `W₀` persist and stay apart, so if the solutions cross at most `k` times at each
point of `W₀`, the multiplicities of the chain there add up to at most `k`.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isOpen_forall_mk_mem`: open sets around marked points.
* `FloerTheory.BorderedUniqueness.sum_multiplicity_le_of_crossings`: the bound.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FarFloer.Based
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {D : BasedDiagram} (A : AnalyticData D)

/-- Every tuple with a point near a marked point is near the diagonal. -/
theorem exists_isOpen_forall_mk_mem {z : D.Surface} (hz : z ∈ A.marked) :
    ∃ W : Set D.Surface, IsOpen W ∧ z ∈ W ∧ ∀ q ∈ W, ∀ t : Fin D.d → D.Surface,
      (∃ i, t i = q) → SymmetricProductSpace.mk t ∈ A.nearDiagonal := by
  obtain ⟨-, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  set F := {t : Fin D.d → D.Surface | SymmetricProductSpace.mk t ∉ A.nearDiagonal}
  have hF : IsClosed F :=
    hV.isClosed_compl.preimage (SymmetricProductSpace.mk : C(Fin D.d → D.Surface, _)).continuous
  refine ⟨(⋃ i, (fun t : Fin D.d → D.Surface => t i) '' F)ᶜ,
    (isClosed_iUnion_of_finite fun i => (hF.isCompact.image (continuous_apply i)).isClosed)
      |>.isOpen_compl, ?_, fun q hq t ⟨i, hi⟩ => ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, not_exists, mem_image, not_and]
    exact fun i t ht hti => ht (hBV ⟨t, ⟨i, hti ▸ hz⟩, rfl⟩)
  · by_contra ht
    exact hq (mem_iUnion.2 ⟨i, t, ht, hi⟩)

/-- **The multiplicities of the chain are at most the crossings.** -/
theorem sum_multiplicity_le_of_crossings
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsInducing e) {p₀ : D.Surface}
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
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (v n z)}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (v n z)}.ncard ≤ k)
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
    ∑ j, N j ≤ (k : ℤ) := by
  classical
  obtain ⟨-, ⟨-, -, hV, hdiag, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hhol : ∀ j, Bubble.IsHolomorphicIn A.nearDiagonal (u j) := fun j =>
    .of_mem_moduliSpace (fun s hs => hJ.2.1 s hs) (huM j)
  choose hwd hcls _ using fun j => (huM j).2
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
  -- a regular point missed at the punctures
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
  have hev : ∀ᶠ n in atTop, ∀ i ∈ I, ∃ y ∈ closedBall i.2 r,
      (y.1, y.2 + c n i.1) ∈ Ω ∧ q ∈ points (v n (y.1, y.2 + c n i.1)) :=
    (Finset.eventually_all _).2 fun i hi => by
      have hi2 := (hcross i.1).1.mem_toFinset.1 (Finset.mem_sigma.1 hi).2
      refine (Bubble.eventually_exists_crossing he hV (fun s hs => hJ.2.1 s hs) hO hv
        (hwin i.1).2.1.finite
        ((hwin i.1).1.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩)
        (hwin i.1).2.1.tendsto (hwin i.1).2.2 (hcross i.1).1 hi2.1 (hqB i.1 i.2 hi2.1 hi2.2)
        hi2.2 ?_ hr).mono fun n ⟨y, hy, h1, _, h3⟩ => ⟨y, hy, h1, h3⟩
      obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (w i.1 i.2)
      rw [← ht]
      exact hW₀V q hqW t (SymmetricProductSpace.mem_points_mk.1 (ht.symm ▸ hi2.2))
  obtain ⟨n, hn, hn', hfin, hle⟩ := (hev.and (hsep.and (hpre q hqW))).exists
  choose! y hy hyΩ hyq using hn
  have hinj : InjOn (fun i : Σ _ : Fin m, ℝ × ℝ => ((y i).1, (y i).2 + c n i.1)) I :=
    fun i hi i' hi' h => hn' i hi i' hi' _ (hy i hi) _ (hy i' hi') h
  have hcard : I.card ≤ k := by
    rw [← ncard_coe_finset, ← hinj.ncard_image]
    refine (ncard_le_ncard ?_ hfin).trans hle
    exact image_subset_iff.2 fun i hi => ⟨hyΩ i hi, hyq i hi⟩
  exact hIcard ▸ by exact_mod_cast hcard

end FloerTheory.BorderedUniqueness

end
