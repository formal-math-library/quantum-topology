/-
No pole of a strip with a generic phase and place comes from the lowest common point.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.LowPoles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NearRegular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleResidue

/-!
# Poles on the necks

Near the edges of the bigon the discs with a pole run along a neck, where they are strips between a
subset and its image under a flow.  The residue and the values of the first row at the pole form a
closed set, given the phase of the residue and the place of the pole.  For a generic phase and place
no such strip comes from the lowest common point, if the first row does not vanish there at a root.

## Main definitions and results

* `SymplecticKhovanov.poleRays μ N w`: the residues and values at poles with given phases.
* `SymplecticKhovanov.isClosed_poleRays`: they are a closed set.
* `SymplecticKhovanov.IsPoleTarget.ae_forall_ne_of_isPoleStrip`: the strips with a pole do not come
  from the lowest point.
-/

open EmbeddedKahler Function Set SeidelSmith HeegaardFloer FloerAnalysis Filter
open FloerAnalysis.Orientation (IsTamedPath)
open Manifold.IsChartExtension (restrictPath)
open MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {n : ℕ}

/-- The residues and the values of the first row at poles with the phase and the place `q.1`: the
residue of the leading coefficient, times `w`, lies on the ray through `1 + i q.1.1`. -/
def poleRays (μ : Fin (2 * n) → ℂ) (N : ℕ) (w : ℝ → ℂ) : Set ((ℝ × ℝ) ×
    (PlaneSpace (Slice n) N × ((Fin (2 * n) → Fin 2 → ℂ) × EuclideanSpace ℂ (Fin N)))) :=
  {q | ∃ (s : ℂ) (x : ℝ), 0 ≤ x ∧ s * w q.1.2 = x * (1 + q.1.1 * Complex.I) ∧
    IsPoleData μ s q.2.1 q.2.2}

/-- This is a closed condition. -/
theorem isClosed_poleRays (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ) {N : ℕ}
    {w : ℝ → ℂ} (hw : Continuous w) : IsClosed (poleRays μ N w) := by
  refine IsSeqClosed.isClosed fun q q' hq hlim => ?_
  choose s x hx hsx hs using hq
  have h1 : Tendsto s atTop (𝓝 (-poleFunction n q'.2.1.fst)) := by
    have h2 : Continuous fun r : PlaneSpace (Slice n) N => -poleFunction n r.fst :=
      ((LinearMap.toContinuousLinearMap (poleFunction n)).continuous.comp
        (WithLp.fstL 2 ℂ _ _).continuous).neg
    refine ((h2.tendsto _).comp ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hlim)).congr
      fun i => ?_
    rw [comp_apply, comp_apply, comp_apply, (hs i).poleFunction_eq, neg_neg]
  have h2 : Tendsto (fun i => s i * w (q i).1.2) atTop
      (𝓝 (-poleFunction n q'.2.1.fst * w q'.1.2)) :=
    h1.mul (((hw.comp (continuous_snd.comp continuous_fst)).tendsto q').comp hlim)
  have h3 : Tendsto x atTop (𝓝 (-poleFunction n q'.2.1.fst * w q'.1.2).re) :=
    ((Complex.continuous_re.tendsto _).comp h2).congr fun i => by simp [hsx i]
  refine ⟨_, _, ge_of_tendsto' h3 hx, tendsto_nhds_unique h2 ?_, IsPoleData.of_tendsto hn hμ hs h1
    (((continuous_fst.comp continuous_snd).tendsto q').comp hlim)
    (((continuous_snd.comp continuous_snd).tendsto q').comp hlim)⟩
  refine (((Complex.continuous_ofReal.tendsto _).comp h3).mul (tendsto_const_nhds.add
    ((((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).tendsto q').comp
      hlim).mul_const Complex.I))).congr fun i => (hsx i).symm

variable {N : ℕ} {M Z X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X]
  {ι : M → Slice n} {κ : Z → Slice n} {j : M → X} {i : Z → X}

/-- **No pole comes from the lowest point**, for a generic phase and place. -/
theorem IsPoleTarget.ae_forall_ne_of_isPoleStrip [T2Space X] [SecondCountableTopology X]
    (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ)) {s : ℝ} (hs : 0 < s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {c : ℝ} {T : Set ℝ}
    {C Tα Tβ : Set (M × (Fin N → ℂ))} (hT : IsStraightPair (d := 2 * n + N) Tα Tβ)
    {K : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (X × (Fin N → ℂ))}
    (hK : IsNeckPath (d := 2 * n + N) p c T C Tα Tβ (Prod.map j id) (planesEmbedding s N ι) K)
    {gα gβ : M × (Fin N → ℂ) → ℝ} (hν : StripIndex.IsPhasedPair (pullbackVolume
      (isKahlerEmbedding_planesEmbedding (N := N) hs hι) (planeVolume N (fibreVolume n))) Tα Tβ
        gα gβ) {deg : M × (Fin N → ℂ) → ℤ} (hdeg : ∀ z ∈ Tα ∩ Tβ,
      ∃ (B : (Fin (2 * n + N) → ℂ) →L[ℝ] (Fin (2 * n + N) → ℂ)) (θ : Fin (2 * n + N) → ℝ),
        StripIndex.IsEndBasis Tα Tβ z B θ ∧ StripIndex.degree gα gβ θ z = deg z)
    {q₀ : M × (Fin N → ℂ)} (hq₀ : q₀ ∈ Tα ∩ Tβ) (hmin : ∀ q ∈ Tα ∩ Tβ, deg q₀ ≤ deg q)
    (hE : ∀ k, rootValue μ (ι q₀.1) k 0 ≠ 0)
    {ϑ : PlaneSpace (Slice n) N → PlaneSpace (Slice n) N →L[ℝ] ℝ}
    {kα kβ : PlaneSpace (Slice n) N → ℝ} {B : Set (M × (Fin N → ℂ))}
    (hL : IsConfinedPair Tα Tβ (restrictPath (Prod.map j id) K) (planesEmbedding s N ι) ϑ kα kβ B)
    (htame : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M × (Fin N → ℂ))
      (a : TangentSpace 𝓘(ℝ, Fin (2 * n + N) → ℂ) x), a ≠ 0 →
        0 < taming (planesEmbedding s N ι) ϑ (restrictPath (Prod.map j id) K t x) a)
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t ∈ Ioo (0 : ℝ) 1, w t ≠ 0) :
    ∀ᵐ a : ℝ × ℝ, a.2 ∈ Ioo (0 : ℝ) 1 → ∀ (ρ R A : ℝ) (r : PlaneSpace (Slice n) N)
      (b : (Fin (2 * n) → Fin 2 → ℂ) × EuclideanSpace ℂ (Fin N)) (v : ℝ × ℝ → M × (Fin N → ℂ)),
      0 < ρ → IsPoleStrip Tα Tβ (restrictPath (Prod.map j id) K) (planesEmbedding s N ι)
        (firstRow μ N) ρ R A univ a.2 r b v → (a, (r, b)) ∈ poleRays μ N w →
      ∀ q, (∀ ε > 0, ∃ T : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-T),
        dist (planesEmbedding s N ι (v z)) (planesEmbedding s N ι q) < ε) → q ≠ q₀ := by
  have hj := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n + N) → ℂ)
      (complexStructurePath (d := 2 * n + N) (X × (Fin N → ℂ))) := by
    rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath (h.isAlmostComplexPath_complexStructurePath hι hκ)
      ComplexStructurePath.isAlmostComplexPath_smul_I
  have hjo := h.isChartExtension.isOpenEmbedding
  set O : Set X := range i ∩ (j '' (Prod.fst '' C))ᶜ with hO
  have hOo : IsOpen O := h.isLocalDiffeomorph.isOpen_range.inter
    ((hK.isCompact.image continuous_fst).image hjo.continuous).isClosed.isOpen_compl
  have hOi : O ⊆ range i := inter_subset_left
  have hOj : (range j)ᶜ ⊆ O := fun x hx =>
    ⟨(h.range_union_range.symm ▸ mem_univ x : x ∈ range j ∪ range i).resolve_left hx,
      fun hx' => hx (image_subset_range _ _ hx')⟩
  have hf := (h.isPoleFunction hn hκ hY hZ (J := complexStructurePath (d := 2 * n) X) hOo hOi hOj
    fun _ _ _ _ => rfl).comp_fst (B := Fin N → ℂ) (A := K) fun t ht p hp v => by
      rw [hK.eq_of_notMem_image t ht p]
      · rfl
      · rintro ⟨q, hq, rfl⟩
        exact hp.2 (mem_image_of_mem j (mem_image_of_mem Prod.fst hq))
  have hfj : ∀ x : X × (Fin N → ℂ), x ∈ Prod.fst ⁻¹' O ∧
      (extend i (fun z => poleFunction n (κ z)) 0 ∘ Prod.fst) x = 0 ↔
        x ∉ range (Prod.map j (id : (Fin N → ℂ) → _)) := fun x =>
    (h.mem_and_eq_zero_iff hn hY hZ hOi hOj x.1).trans (not_congr (by simp))
  have hpoles : ∀ (u : ℝ × ℝ → X × (Fin N → ℂ)) (a r : ℂ),
      ContinuousAt u (Complex.equivRealProdCLM a) → HasResidue (Prod.fst ⁻¹' O)
        (extend i (fun z => poleFunction n (κ z)) 0 ∘ Prod.fst) u a r →
      StripIndex.HasPoles (range (Prod.map j (id : (Fin N → ℂ) → _)))ᶜ
        (extend (Prod.map j id) (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι)
          (planeVolume N (fibreVolume n))) 0) u {Complex.equivRealProdCLM a} := fun u a r hu hr =>
    h.hasPoles hn hY hZ hOi hOj hι hκ hμ hs hOo hu hr
  have hD : ∀ (v : ℂ → M × (Fin N → ℂ)) (a : ℂ) (r : PlaneSpace (Slice n) N)
      (b : (Fin (2 * n) → Fin 2 → ℂ) × EuclideanSpace ℂ (Fin N)) (ρ : ℝ) (t : ℂ), 0 < ρ →
      DifferentiableOn ℂ (planesEmbedding s N ι ∘ v) (ball a ρ \ {a}) →
      HasSimplePole (firstRow μ N) (planesEmbedding s N ι ∘ v) a r b → IsPoleData μ t r b →
        (t = 0 → ∃ x ≠ q₀, Tendsto v (𝓝[≠] a) (𝓝 x)) ∧ (t ≠ 0 →
          ∃ x ∉ range (Prod.map j (id : (Fin N → ℂ) → _)), Tendsto (Prod.map j id ∘ v) (𝓝[≠] a)
            (𝓝 x) ∧ HasDerivAt (fun z => (extend i (fun z => poleFunction n (κ z)) 0 ∘ Prod.fst)
              (update (Prod.map j id ∘ v) a x z)) t⁻¹ a) := fun v a r b ρ t hρ hv hb ht => by
    refine ⟨fun ht0 => ?_, fun ht0 => ?_⟩
    · obtain ⟨x, hx, k, hk⟩ :=
        SymplecticKhovanov.exists_update_contMDiffAt hn hι hμ hY hs hρ hv hb ht ht0
      exact ⟨x, fun h => hE k (h ▸ hk), continuousAt_update_same.1 hx.continuousAt⟩
    · obtain ⟨x, hx, hx', hx''⟩ := h.exists_update_contMDiffAt hn hμ hY hκ hZ hs hρ hv hb ht ht0
      exact ⟨x, fun ⟨y, hy⟩ => hx ⟨y.1, congrArg Prod.fst hy⟩,
        continuousAt_update_same.1 hx'.continuousAt, hx''⟩
  filter_upwards [SeidelSmith.ae_forall_ne_of_isPoleStrip (e := planesEmbedding s N ι) (ϑ := ϑ) hj
    hT hL.finite_inter hK.isTamedPath hK.isRegularDisc hI hν hdeg hf hfj hpoles hq₀ hmin hp hp' hL
    htame (ℓ := firstRow μ N) (D := IsPoleData μ) hD hw hw0] with a ha ha2 ρ R A r b v hρ hv hr q hq
  obtain ⟨t, x, hx, htx, ht⟩ := hr
  exact ha ha2 ρ R A r b v t x hρ hv ht hx htx q hq

end SymplecticKhovanov
