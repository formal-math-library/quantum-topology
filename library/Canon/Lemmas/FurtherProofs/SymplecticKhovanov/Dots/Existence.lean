/-
Every regular pair has a cohomology with dots.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Signs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Comparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.MarkedPairs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.ShiftedValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Transfer

/-!
# Existence of cohomology with dots

The dots of a condition for two values are equal on cohomology, for almost every value and almost
every second value: the constant motion compares them, while the value moves from the first to the
second.  So every regular pair of products of spheres has a cohomology with dots.

## Main results

* `SeidelSmith.IsExactMotion.exists_dottedMap`: the dots at the two ends of a motion.
* `SeidelSmith.IsSpherePair.exists_hasDots`: **cohomology with dots exists.**
* `SeidelSmith.IsSpherePair.exists_hasDots_marked`: the dots of a mark.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open EmbeddedKahler MeasureTheory FurtherTheory.SymplecticKhovanov
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

section Motion

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {ι : M → E} {F F' : ℝ → M → M} {L₀ L₁ T₀ T₁ K : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ : M → ℝ} {g : ℝ → M → ℝ} {deg₀ deg₁ : M → ℤ}

/-- **The dots at the two ends of a motion.**  For all systems of orientations there are maps of
complexes that are injective on cohomology.  For almost every value and almost every second value
the dots of a condition commute with the differentials, and the maps respect them on cohomology. -/
theorem IsExactMotion.exists_dottedMap (hF : IsExactMotion (d := d) ι F F' L₁)
    (hι : IsKahlerEmbedding (d := d) ι) (hK : IsCompact K) (hJ : IsTamedFamily ι K J)
    (hJ₀ : J 0 = J₀) (hJ₁ : J 1 = J₁) (hT₀ : F 0 '' L₁ = T₀) (hT₁ : F 1 '' L₁ = T₁)
    (hs₀ : IsStraightPair (d := d) L₀ T₀) (hs₁ : IsStraightPair (d := d) L₀ T₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) (hex : IsExactSubset (d := d) ι L₀)
    (hg : IsGradedMotion ν F L₀ L₁ g₀ g) (hd₀ : HasDegrees (d := d) L₀ T₀ g₀ (g 0) deg₀)
    (hd₁ : HasDegrees (d := d) L₀ T₁ g₀ (g 1) deg₁) (hr₀ : IsRegularFor J₀ L₀ T₀)
    (hr₁ : IsRegularFor J₁ L₀ T₁) (hf₀ : IsStablyFramed d (ι '' L₀))
    (hf₁ : IsStablyFramed d (ι '' L₁)) [SimplyConnectedSpace L₀] [SimplyConnectedSpace L₁]
    (R : Type*) [CommRing R] :
    ∃ f : CoherentOrientation {J₀} L₀ T₀ → CoherentOrientation {J₁} L₀ T₁ →
        (↥(L₀ ∩ T₀) →₀ R) →ₗ[R] (↥(L₀ ∩ T₁) →₀ R),
      (∀ o₀ o₁, EmbedsCohomology (signedDifferential R o₀ J₀)
        (fun k => Finsupp.supported R R {x | deg₀ x.1 = k}) (signedDifferential R o₁ J₁)
        (fun k => Finsupp.supported R R {x | deg₁ x.1 = k}) (f o₀ o₁)) ∧
      ∀ h : PointCondition d M, IsClosed {p : M × ℂ | p.1 ∈ h.fibre p.2} →
        ∀ᵐ c : ℂ, ∀ᵐ c' : ℂ, ∀ o₀ o₁,
          h.dot R o₀ J₀ c ∘ₗ signedDifferential R o₀ J₀ =
              signedDifferential R o₀ J₀ ∘ₗ h.dot R o₀ J₀ c ∧
            h.dot R o₁ J₁ c' ∘ₗ signedDifferential R o₁ J₁ =
              signedDifferential R o₁ J₁ ∘ₗ h.dot R o₁ J₁ c' ∧
            ∀ z, signedDifferential R o₀ J₀ z = 0 →
              f o₀ o₁ (h.dot R o₀ J₀ c z) - h.dot R o₁ J₁ c' (f o₀ o₁ z) ∈
                LinearMap.range (signedDifferential R o₁ J₁) := by
  obtain ⟨deg, rfl, rfl⟩ : ∃ deg : ℝ → M → ℤ, deg 0 = deg₀ ∧ deg 1 = deg₁ :=
    ⟨fun r => if r = 0 then deg₀ else deg₁, if_pos rfl, if_neg one_ne_zero⟩
  subst hJ₀ hJ₁ hT₀ hT₁
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨A, hA⟩ := hF.exists_isComparison hι hK hJ hs₀ hs₁ hc₀ hc₁ hex hg hd₀ hd₁ hr₀ hr₁
  choose f hf hfX using fun o₀ o₁ => hA.exists_dottedMap hF hι hJ hs₀ hs₁ hc₀.isClosed hc₁.isClosed
    hex hg hf₀ hf₁ hp hp' R o₀ o₁
  refine ⟨f, hf, fun h hh => ?_⟩
  obtain ⟨W, _, _, _, e, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  have : SecondCountableTopology (M × PlanePair) :=
    hconf.isClosedEmbedding.isEmbedding.secondCountableTopology
  have hreg := hA.hasIndices.hasRegularDiscs hconf.tamedPath.complex.1 hconf.straight
    hconf.tamedPath hp hp'
  have hfst : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (Prod.fst : M × PlanePair → M) := contMDiff_fst.comp contMDiff_ofJoined
  have hβ : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ fun p : M × PlanePair => bend p.2 :=
    contMDiff_bend.comp (contMDiff_snd.comp contMDiff_ofJoined)
  filter_upwards [(h.comap hfst).ae_ae_isRegularValue_shift hβ hp hp' hconf.straight
    hconf.tamedPath hconf.finite_inter hreg fun p => (bend_mem p.2).1] with c hc
  filter_upwards [hc] with c' hc' o₀ o₁
  have key := hfX o₀ o₁ _ c ((h.comap hfst).isClosed_fibre_shift hβ (hh.preimage
    (f := fun q : (M × PlanePair) × ℂ => (q.1.1, q.2)) (by fun_prop)) (c' - c) c) hc'
  have h1 := PointCondition.dot_eq_of_sub_const (h := h) (J := J 0) (a := 0)
    (h' := ((h.comap hfst).shift hβ (c' - c)).onFibre (corners (true, true))) o₀ rfl
    (fun x => congrArg (h.toFun x - ·) (by simp [bend_corners, fibreInclusion])) R c
  have h2 := PointCondition.dot_eq_of_sub_const (h := h) (J := J 1) (a := c' - c)
    (h' := ((h.comap hfst).shift hβ (c' - c)).onFibre (corners (true, false))) o₁ rfl
    (fun x => congrArg (h.toFun x - ·) (by simp [bend_corners, fibreInclusion])) R c
  rw [add_zero] at h1
  rw [add_sub_cancel] at h2
  rwa [h1, h2] at key

end Motion

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

/-- Formal sums are the direct sum of those of the generators of one degree. -/
theorem isInternal_supported {α R ι : Type*} [Ring R] [DecidableEq ι] (deg : α → ι) :
    DirectSum.IsInternal fun k => Finsupp.supported R R {x | deg x = k} := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun k => (Finsupp.disjoint_supported_supported disjoint_compl_right).mono_right
    (iSup₂_le fun j hj => Finsupp.supported_mono fun x hx h => hj (hx.symm.trans h)), ?_⟩
  rw [← Finsupp.supported_iUnion, eq_univ_of_forall fun x => mem_iUnion.2 ⟨deg x, rfl⟩,
    Finsupp.supported_univ]

/-- Numbers between generators whose degrees differ by `r` move the degree by `r`. -/
theorem countMap_mem_supported {A R : Type*} [CommRing R] [Finite A] {c : A → A → R} {deg : A → ℤ}
    {r : ℤ} (hc : ∀ x y, c x y ≠ 0 → deg x - deg y = r) {k : ℤ} {z : A →₀ R}
    (hz : z ∈ Finsupp.supported R R {x | deg x = k}) :
    countMap c z ∈ Finsupp.supported R R {x | deg x = k + r} := by
  classical
  have := Fintype.ofFinite A
  rw [countMap_eq_matrixMap]
  refine map_supported_le (S := {x | deg x = k}) (fun y hy x hx => ?_) ⟨z, hz, rfl⟩
  exact eq_add_of_sub_eq' (hy ▸ hc x y hx)

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d n m : ℕ} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {ι : M → E} {L₀ L₁ : Set E}
  {a₀ a₁ : E → ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ}

/-- **Cohomology with dots exists** for every regular pair of products of spheres. -/
theorem IsSpherePair.exists_hasDots (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg)
    (H : Fin m → PointCondition d M) (hH : ∀ k, IsClosed {p : M × ℂ | p.1 ∈ (H k).fibre p.2})
    (F : Type) [Field F] : ∃ V, HasDots F J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg H V := by
  obtain rfl := h.dim_eq
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hι := h.isKahlerEmbedding
  have : T2Space M := hι.1.isEmbedding.t2Space
  have h₀ := h.isGradedLagrangian_fst
  have h₁ := h.isGradedLagrangian_snd
  have hc₀ := isCompact_of_isSpherePower h.isSpherePower_fst
  have hc₁ := isCompact_of_isSpherePower h.isSpherePower_snd
  obtain ⟨K, hK, hJ⟩ := h.isTamedStructure
  have hind := h.hasIndices
  obtain ⟨o⟩ := (h.sameSignedCohomology_self F).nonempty_fst
  -- the constant motion
  obtain ⟨k, hk, hkL⟩ := isExactSubset_preimage hι h₁ hc₁.isClosed
  have hF : IsExactMotion (d := 2 * n) ι (fun _ => id) (fun _ => id) (ι ⁻¹' L₁) :=
    ⟨contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => k,
      hk.comp contMDiff_snd, fun _ _ => hkL⟩
  obtain ⟨J', hJ', h0, h1⟩ := exists_isTamedFamily hι hJ hJ
  have hst := isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 h.inf_eq_bot
  have hν := isPhasedPair_pullbackVolume hι h.isVolumeFormOn h₀.2.2.2.2 h₁.2.2.2.2
  have hg : IsGradedMotion (pullbackVolume hι η) (fun _ => id) (ι ⁻¹' L₀) (ι ⁻¹' L₁) (a₀ ∘ ι)
      fun _ => a₁ ∘ ι := ⟨fun r _ => by rwa [image_id], hν.continuousOn_snd.comp
        continuousOn_snd fun q hq => hq.2⟩
  have hdeg : HasDegrees (d := 2 * n) (ι ⁻¹' L₀) (ι ⁻¹' L₁) (a₀ ∘ ι) (a₁ ∘ ι) deg := fun x hx =>
    exists_isEndBasis_of_hasMaslovDegree hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hx
      (h.hasMaslovDegree x hx.1 hx.2)
  obtain ⟨_, hf₀⟩ := simplyConnected_preimage_of_isSpherePower hι.1.isEmbedding h₀.1
    h.isSpherePower_fst
  obtain ⟨_, hf₁⟩ := simplyConnected_preimage_of_isSpherePower hι.1.isEmbedding h₁.1
    h.isSpherePower_snd
  obtain ⟨f, hf, hfX⟩ := hF.exists_dottedMap hι hK hJ' h0 h1 (image_id _) (image_id _) hst hst
    ((hι.1.isEmbedding.isInducing.isCompact_preimage_iff h₀.1).2 hc₀)
    ((hι.1.isEmbedding.isInducing.isCompact_preimage_iff h₁.1).2 hc₁)
    (isExactSubset_preimage hι h₀ hc₀.isClosed) hg hdeg hdeg h.isRegularFor h.isRegularFor hf₀ hf₁ F
  -- one value for every dot
  choose c hc using fun k => (hfX (H k) (hH k)).exists
  have hfin : (ι ⁻¹' (L₀ ∩ L₁)).Finite :=
    (finite_inter_of_transverse h₀.2.1 h₁.2.1 hc₀ hc₁ h.inf_eq_bot).preimage
      hι.1.isEmbedding.injective.injOn
  have : Finite ↥(ι ⁻¹' L₀ ∩ ι ⁻¹' L₁) := hfin.to_subtype
  let X (p : ℕ) : Module.End F (↥(ι ⁻¹' L₀ ∩ ι ⁻¹' L₁) →₀ F) :=
    if hp : p < m then (H ⟨p, hp⟩).dot F o J (c ⟨p, hp⟩) else 0
  have hX : ∀ k : Fin m, X k = (H k).dot F o J (c k) := fun k => dif_pos k.2
  have hX0 : ∀ p ≥ m, X p = 0 := fun p hp => dif_neg (not_lt.2 hp)
  obtain ⟨V, q, hq, hqX⟩ : ∃ (V : DottedSpace F) (q : (↥(ι ⁻¹' L₀ ∩ ι ⁻¹' L₁) →₀ F) →ₗ[F] _),
      V.IsClassMap (fun k => Finsupp.supported F F {x : ↥(ι ⁻¹' L₀ ∩ ι ⁻¹' L₁) | deg x = k})
        (signedDifferential F o J) q ∧ ∀ p, V.IsDot (signedDifferential F o J) q p (X p) := by
    refine DottedSpace.exists_isClassMap (isInternal_supported _) (fun k z hz => ?_) (fun p => ?_)
      fun p k z hz => ?_
    · refine countMap_mem_supported (fun x y hxy => by_contra fun hne => hxy ?_) hz
      rw [signedCount_eq_zero, Int.cast_zero]
      rw [hind.rigidStrips_eq h.isAlmostComplexPath x.2 y.2]
      exact eq_empty_of_forall_notMem fun O hO => hne hO.1
    · by_cases hp : p < m
      · obtain ⟨c', hc'⟩ := (hc ⟨p, hp⟩).exists
        exact (hX ⟨p, hp⟩).symm ▸ (hc' o o).1
      · rw [hX0 p (not_lt.1 hp), LinearMap.zero_comp, LinearMap.comp_zero]
    · by_cases hp : p < m
      · rw [hX ⟨p, hp⟩]
        refine countMap_mem_supported (fun x y hxy => by_contra fun hne => hxy ?_) hz
        rw [← Int.cast_zero]
        refine congrArg Int.cast (finsum_eq_zero_of_forall_eq_zero fun φ =>
          finsum_mem_eq_zero_of_forall_eq_zero fun u hu => by_contra fun h0 =>
            hne (hind.deg_sub_deg_of_dotSign_ne_zero hu h0))
      · rw [hX0 p (not_lt.1 hp)]
        exact Submodule.zero_mem _
  refine ⟨V, ⟨o⟩, fun o' => ?_, fun p hp => LinearMap.ext fun v => ?_⟩
  · obtain ⟨q', hq', -, hX'⟩ := hq.exists_of_embeds (hf o o') (hf o' o)
    refine ⟨q', hq', fun k => (hc k).mono fun c' hc' => ?_⟩
    exact hX' k _ _ (hX k ▸ hqX k) (hc' o o').2.1 (hc' o o').2.2
  · obtain ⟨z, hz, rfl⟩ := hq.exists_cycle v
    have h1 := (hqX p z hz).2
    rw [hX0 p hp, LinearMap.zero_apply, map_zero] at h1
    exact h1.symm

/-- **The cohomology with the dots of a mark** exists, for marks with values in the tuples of
singular matrices. -/
theorem IsSpherePair.exists_hasDots_marked (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg)
    {v : M → Fin m → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ k i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x k i j)
    (hS : ∀ x k, v x k ∈ singularMatrices) (F : Type) [Field F] :
    ∃ V, MarkedPair.HasDots ⟨d, M, J, ι ⁻¹' L₀, ι ⁻¹' L₁, deg, v⟩ F V :=
  let ⟨V, hV⟩ := h.exists_hasDots (fun k => lineCondition (fun x => v x k) (hv k))
    (fun k => isClosed_graph_lineCondition (hv k) fun x => hS x k) F
  ⟨V, hv, hV⟩

end SeidelSmith
