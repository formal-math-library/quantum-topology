/-
Floer cohomology embeds along a motion.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.SquareZero
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Blocks
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Confined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Graded
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.GradedInjection
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductStructure
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Regular
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Subsets
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedPath

/-!
# Floer cohomology along a motion

The square of the differential of the suspension is zero.  So the Floer cohomologies at the two ends
of an exact motion embed in each other, and they are isomorphic.

## Main definitions

* `SeidelSmith.IsComparison J F L₀ L₁ deg A`: the path `A` of structures on the suspension compares
  the two ends of the motion.

## Main results

* `SeidelSmith.IsConfinedMotion.exists_isComparison`: such paths exist.
* `SeidelSmith.IsExactMotion.exists_isComparison`: they exist for compact subsets.
* `SeidelSmith.IsExactMotion.exists_injective`: the cohomology at the start embeds in that at the
  end.
* `SeidelSmith.IsExactMotion.nonempty_linearEquiv`: the two are isomorphic.
-/

open Set HeegaardFloer EmbeddedKahler Function
open FloerAnalysis.Orientation (IsTamedPath)
open SeidelSmith.StripIndex (IsEndBasis degree)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {F F' : ℝ → M → M} {L₀ L₁ K W W' : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- The common points of two graded subsets have the degrees `deg`. -/
def HasDegrees (Tα Tβ : Set M) (gα gβ : M → ℝ) (deg : M → ℤ) : Prop :=
  ∀ x ∈ Tα ∩ Tβ, ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
    IsEndBasis Tα Tβ x B θ ∧ degree gα gβ θ x = deg x

/-- The Liouville form restricts to the subset `L` as a differential. -/
def IsExactSubset (ι : M → E) (L : Set M) : Prop :=
  ∃ k : M → ℝ, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ k ∧ ∀ m ∈ L, ∀ v ∈ tangentVectors (d := d) L m,
    liouvilleForm (ι m) (differentialAt (d := d) ι m v) = derivAt k m v

/-- A tamed structure is a tamed path for two subsets on which the Kähler form vanishes. -/
theorem IsTamedStructure.isTamedPath (hι : IsKahlerEmbedding (d := d) ι)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsTamedStructure ι K J)
    (h₀ : ∀ m ∈ L₀, ∀ v ∈ tangentVectors (d := d) L₀ m, ∀ w ∈ tangentVectors (d := d) L₀ m,
      inducedForm ι m v w = 0)
    (h₁ : ∀ m ∈ L₁, ∀ v ∈ tangentVectors (d := d) L₁ m, ∀ w ∈ tangentVectors (d := d) L₁ m,
      inducedForm ι m v w = 0) : IsTamedPath (d := d) L₀ L₁ J :=
  ⟨hJ.isAlmostComplexPath, fun x => ⟨kahlerForm ι x, isTamingForm_kahlerForm hι x,
    fun s hs v hv => hJ.pos s hs x v hv, fun hx v hv w hw => h₀ x hx v hv w hw,
    fun hx v hv w hw => h₁ x hx v hv w hw⟩⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The Liouville form restricts as a differential to the members of an exact motion. -/
theorem IsExactMotion.isExactSubset (hF : IsExactMotion (d := d) ι F F' L₁)
    (hι : IsKahlerEmbedding (d := d) ι) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsExactSubset (d := d) ι (F r '' L₁) := by
  obtain ⟨k, hk, hkF⟩ := hF.exact
  have hFs : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (F r) :=
    hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hFs' : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (F' r) :=
    hF.contMDiff_inv.comp (contMDiff_const.prodMk contMDiff_id)
  have hks : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ (k r) :=
    hk.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun m => k r (F' r m), hks.comp hFs', ?_⟩
  rintro x hx v hv
  have h1 : ∀ z ∈ F r '' L₁, F' r z ∈ L₁ := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [hF.leftInverse r z]
  have h2 := hkF r hr _ (h1 x hx) _ (mfderiv_mem_tangentVectors hFs' h1 hv)
  refine ((congrArg₂ liouvilleForm ?_ ?_).trans h2).trans
    (mfderiv_comp_apply (f := k r) hks hFs' x v).symm
  · rw [hF.rightInverse r x]
  · refine Eq.trans ?_
      (mfderiv_comp_apply (f := fun x => ι (F r x)) (hι.1.contMDiff.comp hFs) hFs' x v)
    simp only [hF.rightInverse r _]
    rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The Kähler form vanishes on exact subsets. -/
theorem IsExactSubset.inducedForm_eq_zero (hL : IsExactSubset (d := d) ι L₀)
    (hι : IsKahlerEmbedding (d := d) ι) (h₀ : FloerAnalysis.GLUB.IsFlattened (d := d) L₀) :
    ∀ m ∈ L₀, ∀ v ∈ tangentVectors (d := d) L₀ m, ∀ w ∈ tangentVectors (d := d) L₀ m,
      inducedForm ι m v w = 0 :=
  let ⟨_, hk, hkL⟩ := hL
  fun _ hm _ hv _ hw => symplecticForm_eq_zero_of_isFlattened h₀ hι.1.contMDiff hk hkL hm hv hw

/-- The structures of a tamed family are tamed paths for the members of an exact motion. -/
theorem IsTamedFamily.isTamedPath (hJ : IsTamedFamily ι K J) (hF : IsExactMotion (d := d) ι F F' L₁)
    (hι : IsKahlerEmbedding (d := d) ι) (hex : IsExactSubset (d := d) ι L₀) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hs : IsStraightPair (d := d) L₀ (F r '' L₁)) :
    IsTamedPath (d := d) L₀ (F r '' L₁) (J r) :=
  (hJ.isTamedStructure r).isTamedPath hι (hex.inducedForm_eq_zero hι hs.flattened_fst)
    ((hF.isExactSubset hι hr).inducedForm_eq_zero hι hs.flattened_snd)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The degrees of the corners of the suspension. -/
theorem hasDegrees_suspension {g₀ : M → ℝ} {g : ℝ → M → ℝ}
    {deg : ℝ → M → ℤ} {gα gβ : M × PlanePair → ℝ}
    (h : ∀ (b : Bool × Bool), ∀ x ∈ L₀ ∩ F (bend (corners b)) '' L₁,
        ∀ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
          IsEndBasis L₀ (F (bend (corners b)) '' L₁) x B θ →
          ∃ (B' : (Fin (d + (1 + 1)) → ℂ) →L[ℝ] (Fin (d + (1 + 1)) → ℂ))
            (θ' : Fin (d + (1 + 1)) → ℝ),
            IsEndBasis (restingSet L₀) (movingSet F L₁) (x, corners b) B' θ' ∧
            degree gα gβ θ' (x, corners b) = degree g₀ (g (bend (corners b))) θ x +
              (if b.1 then 0 else 1) + (if b.2 then 0 else 1))
    (hd₀ : HasDegrees (d := d) L₀ (F 0 '' L₁) g₀ (g 0) (deg 0))
    (hd₁ : HasDegrees (d := d) L₀ (F 1 '' L₁) g₀ (g 1) (deg 1)) :
    HasDegrees (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁) gα gβ (suspendedDegree deg) := by
  intro p hp
  rw [restingSet_inter_movingSet] at hp
  obtain ⟨b, hb, hx⟩ := hp
  obtain ⟨x, ζ⟩ := p
  obtain rfl : ζ = corners b := hb
  obtain ⟨B, θ, hB, hdeg⟩ : ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      IsEndBasis L₀ (F (bend (corners b)) '' L₁) x B θ ∧
        degree g₀ (g (bend (corners b))) θ x = deg (bend (corners b)) x := by
    rw [bend_corners] at hx ⊢
    split_ifs at hx ⊢
    · exact hd₁ x hx
    · exact hd₀ x hx
  obtain ⟨B', θ', hB', hdeg'⟩ := h b x hx B θ hB
  refine ⟨B', θ', hB', ?_⟩
  rw [hdeg', hdeg, suspendedDegree_corners]
  push_cast
  rfl

/-- The path `A` of structures compares the pairs at the times zero and one of a motion: the discs
between the subsets of the suspension and those of the two pairs are cut out, with the indices that
the degrees give, and the discs in the suspension are confined. -/
structure IsComparison (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (F : ℝ → M → M) (L₀ L₁ : Set M)
    (deg : ℝ → M → ℤ) (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)) :
    Prop where
  exists_isSuspension : ∃ O, IsSuspension J O A ∧ ∀ p ∈ O, p.2 ∉ restRegion
  isTamedPath : IsTamedPath (restingSet L₀) (movingSet F L₁) A
  exists_hasDegrees : ∃ gα gβ : M × PlanePair → ℝ,
    HasDegrees (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁) gα gβ (suspendedDegree deg)
  hasIndices : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg)
  exists_isConfinedPair : ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
    (_ : FiniteDimensional ℝ W) (e : M × PlanePair → W) (θ : W → W →L[ℝ] ℝ) (kα kβ : W → ℝ)
    (K : Set (M × PlanePair)), IsConfinedPair (restingSet L₀) (movingSet F L₁) A e θ kα kβ K
  hasIndices_start : HasIndices (J 0) L₀ (F 0 '' L₁) (deg 0)
  hasIndices_end : HasIndices (J 1) L₀ (F 1 '' L₁) (deg 1)
  degree_lt : ∀ x y u, IsDiscBetween L₀ (F 0 '' L₁) (J 0) x y u → (∃ z z', u z ≠ u z') →
    deg 0 y < deg 0 x

variable {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ : M → ℝ} {g : ℝ → M → ℝ} {deg : ℝ → M → ℤ}

/-- **The two pairs of a confined motion can be compared.** -/
theorem IsConfinedMotion.exists_isComparison [FiniteDimensional ℂ E]
    (hW : IsConfinedMotion J F L₀ L₁ W W') (hF : IsExactMotion (d := d) ι F F' L₁)
    (hι : IsKahlerEmbedding (d := d) ι) (hJ : IsTamedFamily ι K J)
    (hs₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁)) (hs₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁))
    (hex : IsExactSubset (d := d) ι L₀) (hg : IsGradedMotion ν F L₀ L₁ g₀ g)
    (hd₀ : HasDegrees (d := d) L₀ (F 0 '' L₁) g₀ (g 0) (deg 0))
    (hd₁ : HasDegrees (d := d) L₀ (F 1 '' L₁) g₀ (g 1) (deg 1))
    (hr₀ : IsRegularFor (J 0) L₀ (F 0 '' L₁)) (hr₁ : IsRegularFor (J 1) L₀ (F 1 '' L₁)) :
    ∃ A, IsComparison J F L₀ L₁ deg A := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hω := hex.inducedForm_eq_zero hι hs₀.flattened_fst
  obtain ⟨A, hA, hreg⟩ := exists_regular_suspension hι hF hJ hs₀ hs₁ hW hω hr₀ hr₁
  have hAt := hA.isTamedPath hι hF hJ hω hs₀.flattened_snd
  obtain ⟨ν', gα, gβ, hg', hdeg⟩ := hg.exists_isPhasedPair hF
  have hd := hasDegrees_suspension hdeg hd₀ hd₁
  have hI := isAlmostComplexPath_complexStructurePath hι
  have hJ₀ := hJ.isTamedPath hF hι hex h01 hs₀
  have hi₀ := hs₀.hasIndices hJ₀ hI (hg.isPhasedPair 0 h01) hd₀ hr₀
  have : T2Space M := hι.1.isEmbedding.t2Space
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact ⟨A, ⟨_, hA, fun p hp => hp.2⟩, hAt, ⟨gα, gβ, hd⟩,
    (isStraightPair_suspension hF hs₀ hs₁).hasIndices hAt
      (isAlmostComplexPath_complexStructurePath_suspension hι) hg' hd hreg,
    hA.exists_isConfinedPair hι hF hJ hW (fun p hp => interior_subset hp.1) hs₀ hs₁ hex, hi₀,
    hs₁.hasIndices (hJ.isTamedPath hF hι hex h11 hs₁) hI (hg.isPhasedPair 1 h11) hd₁ hr₁,
    fun _ _ _ hu hne => hs₀.degree_lt hJ₀ hp hp' (hi₀.hasRegularDiscs hI hs₀ hJ₀ hp hp') hu hne⟩

/-- **The two pairs of a motion of compact subsets can be compared.** -/
theorem IsExactMotion.exists_isComparison [FiniteDimensional ℂ E]
    (hF : IsExactMotion (d := d) ι F F' L₁) (hι : IsKahlerEmbedding (d := d) ι) (hK : IsCompact K)
    (hJ : IsTamedFamily ι K J) (hs₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁))
    (hs₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁)) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (hex : IsExactSubset (d := d) ι L₀) (hg : IsGradedMotion ν F L₀ L₁ g₀ g)
    (hd₀ : HasDegrees (d := d) L₀ (F 0 '' L₁) g₀ (g 0) (deg 0))
    (hd₁ : HasDegrees (d := d) L₀ (F 1 '' L₁) g₀ (g 1) (deg 1))
    (hr₀ : IsRegularFor (J 0) L₀ (F 0 '' L₁)) (hr₁ : IsRegularFor (J 1) L₀ (F 1 '' L₁)) :
    ∃ A, IsComparison J F L₀ L₁ deg A :=
  let ⟨_, _, hW⟩ := exists_isConfinedMotion hι hF hJ hK hc₀ hc₁
  hW.exists_isComparison hF hι hJ hs₀ hs₁ hex hg hd₀ hd₁ hr₀ hr₁

/-- **Cohomology embeds along a comparison**, as the square of the differential of the suspension is
zero. -/
theorem IsComparison.exists_injective {A} (hA : IsComparison J F L₀ L₁ deg A)
    (hι : IsKahlerEmbedding (d := d) ι) (k : ℤ) :
    ∃ f : DiscCohomology (J 0) L₀ (F 0 '' L₁) (deg 0) k →ₗ[ZMod 2]
      DiscCohomology (J 1) L₀ (F 1 '' L₁) (deg 1) k, Injective f := by
  have : T2Space M := hι.1.isEmbedding.t2Space
  obtain ⟨O, hO, hOr⟩ := hA.exists_isSuspension
  obtain ⟨W, _, _, _, e, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  exact exists_injective_of_suspension hO hOr hA.hasIndices hA.degree_lt hA.hasIndices_start
    hA.hasIndices_end hconf.finite_inter (hconf.discDifferential_comp_self hA.hasIndices
      (isAlmostComplexPath_complexStructurePath_suspension hι)) k

variable {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {T₀ T₁ : Set M} {deg₀ deg₁ : M → ℤ}

/-- **Cohomology embeds along a motion.** -/
theorem IsExactMotion.exists_injective [FiniteDimensional ℂ E]
    (hF : IsExactMotion (d := d) ι F F' L₁) (hι : IsKahlerEmbedding (d := d) ι) (hK : IsCompact K)
    (hJ : IsTamedFamily ι K J) (hJ₀ : J 0 = J₀) (hJ₁ : J 1 = J₁) (hT₀ : F 0 '' L₁ = T₀)
    (hT₁ : F 1 '' L₁ = T₁) (hs₀ : IsStraightPair (d := d) L₀ T₀)
    (hs₁ : IsStraightPair (d := d) L₀ T₁) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (hex : IsExactSubset (d := d) ι L₀)
    (hg : IsGradedMotion ν F L₀ L₁ g₀ g) (hd₀ : HasDegrees (d := d) L₀ T₀ g₀ (g 0) deg₀)
    (hd₁ : HasDegrees (d := d) L₀ T₁ g₀ (g 1) deg₁) (hr₀ : IsRegularFor J₀ L₀ T₀)
    (hr₁ : IsRegularFor J₁ L₀ T₁) (k : ℤ) :
    ∃ f : DiscCohomology J₀ L₀ T₀ deg₀ k →ₗ[ZMod 2] DiscCohomology J₁ L₀ T₁ deg₁ k,
      Injective f := by
  obtain ⟨deg, rfl, rfl⟩ : ∃ deg : ℝ → M → ℤ, deg 0 = deg₀ ∧ deg 1 = deg₁ :=
    ⟨fun r => if r = 0 then deg₀ else deg₁, if_pos rfl, if_neg one_ne_zero⟩
  subst hJ₀ hJ₁ hT₀ hT₁
  obtain ⟨A, hA⟩ := hF.exists_isComparison hι hK hJ hs₀ hs₁ hc₀ hc₁ hex hg hd₀ hd₁ hr₀ hr₁
  exact hA.exists_injective hι k

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The motion backwards. -/
theorem IsExactMotion.reverse (hF : IsExactMotion (d := d) ι F F' L₁) :
    IsExactMotion (d := d) ι (fun r => F (1 - r)) (fun r => F' (1 - r)) L₁ := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      fun q : ℝ × M => (1 - q.1, q.2) :=
    ((contDiff_const.sub contDiff_id : ContDiff ℝ ∞ fun r : ℝ => 1 - r).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd
  obtain ⟨k, hk, hkF⟩ := hF.exact
  exact ⟨hF.contMDiff.comp h, hF.contMDiff_inv.comp h, fun _ => hF.leftInverse _,
    fun _ => hF.rightInverse _, fun r => k (1 - r), hk.comp h,
    fun r hr => hkF _ ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩⟩

/-- The family backwards. -/
theorem IsTamedFamily.reverse (hJ : IsTamedFamily ι K J) :
    IsTamedFamily ι K fun r => J (1 - r) :=
  ⟨fun x₀ => (hJ.contDiffOn x₀).comp (f := fun q : ℝ × (ℝ × (Fin d → ℂ)) => (1 - q.1, q.2))
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hq => ⟨mem_univ _, hq.2⟩, fun _ => hJ.isTamedStructure _⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The gradings backwards. -/
theorem IsGradedMotion.reverse (hg : IsGradedMotion ν F L₀ L₁ g₀ g) :
    IsGradedMotion ν (fun r => F (1 - r)) L₀ L₁ g₀ fun r => g (1 - r) :=
  ⟨fun _ hr => hg.isPhasedPair _ ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩,
    hg.continuousOn.comp (f := fun q : ℝ × M => (1 - q.1, q.2)) (by fun_prop)
      fun _ hq => ⟨⟨sub_nonneg.2 hq.1.2, sub_le_self _ hq.1.1⟩, hq.2⟩⟩

/-- **Cohomology does not change along a motion.** -/
theorem IsExactMotion.nonempty_linearEquiv [FiniteDimensional ℂ E]
    (hF : IsExactMotion (d := d) ι F F' L₁) (hι : IsKahlerEmbedding (d := d) ι) (hK : IsCompact K)
    (hJ : IsTamedFamily ι K J) (hJ₀ : J 0 = J₀) (hJ₁ : J 1 = J₁) (hT₀ : F 0 '' L₁ = T₀)
    (hT₁ : F 1 '' L₁ = T₁) (hs₀ : IsStraightPair (d := d) L₀ T₀)
    (hs₁ : IsStraightPair (d := d) L₀ T₁) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (hex : IsExactSubset (d := d) ι L₀)
    (hg : IsGradedMotion ν F L₀ L₁ g₀ g) (hd₀ : HasDegrees (d := d) L₀ T₀ g₀ (g 0) deg₀)
    (hd₁ : HasDegrees (d := d) L₀ T₁ g₀ (g 1) deg₁) (hr₀ : IsRegularFor J₀ L₀ T₀)
    (hr₁ : IsRegularFor J₁ L₀ T₁) (k : ℤ) :
    Nonempty (DiscCohomology J₀ L₀ T₀ deg₀ k ≃ₗ[ZMod 2] DiscCohomology J₁ L₀ T₁ deg₁ k) := by
  obtain ⟨f, hf⟩ := hF.exists_injective hι hK hJ hJ₀ hJ₁ hT₀ hT₁ hs₀ hs₁ hc₀ hc₁ hex hg hd₀ hd₁ hr₀
    hr₁ k
  obtain ⟨f', hf'⟩ := hF.reverse.exists_injective hι hK hJ.reverse (J₀ := J₁) (J₁ := J₀) (T₀ := T₁)
    (T₁ := T₀) (by simpa using hJ₁) (by simpa using hJ₀) (by simpa using hT₁) (by simpa using hT₀)
    hs₁ hs₀ hc₀ hc₁ hex hg.reverse (by simpa using hd₁) (by simpa using hd₀) hr₁ hr₀ k
  exact nonempty_linearEquiv_of_injective hf hf'

end SeidelSmith
