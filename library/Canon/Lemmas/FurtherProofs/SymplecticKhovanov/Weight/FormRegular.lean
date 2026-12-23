/-
Generic paths compatible with a form have regular discs.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Target
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.EndBasis
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FormSpan
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fredholm

/-!
# Regular discs for a form

Let a smooth form tame multiplication by `i` on a closed submanifold of a vector space, and let the
tangent vectors of two transverse closed submanifolds be isotropic for it.  Change a compatible path
of almost complex structures inside an open set that contains the common points, and only at the
times in an open set.  For a generic change all discs that are not constant are regular.

## Main definitions and results

* `SeidelSmith.timedPaths Ω U T J₀`: the paths.
* `SeidelSmith.IsSmoothForm.exists_isGδ_dense_isRegularDisc`: generic paths.
-/

open Set Function Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.GLUB (flatPath flatDeriv)
open FloerAnalysis.Orientation (IsTamedPath IsTamingForm)
open FloerAnalysis.PathSpace (smoothPaths)
open FloerAnalysis.TR (IsRegularDisc)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The smooth paths of complex structures compatible with `Ω` that are `J₀` outside `U` and at the
times outside `T`. -/
def timedPaths (Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (U : Set X) (T : Set ℝ)
    (J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :=
  smoothPaths (Fin d → ℂ) fun s x =>
    {L | (IsCompatible (Ω x) L ∧ (x ∉ U → L = flatPath J₀ s x)) ∧ (s ∉ T → L = flatPath J₀ s x)}

variable {Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} {U : Set X} {T : Set ℝ}
  {J₀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

theorem mem_timedPaths_iff : J ∈ timedPaths Ω U T J₀ ↔ J ∈ compatiblePaths Ω U J₀ ∧
    ∀ s ∈ Icc (0 : ℝ) 1, s ∉ T → ∀ x, flatPath J s x = flatPath J₀ s x :=
  ⟨fun h => ⟨⟨h.1, fun s hs x => (h.2 s hs x).1⟩, fun s hs hT x => (h.2 s hs x).2 hT⟩,
    fun h => ⟨h.1.1, fun s hs x => ⟨h.1.2 s hs x, fun hT => h.2 s hs hT x⟩⟩⟩

/-- The directions that vanish at the times outside `T`. -/
abbrev TimedDirection (Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (U : Set X) (T : Set ℝ) :
    Type _ :=
  {Y : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X //
    IsFormDirection Ω U Y ∧ ∀ s ∉ T, ∀ x, flatPath Y s x = 0}

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The conjugates of a path by the exponentials of directions. -/
theorem expConjugate_mem_timedPaths (hJ : J ∈ timedPaths Ω U T J₀) {m : ℕ}
    (Y : Fin m → TimedDirection Ω U T) (a : EuclideanSpace ℝ (Fin m)) :
    expConjugate J (fun i => (Y i).1) a ∈ timedPaths Ω U T J₀ := by
  obtain ⟨h1, h2⟩ := mem_timedPaths_iff.1 hJ
  refine mem_timedPaths_iff.2 ⟨expConjugate_mem h1 (fun i => (Y i).2.1) a, fun s hs hT x => ?_⟩
  have h0 : combination (fun i => (Y i).1) a s x = 0 := by
    simp [combination, (Y _).2.2 s hT x]
  rw [← h2 s hs hT, flatPath_expConjugate, h0, neg_zero, NormedSpace.exp_zero]
  rfl

/-- The paths are a stock. -/
theorem IsSmoothForm.isPathStock_timedPaths (hΩ : IsSmoothForm Ω) (hi : ∀ x, IsTamingForm (Ω x))
    (hα : ∀ x ∈ Tα, ∀ v ∈ tangentVectors Tα x, ∀ w ∈ tangentVectors Tα x, Ω x v w = 0)
    (hβ : ∀ x ∈ Tβ, ∀ v ∈ tangentVectors Tβ x, ∀ w ∈ tangentVectors Tβ x, Ω x v w = 0) :
    IsPathStock Tα Tβ (timedPaths Ω U T J₀)
      fun Y : TimedDirection Ω U T => commutatorPath Y.1 where
  isTamedPath J hJ := (hΩ.isPathStock hi hα hβ).isTamedPath J (mem_timedPaths_iff.1 hJ).1
  exists_family J {_} Y := by
    have h := isFamilyThrough_expConjugate ⟨J.1, (mem_timedPaths_iff.1 J.2).1⟩
      fun i => (Y i).2.1
    have h0 := congrArg Subtype.val h.apply_zero
    have hc := continuous_subtype_val.continuousAt.comp h.continuousAt
    exact ⟨univ, fun a => ⟨_, expConjugate_mem_timedPaths J.2 Y a⟩, isOpen_univ, mem_univ _,
      Subtype.ext h0, Topology.IsInducing.subtypeVal.continuousAt_iff.2 hc, h.contDiffOn,
      h.hasDerivAt⟩

/-- The paths are a Baire space. -/
theorem baireSpace_timedPaths [LindelofSpace X] : BaireSpace (timedPaths Ω U T J₀) := by
  refine PathSpace.baireSpace_smoothPaths_of_lindelof fun s _ x => ?_
  have hc : ∀ v, Continuous fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v := fun v => by fun_prop
  have h1 : IsClosed {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | ∀ v, L (L v) = -v} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | ∀ v w, Ω x (L v) (L w) = Ω x v w} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | ∀ v, 0 ≤ Ω x v (L v)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)
  have h4 (P : Prop) : IsClosed {L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | P → L = flatPath J₀ s x} := by
    by_cases hP : P <;> simp [hP]
  convert (((h1.inter h2).inter h3).inter (h4 (x ∉ U))).inter (h4 (s ∉ T)) using 1
  ext L
  exact ⟨fun h => ⟨⟨⟨⟨h.1.1.sq, h.1.1.form_map⟩, h.1.1.nonneg⟩, h.1.2⟩, h.2⟩,
    fun h => ⟨⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩, h.1.2⟩, h.2⟩⟩

/-- **Values of the commutators.**  At an interior time the commutators of a compatible path with
cut off antisymmetric endomorphisms send a non-zero vector to every vector. -/
theorem IsSmoothForm.exists_velocity_eq_timed [T2Space X] (hΩ : IsSmoothForm Ω) (hU : IsOpen U)
    (hT : IsOpen T) (hJ : J ∈ timedPaths Ω U T J₀) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hsT : s ∈ T)
    {x₀ : X} (hx₀ : x₀ ∈ U) {e : Fin d → ℂ} (he : e ≠ 0) (w : Fin d → ℂ) :
    ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ q in 𝓝 (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀), ContinuousAt (coefficients Z₀ x₀) q) ∧
      flatPath Z₀ s x₀ e = w ∧ ∃ r > 0,
      ∀ f : ContDiffBump (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀), f.rOut ≤ r →
        ∃ Y : TimedDirection Ω U T, IsCutOffOf x₀ f Z₀ (commutatorPath Y.1 J) := by
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hc
  have hJ' := (mem_timedPaths_iff.1 hJ).1
  obtain ⟨g, hg, hgY⟩ := exists_unit_of_mem_source Ω (mem_chart_source (Fin d → ℂ) x₀)
  have hpos : 0 < formInChart Ω x₀ (c x₀) (g.1 e) (coefficients J x₀ (s, c x₀) (g.1 e)) := by
    rw [← hgY, ← hg]
    exact (hJ'.2 s (Ioo_subset_Icc_self hs) x₀).1.pos (hΩ.skew x₀) (hΩ.nondegenerate x₀) he
  obtain ⟨a, b, hab⟩ := exists_commutator_eq (β := formInChart Ω x₀ (c x₀))
    (fun v v' => hΩ.skew _ _ _) hpos (g.1 w)
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ c.target) := isOpen_Ioo.prod (isOpen_extChartAt_target x₀)
  have hmem : (s, c x₀) ∈ Ioo (0 : ℝ) 1 ×ˢ c.target := ⟨hs, mem_extChartAt_target x₀⟩
  refine ⟨commutatorPath (chartField x₀ (symmetricField Ω x₀ a b)) J, ?_, injective_unit g ?_, ?_⟩
  · filter_upwards [hO.mem_nhds hmem] with q hq
    refine ContinuousAt.congr (f := fun q =>
      (symmetricField Ω x₀ a b q).comp (coefficients J x₀ q) -
        (coefficients J x₀ q).comp (symmetricField Ω x₀ a b q)) ?_ ?_
    · have h1 := ((hΩ.contDiffOn_symmetricField a b).continuousOn (x := q)
        ⟨mem_univ _, hq.2⟩).continuousAt
          ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds ⟨mem_univ _, hq.2⟩)
      have h2 := ((hJ'.1 x₀).continuousOn (x := q) ⟨Ioo_subset_Icc_self hq.1, hq.2⟩).continuousAt
        (Filter.mem_of_superset (hO.mem_nhds hq) (prod_mono Ioo_subset_Icc_self Subset.rfl))
      exact (h1.clm_comp h2).sub (h2.clm_comp h1)
    · filter_upwards [hO.mem_nhds hq] with q' hq'
      rw [coefficients_commutatorPath _ _ x₀ hq'.2, coefficients_chartField_self hq'.2]
  · rw [hgY, coefficients_commutatorPath _ _ x₀ hmem.2, coefficients_chartField_self hmem.2]
    exact hab
  · have hn : T ×ˢ (c.target ∩ c.symm ⁻¹' U) ∈ 𝓝 (s, c x₀) := by
      refine prod_mem_nhds (hT.mem_nhds hsT) (Filter.inter_mem (extChartAt_target_mem_nhds x₀)
        ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds ?_))
      rw [extChartAt_to_inv]
      exact hU.mem_nhds hx₀
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hn
    refine ⟨r, hr, fun f hf => ⟨⟨_, hΩ.isFormDirection (U := U) f (((closedBall_subset_closedBall
      hf).trans hsub).trans (prod_mono (subset_univ _) Subset.rfl)) a b, fun s' hs' x => ?_⟩,
      isCutOffOf_commutatorPath J x₀ f _⟩⟩
    refine flatPath_chartField_eq_zero fun _ => ?_
    have h0 : f (s', c x) = 0 := image_eq_zero_of_notMem_tsupport (f.tsupport_eq ▸ fun h =>
      hs' (hsub (closedBall_subset_closedBall hf h)).1)
    rw [h0]
    exact zero_smul ℝ (symmetricField Ω x₀ a b _)

/-- **Spanning directions.**  When `U` contains the common points of the two subsets, the directions
of a path complete the range of the linearised equation at every non-constant disc. -/
theorem IsSmoothForm.hasSpanningDirections_timed [T2Space X] (hΩ : IsSmoothForm Ω)
    (hTT : IsStraightPair (d := d) Tα Tβ) (hU : IsOpen U) (hTU : Tα ∩ Tβ ⊆ U) (hT : IsOpen T)
    (hT' : (T ∩ Ioo (0 : ℝ) 1).Nonempty) (hJ : J ∈ timedPaths Ω U T J₀) (hJt : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J x y u)
    (hne : ∃ z z', u z ≠ u z') :
    HasSpanningDirections p Tα Tβ (fun Y : TimedDirection Ω U T => commutatorPath Y.1) J x y
      u := by
  have hs : IsOpenStripSolution J (stripForm u) x y :=
    IsOpenStripSolution.of_isHolomorphicDisk hJt.1 hu.isWhitneyDisk hu.isHolomorphicDisk
  have hnc : ∃ q ∈ openStrip, stripForm u q ≠ x := by
    refine IsOpenStripSolution.exists_ne_of_nonconstant ?_
    obtain ⟨z, z', h⟩ := hne
    by_cases hz : u z = x
    · exact ⟨z', fun h' => h (hz.trans h'.symm)⟩
    · exact ⟨z, hz⟩
  have hopen : IsOpen (openStrip ∩ stripForm u ⁻¹' U ∩ Prod.fst ⁻¹' T) :=
    (hs.smooth.continuousOn.isOpen_inter_preimage isOpen_openStrip hU).inter
      (hT.preimage continuous_fst)
  have hsub : openStrip ∩ stripForm u ⁻¹' U ∩ Prod.fst ⁻¹' T ⊆ openStrip := fun q hq => hq.1.1
  have hoff : (openStrip ∩ stripForm u ⁻¹' U ∩ Prod.fst ⁻¹' T).Nonempty := by
    obtain ⟨t, htT, ht⟩ := hT'
    obtain ⟨R, hR⟩ := hs.bot U (hU.mem_nhds (hTU hu.left_mem))
    exact ⟨(t, -R), ⟨⟨ht, mem_univ _⟩, hR _ ⟨ht, mem_univ _⟩ (by simp)⟩, htT⟩
  obtain ⟨U', hU'W, hU'o, hU'ne, hinj⟩ := hs.exists_isOpen_injective hnc hopen hsub hoff
  exact hTT.hasSpanningDirections hJt hfred hp hp' hu hU'o hU'ne (hU'W.trans hsub)
    (fun z hz => (hinj z hz).2) fun z hz w =>
      hΩ.exists_velocity_eq_timed hU hT hJ (hU'W hz).1.1.1 (hU'W hz).2 (hU'W hz).1.2 (hinj z hz).1 w

/-- **Generic regularity.**  For a generic compatible path that agrees with a given one outside an
open set containing the common points, and outside an open set of times, the discs that are not
constant are regular. -/
theorem IsSmoothForm.exists_isGδ_dense_isRegularDisc (hΩ : IsSmoothForm Ω)
    (hi : ∀ x, IsTamingForm (Ω x))
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X)) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hTT : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hfin : (Tα ∩ Tβ).Finite)
    (hα' : ∀ x ∈ Tα, ∀ v ∈ tangentVectors Tα x, ∀ w ∈ tangentVectors Tα x, Ω x v w = 0)
    (hβ' : ∀ x ∈ Tβ, ∀ v ∈ tangentVectors Tβ x, ∀ w ∈ tangentVectors Tβ x, Ω x v w = 0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : X → W}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) (hec : Topology.IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x)) (hU : IsOpen U)
    (hTU : Tα ∩ Tβ ⊆ U) (hT : IsOpen T) (hT' : (T ∩ Ioo (0 : ℝ) 1).Nonempty) :
    ∃ G : Set (timedPaths Ω U T J₀), IsGδ G ∧ Dense G ∧ ∀ J ∈ G, IsTamedPath Tα Tβ J.1 ∧
      ∀ x y u, IsDiscBetween Tα Tβ J.1 x y u → (∃ z z', u z ≠ u z') →
        IsRegularDisc p J.1 Tα Tβ x y u := by
  have : T2Space X := hec.isEmbedding.t2Space
  have : SecondCountableTopology X := hec.isEmbedding.secondCountableTopology
  have S := hΩ.isPathStock_timedPaths (U := U) (T := T) (J₀ := J₀) hi hα' hβ'
  have hfred : ∀ J ∈ timedPaths Ω U T J₀, HasFredholmDiscs p Tα Tβ J := fun J hJ =>
    hTT.hasFredholmDiscs (S.isTamedPath J hJ) hp hp' hI
      fun z hz => hTT.exists_isEndBasis (S.isTamedPath J hJ) hz
  let e' : W ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) := toEuclidean
  have T' := hTT.isStripTarget (e := e' ∘ e) hα hβ hfin (e'.contDiff.contMDiff.comp he)
    (e'.toHomeomorph.isClosedEmbedding.comp hec) fun x => by
      rw [mfderiv_comp x (e'.differentiable _).mdifferentiableAt
        ((he x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, e'.fderiv]
      exact e'.injective.comp (hinj x)
  have := baireSpace_timedPaths (Ω := Ω) (U := U) (T := T) (J₀ := J₀)
  have : FirstCountableTopology (timedPaths Ω U T J₀) := firstCountableTopology_smoothPaths
  obtain ⟨G, hGδ, hGd, hG⟩ := S.exists_isGδ_dense hTT hfred hp hp' T'
    fun J hJ x y u hu hne => hΩ.hasSpanningDirections_timed hTT hU hTU hT hT' hJ
      (S.isTamedPath J hJ) (hfred J hJ) hp hp' hu hne
  exact ⟨G, hGδ, hGd, fun J hJ => ⟨S.isTamedPath _ J.2, hG J hJ⟩⟩

end SeidelSmith
