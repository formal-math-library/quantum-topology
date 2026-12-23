/-
The space of holomorphic strips near a strip that is cut out transversally.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.DiscClasses
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularPathExists

/-!
# Spaces of holomorphic strips

Near a strip that is cut out transversally with index `n` the strips in its class form a manifold of
dimension `n`.  As translates of a strip are near it, a strip of index zero is constant.  For a
regular path the translates of a strip that is not constant are isolated among all strips exactly
when its index is one.

## Main results

* `SeidelSmith.IsStraightPair.exists_chart_moduliSpace`: the chart at a strip that is cut out.
* `SeidelSmith.IsStraightPair.eq_of_isCutOutWithIndex_zero`: strips of index zero are constant.
* `SeidelSmith.mem_rigidStrips_iff_isOpen`: the rigid strips are the strips that are isolated up to
  translation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis EmbeddedKahler
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace SeidelSmith

section Pair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {u : C(closedBall (0 : ℂ) 1, X)}

namespace IsStraightPair

variable (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
  (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)
include hT hJ hI hx hy hu

/-- At a disc that is cut out the discs between its ends have a chart. -/
theorem exists_chart_discs {n : ℕ} (h : IsCutOutWithIndex J φ u n) :
    ∃ (hd : IsDiscBetween Tα Tβ J x y u) (e : OpenPartialHomeomorph
      {v | IsDiscBetween Tα Tβ J x y v} (EuclideanSpace ℝ (Fin n))), ⟨u, hd⟩ ∈ e.source := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact ⟨((mem_moduliSpace_iff hJ.1 hx hy).1 hu).1, hT.exists_chart_of_regular hJ hp hp'
    (hT.hasFredholmDiscs hJ hp hp' hI fun z hz => hT.exists_isEndBasis hJ hz) ⟨u, _⟩
    (hT.isRegularOfIndex hJ hI hx hy hu hp hp' h)⟩

/-- **The discs in a class near a disc that is cut out** with index `n` form a manifold of dimension
`n`. -/
theorem exists_chart_moduliSpace {n : ℕ} (h : IsCutOutWithIndex J φ u n) :
    ∃ e : OpenPartialHomeomorph (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ)
      (EuclideanSpace ℝ (Fin n)), ⟨u, hu⟩ ∈ e.source := by
  obtain ⟨hd, e, he⟩ := hT.exists_chart_discs hJ hI hx hy hu h
  have hsub : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ ⊆ {v | IsDiscBetween Tα Tβ J x y v} :=
    fun v hv => ((mem_moduliSpace_iff hJ.1 hx hy).1 hv).1
  have hopen : Topology.IsOpenEmbedding (inclusion hsub) :=
    ⟨Topology.IsEmbedding.inclusion hsub, isOpen_iff_mem_nhds.2 fun v hv => by
      rw [range_inclusion] at hv ⊢
      obtain ⟨hv', hφ⟩ := (mem_moduliSpace_iff hJ.1 hx hy).1 hv
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hT.eventually_mk_eq hJ hv')]
        with w hw
      exact (mem_moduliSpace_iff hJ.1 hx hy).2 ⟨w.2, (hw _).trans hφ⟩⟩
  have : Nonempty (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) := ⟨⟨u, hu⟩⟩
  exact ⟨hopen.toOpenPartialHomeomorph.trans e, by simpa using he⟩

/-- **A disc that is cut out with index zero is constant**, as its translates are near it. -/
theorem eq_of_isCutOutWithIndex_zero (h : IsCutOutWithIndex J φ u 0) (z : closedBall (0 : ℂ) 1) :
    u z = x := by
  obtain ⟨hd, e, he⟩ := hT.exists_chart_discs hJ hI hx hy hu h
  by_contra hz
  exact not_isolated_of_comp_diskShift_mem (M := {v | IsDiscBetween Tα Tβ J x y v})
    (fun τ v hv => hv.translate hJ.1 τ) hd
    ⟨z, ⟨-Complex.I, by simp⟩, fun e => hz (e.trans (hd.isWhitneyDisk.1 _ rfl))⟩
    (TR.isolated_of_chart e he)

end IsStraightPair

omit [T2Space X] in
/-- The discs of all classes between two points. -/
theorem iUnion_moduliSpace (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) : ⋃ φ, moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ =
      {v | IsDiscBetween Tα Tβ J x y v} :=
  Set.ext fun _ => mem_iUnion.trans ⟨fun ⟨_, h⟩ => ((mem_moduliSpace_iff hJ hx hy).1 h).1,
    fun h => ⟨_, (mem_moduliSpace_iff hJ hx hy).2 ⟨h, rfl⟩⟩⟩

/-- Where the discs between two points are regular of index one, their translates are isolated. -/
theorem HasRegularDiscs.isOpen_setOf_isTranslate {p : ℝ≥0∞} [Fact (1 ≤ p)] {deg : X → ℤ}
    (hreg : HasRegularDiscs p Tα Tβ J deg) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) (hxy : deg x - deg y = 1)
    (v : {v | IsDiscBetween Tα Tβ J x y v}) :
    IsOpen {w : {v | IsDiscBetween Tα Tβ J x y v} |
      IsTranslate (v : C(closedBall (0 : ℂ) 1, X)) w} := by
  refine FloerAnalysis.isOpen_setOf_isTranslate (fun u => ?_) (fun u hu v huv => ?_)
    (fun u hu c c' hc hc' hcc => ?_) v
  · obtain ⟨n, hn, hdeg⟩ := hreg x y u.1 u.2
    obtain rfl : n = 1 := by omega
    obtain ⟨Φ, hΦ⟩ := hT.exists_chart_of_regular hJ hp hp' (hreg.hasFredholmDiscs hp hp') u hn
    exact ⟨Φ.trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hΦ⟩
  · obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq huv
    exact IsDiscBetween.translate hJ.1 hu τ
  · have e : ∀ {a : ℝ} (ha : |a| < 1),
        diskShift (-(2 / Real.pi) * Real.artanh a) = diskTranslation a ha := fun ha => by
      simp only [diskShift, shiftParam_artanh ha]
    rw [← e hc, ← e hc'] at hcc
    have h0 := eq_zero_of_comp_diskShift_eq
      (IsDiscBetween.exists_ne hu fun he => by simp [he] at hxy)
      (τ := -(2 / Real.pi) * Real.artanh c - -(2 / Real.pi) * Real.artanh c') (by
        rw [sub_eq_add_neg, diskShift_add, ← ContinuousMap.comp_assoc, hcc,
          ContinuousMap.comp_assoc, ← diskShift_add, add_neg_cancel, diskShift_zero,
          ContinuousMap.comp_id])
    rw [← shiftParam_artanh hc, ← shiftParam_artanh hc', sub_eq_zero.1 h0]

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The translates of a map that is not constant form a line. -/
theorem isEmbedding_translate (hu : ∃ z z', u z ≠ u z') :
    Topology.IsEmbedding fun τ : ℝ => translate τ u := by
  set M := {v : C(closedBall (0 : ℂ) 1, X) | ∃ z z', v z ≠ v z'}
  have hinv (τ : ℝ) (v) (hv : v ∈ M) : v.comp (diskShift τ) ∈ M := by
    obtain ⟨z, z', hz⟩ := hv
    refine ⟨diskShift (-τ) z, diskShift (-τ) z', fun h => hz ?_⟩
    have hz (z) : diskShift τ (diskShift (-τ) z) = z := by
      rw [← ContinuousMap.comp_apply, ← diskShift_add, add_neg_cancel, diskShift_zero,
        ContinuousMap.id_apply]
    simpa [hz] using h
  have hp := (isProperMap_comp_diskShift (fun _ h => h) hinv).comp
    (Topology.IsClosedEmbedding.isProperMap (f := fun τ : ℝ => (τ, (⟨u, hu⟩ : M)))
      ⟨isEmbedding_prodMkLeft _, by
        convert isClosed_singleton.preimage (continuous_snd (X := ℝ) (Y := M)) (t := {⟨u, hu⟩})
        ext ⟨a, b⟩
        simp [eq_comm]⟩)
  have hc := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hp.continuous
    (fun a b h => ?_) hp.isClosedMap
  · have h := Topology.IsEmbedding.subtypeVal.comp (.of_comp (f := fun τ : ℝ =>
      (⟨u.comp (diskShift τ), hinv τ u hu⟩ : M)) (g := fun m : M => (m, (⟨u, hu⟩ : M)))
      (Continuous.subtype_mk (continuous_comp_diskShift.comp
        (continuous_id.prodMk continuous_const)) _) (by fun_prop) hc.isEmbedding)
    simpa [Function.comp_def, translate_eq_comp_diskShift] using h
  · have hab : u.comp (diskShift a) = u.comp (diskShift b) :=
      congrArg (fun p : M × M => (p.1 : C(closedBall (0 : ℂ) 1, X))) h
    refine sub_eq_zero.1 (eq_zero_of_comp_diskShift_eq hu ?_)
    rw [sub_eq_add_neg, diskShift_add, ← ContinuousMap.comp_assoc, hab, ContinuousMap.comp_assoc,
      ← diskShift_add, add_neg_cancel, diskShift_zero, ContinuousMap.comp_id]

/-- Where the translates of a disc form an open set among the discs, a chart has dimension one. -/
theorem eq_one_of_isOpen_setOf_isTranslate {n : ℕ} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : IsDiscBetween Tα Tβ J x y u) (hne : ∃ z z', u z ≠ u z')
    {e : OpenPartialHomeomorph {v | IsDiscBetween Tα Tβ J x y v} (EuclideanSpace ℝ (Fin n))}
    (he : ⟨u, hu⟩ ∈ e.source)
    (ho : IsOpen {w : {v | IsDiscBetween Tα Tβ J x y v} |
      IsTranslate u (w : C(closedBall (0 : ℂ) 1, X))}) : n = 1 := by
  let f (τ : ℝ) : {v | IsDiscBetween Tα Tβ J x y v} := ⟨translate τ u, hu.translate hJ τ⟩
  have hf : Topology.IsOpenEmbedding f := by
    refine ⟨.of_comp (Continuous.subtype_mk (isEmbedding_translate hne).continuous _)
      continuous_subtype_val (isEmbedding_translate hne), ?_⟩
    convert ho
    ext w
    exact ⟨fun ⟨τ, h⟩ => h ▸ GLUB.isTranslate_translate τ u, fun h =>
      (GLUB.exists_translate_eq h).imp fun τ h => Subtype.ext h⟩
  let Φ := hf.toOpenPartialHomeomorph.trans e
  have h0 : f 0 = ⟨u, hu⟩ := Subtype.ext (by simp [f, translate_eq_comp_diskShift, diskShift_zero])
  simpa using (Brouwer.finrank_eq_of_homeomorph Φ.open_source Φ.open_target
    ⟨0, by simpa [Φ, h0] using he⟩ Φ.toHomeomorphSourceTarget).symm

end Pair

section Kahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
  {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {x y : M}

/-- **The rigid strips are the isolated solutions** up to translation, for a regular path: the
orbits of strips that are not constant and form an open set in the space of all strips between the
two points. -/
theorem mem_rigidStrips_iff_isOpen (hι : IsKahlerEmbedding (d := d) ι)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hη : IsVolumeFormOn (range ι) η) (hJ : IsRegularPath ι J L₀ L₁)
    (hx : x ∈ ι ⁻¹' (L₀ ∩ L₁)) (hy : y ∈ ι ⁻¹' (L₀ ∩ L₁)) {O : Set C(closedBall (0 : ℂ) 1, M)} :
    O ∈ rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y ↔
      (∃ φ, O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ) ∧
        (∃ u ∈ O, ∃ z z', u z ≠ u z') ∧ ∃ U, IsOpen U ∧
          O = U ∩ ⋃ φ, moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ := by
  have : T2Space M := hι.1.isEmbedding.t2Space
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hT := isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hJ.2.1
  have hJT := isTamedPath_of_isFloerPath hι hJ.1 h₀.2.2.1 h₁.2.2.1
  obtain ⟨deg, hdeg⟩ := exists_maslovDegree hι h₀ h₁ hJ.2.1
  have hind := hasIndices_of_isRegularPath hι hη h₀ h₁ hJ hdeg
  have hreg := hind.hasRegularDiscs (isAlmostComplexPath_complexStructurePath hι) hT hJT hp hp'
  rw [iUnion_moduliSpace (Tα := ι ⁻¹' L₀) (Tβ := ι ⁻¹' L₁) hJT.1 hx hy]
  constructor
  · intro hO
    obtain ⟨φ, hφ, -⟩ := id hO
    rw [hind.rigidStrips_eq hJT.1 hx hy] at hO
    obtain ⟨hxy, u, hu, rfl⟩ := hO
    obtain ⟨U, hU, h⟩ := isOpen_induced_iff.1 (hreg.isOpen_setOf_isTranslate hT hJT hp hp' hxy
      ⟨u, hu⟩)
    refine ⟨⟨φ, hφ⟩, ⟨u, .refl u, hu.exists_ne fun h => by simp [h] at hxy⟩, U, hU,
      Set.ext fun v => ⟨fun hv => ?_, fun ⟨hv, hd⟩ => (Set.ext_iff.1 h ⟨v, hd⟩).1 hv⟩⟩
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hv
    exact ⟨(Set.ext_iff.1 h ⟨_, hu.translate hJT.1 τ⟩).2 hv, hu.translate hJT.1 τ⟩
  · rintro ⟨⟨φ, u, hu, rfl⟩, ⟨v, hv, z, z', hz⟩, U, hU, hO⟩
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hv
    have hd := ((mem_moduliSpace_iff hJT.1 hx hy).1 hu).1
    obtain ⟨n, hn, hxy⟩ := hreg x y u hd
    obtain ⟨e, he⟩ := hT.exists_chart_of_regular hJT hp hp' (hreg.hasFredholmDiscs hp hp')
      ⟨u, hd⟩ hn
    obtain rfl := eq_one_of_isOpen_setOf_isTranslate hJT.1 hd ⟨_, _, hz⟩ he
      (isOpen_induced_iff.2 ⟨U, hU, Set.ext fun w =>
        ⟨fun h => (Set.ext_iff.1 hO w).2 ⟨h, w.2⟩, fun h => ((Set.ext_iff.1 hO w).1 h).1⟩⟩)
    rw [hind.rigidStrips_eq hJT.1 hx hy]
    exact ⟨by omega, u, hd, rfl⟩

/-- **Rigid strips are isolated**: for a regular path their translates form an open set in the space
of all strips between the two points. -/
theorem exists_isOpen_of_mem_rigidStrips (hι : IsKahlerEmbedding (d := d) ι)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hη : IsVolumeFormOn (range ι) η) (hJ : IsRegularPath ι J L₀ L₁)
    (hx : x ∈ ι ⁻¹' (L₀ ∩ L₁)) (hy : y ∈ ι ⁻¹' (L₀ ∩ L₁)) {O : Set C(closedBall (0 : ℂ) 1, M)}
    (hO : O ∈ rigidStrips J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y) :
    ∃ U, IsOpen U ∧
      O = U ∩ ⋃ φ, moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ :=
  ((mem_rigidStrips_iff_isOpen hι h₀ h₁ hη hJ hx hy).1 hO).2.2

end Kahler

end SeidelSmith

end
