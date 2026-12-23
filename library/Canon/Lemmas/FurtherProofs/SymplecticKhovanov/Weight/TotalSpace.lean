/-
Regular structures for discs with poles.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSuspension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.LeavingEdge
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ProductTarget
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TargetEmbedding

/-!
# Regular structures for discs with poles

The total space of the discs with poles is the product of the target, some planes and a pair of
planes.  A disc that leaves the region of rest begins to do so over a ball of the fibre and a box in
the planes.  So shears over this part, at the beginning of the motion, make all these discs regular.

## Main definitions

* `SymplecticKhovanov.startRegion`: the part of the total space where the structures are sheared.

## Main results

* `SymplecticKhovanov.exists_stripForm_mem_startRegion`: the discs that leave the region of rest
  meet it.
* `SymplecticKhovanov.IsPoleTarget.exists_isGδ_dense_isRegularDisc`: regular structures are dense.
-/

open EmbeddedKahler FloerAnalysis HeegaardFloer Metric SeidelSmith Set
open FloerAnalysis.GLUB (flatPath)
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open FurtherProofs.SeidelSmith
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- A closed subset is closed in a larger space if its image lies in a closed subset of the image
of the space. -/
theorem isClosed_image_of_subset {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    (hf : Topology.IsInducing f) {S : Set A} {K : Set B} (hS : IsClosed S) (hK : IsClosed K)
    (hSK : f '' S ⊆ K) (hKf : K ⊆ range f) : IsClosed (f '' S) := by
  obtain ⟨T, hT, rfl⟩ := hf.isClosed_iff.1 hS
  convert hT.inter hK using 1
  refine Subset.antisymm (fun q hq => ⟨image_preimage_subset f T hq, hSK hq⟩) fun q hq => ?_
  obtain ⟨p, rfl⟩ := hKf hq.2
  exact mem_image_of_mem f hq.1

/-- A disc that does not meet the set `U` does not change when the structures change there. -/
theorem isDiscBetween_of_notMem {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {A A₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ U : Set X}
    {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ U, flatPath A s p = flatPath A₀ s p)
    (hu : IsDiscBetween Tα Tβ A x y u) (hU : ∀ q ∈ HeegaardFloer.strip, stripForm u q ∉ U) :
    IsDiscBetween Tα Tβ A₀ x y u := by
  refine ⟨hu.left_mem, hu.right_mem, hu.isWhitneyDisk, hu.isHolomorphicDisk.1, fun z hz => ?_⟩
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h1 : diskExtension u z ∉ U := by
    have h := hU ((stripInv z).re, (stripInv z).im)
      ⟨⟨(re_stripInv_pos hz').le, (re_stripInv_lt_one hz').le⟩, mem_univ _⟩
    rwa [stripForm, Complex.re_add_im, stripMap_stripInv hz'] at h
  exact (hu.isHolomorphicDisk.2 z hz).trans (ContinuousLinearMap.ext_iff.1
    (hA _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ h1) _)

section Region

variable {N : ℕ} {M X E : Type*} [NormedAddCommGroup E]

variable (N) in
/-- The part of the total space over a ball of the fibre, a box in the planes without discs about
the points `-c (1 + i)`, and the beginning of the motion. -/
def startRegion (ι : M → E) (j : M → X) (R ρ c δ ε : ℝ) : Set ((X × (Fin N → ℂ)) × PlanePair) :=
  {p | p.1.1 ∈ j '' {m | ‖ι m‖ < R} ∧
    (∀ k, ‖p.1.2 k‖ < ρ ∧ δ < ‖p.1.2 k + c * (1 + Complex.I)‖) ∧ bend p.2 ∈ Ioo 0 ε}

variable {ι : M → E} {j : M → X} {R ρ c δ ε : ℝ} [TopologicalSpace M] [TopologicalSpace X]

theorem isOpen_startRegion (hι : Continuous ι) (hj : IsOpenMap j) :
    IsOpen (startRegion N ι j R ρ c δ ε) := by
  have h1 : IsOpen (j '' {m | ‖ι m‖ < R}) := hj _ (isOpen_lt hι.norm continuous_const)
  have h2 : Continuous fun p : (X × (Fin N → ℂ)) × PlanePair => bend p.2 :=
    contMDiff_bend.continuous.comp continuous_snd
  simp only [startRegion, ofPred_and, ofPred_forall]
  refine (h1.preimage (continuous_fst.comp continuous_fst)).inter
    ((isOpen_iInter_of_finite fun k => ?_).inter (isOpen_Ioo.preimage h2))
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))

end Region

section Discs

variable {d N : ℕ} {M X E : Type*} [NormedAddCommGroup E] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {ι : M → E} {j : M → X}
  {R ρ c δ ε : ℝ} {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (X × (Fin N → ℂ))}
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  {L₀ : Set M} {L V : Set (X × (Fin N → ℂ))} {x y : (X × (Fin N → ℂ)) × PlanePair}
  {u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}

/-- **Discs that leave the region of rest** begin to do so over a ball of the fibre and a box in the
planes, if they have bounds in the planes. -/
theorem exists_stripForm_mem_startRegion (hA : IsSheared J O A)
    (hu : IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u)
    (hne : ∃ z, (u z).2 ∉ restRegion) (hL : L ⊆ (j '' L₀) ×ˢ antidiagonal N)
    (hR : ∀ m ∈ L₀, ‖ι m‖ < R) (hρ : ∀ t k, ‖(stripForm u (1, t)).1.2 k‖ < ρ)
    (hc : δ ^ 2 < 2 * c ^ 2) (hε : 0 < ε) :
    ∃ q ∈ HeegaardFloer.strip, stripForm u q ∈ startRegion N ι j R ρ c δ ε := by
  obtain ⟨t, ht⟩ := exists_bend_mem_Ioo hA hu hne hε
  obtain ⟨h1, h2⟩ := hL (StripDisc.stripForm_mem_of_one hu.isWhitneyDisk t).1
  refine ⟨(1, t), ⟨right_mem_Icc.2 zero_le_one, mem_univ t⟩, image_mono hR h1,
    fun k => ⟨hρ t k, ?_⟩, ht⟩
  set w := (stripForm u (1, t)).1.2 k
  have h3 : c * (w.re + w.im) = 0 := by rw [h2 k, mul_zero]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (hc.trans_le ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  nlinarith [sq_nonneg w.re, sq_nonneg w.im]

end Discs

namespace IsPoleTarget

variable {n N : ℕ} {M P X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [T2Space X] [SecondCountableTopology X] {ι : M → Slice n}
  {κ : P → Slice n} {j : M → X} {i : P → X} (h : IsPoleTarget ι κ j i)
  (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)

include h hι hκ

/-- **The total space is a target of strips.** -/
theorem exists_isStripTarget {T V : Set (X × (Fin N → ℂ))}
    (hT : IsStraightPair (d := 2 * n + N) T V) (hTc : IsClosed T) (hVc : IsClosed V)
    (hfin : (T ∩ V).Finite) :
    ∃ (m : ℕ) (e : (X × (Fin N → ℂ)) × PlanePair → EuclideanSpace ℝ (Fin m)),
      IsStripTarget (E := Fin (2 * n + N + (1 + 1)) → ℂ) (movingSet (fun _ => id) V)
        (restingSet T) e := by
  have : FiniteDimensional ℝ (Slice n) := FiniteDimensional.complexToReal (Slice n)
  obtain ⟨e, he, hec, hed, -⟩ := h.exists_isClosedEmbedding hι hκ (A := ∅) (by simp)
  have hid (z : Fin N → ℂ) : Function.Injective (mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) id z) := by
    rw [mfderiv_id]
    exact Function.injective_id
  exact exists_isStripTarget_planes hT hTc hVc hfin (contMDiff_prodMap_joined he contMDiff_id)
    (hec.prodMap Topology.IsClosedEmbedding.id)
    (injective_mfderiv_prodMap_joined he contMDiff_id hed hid)

/-- **Regular structures are dense.**  Among the structures that differ from a given one only over
the start region, those for which all discs that leave the region of rest are regular are dense. -/
theorem exists_isGδ_dense_isRegularDisc [Nonempty M] {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
    (hT : IsStraightPair (d := 2 * n + N) (L₀ ×ˢ antidiagonal N) V) (hL₀ : IsCompact L₀)
    (hV : IsClosed V) (hVc : ∃ C, IsCompact C ∧ ∀ p ∈ V, p.1 ∈ C)
    (hfin : ((L₀ ×ˢ antidiagonal N) ∩ V).Finite)
    {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    (hJ : ∀ ζ, IsTamedPath (L₀ ×ˢ antidiagonal N) V (J ζ))
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A₀ : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    {R ρ c δ ε : ℝ} (hO : startRegion N ι j R ρ c δ ε ⊆ O) (hR : ∀ m ∈ L₀, ‖ι m‖ < R)
    (hρ : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A₀ x y u →
        ∀ t k, ‖(stripForm u (1, t)).1.2 k‖ < ρ)
    (hc : δ ^ 2 < 2 * c ^ 2) (hε : 0 < ε) :
    ∃ G : Set (shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
        h.isChartExtension).extendPath (J ζ)) O (startRegion N ι j R ρ c δ ε) A₀),
      IsGδ G ∧ Dense G ∧ ∀ A ∈ G, ∀ x y u,
        IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
          (movingSet (fun _ => id) (Prod.map j id '' V)) A.1 x y u → (∃ z, (u z).2 ∉ restRegion) →
            IsRegularDisc 4 A.1 (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
              (movingSet (fun _ => id) (Prod.map j id '' V)) x y u := by
  have hj := h.isChartExtension
  have hj' := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) hj
  have hjc := hj.isOpenEmbedding.continuous
  have hTc : IsClosed (Prod.map j (id : (Fin N → ℂ) → _) '' (L₀ ×ˢ antidiagonal N)) := by
    rw [prodMap_image_prod, image_id]
    exact (hL₀.image hjc).isClosed.prod isClosed_antidiagonal
  obtain ⟨C, hC, hVC⟩ := hVc
  have hVc : IsClosed (Prod.map j (id : (Fin N → ℂ) → _) '' V) := by
    refine isClosed_image_of_subset hj'.isOpenEmbedding.isInducing hV
      ((hC.image hjc).isClosed.prod isClosed_univ) ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem j (hVC p hp), mem_univ _⟩
    · rintro ⟨_, z⟩ ⟨⟨m, -, rfl⟩, -⟩
      exact ⟨(m, z), rfl⟩
  have hT' := hj'.isStraightPair_image hT
  obtain ⟨m, e, T⟩ := h.exists_isStripTarget hι hκ hT' hTc hVc (by
    rw [← image_inter hj'.isOpenEmbedding.injective]
    exact hfin.image _)
  have hX : IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n + N) → ℂ)
      (complexStructurePath (d := 2 * n + N) (X × (Fin N → ℂ))) := by
    rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath (h.isAlmostComplexPath_complexStructurePath hι hκ)
      ComplexStructurePath.isAlmostComplexPath_smul_I
  refine SymplecticKhovanov.exists_isGδ_dense_isRegularDisc (isStraightPair_planes hT') ?_ T
    (isOpen_startRegion hι.1.contMDiff.continuous hj.isOpenEmbedding.isOpenMap) hO
    (fun A hA => hA.1.isTamedPath_extendPath hj' hJ) fun A hA x y u hu hne => ?_
  · rw [complexStructurePath_prod (M := X × (Fin N → ℂ))]
    exact isAlmostComplexPath_prodPath hX isAlmostComplexPath_complexStructurePath_planePair
  · by_contra hU
    push Not at hU
    have hu' := isDiscBetween_of_notMem hA.2 hu hU
    obtain ⟨q, hq, hqU⟩ := exists_stripForm_mem_startRegion (ι := ι) (j := j) hA.1 hu hne
      (by rw [prodMap_image_prod, image_id]) hR (hρ x y u hu') hc hε
    exact hU q hq hqU

end IsPoleTarget

end SymplecticKhovanov
