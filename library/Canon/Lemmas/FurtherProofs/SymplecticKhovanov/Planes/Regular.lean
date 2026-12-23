/-
Regular structures for a shifted resolution.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Injection
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.SmallShears
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.DenseRange
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.MovingDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.NearShears
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.StraightPair
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.TamedPath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.VertexBlocks

/-!
# Transversality for a shifted resolution

The lines in the planes and the shifted submanifold meet over the vertices.  When the discs of the
pairs over the vertices are regular, small shears of the product of the structures make all discs
regular: a disc over a vertex is one of the pair there, and at a disc that moves in the planes the
equation in the planes has dense range and the shears give every vertical value.

## Main results

* `SymplecticKhovanov.IsResolved.exists_isRegularFor`: regular structures exist.
-/

open Set Metric HeegaardFloer EmbeddedKahler Function FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ}

/-- The product of the lines is closed. -/
theorem isClosed_antidiagonal : IsClosed (antidiagonal N) := by
  simp only [antidiagonal, ofPred_forall]
  exact isClosed_iInter fun k => isClosed_eq (by fun_prop) continuous_const

/-- Shifted closed subsets are closed. -/
theorem isClosed_shiftPlanes {M : Type*} [TopologicalSpace M] {V : Set (M × (Fin N → ℂ))}
    (hV : IsClosed V) (r : ℝ) : IsClosed (shiftPlanes r '' V) := by
  have h₁ : RightInverse (shiftPlanes (M := M) (N := N) (-r)) (shiftPlanes r) := fun p => by
    simpa using shiftPlanes_neg_shiftPlanes (-r) p
  rw [image_eq_preimage_of_inverse (shiftPlanes_neg_shiftPlanes r) h₁]
  exact hV.preimage (continuous_fst.prodMk (continuous_pi fun k =>
    contDiff_diagonalShift.continuous.comp (by fun_prop : Continuous fun p : M × (Fin N → ℂ) =>
      (-r, p.2 k))))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The product with the planes has no shears. -/
theorem withPlanes_eq_shearedPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) :
    withPlanes N J = shearedPath (n := N) fun _ : Fin N → ℂ => J := by
  funext s p
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (joinEquiv d N).surjective v
  have h₁ : withPlanes N J s p (joinEquiv d N v) = joinEquiv d N (J s p.1 v.1, Complex.I • v.2) :=
    congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) =>
      joinEquiv d N (J s p.1 w.1, Complex.I • w.2)) ((joinEquiv d N).symm_apply_apply v)
  refine h₁.trans (Eq.trans ?_ (shearedMap_joinEquiv (J s p.1) 0 v.1 v.2).symm)
  rw [zero_apply, add_zero]
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : M → E} {s : ℝ} {C L₀ : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {L : (Fin N → Bool) → Set M} {V : Set (M × (Fin N → ℂ))}

/-- The lines over a compact subset and the shifted submanifold have finitely many common points. -/
theorem IsResolved.finite_inter [T2Space M] (hV : IsResolved (d := d) L V)
    (hs : ∀ S, IsStraightPair (d := d) L₀ (L S)) (hL₀ : IsCompact L₀) :
    ((L₀ ×ˢ antidiagonal N) ∩ shiftPlanes 1 '' V).Finite :=
  (hV.isStraightPair_shift hs).finite_inter <|
    (hL₀.prod (finite_range vertex).isCompact).of_isClosed_subset
      ((hL₀.isClosed.prod isClosed_antidiagonal).inter (isClosed_shiftPlanes hV.isClosed 1))
      fun p hp => by
        obtain ⟨S, h₁, h₂⟩ := hV.inter_shift.subset hp
        exact ⟨h₂.1, S, h₁.symm⟩

/-- **Transversality for a shifted resolution.**  When the discs of the pairs over the vertices are
regular, some structure that is sheared only between the vertices is tamed and has regular discs.
It is sheared in the direction of a plane only near the origin of this plane. -/
theorem IsResolved.exists_isRegularFor [FiniteDimensional ℂ E] (hV : IsResolved (d := d) L V)
    (hι : IsKahlerEmbedding (d := d) ι) (hC : IsCompact C) (hJ : IsTamedStructure ι C J)
    (hs : ∀ S, IsStraightPair (d := d) L₀ (L S)) (hr : ∀ S, IsRegularFor J L₀ (L S))
    (hL₀ : IsCompact L₀) (h₀ : IsExactSubset (d := d) ι L₀) (hs' : 0 < s)
    (h : IsExactSubset (d := d + N) (planesEmbedding s N ι) V) :
    ∃ (R : ℝ) (A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))),
      (∀ m ∈ C ∪ L₀, ‖ι m‖ < R) ∧ IsSheared (fun _ => J) (planeShears N ι R) A ∧
      IsTamedStructure (planesEmbedding s N ι) ({m | ‖ι m‖ ≤ R} ×ˢ univ) A ∧
      IsRegularFor A (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p k z, 1 / 2 ≤ ‖p.2 k‖ →
        A t p (joinEquiv d N (0, Pi.single k z)) =
          joinEquiv d N (0, Pi.single k (Complex.I * z)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs' hι
  have hemb' : Topology.IsClosedEmbedding (planesEmbedding s N ι) := ⟨hι'.1.isEmbedding, hι'.2.1⟩
  have : T2Space M := hemb.isEmbedding.t2Space
  have : FiniteDimensional ℂ (PlaneSpace E N) := inferInstance
  have : FiniteDimensional ℝ (PlaneSpace E N) := FiniteDimensional.complexToReal _
  have : SecondCountableTopology (M × (Fin N → ℂ)) := hemb'.isEmbedding.secondCountableTopology
  obtain ⟨R, hR⟩ : ∃ R, ∀ m ∈ C ∪ L₀, ‖ι m‖ < R := by
    obtain ⟨R, -, hR⟩ := ((hC.union hL₀).image hemb.continuous).isBounded.exists_pos_norm_lt
    exact ⟨R, fun m hm => hR _ (mem_image_of_mem ι hm)⟩
  have hJs : IsTamedStructure (planesEmbedding s N ι) ({m | ‖ι m‖ ≤ R} ×ˢ univ)
      (shearedPath (n := N) fun _ : Fin N → ℂ => J) := by
    have h₁ := isTamedStructure_withPlanes (N := N) hs' hι hJ
    rw [withPlanes_eq_shearedPath] at h₁
    exact ⟨h₁.1, h₁.2, fun t ht p hp => h₁.3 t ht p fun hp' =>
      hp ⟨(hR _ (Or.inl hp'.1)).le, mem_univ _⟩⟩
  have hT := hV.isStraightPair_shift hs
  have hI := isAlmostComplexPath_complexStructurePath hι'
  have htame (A) (hA : IsSheared (fun _ => J) (planeShears N ι R) A) :
      IsTamedPath (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A :=
    hV.isTamedPath hι hJ hA h₀ (hs fun _ => true).flattened_fst hs' h
  have hfred (A) (hA : IsSheared (fun _ => J) (planeShears N ι R) A) :
      HasFredholmDiscs 4 (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A :=
    hT.hasFredholmDiscs (htame A hA) hp hp' hI fun z hz => hT.exists_isEndBasis (htame A hA) hz
  have hcl₀ : IsClosed (L₀ ×ˢ antidiagonal N) := hL₀.isClosed.prod isClosed_antidiagonal
  have hcl₁ : IsClosed (shiftPlanes 1 '' V) := isClosed_shiftPlanes hV.isClosed 1
  have hfin := hV.finite_inter hs hL₀
  let e : PlaneSpace E N ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (PlaneSpace E N))) :=
    toEuclidean
  have T := hT.isStripTarget (e := e ∘ planesEmbedding s N ι) hcl₀ hcl₁ hfin
    (e.contDiff.contMDiff.comp hι'.1.contMDiff) (e.toHomeomorph.isClosedEmbedding.comp hemb')
    fun x => by
      rw [mfderiv_comp x (e.differentiable _).mdifferentiableAt
        ((hι'.1.contMDiff x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, e.fderiv]
      exact e.injective.comp (injective_mfderiv_of_isKahlerEmbedding hι' x)
  let 𝒜 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))) :=
    {A | IsNearSheared J (planeShears N ι R) A}
  have : BaireSpace 𝒜 := baireSpace_nearSheared
  have : FirstCountableTopology 𝒜 := firstCountableTopology_nearSheared
  obtain ⟨G, -, hGd, hG⟩ := (isPathStock_nearSheared fun A hA => htame A hA.1).exists_isGδ_dense hT
    (fun A hA => hfred A hA.1) hp hp' T fun A ⟨hA, _⟩ x y u hu _ => by
      by_cases h₁ : ∀ z, (u z).2 = x.2
      · obtain ⟨n, hn⟩ := hV.exists_isCutOutWithIndex hr hA hu h₁
        exact hT.hasSpanningDirections_of_isCutOut (htame A hA) hI hp hp' hu _ hn
      · rw [not_forall] at h₁
        obtain ⟨k, U, hU, hUne, hUs, hUi⟩ := hV.exists_isOpen_injective hι hA
          (fun m hm => hR m (Or.inr hm)) hu h₁
        exact hasSpanningDirections_of_nearShears hT (htame A hA) (hfred A hA) hp hp' hu
          hJs.isAlmostComplexPath (isOpen_planeShears hemb.continuous)
          (fun r hr hm hl => hV.exists_isFibred hp' hA hu hr hm hl) hU hUne hUs
          (fun z hz => (hUi z hz).1) fun z hz => (hUi z hz).2
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hopen := (isOpen_setOf_isTamedStructure (O := planeShears N ι R)
    (K := {m | ‖ι m‖ ≤ R} ×ˢ univ) hι'.1.contMDiff
    ((hemb.isCompact_preimage (isCompact_closedBall 0 R)).prod
      (isCompact_closedBall (0 : Fin N → ℂ) 6)) (fun p hp => ⟨by simpa using hp.1.le, by
        simpa [pi_norm_le_iff_of_nonneg] using fun k => (hp.2.2 k).le⟩)
    (fun p hp => ⟨hp.1.le, mem_univ _⟩) hJs).preimage
      (continuous_inclusion (s := 𝒜) fun A hA => hA.toIsSheared)
  have hmem : shearedPath (fun _ => J) ∈ 𝒜 := isNearSheared_shearedPath hJs.isAlmostComplexPath
  obtain ⟨A, hA, hAG⟩ := hGd.inter_open_nonempty _ hopen ⟨⟨_, hmem⟩, hJs⟩
  refine ⟨R, A.1, hR, A.2.1, hA, hT.isRegularFor (htame _ A.2.1) hI hp hp' (hG A hAG),
    fun t ht p k z hk => (A.2.apply_far t ht p (Pi.single k z) fun l hl => ?_).trans ?_⟩
  · have hlk : l ≠ k := fun h => hl.not_ge (h ▸ hk)
    exact Pi.single_eq_of_ne (M := fun _ => ℂ) hlk z
  · rw [← Pi.single_smul, smul_eq_mul]

end SymplecticKhovanov
