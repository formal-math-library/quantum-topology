/-
The exact triangle of a resolution.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.TwoParts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.DottedComparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.VertexComplex

/-!
# The exact triangle of a resolution

A resolution over one plane gives an exact triangle of the Floer cohomologies of a submanifold and
of its two resolved submanifolds, and the maps commute with the dots.

## Main results

* `SymplecticKhovanov.IsResolution.isTriangle`: the exact triangle.
-/

open Set HeegaardFloer EmbeddedKahler SeidelSmith FloerAnalysis MeasureTheory
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined
  DottedSpace.addCommGroup DottedSpace.module

namespace SymplecticKhovanov

variable {d m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι : M → E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {K T : Set E} {a g : E → ℝ} {L : (Fin 1 → Bool) → Set E}
  {b : (Fin 1 → Bool) → E → ℝ} {V : Set (PlaneSpace E 1)} {θ : PlaneSpace E 1 → ℝ} {r : ℝ}
  {C : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- **The exact triangle of a resolution.** -/
theorem IsResolution.isTriangle (h : IsResolution (range ι) η K a L b V θ r)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η)
    (hT : IsGradedLagrangian (range ι) η T g) (hTc : IsCompact T) (hTf : IsStablyFramed d T)
    [SimplyConnectedSpace T] (hK : IsGradedLagrangian (range ι) η K a) (hC : IsCompact C)
    (hJ : IsTamedStructure ι C J) (hs : IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' K))
    (hr : IsRegularFor J (ι ⁻¹' T) (ι ⁻¹' K))
    (hs' : ∀ S, IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' L S))
    (hr' : ∀ S, IsRegularFor J (ι ⁻¹' T) (ι ⁻¹' L S)) {degK : M → ℤ}
    (hdK : HasDegrees (d := d) (ι ⁻¹' T) (ι ⁻¹' K) (g ∘ ι) (a ∘ ι) degK)
    {degL : (Fin 1 → Bool) → M → ℤ}
    (hdL : ∀ S, HasDegrees (d := d) (ι ⁻¹' T) (ι ⁻¹' L S) (g ∘ ι) (b S ∘ ι) (degL S))
    {P : Fin m → PointCondition d M} (hP : ∀ i c, IsClosed ((P i).fibre c)) {F : Type} [Field F]
    {U : (Fin 1 → Bool) → DottedSpace F} {W : DottedSpace F}
    (hU : ∀ S, HasDots F J (ι ⁻¹' T) (ι ⁻¹' L S) (degL S) P (U S))
    (hW : HasDots F J (ι ⁻¹' T) (ι ⁻¹' K) degK P W) :
    (U fun _ => false).IsTriangle (U fun _ => true) W := by
  have hs0 : 0 < 2 * r := by linarith [h.pos]
  have hκ := isKahlerEmbedding_planesEmbedding (N := 1) hs0 hι
  have hV := h.isGradedLagrangian
  rw [← range_planesEmbedding hs0.ne'] at hV
  have hVr := h.isResolved hι
  have hTc' : IsCompact (ι ⁻¹' T) := (hι.1.isEmbedding.isInducing.isCompact_preimage_iff hT.1).2 hTc
  obtain ⟨R, A, hR, hA, hAt, hAr, -⟩ := hVr.exists_isRegularFor hι hC hJ hs' hr' hTc'
    (isExactSubset_preimage hι hT hTc.isClosed) hs0 (isExactSubset_preimage hκ hV h.isClosed)
  have hCR : ∀ m ∈ C, ‖ι m‖ ≤ R := fun m hm => (hR m (.inl hm)).le
  obtain ⟨deg, hdeg⟩ : ∃ deg : M × (Fin 1 → ℂ) → ℤ,
      ∀ S m, deg (m, vertex S) = degL S m + (1 : ℕ) :=
    ⟨fun p => degL (Function.invFun vertex p.2) p.1 + (1 : ℕ), fun S m =>
      congrArg (fun S => degL S m + _) (Function.leftInverse_invFun vertex_injective S)⟩
  have hm := h.joinedByMotion hι hη hT hTc hTf hC hJ hs hr hs' hdK hdL hCR hA hAt hAr hdeg
  have hWA := h.hasDots hι hη hT hTc hTf hK hC hJ hs hr hs' hdK hdL hCR hA hAt hAr hdeg hP hW
  obtain ⟨hind, _, _, _, _, _, _, _, _, _, hconf⟩ := hm.symm.exists_isConfinedPair
  obtain ⟨o⟩ := hWA.nonempty
  obtain ⟨o', ho⟩ := hVr.exists_isRestriction hA o
  obtain ⟨htri, htriX⟩ := hVr.isTriangular hr' hA hconf hind F ho
  obtain ⟨q, hq, hqX⟩ := hWA.exists_isClassMap o
  choose q' hq' hqX' using fun S => (hU S).exists_isClassMap (o' S)
  have hdeg' S (x : ↥(ι ⁻¹' T ∩ ι ⁻¹' L S)) :
      deg (hVr.vertexEquiv (ι ⁻¹' T) ⟨S, x⟩).1 = degL S x + 1 := hdeg S x
  refine htri.isTriangle (n := 1) (LinearMap.congr_fun ((hm.symm.signedInjection F).2 o).1)
    (Pi.lt_def.2 ⟨fun _ => Bool.false_le _, 0, Bool.false_lt_true⟩) (by decide) (q₀ := q' _)
    (by simpa only [hdeg', add_left_inj] using hq' _) (q₁ := q' _)
    (by simpa only [hdeg', add_left_inj] using hq' _) (q := q)
    ⟨fun k v => ?_, hq.eq_zero_iff⟩ fun p => ?_
  · have h1 := hq.mem_part_iff (k + 1) v
    rwa [show (W.shift (1 : ℕ)).part (k + 1) = W.part k from
      congrArg W.part (add_sub_cancel_right k 1)] at h1
  · by_cases hp : p < m
    · have hcomm := hm.ae_dot_comp F o (P := (P ⟨p, hp⟩).overPlanes 1) fun c =>
        (hP ⟨p, hp⟩ c).preimage continuous_fst
      obtain ⟨c, h0, h1, h2, h3⟩ := ((htriX _ (hP ⟨p, hp⟩)).and ((ae_all_iff.2 fun S =>
        hqX' S ⟨p, hp⟩).and ((hqX ⟨p, hp⟩).and hcomm))).exists
      exact ⟨_, _, h0, h1 _, h1 _, h2, LinearMap.congr_fun h3⟩
    · have h0 {V : DottedSpace F} (hV : V.dot p = 0) {G : Type} (d : (G →₀ F) →ₗ[F] (G →₀ F))
          (q : (G →₀ F) →ₗ[F] V.carrier) : V.IsDot d q p 0 := fun _ _ => by simp [hV]
      have hU0 := fun S => (hU S).dot_eq_zero p (not_lt.1 hp)
      exact ⟨fun _ => 0, 0, ⟨fun _ _ h => (h rfl).elim, fun _ _ _ => rfl⟩, h0 (hU0 _) _ _,
        h0 (hU0 _) _ _, h0 (hW.dot_eq_zero p (not_lt.1 hp)) _ _, fun _ => by simp⟩

end SymplecticKhovanov
