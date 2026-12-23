/-
The complex of a resolution over the states of a planar diagram.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Cocycles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.EdgeRanks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.EdgeComplex
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Cohomology
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.StateComplex

/-!
# The complex of a resolution over the states of a diagram

Let the crossings of a planar diagram be resolved in a graded submanifold, and let the cohomology of
every state have a basis of labellings of its circles.  Then the complex of the resolution is the
complex over the states.

## Main results

* `SeidelSmith.JoinedByMotion.exists_differsAtGenerators`: two systems of orientations.
* `SymplecticKhovanov.IsResolution.exists_isStateComplex`: the complex over the states.
-/

open Set Function EmbeddedKahler SymplecticKhovanov HeegaardFloer SeidelSmith MeasureTheory
open FurtherTheory.SymplecticKhovanov FloerAnalysis.Orientation
open scoped ContDiff Manifold

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined
  DottedSpace.addCommGroup DottedSpace.module

namespace SymplecticKhovanov

/-- Two systems of orientations at the start of a motion differ by signs of the common points. -/
theorem _root_.SeidelSmith.JoinedByMotion.exists_differsAtGenerators {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {L₀ T₀ T₁ : Set X}
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg₀ deg₁ : X → ℤ}
    (h : JoinedByMotion L₀ J₀ T₀ deg₀ J₁ T₁ deg₁) (o o' : CoherentOrientation {J₀} L₀ T₀) :
    ∃ f, DiffersAtGenerators o o' f := by
  obtain ⟨hW, hF, hι, hJ, rfl, -, rfl, -, hs, -, hex, hg, -, -, -, -, -, -, _, _⟩ := h
  have : T2Space X := hι.1.isEmbedding.t2Space
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨hc, _⟩ := hF.isClosed_image_and hW.isClosed_moving 0
  exact hs.exists_differsAtGenerators hW.isClosed_resting hc (hJ.isTamedPath hF hι hex h01 hs)
    (hg.isPhasedPair 0 h01) o o'

variable {m l : ℕ} {P : Diagram.PD} {T K : GradedSubmanifold m}
  {L : P.State → GradedSubmanifold m} {E : P.State → P.Crossing → GradedSubmanifold m} {M : Type}
  [TopologicalSpace M] [ChartedSpace (Fin (2 * m) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ M]
  [IsManifold 𝓘(ℂ, Fin (2 * m) → ℂ) ω M] {ι : M → Slice m}
  {J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) M} {degK : M → ℤ} {degL : P.State → M → ℤ}
  {degE : P.State → P.Crossing → M → ℤ} {V : Set (PlaneSpace (Slice m) P.numCrossings)}
  {θ : PlaneSpace (Slice m) P.numCrossings → ℝ} {r R : ℝ} {C : Set M}
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * m + P.numCrossings) → ℂ) (M × (Fin P.numCrossings → ℂ))}
  {deg : M × (Fin P.numCrossings → ℂ) → ℤ}

/-- **The complex over the states of a planar diagram.**  The crossings are resolved in `K`, the
states are the pairs of `T` and `L S`, and in `E S k` one crossing is left.  The values of the dots
may be taken from sets of full measure, which serve all systems of orientations. -/
theorem IsResolution.exists_isStateComplex (hP : P.IsPlanar) (oP : P.Orientation)
    (h : IsResolution (range ι) (fibreVolume m) K.carrier K.grading (fun S => (L S).carrier)
      (fun S => (L S).grading) V θ r)
    (he : ∀ S k, ∃ θ', IsResolution (range ι) (fibreVolume m) (E S k).carrier (E S k).grading
      (fun t => (L (update S k (t 0))).carrier) (fun t => (L (update S k (t 0))).grading)
      (edgeSet r V S k) θ' r)
    (hK : IsSpherePair m (fibreVolume m) T.carrier T.grading K.carrier K.grading ι J degK)
    (hL : ∀ S, IsSpherePair m (fibreVolume m) T.carrier T.grading (L S).carrier (L S).grading ι J
      (degL S))
    (hE : ∀ S k, IsSpherePair m (fibreVolume m) T.carrier T.grading (E S k).carrier (E S k).grading
      ι J (degE S k))
    (hC : IsCompact C) (hJ : IsTamedStructure ι C J) (hCR : ∀ x ∈ C, ‖ι x‖ ≤ R)
    (hA : IsSheared (fun _ => J) (planeShears P.numCrossings ι R) A)
    (hAt : IsTamedStructure (planesEmbedding (2 * r) P.numCrossings ι) ({x | ‖ι x‖ ≤ R} ×ˢ univ) A)
    (hAr : IsRegularFor A ((ι ⁻¹' T.carrier) ×ˢ antidiagonal P.numCrossings)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) P.numCrossings ι ⁻¹' V)))
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p k z, 1 / 2 ≤ ‖p.2 k‖ →
      A t p (joinEquiv (2 * m) P.numCrossings (0, Pi.single k z)) =
        joinEquiv (2 * m) P.numCrossings (0, Pi.single k (Complex.I * z)))
    (hdeg : ∀ S x, deg (x, vertex S) = degL S x + P.numCrossings)
    {H : Fin l → PointCondition (2 * m) M} (hH : ∀ p c, IsClosed ((H p).fibre c)) {F : Type}
    [Field F] {U : P.State → DottedSpace F} {s : ℤ} (hU : ∀ S, HasDots F J (ι ⁻¹' T.carrier)
      (ι ⁻¹' (L S).carrier) (fun x => degL S x - s) H (U S))
    {e : Fin l → P.Edge} (hcirc : ∀ S, (U S).HasCircles fun p => P.circleOf S (e p))
    (hedge : ∀ S k, ∃ W, HasDots F J (ι ⁻¹' T.carrier) (ι ⁻¹' (E S k).carrier) (degE S k) H W ∧
      ∃ c : ℕ, Module.finrank F W.carrier = 2 ^ c)
    (hV : IsResolved (d := 2 * m) (fun S => ι ⁻¹' (L S).carrier)
      (planesEmbedding (2 * r) P.numCrossings ι ⁻¹' V)) :
    ∃ S : Fin l → Set ℂ, (∀ p, ∀ᵐ c, c ∈ S p) ∧
      ∀ o : CoherentOrientation ({A} : Set (EndomorphismPath
          𝓘(ℝ, Fin (2 * m + P.numCrossings) → ℂ) (M × (Fin P.numCrossings → ℂ))))
        ((ι ⁻¹' T.carrier) ×ˢ antidiagonal P.numCrossings)
        (shiftPlanes 1 '' (planesEmbedding (2 * r) P.numCrossings ι ⁻¹' V)),
      ∃ d₀ z, IsStateComplex oP (hV.vertexEquiv (ι ⁻¹' T.carrier)) (fun p => deg p)
          (P.writhe oP + s + P.numCrossings) (signedDifferential F o A) d₀ z ∧
        ∀ p, ∀ c ∈ S p, ∃ X₀, IsCircleDot (hV.vertexEquiv (ι ⁻¹' T.carrier)) (fun p => deg p)
          (signedDifferential F o A) d₀ z (e p) ((-1) ^ p.val)
          (((H p).overPlanes P.numCrossings).dot F o A c) X₀ := by
  have hι := hK.isKahlerEmbedding
  have hη := hK.isVolumeFormOn
  have : FiniteDimensional ℝ (Slice m) := FiniteDimensional.complexToReal _
  have hT := hK.isGradedLagrangian_fst
  have hTc := T.isExactPath.isCompact
  have hTf : IsStablyFramed (2 * m) T.carrier := isStablyFramed_of_isSpherePower T.isSpherePower
  have := (simplyConnected_of_isSpherePower T.isSpherePower).1
  have hm := h.joinedByMotion hι hη hT hTc hTf hC hJ hK.isStraightPair hK.isRegularFor
    (fun S => (hL S).isStraightPair) hK.hasDegrees (fun S => (hL S).hasDegrees) hCR hA hAt hAr hdeg
  obtain ⟨hind, _, _, _, _, _, _, _, _, _, hconf⟩ := hm.symm.exists_isConfinedPair
  have := hconf.finite_inter.to_subtype
  have := Finite.of_injective _ (hV.vertexEquiv (ι ⁻¹' T.carrier)).injective
  -- each system has a set of values
  have key (o : CoherentOrientation ({A} : Set (EndomorphismPath
      𝓘(ℝ, Fin (2 * m + P.numCrossings) → ℂ) (M × (Fin P.numCrossings → ℂ))))
        ((ι ⁻¹' T.carrier) ×ˢ antidiagonal P.numCrossings)
        (shiftPlanes 1 '' (planesEmbedding (2 * r) P.numCrossings ι ⁻¹' V))) :
      ∃ d₀ z, IsStateComplex oP (hV.vertexEquiv (ι ⁻¹' T.carrier)) (fun p => deg p)
          (P.writhe oP + s + P.numCrossings) (signedDifferential F o A) d₀ z ∧
        ∀ p, ∀ᵐ c : ℂ, ∃ X₀, IsCircleDot (hV.vertexEquiv (ι ⁻¹' T.carrier)) (fun p => deg p)
          (signedDifferential F o A) d₀ z (e p) ((-1) ^ p.val)
          (((H p).overPlanes P.numCrossings).dot F o A c) X₀ := by
    obtain ⟨o', ho⟩ := hV.exists_isRestriction hA o
    obtain ⟨htri, htriX⟩ := hV.isTriangular (fun S => (hL S).isRegularFor) hA hconf hind F ho
    choose q hq hqX using fun S => (hU S).exists_isClassMap (o' S)
    choose z hz hzk hzX using fun S => exists_isCocycleBasis_of_hasCircles oP (hcirc S) (hq S)
    refine ⟨_, z, ⟨htri, LinearMap.congr_fun ((hm.symm.signedInjection F).2 o).1, hz,
      fun S ℓ x hx => ?_, fun S k hk => ?_⟩, fun p => ?_⟩
    · have h1 : degL S x - s = _ := by_contra fun h =>
        hx ((Finsupp.mem_supported' _ _).1 (hzk S ℓ) x h)
      exact (hdeg S x).trans (by linarith)
    · obtain ⟨θ', h₁⟩ := he S k
      obtain ⟨W, hW, c, hc⟩ := hedge S k
      obtain ⟨_, _, e', d', D, q', hd', hdd', hq'⟩ := h.exists_edgeComplex hι hη hT hTc hTf hC hJ
        (fun S => (hL S).isStraightPair) (fun S => (hL S).hasDegrees) hCR hA hAt hAr hI hconf hind o
        hk h₁ (hE S k).isGradedLagrangian_snd (hE S k).isStraightPair (hE S k).isRegularFor
        (hE S k).hasDegrees hH hW
      exact htri.exists_edge_ne_of_isPlanar hP hz hk e' hd' hdd' hq' hc
    · filter_upwards [htriX (H p) (hH p), ae_all_iff.2 fun S => hqX S p, hm.ae_dot_comp F o
        (P := (H p).overPlanes P.numCrossings) fun c => (hH p c).preimage continuous_fst]
        with c h1 h2 h3
      exact ⟨_, h1, LinearMap.congr_fun h3, fun S ℓ => hzX S p _ (h2 S) ℓ⟩
  -- there are finitely many systems up to signs of the common points
  choose d₀ z hz hX using key
  obtain ⟨o₀⟩ := (hm.symm.signedInjection F).1
  choose f hf using hm.symm.exists_differsAtGenerators o₀
  choose g hg using fun a : range f => a.2
  refine ⟨fun p => {c | ∀ a, ∃ X₀, IsCircleDot _ _ _ (d₀ (g a)) (z (g a)) (e p) ((-1) ^ p.val)
    (((H p).overPlanes P.numCrossings).dot F (g a) A c) X₀}, fun p => ae_all_iff.2 fun a =>
      hX (g a) p, fun o => ?_⟩
  let a : range f := ⟨f o, o, rfl⟩
  have ha : f (g a) = f o := hg a
  have h1 : signedDifferential F (g a) A = signedDifferential F o A := by
    simp only [signedDifferential, (hf (g a)).signedCount_eq A, (hf o).signedCount_eq A, ha]
  have h2 p c : ((H p).overPlanes P.numCrossings).dot F (g a) A c =
      ((H p).overPlanes P.numCrossings).dot F o A c := by
    have h3 o := ((H p).overPlanes P.numCrossings).dotCount_eq_of_differsAtGenerators (hf o)
      hconf.tamedPath.1 c
    simp only [PointCondition.dot, h3 (g a), h3 o, ha]
  refine ⟨d₀ (g a), z (g a), h1 ▸ hz (g a), fun p c hc => ?_⟩
  rw [← h1, ← h2]
  exact hc a

end SymplecticKhovanov
