/-
The complex over an edge of the cube of a resolution.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.EdgeSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.ResolutionTriangle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Edges

/-!
# The complex over an edge

The part of a resolution over an edge of the cube is a resolution over one plane.  So the part of
the complex of the whole resolution over the two ends of the edge is a complex too, and its
cohomology is that of the submanifold which the edge resolves.

## Main results

* `SymplecticKhovanov.IsResolution.exists_edgeComplex`: the complex over an edge.
-/

open Set HeegaardFloer EmbeddedKahler SeidelSmith FloerAnalysis Function
open Finsupp (single)
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined
  DottedSpace.addCommGroup DottedSpace.module

namespace SymplecticKhovanov

variable {d : ℕ} {M : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E}

/-- The part of a resolution over an edge, near the axes and far out. -/
theorem edgePart_preimage {n : ℕ} {K : Set E} {L : (Fin (n + 1) → Bool) → Set E}
    {V : Set (PlaneSpace E (n + 1))} {r : ℝ} (h : IsTrace d K L V r) (s : Fin (n + 1) → Bool)
    (k : Fin (n + 1)) :
    edgePart (planesEmbedding (2 * r) (n + 1) ι ⁻¹' V) k (fun l => s (k.succAbove l)) =
      planesEmbedding (2 * r) 1 ι ⁻¹' edgeSet r V s k := by
  rw [← h.edgeSet_eq (r' := 4 * r) (by linarith [h.pos])]
  ext q
  refine (congrArg (fun ζ : Fin (n + 1) → ℂ => planePoint (ι q.1) ζ ∈ V)
    (funext (k.forall_iff_succAbove.2 ⟨?_, fun l => ?_⟩))).to_iff
  · rw [update_self]
    exact congrArg ((2 * r) • ·) (insertPlane_apply_same k (q.2, _))
  · rw [update_of_ne (k.succAbove_ne l), show 4 * r = 2 * r * 2 by ring, corner_mul]
    exact (congrArg ((2 * r) • ·) (insertPlane_apply_succAbove k (q.2, _) l)).trans
      (Complex.real_smul.trans (by rfl))

/-- The two ends of an edge are vertices of the cube. -/
theorem insertPlane_vertex {n : ℕ} (k : Fin (n + 1)) (s : Fin (n + 1) → Bool) (t : Fin 1 → Bool) :
    insertPlane k (vertex t, vertex fun l => s (k.succAbove l)) = vertex (update s k (t 0)) := by
  refine funext (k.forall_iff_succAbove.2 ⟨(insertPlane_apply_same k _).trans ?_,
    fun l => (insertPlane_apply_succAbove k _ l).trans ?_⟩)
  · simp only [vertex, corner, update_self]
  · simp only [vertex, corner, update_of_ne (k.succAbove_ne l)]

variable {m N : ℕ} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [FiniteDimensional ℂ E]
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {K T B : Set E} {a g a₁ : E → ℝ} {L : (Fin N → Bool) → Set E}
  {b : (Fin N → Bool) → E → ℝ} {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r : ℝ}
  {C : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- **The complex over an edge** has the cohomology of the submanifold over the edge. -/
theorem IsResolution.exists_edgeComplex (h : IsResolution (range ι) η K a L b V θ r)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η)
    (hT : IsGradedLagrangian (range ι) η T g) (hTc : IsCompact T) (hTf : IsStablyFramed d T)
    [SimplyConnectedSpace T] (hC : IsCompact C) (hJ : IsTamedStructure ι C J)
    (hs : ∀ S, IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' L S)) {degL : (Fin N → Bool) → M → ℤ}
    (hdL : ∀ S, HasDegrees (d := d) (ι ⁻¹' T) (ι ⁻¹' L S) (g ∘ ι) (b S ∘ ι) (degL S)) {R : ℝ}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
    (hCR : ∀ m ∈ C, ‖ι m‖ ≤ R) (hA : IsSheared (fun _ => J) (planeShears N ι R) A)
    (hAt : IsTamedStructure (planesEmbedding (2 * r) N ι) ({m | ‖ι m‖ ≤ R} ×ˢ univ) A)
    (hAr : IsRegularFor A ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)))
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p k z, 1 / 2 ≤ ‖p.2 k‖ → A t p (joinEquiv d N (0, Pi.single k z)) =
      joinEquiv d N (0, Pi.single k (Complex.I * z)))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {Q : Set (M × (Fin N → ℂ))} {e : M × (Fin N → ℂ) → W} {φ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ}
    (hc : IsConfinedPair ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)) A e φ gα gβ Q)
    {deg : M × (Fin N → ℂ) → ℤ} (hind : HasIndices A ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)) deg)
    (o : CoherentOrientation ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))))
      ((ι ⁻¹' T) ×ˢ antidiagonal N) (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)))
    {s : Fin N → Bool} {k : Fin N} (hk : s k = false) {θ₁ : PlaneSpace E 1 → ℝ}
    (h₁ : IsResolution (range ι) η B a₁ (fun t => L (update s k (t 0)))
      (fun t => b (update s k (t 0))) (edgeSet r V s k) θ₁ r)
    (hB : IsGradedLagrangian (range ι) η B a₁)
    (hsB : IsStraightPair (d := d) (ι ⁻¹' T) (ι ⁻¹' B)) (hrB : IsRegularFor J (ι ⁻¹' T) (ι ⁻¹' B))
    {degB : M → ℤ} (hdB : HasDegrees (d := d) (ι ⁻¹' T) (ι ⁻¹' B) (g ∘ ι) (a₁ ∘ ι) degB)
    {P : Fin m → PointCondition d M} (hP : ∀ i c, IsClosed ((P i).fibre c)) {F : Type} [Field F]
    {U : DottedSpace F} (hU : HasDots F J (ι ⁻¹' T) (ι ⁻¹' B) degB P U) :
    ∃ (G : Type) (_ : Finite G)
      (e : ↥(ι ⁻¹' T ∩ ι ⁻¹' L s) ⊕ ↥(ι ⁻¹' T ∩ ι ⁻¹' L (update s k true)) ≃ G)
      (d' : Module.End F (G →₀ F)) (D : ℤ → Submodule F (G →₀ F))
      (q : (G →₀ F) →ₗ[F] (U.shift (1 : ℕ)).carrier),
      (∀ x y, d' (single (e x) 1) (e y) = signedDifferential F o A
        (single ((h.isResolved hι).vertexEquiv (ι ⁻¹' T) (x.elim (Sigma.mk _) (Sigma.mk _))) 1)
          ((h.isResolved hι).vertexEquiv (ι ⁻¹' T) (y.elim (Sigma.mk _) (Sigma.mk _)))) ∧
      (∀ v, d' (d' v) = 0) ∧ (U.shift (1 : ℕ)).IsClassMap D d' q := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact k.elim0)
  have hs0 : 0 < 2 * r := by linarith [h.pos]
  have hκ := isKahlerEmbedding_planesEmbedding (N := n + 1) hs0 hι
  have hκ₁ := isKahlerEmbedding_planesEmbedding (N := 1) hs0 hι
  have hV := h.isGradedLagrangian
  have hV₁ := h₁.isGradedLagrangian
  rw [← range_planesEmbedding hs0.ne'] at hV hV₁
  have hVr := h.isResolved hι
  have hVr₁ := h₁.isResolved hι
  have hedge := edgePart_preimage (ι := ι) h.toIsTrace s k
  have : T2Space M := hι.1.isEmbedding.t2Space
  have hex := isExactSubset_preimage hι hT hTc.isClosed
  have hflat := (hs s).flattened_fst
  have hA₁ := isSheared_edgePath (k := k) (S := fun l => s (k.succAbove l)) hA
  have hAt₁ := isTamedStructure_edgePath (k := k) (S := fun l => s (k.succAbove l)) hs0.ne'
    hι.1.contMDiff hA hAt
  obtain ⟨hr₁, hsig⟩ := hVr.exists_edgeOrientation (S := fun l => s (k.succAbove l)) (k := k) hA hI
    (hVr.isStraightPair_shift hs)
    (hVr.isTamedPath hι hJ hA hex hflat hs0 (isExactSubset_preimage hκ hV h.isClosed))
    (isAlmostComplexPath_complexStructurePath hκ) hAr
    (by
      rw [hedge]
      exact hVr₁.isStraightPair_shift fun t => hs _)
    (by
      rw [hedge]
      exact hVr₁.isTamedPath hι hJ hA₁ hex hflat hs0 (isExactSubset_preimage hκ₁ hV₁ h₁.isClosed))
    (isAlmostComplexPath_complexStructurePath hκ₁)
  rw [hedge] at hr₁ hsig
  have hκI := isAlmostComplexPath_complexStructurePath hκ
  have := hc.finite_inter.to_subtype
  obtain ⟨o₁, ho₁⟩ := hsig (fun x hx y hy => hc.finite_rigidStrips_of_hasIndices hind hκI hx hy) o
  obtain ⟨deg, hdeg⟩ : ∃ deg : M × (Fin 1 → ℂ) → ℤ,
      ∀ t m, deg (m, vertex t) = degL (update s k (t 0)) m + (1 : ℕ) :=
    ⟨fun p => degL (update s k (invFun vertex p.2 0)) p.1 + (1 : ℕ), fun t m =>
      congrArg (fun t : Fin 1 → Bool => degL (update s k (t 0)) m + _)
        (leftInverse_invFun vertex_injective t)⟩
  have hm := h₁.joinedByMotion hι hη hT hTc hTf hC hJ hsB hrB (fun t => hs _) hdB (fun t => hdL _)
    hCR hA₁ hAt₁ hr₁ hdeg
  obtain ⟨-, _, _, _, _, _, _, _, _, _, hconf⟩ := hm.symm.exists_isConfinedPair
  have := hconf.finite_inter.to_subtype
  obtain ⟨q, hq, -⟩ := (h₁.hasDots hι hη hT hTc hTf hB hC hJ hsB hrB (fun t => hs _) hdB
    (fun t => hdL _) hCR hA₁ hAt₁ hr₁ hdeg hP hU).exists_isClassMap o₁
  have h0 : update s k false = s := by rw [← hk, update_eq_self]
  let f : ↥(ι ⁻¹' T ∩ ι ⁻¹' L s) ⊕ ↥(ι ⁻¹' T ∩ ι ⁻¹' L (update s k true)) →
      Σ t : Fin 1 → Bool, ↥(ι ⁻¹' T ∩ ι ⁻¹' L (update s k (t 0))) :=
    Sum.elim (fun x => ⟨fun _ => false, x.1, by rw [h0]; exact x.2⟩) fun x => ⟨fun _ => true, x⟩
  have hf : Bijective f := by
    constructor
    · rintro (x | x) (y | y) hxy
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z => (z.2 : M)) hxy))
      · exact (Bool.false_ne_true (congrFun (congrArg Sigma.fst hxy) 0)).elim
      · exact (Bool.false_ne_true (congrFun (congrArg Sigma.fst hxy) 0).symm).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z => (z.2 : M)) hxy))
    · rintro ⟨t, x, hx⟩
      obtain ⟨b, rfl⟩ : ∃ b, t = fun _ => b :=
        ⟨t 0, funext fun i => congrArg t (Subsingleton.elim i 0)⟩
      cases b
      · exact ⟨.inl ⟨x, by rwa [h0] at hx⟩, rfl⟩
      · exact ⟨.inr ⟨x, hx⟩, rfl⟩
  refine ⟨_, this, (Equiv.ofBijective f hf).trans (hVr₁.vertexEquiv (ι ⁻¹' T)),
    signedDifferential F o₁ _, _, q, fun x y => ?_,
      LinearMap.congr_fun ((hm.symm.signedInjection F).2 o₁).1, hq⟩
  have hp : ∀ x, edgeInclusion M k (fun l => s (k.succAbove l))
      (hVr₁.vertexEquiv (ι ⁻¹' T) (f x)).1 =
        (hVr.vertexEquiv (ι ⁻¹' T) (x.elim (Sigma.mk _) (Sigma.mk _))).1 := by
    rintro (x | x)
    · refine Prod.ext rfl ((insertPlane_vertex k s fun _ => false).trans ?_)
      rw [h0]
      rfl
    · exact Prod.ext rfl (insertPlane_vertex k s fun _ => true)
  refine (countMap_single_apply (fun x y => (o₁.signedCount _ x y (fun _ => True) : F)) _ _).trans
    (Eq.trans (congrArg Int.cast ?_) (countMap_single_apply
      (fun x y => (o.signedCount A x y (fun _ => True) : F)) _ _).symm)
  exact ho₁ _ _ _ _ (hp y) (hp x)

end SymplecticKhovanov
