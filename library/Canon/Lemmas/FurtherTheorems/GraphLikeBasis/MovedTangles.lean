/-
Tangles of a planar handlebody that are moved to each other have one vector.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.IsotopicTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation
import Canon.Lemmas.FurtherNotions.TransverseEnds.DirectedLinks

/-!
# Moved tangles have one vector

A handlebody is presented as a rounded product in a thickened surface.  A diffeomorphism of the
thickened surface which is the identity off a compact part of the inside of the product comes from
one of the handlebody, so it does not change the vector of a tangle.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_diffeomorph_comp`: the diffeomorphism of the handlebody.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_mk_eq_of_isMoved`: what a tangle is moved
  to is a tangle with the same vector.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.mk_eq_mk_of_isMoved`: the vectors are equal.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Embedded

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX]
  {I : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold I ∞ X]
  {EW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW] [FiniteDimensional ℝ EW]
  {HW : Type*} [TopologicalSpace HW]
  {J : ModelWithCorners ℝ EW HW} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace HW W]
  [IsManifold J ∞ W]

/-- **A diffeomorphism supported inside an embedded manifold comes from the manifold.** -/
theorem exists_diffeomorph_comp {oX : Manifold.Orientation I X} {oW : Manifold.Orientation J W}
    {κ : X → W} (hκ : ContMDiff I J ∞ κ) (hinj : Injective κ) (hκo : oX.Preserves oW κ)
    {K : Set W} (hK : IsCompact K) (hKr : K ⊆ range κ) (hKi : ∀ y, κ y ∈ K → I.IsInteriorPoint y)
    {Θ : W ≃ₘ^∞⟮J, J⟯ W} (hΘo : oW.Preserves oW Θ) (hΘ : ∀ x ∉ K, Θ x = x) :
    ∃ φ : X ≃ₘ^∞⟮I, I⟯ X, oX.Preserves oX φ ∧ ∀ y, κ (φ y) = Θ (κ y) := by
  -- the diffeomorphism keeps `K`, and so does its inverse
  have hmem : ∀ x, Θ x ∈ K ↔ x ∈ K := fun x => by
    refine ⟨fun h => by_contra fun hx => hx (hΘ x hx ▸ h), fun h => by_contra fun hx => ?_⟩
    have h1 : Θ x = x := Θ.injective (hΘ _ hx)
    exact hx (by rwa [h1])
  have hex : ∀ y, ∃ z, κ z = Θ (κ y) := fun y => by
    by_cases hy : κ y ∈ K
    · exact hKr ((hmem _).2 hy)
    · exact ⟨y, (hΘ _ hy).symm⟩
  choose φ hφ using hex
  have hsurj : Surjective φ := fun z => by
    by_cases hz : κ z ∈ K
    · obtain ⟨y, hy⟩ := hKr ((hmem (Θ.symm (κ z))).1 (by rwa [Θ.apply_symm_apply]))
      exact ⟨y, hinj (by rw [hφ, hy, Θ.apply_symm_apply])⟩
    · exact ⟨z, hinj (by rw [hφ, hΘ _ hz])⟩
  have hφi : Injective φ := fun y z h => hinj (Θ.injective
    (show Θ (κ y) = Θ (κ z) by rw [← hφ, ← hφ, h]))
  have hoff : ∀ y, κ y ∉ K → φ =ᶠ[𝓝 y] id := fun y hy => by
    filter_upwards [hκ.continuous.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds hy)] with z hz
    exact hinj ((hφ z).trans (hΘ _ hz))
  have hcomp : κ ∘ φ = Θ ∘ κ := funext hφ
  have hld : IsLocalDiffeomorph I I ∞ φ := fun y => by
    by_cases hy : κ y ∈ K
    · have hκl : ∀ z, κ z ∈ K → IsLocalDiffeomorphAt I J ∞ κ z := fun z hz =>
        (hκo z).isLocalDiffeomorphAt (hKi z hz) (Filter.Eventually.of_forall fun y => hκ y)
      refine Manifold.isLocalDiffeomorphAt_of_comp_left hinj
        (hκl (φ y) (by rw [hφ]; exact (hmem _).2 hy)) ?_
      rw [hcomp]
      exact IsLocalDiffeomorphAt.comp J W (hκl y hy) (Θ.isLocalDiffeomorph _)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl I X ∞).isLocalDiffeomorph y) (hoff y hy).symm
  refine ⟨hld.diffeomorphOfBijective ⟨hφi, hsurj⟩, fun y => ?_, hφ⟩
  refine (hκo (φ y)).of_comp_left ?_ (hκ.mdifferentiable (by simp) _)
    ((hld y).contMDiffAt.mdifferentiableAt (by simp))
  rw [hcomp]
  exact (hΘo _).comp (hκo y) (Θ.mdifferentiable (by simp) _) (hκ.mdifferentiable (by simp) _)

end Embedded

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : Skein.StripGraph F nV nE}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {S E : ExtendedSurface}
  {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ} {p : ℕ} {A : ℂˣ} {T T' : Set H.toBordismB.carrier}
  {L : Set (F × ℝ)}

/-- **Moved tangles are tangles.** -/
theorem IsMoved.isTangle (hT : P.IsTangle H.toBordismB.outCollar T)
    (hm : IsMoved H.toBordismB.orientation {x | (𝓡∂ (2 + 1)).IsInteriorPoint x} T T') :
    P.IsTangle H.toBordismB.outCollar T' := by
  obtain ⟨K, Θ, hK, hKO, -, hΘ, rfl⟩ := hm
  obtain ⟨hL, ε, hε, hεT⟩ := hT
  have hb : ∀ y, H.toBordismB.outCollar (Manifold.halfLineMk 0, y) ∉ K := fun y hy =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hKO hy)
      ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff _).2 (by simp))
  obtain ⟨δ, hδ, hout⟩ :=
    FurtherNotions.ColouredCylinder.exists_outCollar_notMem H.toBordismB hK.isClosed hb
  refine ⟨hL.map_diffeomorph Θ fun i t _ => hΘ _ (hb _), min ε δ, lt_min hε hδ, fun q hq => ?_⟩
  rw [← hεT q (hq.trans_le (min_le_left _ _))]
  have hfix := hΘ _ (hout q (hq.trans_le (min_le_right _ _)))
  exact ⟨fun ⟨y, hy, he⟩ => Θ.injective (he.trans hfix.symm) ▸ hy, fun hy => ⟨_, hy, hfix⟩⟩

section Planar

variable (h : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
  (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
include h hρ hr h0

/-- The inside of a planar handlebody. -/
theorem IsFlatPresentation.isInteriorPoint_iff (y : H.toBordismB.carrier) :
    (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1 :=
  isInteriorPoint_iff_sq_lt h.contMDiff h.injective (fun y => by
    obtain ⟨B, hB, -⟩ := h.preserves y
    rw [show (⇑(mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y)) = B from
      funext fun v => (hB v).symm]
    exact B.bijective) hρ hr h0 y

/-- A tangle that is moved inside the rounded product is moved inside the handlebody. -/
theorem IsFlatPresentation.exists_isMoved
    (hm : IsMoved (Skein.thickenedOrientation o) {q | q.2 ^ 2 < ρ q.1} (κ '' T) L) :
    ∃ T', κ '' T' = L ∧
      IsMoved H.toBordismB.orientation {x | (𝓡∂ (2 + 1)).IsInteriorPoint x} T T' := by
  obtain ⟨K, Θ, hK, hKO, hΘo, hΘ, rfl⟩ := hm
  have hint := h.isInteriorPoint_iff hρ hr h0
  obtain ⟨φ, hφo, hφ⟩ := exists_diffeomorph_comp h.contMDiff h.injective h.preserves hK
    (fun q hq => hr.superset (show q.2 ^ 2 ≤ ρ q.1 from (hKO hq).le))
    (fun y hy => (hint y).2 (hKO hy)) hΘo hΘ
  refine ⟨φ '' T, ?_, κ ⁻¹' K, φ, (hK.isClosed.preimage h.contMDiff.continuous).isCompact,
    fun y hy => (hint y).2 (hKO hy), hφo, fun y hy => h.injective ((hφ y).trans (hΘ _ hy)), rfl⟩
  rw [image_image, image_image]
  exact image_congr fun y _ => hφ y

end Planar

variable [IsEmpty E.surface.carrier]

/-- **A tangle that is moved inside the rounded product** becomes a tangle with the same vector. -/
theorem IsFlatPresentation.exists_mk_eq_of_isMoved (hu : HasUniqueValues p A)
    (h : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    (hT : P.IsTangle H.toBordismB.outCollar T)
    (hm : IsMoved (Skein.thickenedOrientation o) {q | q.2 ^ 2 < ρ q.1} (κ '' T) L) :
    ∃ (T' : Set H.toBordismB.carrier) (hT' : P.IsTangle H.toBordismB.outCollar T'),
      κ '' T' = L ∧ PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  obtain ⟨T', h1, h2⟩ := h.exists_isMoved hρ hr h0 hm
  exact ⟨T', h2.isTangle hT, h1, mk_eq_mk_of_isMoved hu hT _ h2⟩

/-- Tangles that are moved to each other inside the rounded product have one vector. -/
theorem IsFlatPresentation.mk_eq_mk_of_isMoved (hu : HasUniqueValues p A)
    (h : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    (hT : P.IsTangle H.toBordismB.outCollar T) (hT' : P.IsTangle H.toBordismB.outCollar T')
    (hm : IsMoved (Skein.thickenedOrientation o) {q | q.2 ^ 2 < ρ q.1} (κ '' T) (κ '' T')) :
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
      PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  obtain ⟨T'', hT'', h1, h2⟩ := h.exists_mk_eq_of_isMoved hu hρ hr h0 hT hm
  obtain rfl := h.injective.image_injective h1
  exact h2

end FurtherTheorems.GraphLikeBasis
