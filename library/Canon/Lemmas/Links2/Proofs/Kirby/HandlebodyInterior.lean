/-
The openly embedded handlebodies of the proofs as interiors of official 2-handlebodies.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.Kirby.TwoHandlebodyTransfer
import Canon.Lemmas.Links2.Proofs.Kirby.TubePush
import Canon.Lemmas.Links2.Proofs.Knot.TubeFramings
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.DualExterior
import Canon.Lemmas.Topology.CompactQuotient
import Canon.RozanskyWitten.Proofs.FramingDefect.Signature.BoxForms

/-!
# The interior of a 2-handlebody

In the proofs the handlebody of a framed link of `ℝ³` is a subset of a 4-dimensional space: an open
ball with open handles `ℂ × ℂ`, all openly embedded
(`ConjectureProofs.FramingDefect.handlebody`).  The official notion `Kirby.IsTwoHandlebody` is a
relation between a framed link of the 3-sphere and a compact 4-manifold with boundary.  For every
framed link, every such embedding in a space and every official 2-handlebody of the link, the subset
is homeomorphic to the interior of the 2-handlebody.

## Main results

* `Published2.Links.Kirby.nonempty_homeomorph_handlebody`: the comparison.
* `Published2.Links.Kirby.isOpenHandlebodyEmbedding_interior`,
  `Published2.Links.Kirby.handlebody_eq_interior`: the interior of a 2-handlebody is an openly
  embedded handlebody.
-/

noncomputable section

open Set Metric Topology Real
open scoped Manifold ContDiff

namespace Published2.Links.Kirby

open Canon (SpatialFramedLink toSphereThree unitPoint)
open Canon.Link (collarRadius collarRadius_mem)
open ConjectureProofs.FramingDefect (handlebody)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ### Handlebodies with the same tubes -/

section Comparison

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {F : SpatialFramedLink}
  {S : Finset (Fin F.numComponents)} {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : E4 → M} {σ : {i // i ∉ S} → ℂ × ℂ → M} {ψ' : E4 → M'} {σ' : {i // i ∉ S} → ℂ × ℂ → M'}

/-- The points of the ball and of the handles of an embedded handlebody. -/
def pieces (F : SpatialFramedLink) (S : Finset (Fin F.numComponents))
    (Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : E4 → M)
    (σ : {i // i ∉ S} → ℂ × ℂ → M) :
    ↥(F.toLink.dottedBall S Δ) ⊕ (_ : {i // i ∉ S}) × ℂ × ℂ → M :=
  Sum.elim (fun x => ψ x) fun p => σ p.1 p.2

omit [TopologicalSpace M] in
/-- The ball and the handles make up the handlebody. -/
theorem range_pieces :
    range (pieces F S Δ ψ σ) = ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i) := by
  rw [pieces, Sum.elim_range, image_eq_range, range_sigma_eq_iUnion_range]

/-- The ball meets the handles in the same points in all embeddings with the same tubes. -/
theorem eq_handle_of_eq (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ)
    (h' : F.IsOpenHandlebodyEmbedding S τ Δ ψ' σ') {x : E4} (hx : x ∈ F.toLink.dottedBall S Δ)
    {i : {i // i ∉ S}} {p : ℂ × ℂ} (e : ψ x = σ i p) : ψ' x = σ' i p := by
  have hp : 1 < ‖p.1‖ := (h.handle_mem_image_ball_iff i p).1 ⟨x, hx, e⟩
  obtain ⟨t, ht, he⟩ := h.exists_collar i hp
  rw [h.ball_injective hx (h.smul_mem_dottedBall i t p.2
    (Ioo_subset_Ico_self (collarRadius_mem hp))) (e.trans he), ← h'.attach i t p.2 ‖p.1‖ hp, ← ht]

/-- The ball and the handles are glued in the same way in all embeddings with the same tubes. -/
theorem pieces_eq_of_eq (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ)
    (h' : F.IsOpenHandlebodyEmbedding S τ Δ ψ' σ')
    {a b : ↥(F.toLink.dottedBall S Δ) ⊕ (_ : {i // i ∉ S}) × ℂ × ℂ}
    (e : pieces F S Δ ψ σ a = pieces F S Δ ψ σ b) :
    pieces F S Δ ψ' σ' a = pieces F S Δ ψ' σ' b := by
  rcases a with x | ⟨i, p⟩ <;> rcases b with y | ⟨j, q⟩
  · rw [Subtype.ext (h.ball_injective x.2 y.2 e)]
  · exact eq_handle_of_eq h h' x.2 e
  · exact (eq_handle_of_eq h h' y.2 e.symm).symm
  · obtain ⟨rfl, rfl⟩ := h.handle_injective i j p q e
    rfl

/-- The ball and the handles are glued by an open map. -/
theorem isQuotientMap_pieces (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) :
    IsQuotientMap (rangeFactorization (pieces F S Δ ψ σ)) := by
  have ho : IsOpenMap (pieces F S Δ ψ σ) := h.isOpenEmbedding_ball.isOpenMap.sumElim
    (isOpenMap_sigma.2 fun i => (h.isOpenEmbedding_handle i).isOpenMap)
  have hc : Continuous (pieces F S Δ ψ σ) := h.isOpenEmbedding_ball.continuous.sumElim
    (continuous_sigma fun i => (h.isOpenEmbedding_handle i).continuous)
  exact (ho.codRestrict _).isQuotientMap (hc.codRestrict _) rangeFactorization_surjective

/-- Two openly embedded handlebodies with the same tubes are homeomorphic. -/
theorem nonempty_homeomorph_of_tubes (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ)
    (h' : F.IsOpenHandlebodyEmbedding S τ Δ ψ' σ') :
    Nonempty (↥(ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i)) ≃ₜ
      ↥(ψ' '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ' i))) := by
  rw [← range_pieces, ← range_pieces]
  exact ⟨(isQuotientMap_pieces h).homeomorphOfKerEq (isQuotientMap_pieces h') fun a b =>
    ⟨fun e => Subtype.ext (pieces_eq_of_eq h h' (congrArg Subtype.val e)),
      fun e => Subtype.ext (pieces_eq_of_eq h' h (congrArg Subtype.val e))⟩⟩

end Comparison

/-! ### The interior of a 2-handlebody -/

section Interior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {W : Type} {g : E4 → W} {η : Fin n → ℂ × ℂ → W}

/-- The open handle `ℂ × ℂ` in the interior of a 2-handlebody: over the unit disc it fills the
handle without its outer boundary, and further outside it follows the cone over the tube. -/
def openHandle (T : Knot.Tube L) (g : E4 → W) (η : Fin n → ℂ × ℂ → W) (i : Fin n) (p : ℂ × ℂ) : W :=
  if ‖p.1‖ ≤ 1 then η i (push p) else g (conePoint T i (push p))

/-- The part of an open handle over the unit disc. -/
theorem openHandle_of_le (i : Fin n) {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 1) :
    openHandle T g η i p = η i (push p) := if_pos hp

/-- The part of an open handle in the ball. -/
theorem openHandle_of_lt (i : Fin n) {p : ℂ × ℂ} (hp : 1 < ‖p.1‖) :
    openHandle T g η i p = g (pushBall T (conePoint T i p)) := by
  rw [openHandle, if_neg hp.not_ge, pushBall_conePoint T i hp]

/-- Over the unit disc the push has values in the handle. -/
theorem push_mem {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 1) :
    push p ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
  ⟨mem_closedBall_zero_iff.2 hp, mem_closedBall_zero_iff.2 (norm_push_snd_lt hp).le⟩

/-- The cones over the tubes are in the open ball. -/
theorem conePoint_mem_ball (i : Fin n) {p : ℂ × ℂ} (hp : 1 < ‖p.1‖) :
    conePoint T i p ∈ ball (0 : E4) 1 := by
  rw [mem_ball_zero_iff, norm_conePoint]
  exact (collarRadius_mem hp).2

/-- The open ball is carried into itself. -/
theorem pushBall_mem {x : E4} (hx : x ∈ ball (0 : E4) 1) : pushBall T x ∈ ball (0 : E4) 1 := by
  rwa [mem_ball_zero_iff, norm_pushBall, ← mem_ball_zero_iff]

variable [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- Continuous injective maps of open subsets of a 4-dimensional vector space are open. -/
theorem isOpenEmbedding_of_injective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 4) {U : Set E} (hU : IsOpen U) {f : U → W}
    (hc : Continuous f) (hi : Function.Injective f) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hc hi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := E) (F := E4)
      (ι := fun x : EuclideanHalfSpace 4 => x.1) (by simp [hE]) continuous_subtype_val
      Subtype.val_injective (fun p => ?_) (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hc hi)
  have : Nonempty U := ⟨p⟩
  exact ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩

variable [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  (h : Lasagna.IsHandleMaps o T g η)

include h in
/-- The open handles are continuous. -/
theorem continuous_openHandle (i : Fin n) : Continuous (openHandle T g η i) := by
  refine continuous_if_le continuous_fst.norm continuous_const
    ((h.continuousOn_handle i).comp continuous_push.continuousOn fun p hp => push_mem hp)
    (h.continuousOn_ball.comp ((continuousOn_conePoint T i).comp continuous_push.continuousOn
      fun p hp => hp) fun p hp => ?_) fun p hp => ?_
  · rw [mem_closedBall_zero_iff, norm_conePoint, push_fst]
    rcases eq_or_lt_of_le (show 1 ≤ ‖p.1‖ from hp) with h1 | h1
    · rw [← h1, Canon.Link.collarRadius_one]
    · exact (collarRadius_mem h1).2.le
  · refine ((h.ball_eq_handle_iff ?_ (push_mem hp.le)).2 ⟨hp, ?_⟩).symm
    · rw [norm_conePoint, push_fst, hp, Canon.Link.collarRadius_one]
    · rw [conePoint, push_fst, hp, Canon.Link.collarRadius_one, one_smul]

include h in
/-- The part of an open handle over the unit disc is off the ball. -/
theorem handle_push_ne (i : Fin n) {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 1) {x : E4}
    (hx : x ∈ ball (0 : E4) 1) : g (pushBall T x) ≠ η i (push p) := fun e => by
  have hx' := mem_ball_zero_iff.1 (pushBall_mem (T := T) hx)
  obtain ⟨-, he⟩ := (h.ball_eq_handle_iff hx'.le (push_mem hp)).1 e
  rw [he, mem_sphere_zero_iff_norm.1 (T i _).2] at hx'
  exact lt_irrefl _ hx'

include h in
/-- The open handles are disjoint and embedded. -/
theorem openHandle_eq {i j : Fin n} {p q : ℂ × ℂ}
    (e : openHandle T g η i p = openHandle T g η j q) : i = j ∧ p = q := by
  rcases le_or_gt ‖p.1‖ 1 with hp | hp <;> rcases le_or_gt ‖q.1‖ 1 with hq | hq
  · rw [openHandle_of_le i hp, openHandle_of_le j hq,
      h.handle_eq_handle_iff (push_mem hp) (push_mem hq)] at e
    exact ⟨e.1, push_injective e.2⟩
  · rw [openHandle_of_le i hp, openHandle_of_lt j hq] at e
    exact absurd e.symm (handle_push_ne h i hp (conePoint_mem_ball j hq))
  · rw [openHandle_of_lt i hp, openHandle_of_le j hq] at e
    exact absurd e (handle_push_ne h j hq (conePoint_mem_ball i hp))
  · rw [openHandle_of_lt i hp, openHandle_of_lt j hq] at e
    exact conePoint_injective T hp hq (pushBall_injective T (h.injOn_ball
      (ball_subset_closedBall (pushBall_mem (conePoint_mem_ball i hp)))
      (ball_subset_closedBall (pushBall_mem (conePoint_mem_ball j hq))) e))

include h in
/-- The open handles and the open ball fill the interior of the 2-handlebody. -/
theorem image_union_range_openHandle :
    (g ∘ pushBall T) '' ball 0 1 ∪ ⋃ i, range (openHandle T g η i) = (𝓡∂ 4).interior W := by
  obtain ⟨φ, hφ⟩ := id h
  rw [image_comp, image_pushBall, ← (𝓡∂ 4).compl_boundary, FurtherNotions.SpinSurface.boundary_eq hφ]
  have hmem : ∀ i (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ < 1 → η i q ∈ range (openHandle T g η i) :=
    fun i q h1 h2 => by
      obtain ⟨p, rfl⟩ := exists_push_eq (Or.inr h2)
      exact ⟨p, openHandle_of_le i h1⟩
  refine Subset.antisymm ?_ fun x hx => ?_
  · have hball : ∀ y ∈ ball (0 : E4) 1, g y ∉
        (fun x : sphere (0 : E4) 1 => g x) '' T.exterior ∪
          ⋃ i, η i '' (closedBall 0 1 ×ˢ sphere 0 1) := by
      rintro y hy (⟨z, -, e⟩ | hm)
      · have := h.injOn_ball (sphere_subset_closedBall z.2) (ball_subset_closedBall hy) e
        exact (mem_ball_zero_iff.1 hy).ne (this ▸ mem_sphere_zero_iff_norm.1 z.2)
      · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hm
        obtain ⟨-, he⟩ := (h.ball_eq_handle_iff (mem_ball_zero_iff.1 hy).le
          ⟨hq.1, sphere_subset_closedBall hq.2⟩).1 e.symm
        exact (mem_ball_zero_iff.1 hy).ne (he ▸ mem_sphere_zero_iff_norm.1 (T i _).2)
    rintro _ (⟨y, hy, rfl⟩ | hm)
    · exact hball y hy
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hm
      rcases lt_or_ge 1 ‖p.1‖ with hp | hp
      · rw [openHandle_of_lt i hp]
        exact hball _ (pushBall_mem (conePoint_mem_ball i hp))
      rw [openHandle_of_le i hp]
      rintro (⟨z, hz, e⟩ | hm)
      · obtain ⟨-, he⟩ := (h.ball_eq_handle_iff (mem_sphere_zero_iff_norm.1 z.2).le
          (push_mem hp)).1 e
        rw [Subtype.ext he, T.apply_mem_exterior_iff] at hz
        exact (norm_push_snd_lt hp).not_ge hz
      · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hm
        obtain ⟨-, he⟩ := (h.handle_eq_handle_iff ⟨hq.1, sphere_subset_closedBall hq.2⟩
          (push_mem hp)).1 e
        exact (norm_push_snd_lt hp).ne (he ▸ mem_sphere_zero_iff_norm.1 hq.2)
  · rcases FurtherNotions.SpinSurface.exists_ball_or_handle hφ x with ⟨y, hy, rfl⟩ | ⟨i, q, hq, rfl⟩
    · rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h1 | h1
      · exact .inl ⟨y, mem_ball_zero_iff.2 h1, rfl⟩
      · let z : sphere (0 : E4) 1 := ⟨y, mem_sphere_zero_iff_norm.2 h1⟩
        have hz : z ∈ T.openTube := not_not.1 fun hz => hx (.inl ⟨z, hz, rfl⟩)
        obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hz
        refine .inr (mem_iUnion.2 ⟨i, ?_⟩)
        rw [show y = T i (t, w) from congrArg Subtype.val e.symm,
          h.ball_tube i t (mem_ball_zero_iff.1 hw).le]
        exact hmem i _ (Circle.norm_coe _).le (mem_ball_zero_iff.1 hw)
    · refine .inr (mem_iUnion.2 ⟨i, hmem i q (mem_closedBall_zero_iff.1 hq.1)
        ((mem_closedBall_zero_iff.1 hq.2).lt_of_ne fun h1 => hx (.inr (mem_iUnion.2
          ⟨i, q, ⟨hq.1, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩)))⟩)

end Interior

section Embedding

variable {F : SpatialFramedLink}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) F.numComponents}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : E4 → W}
  {η : Fin F.numComponents → ℂ × ℂ → W}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The ball without dots. -/
theorem dottedBall_empty (F : SpatialFramedLink)
    (Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)) :
    F.toLink.dottedBall ∅ Δ = ball (0 : E4) 1 := by
  simp [Canon.Link.dottedBall, Canon.Link.pushedDiscs]

/-- **A 2-handlebody contains an openly embedded handlebody.**  Let the tube `T` be that of the
open tubes `τ` of a framed link of `ℝ³`, seen in the 3-sphere.  Then the ball and the open handles
are an openly embedded handlebody of the framed link in the 2-handlebody of the tube. -/
theorem isOpenHandlebodyEmbedding_interior (h : Lasagna.IsHandleMaps o T g η)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (hT : ∀ i t z, toSphereThree (τ i (t, z)) = T i (2 * π * t, z)) :
    F.IsOpenHandlebodyEmbedding ∅ τ Δ (g ∘ pushBall T) fun i => openHandle T g η i.1 where
  tubes := hτ
  discs := ⟨by simp, by simp, by simp, by simp⟩
  isOpenEmbedding_ball := by
    rw [dottedBall_empty]
    refine isOpenEmbedding_of_injective finrank_euclideanSpace_fin isOpen_ball ?_ fun x y e => ?_
    · exact h.continuousOn_ball.comp_continuous
        (continuousOn_iff_continuous_domRestrict.1 (continuousOn_pushBall T))
        fun x => ball_subset_closedBall (pushBall_mem x.2)
    · exact Subtype.ext (pushBall_injective T (h.injOn_ball
        (ball_subset_closedBall (pushBall_mem x.2)) (ball_subset_closedBall (pushBall_mem y.2)) e))
  isOpenEmbedding_handle i := by
    have h1 := isOpenEmbedding_of_injective (W := W) (E := ℂ × ℂ)
      (by simp [Complex.finrank_real_complex]) isOpen_univ
      (f := fun p => openHandle T g η i.1 p)
      ((continuous_openHandle h i.1).comp continuous_subtype_val)
      fun p q e => Subtype.ext (openHandle_eq h e).2
    exact h1.comp (Homeomorph.Set.univ (ℂ × ℂ)).symm.isOpenEmbedding
  attach i t z r hr := by
    have hr0 : (0 : ℝ) < r := by linarith
    have hn : ‖((r : ℂ) * unitPoint t, z).1‖ = r := by
      show ‖(r : ℂ) * unitPoint t‖ = r
      rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
    rw [openHandle_of_lt i.1 (hn.symm ▸ hr), conePoint, hn, hT]
    simp only [Function.comp_apply]
    rw [Complex.arg_real_mul _ hr0, unitPoint, T.apply_arg_exp]
  handle_injective i j p q e := (openHandle_eq h e).imp_left Subtype.ext
  core_notMem i p hp := by
    rw [dottedBall_empty, openHandle_of_le i.1 hp]
    rintro ⟨x, hx, e⟩
    exact handle_push_ne h i.1 hp hx e

/-- **The interior of a 2-handlebody is an openly embedded handlebody.** -/
theorem handlebody_eq_interior (h : Lasagna.IsHandleMaps o T g η) :
    handlebody F Δ (g ∘ pushBall T) (fun i => openHandle T g η i.1) = (𝓡∂ 4).interior W := by
  rw [← image_union_range_openHandle h, handlebody, dottedBall_empty]
  congr 1
  ext x
  simp

/-- **Handlebodies.**  Let a framed link `F` of `ℝ³` have a handlebody openly embedded in a space
`M`, and let `(W, o)` be an official 2-handlebody of `F`, seen as a framed link of the 3-sphere in
period `2π`.  Then the handlebody in `M` is homeomorphic to the interior of `W`. -/
theorem nonempty_homeomorph_handlebody {M : Type} [TopologicalSpace M] {ψ : E4 → M}
    {σ : {i // i ∉ (∅ : Finset (Fin F.numComponents))} → ℂ × ℂ → M}
    (h : F.IsOpenHandlebodyEmbedding ∅ τ Δ ψ σ)
    (hW : Kirby.IsTwoHandlebody (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere W o) :
    Nonempty (handlebody F Δ ψ σ ≃ₜ (𝓡∂ 4).interior W) := by
  obtain ⟨-, T₀, hT₀, φ₀, g₀, η₀, h₀⟩ := hW
  obtain ⟨T, hT, hf⟩ := (OpenTubeFamily.hasTubeFramings_iff (Equiv.refl _)).1 h.tubes
  obtain ⟨φ, g, η, hφ⟩ := h₀.exists_of_isotopicB T.toSphere (Equiv.refl _) (fun _ => false)
    (.of_eq (Knot.Link.ext fun _ _ => rfl)) fun k => (hf k).trans (hT₀ k).symm
  have hm : Lasagna.IsHandleMaps o T.toSphere g η := ⟨φ, hφ⟩
  rw [← handlebody_eq_interior (F := F) (Δ := Δ) hm]
  exact nonempty_homeomorph_of_tubes h (isOpenHandlebodyEmbedding_interior hm h.tubes
    fun i t z => by
      rw [Knot.toSphereThree_eq_stereoInv]
      exact congrArg Knot.stereoInv (hT i t z))

end Embedding

end Published2.Links.Kirby

end
