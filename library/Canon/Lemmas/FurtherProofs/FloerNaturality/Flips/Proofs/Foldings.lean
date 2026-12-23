/-
Surfaces folded along a circle.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ChangeOfCoordinates
import Mathlib.Analysis.Convex.Gauge

/-!
# Surfaces folded along a circle

The double of a surface without an open disc is folded to the surface along the boundary of the
disc. Each half of the double is a copy of the part of the surface off the disc. Closed sets off
the disc that do not separate the surface have copies that do not separate the double.

## Main definitions

* `FurtherProofs.FloerNaturality.IsFolding`: maps that fold a surface;
* `FurtherProofs.FloerNaturality.IsHalf`: the copies of the folded surface.

## Main results

* `FurtherProofs.FloerNaturality.exists_radialRetraction`: retractions to the part off a disc;
* `FurtherProofs.FloerNaturality.IsFolding.exists_isHalf`: the halves are copies;
* `FurtherProofs.FloerNaturality.IsFolding.isConnected_compl`: sets that do not separate.
-/

noncomputable section

open Set Function Metric Topology Canon
open scoped Manifold ContDiff Pointwise

namespace FurtherProofs.FloerNaturality

/-- **Radial retractions.** A space without a point of an open disc retracts to the part off the
disc. -/
theorem exists_radialRetraction {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [TopologicalSpace M] [T2Space M] {d : E → M} (hd : IsOpenEmbedding d) {w : E}
    {s : ℝ} (hw : w ∈ ball 0 s) : ∃ ρ : M → M, ContinuousOn ρ {d w}ᶜ ∧
      (∀ x ∉ d '' ball 0 s, ρ x = x) ∧ ∀ x ∈ d '' ball 0 s, x ≠ d w → ρ x ∈ d '' sphere 0 s := by
  have hs : s ≠ 0 := (pos_of_mem_ball hw).ne'
  have hw' : ball (-w) s ∈ 𝓝 (0 : E) :=
    isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using hw)
  set g : E → ℝ := fun y => gauge (ball (-w) s) (y - w)
  have hgc : Continuous g := (continuous_gauge (convex_ball _ _) hw').comp (by fun_prop)
  have hg1 : ∀ y, g y < 1 ↔ y ∈ ball 0 s := fun y => by
    rw [gauge_lt_one_iff_mem_interior (convex_ball _ _) hw', isOpen_ball.interior_eq]
    simp [dist_eq_norm]
  have hg0 : ∀ y, y ≠ w → 0 < g y := fun y hy =>
    (gauge_pos (absorbent_nhds_zero hw')
      ((NormedSpace.isVonNBounded_iff ℝ).2 isBounded_ball)).2 (sub_ne_zero.2 hy)
  let k : E → E := fun y => w + (min 1 (g y))⁻¹ • (y - w)
  have hk : ∀ y, y ≠ w → ContinuousAt k y := fun y hy => by
    have h : min 1 (g y) ≠ 0 := (lt_min one_pos (hg0 y hy)).ne'
    exact continuousAt_const.add (((continuous_const.min hgc).continuousAt.inv₀ h).smul
      (by fun_prop))
  have hk1 : ∀ y ∉ ball 0 s, k y = y := fun y hy => by
    simp only [k]
    rw [min_eq_left (not_lt.1 ((hg1 y).not.2 hy)), inv_one, one_smul, add_sub_cancel]
  have hk2 : ∀ y ∈ ball 0 s, y ≠ w → k y ∈ sphere 0 s := fun y hy hyw => by
    have h0 := hg0 y hyw
    have h1 : gauge (ball (-w) s) ((g y)⁻¹ • (y - w)) = 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.2 h0.le), smul_eq_mul]
      exact inv_mul_cancel₀ h0.ne'
    rw [gauge_eq_one_iff_mem_frontier (convex_ball _ _) hw', frontier_ball _ hs] at h1
    simp only [k]
    rw [min_eq_right ((hg1 y).2 hy).le, mem_sphere_zero_iff_norm]
    rwa [mem_sphere_iff_norm, sub_neg_eq_add, add_comm] at h1
  have hρ : ∀ y, extend d (d ∘ k) id (d y) = d (k y) := hd.injective.extend_apply _ _
  have hout : ∀ x ∉ d '' ball 0 s, extend d (d ∘ k) id x = x := fun x hx => by
    by_cases h : x ∈ range d
    · obtain ⟨y, rfl⟩ := h
      rw [hρ, hk1 y fun hy => hx ⟨y, hy, rfl⟩]
    · exact extend_apply' _ _ _ h
  refine ⟨extend d (d ∘ k) id, fun x hx => ContinuousAt.continuousWithinAt ?_, hout, ?_⟩
  · by_cases h : x ∈ range d
    · obtain ⟨y, rfl⟩ := h
      rw [← hd.continuousAt_iff, show extend d (d ∘ k) id ∘ d = d ∘ k from funext hρ]
      exact hd.continuous.continuousAt.comp (hk y fun h => hx (congrArg d h))
    · have hO : IsOpen (d '' closedBall 0 s)ᶜ :=
        ((isCompact_closedBall _ _).image hd.continuous).isClosed.isOpen_compl
      refine continuousAt_id.congr ?_
      filter_upwards [hO.mem_nhds fun ⟨y, _, hy⟩ => h ⟨y, hy⟩] with z hz
      exact (hout z fun h => hz (image_mono ball_subset_closedBall h)).symm
  · rintro _ ⟨y, hy, rfl⟩ hyw
    exact ⟨k y, hk2 y hy fun h => hyw (congrArg d h), (hρ y).symm⟩

variable {F D : BasedSurface}

/-- The map `q` folds the surface `D` along a circle. Its halves `A` and `B` are copies of the
surface `F` without the open disc of radius `r` of the plane `d`. -/
structure IsFolding (q : D → F) (A B : Set D) (d : EuclideanSpace ℝ (Fin 2) → F) (r : ℝ) :
    Prop where
  continuous : Continuous q
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  union_eq : A ∪ B = univ
  inter_eq : A ∩ B = q ⁻¹' (d '' sphere 0 r)
  injOn_left : InjOn q A
  injOn_right : InjOn q B
  image_left : q '' A = (d '' ball 0 r)ᶜ
  image_right : q '' B = (d '' ball 0 r)ᶜ
  isLocalDiffeomorphAt : ∀ y, q y ∉ d '' sphere 0 r → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ q y

/-- The map `u` copies the surface without the open disc of radius `r` to the half `A` of the
surface that is folded by `q`. -/
structure IsHalf (q : D → F) (A : Set D) (d : EuclideanSpace ℝ (Fin 2) → F) (r : ℝ) (u : F → D) :
    Prop where
  continuousOn : ContinuousOn u (d '' ball 0 r)ᶜ
  image_eq : u '' (d '' ball 0 r)ᶜ = A
  apply_eq : ∀ x ∉ d '' ball 0 r, q (u x) = x
  isLocalDiffeomorphAt : ∀ x ∉ d '' closedBall 0 r, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ u x

namespace IsFolding

variable {q : D → F} {A B : Set D} {d : EuclideanSpace ℝ (Fin 2) → F} {r : ℝ}

/-- The halves are exchanged. -/
theorem symm (h : IsFolding q A B d r) : IsFolding q B A d r where
  continuous := h.continuous
  isClosed_left := h.isClosed_right
  isClosed_right := h.isClosed_left
  union_eq := (union_comm _ _).trans h.union_eq
  inter_eq := (inter_comm _ _).trans h.inter_eq
  injOn_left := h.injOn_right
  injOn_right := h.injOn_left
  image_left := h.image_right
  image_right := h.image_left
  isLocalDiffeomorphAt := h.isLocalDiffeomorphAt

/-- **The first half** is a copy of the folded surface. -/
theorem exists_isHalf (h : IsFolding q A B d r) (hd : Continuous d) : ∃ u, IsHalf q A d r u := by
  have : Nonempty D := ⟨D.point⟩
  have hinv := h.injOn_left.leftInvOn_invFunOn
  have hq : ∀ x ∉ d '' ball 0 r, q (invFunOn q A x) = x := fun x hx =>
    invFunOn_eq (h.image_left.ge hx)
  have hu : ContinuousOn (invFunOn q A) (d '' ball 0 r)ᶜ := by
    rw [continuousOn_iff_isClosed]
    refine fun C hC => ⟨q '' (A ∩ C), ?_, ?_⟩
    · exact ((h.isClosed_left.inter hC).isCompact.image h.continuous).isClosed
    · rw [← h.image_left]
      ext x
      constructor
      · rintro ⟨hx, y, hy, rfl⟩
        exact ⟨⟨y, ⟨hy, by rwa [mem_preimage, hinv hy] at hx⟩, rfl⟩, y, hy, rfl⟩
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        exact ⟨by rw [mem_preimage, hinv hy.1]; exact hy.2, hx⟩
  refine ⟨invFunOn q A, hu, by rw [← h.image_left, hinv.image_image], hq, fun x hx => ?_⟩
  have hB : IsOpen (d '' closedBall 0 r)ᶜ :=
    ((isCompact_closedBall _ _).image hd).isClosed.isOpen_compl
  have hsub : (d '' closedBall 0 r)ᶜ ⊆ (d '' ball 0 r)ᶜ :=
    compl_subset_compl.2 (image_mono ball_subset_closedBall)
  refine .of_comp_left (q := q) (hu.continuousAt (Filter.mem_of_superset (hB.mem_nhds hx) hsub))
    (h.isLocalDiffeomorphAt _ ?_) ?_
  · rw [hq x (hsub hx)]
    exact fun h => hx (image_mono sphere_subset_closedBall h)
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl (𝓡 2) F ∞).isLocalDiffeomorph x) ?_
    filter_upwards [hB.mem_nhds hx] with y hy
    exact (hq y (hsub hy)).symm

/-- Off the disc a closed set that does not separate the surface does not separate its part. -/
private theorem isConnected_sdiff (hd : IsOpenEmbedding d) (hr : 0 < r) {S : Set F}
    (hS : IsClosed S) (hSd : Disjoint S (d '' closedBall 0 r)) (hc : IsConnected Sᶜ) :
    IsConnected ((d '' ball 0 r)ᶜ \ S) := by
  obtain ⟨ρ, hρc, hρ, hρd⟩ := exists_radialRetraction hd (mem_ball_self hr)
  have h0 : ∀ x ∉ d '' ball 0 r, x ≠ d 0 := fun x hx h => hx ⟨0, mem_ball_self hr, h.symm⟩
  have heq : (d '' ball 0 r)ᶜ \ S = ρ '' (Sᶜ \ {d 0}) := by
    ext x
    constructor
    · exact fun hx => ⟨x, ⟨hx.2, h0 x hx.1⟩, hρ x hx.1⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      by_cases h : x ∈ d '' ball 0 r
      · obtain ⟨y, hy, hyx⟩ := hρd x h hx0
        rw [← hyx]
        refine ⟨?_, fun hS => disjoint_left.1 hSd hS ⟨y, sphere_subset_closedBall hy, rfl⟩⟩
        rintro ⟨z, hz, hzy⟩
        rw [hd.injective hzy] at hz
        exact (mem_ball.1 hz).ne hy
      · rw [hρ x h]
        exact ⟨h, hx⟩
  obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))).2 hr.le
  refine ⟨⟨d z, ?_, fun h => disjoint_left.1 hSd h ⟨z, sphere_subset_closedBall hz, rfl⟩⟩, ?_⟩
  · rintro ⟨y, hy, hyz⟩
    rw [hd.injective hyz] at hy
    exact (mem_ball.1 hy).ne hz
  · rw [heq]
    exact (BasedSurface.isPreconnected_sdiff_singleton hS.isOpen_compl hc.isPreconnected _).image _
      (hρc.mono fun x hx => hx.2)

/-- **Copies of sets that do not separate** the surface do not separate the double. -/
theorem isConnected_compl (h : IsFolding q A B d r) (hd : IsOpenEmbedding d) (hr : 0 < r)
    {u : F → D} (hu : IsHalf q A d r u) {S : Set F} (hS : IsClosed S)
    (hSd : Disjoint S (d '' closedBall 0 r))
    (hc : IsConnected Sᶜ) : IsConnected (u '' S)ᶜ := by
  obtain ⟨v, hv⟩ := h.symm.exists_isHalf hd.continuous
  have hball : ∀ x ∉ d '' closedBall 0 r, x ∉ d '' ball 0 r := fun x hx h =>
    hx (image_mono ball_subset_closedBall h)
  have hS' : ∀ x ∈ S, x ∉ d '' closedBall 0 r := fun x hx => disjoint_left.1 hSd hx
  have heq : (u '' S)ᶜ = v '' (d '' ball 0 r)ᶜ ∪ u '' ((d '' ball 0 r)ᶜ \ S) := by
    ext y
    constructor
    · intro hy
      rcases h.union_eq.ge (mem_univ y) with hA | hB
      · obtain ⟨x, hx, rfl⟩ := hu.image_eq.ge hA
        exact .inr ⟨x, ⟨hx, fun h => hy ⟨x, h, rfl⟩⟩, rfl⟩
      · exact .inl (hv.image_eq.ge hB)
    · rintro hy ⟨x, hx, rfl⟩
      have hx' := hball x (hS' x hx)
      rcases hy with hy | ⟨x', ⟨hx₁, hx₂⟩, hxx⟩
      · have h1 := h.inter_eq.le ⟨hu.image_eq.le ⟨x, hx', rfl⟩, hv.image_eq.le hy⟩
        rw [mem_preimage, hu.apply_eq x hx'] at h1
        exact hS' x hx (image_mono sphere_subset_closedBall h1)
      · have h1 := congrArg q hxx
        rw [hu.apply_eq x hx', hu.apply_eq x' hx₁] at h1
        exact hx₂ (h1 ▸ hx)
  have h1 := isConnected_sdiff hd hr isClosed_empty (empty_disjoint _) (by
    rw [compl_empty]; exact isConnected_univ)
  rw [sdiff_empty] at h1
  have h2 := isConnected_sdiff hd hr hS hSd hc
  obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))).2 hr.le
  have hz' : d z ∉ d '' ball 0 r := by
    rintro ⟨y, hy, hyz⟩
    rw [hd.injective hyz] at hy
    exact (mem_ball.1 hy).ne hz
  rw [heq]
  refine (h1.image v hv.continuousOn).union ⟨u (d z), ?_, d z, ⟨hz', fun h => hS' _ h ⟨z,
    sphere_subset_closedBall hz, rfl⟩⟩, rfl⟩ (h2.image u (hu.continuousOn.mono sdiff_subset))
  rw [hv.image_eq]
  refine (h.inter_eq.ge ?_).2
  rw [mem_preimage, hu.apply_eq _ hz']
  exact ⟨z, hz, rfl⟩

end IsFolding

end FurtherProofs.FloerNaturality

end
