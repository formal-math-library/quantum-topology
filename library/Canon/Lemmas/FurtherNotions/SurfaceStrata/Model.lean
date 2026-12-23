/-
Surfaces made of standard discs and annuli.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Holes
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Setting
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.RiemannSurface.SphereGenus
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Summands

/-!
# Standard discs and annuli

A surface in `G(α, β)` with given combinatorial data: discs `|z| ≤ 2` and rings `1 ≤ |z| ≤ 2` in
copies of the Riemann sphere, special points on the outer circles, and branes between them.

## Main definitions

* `FurtherNotions.SurfaceStrata.Spheres`, `FurtherNotions.SurfaceStrata.spheresCoords`: the copies of the
  Riemann sphere and their holes.

## Main results

* `FurtherNotions.SurfaceStrata.pieceMap_copy`: the ring.
* `FurtherNotions.SurfaceStrata.exists_surface`: the surface.
-/

open ComplementaryLemmas.GluingStage Filter Function OnePoint Set Topology
open Canon.Models.RiemannSphereOnePoint
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.SurfaceStrata

open StableMappingClass.Moduli

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

/-- Copies of the Riemann sphere. -/
abbrev Spheres (a : ℕ) : Type := Σ _ : Fin a, OnePoint ℂ

variable {a : ℕ}

/-- The inclusion of a copy. -/
def copy (k : Fin a) (x : OnePoint ℂ) : Spheres a := ⟨k, x⟩

theorem copy_eq_iff {j k : Fin a} {x y : OnePoint ℂ} : copy j x = copy k y ↔ j = k ∧ x = y :=
  ⟨fun h => ⟨congrArg Sigma.fst h, eq_of_heq (Sigma.mk.inj h).2⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩

theorem isOpenEmbedding_copy (k : Fin a) : IsOpenEmbedding (copy k) :=
  IsOpenEmbedding.sigmaMk (σ := fun _ => OnePoint ℂ)

theorem isClosed_range_copy (k : Fin a) : IsClosed (range (copy k)) :=
  (IsClosedEmbedding.sigmaMk (σ := fun _ => OnePoint ℂ)).isClosed_range

/-- The components are the copies. -/
theorem mem_connectedComponent_copy {j k : Fin a} {x y : OnePoint ℂ} :
    copy j y ∈ connectedComponent (copy k x) ↔ j = k := by
  rw [← image_connectedComponent_eq (isOpenEmbedding_copy k) (isClosed_range_copy k),
    PreconnectedSpace.connectedComponent_eq_univ, image_univ]
  constructor
  · rintro ⟨z, h⟩
    exact (congrArg Sigma.fst h).symm
  · rintro rfl
    exact ⟨y, rfl⟩

/-- The components have genus zero. -/
theorem hasGenus_copy (k : Fin a) (x : OnePoint ℂ) :
    Surface.HasGenus (connectedComponent (copy k x)) 0 := by
  refine (hasGenus_image (isOpenEmbedding_copy k) (isClosed_range_copy k) x 0).2 ?_
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact hasGenus_zero_of_homeomorph (Homeomorph.Set.univ _)

/-- The coordinate `2 / z` of the Riemann sphere. -/
def outerCoord : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  chartInfty ≫ₕ (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph

theorem outerCoord_mem_maximalAtlas :
    outerCoord ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) := by
  refine mem_maximalAtlas_of_mdifferentiableOn ?_
  have h := (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (IsManifold.subset_maximalAtlas chartInfty_mem_atlas)).mdifferentiableOn (by simp)
  have h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ => 2 * z :=
    (differentiable_id.const_mul (2 : ℂ)).mdifferentiable
  exact (h2.comp_mdifferentiableOn h).mono fun x hx => by simpa [outerCoord] using hx

theorem outerCoord_symm_zero : outerCoord.symm 0 = (∞ : OnePoint ℂ) := by
  change sphereInv (((2 : ℂ)⁻¹ * 0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ)
  rw [mul_zero, sphereInv_zero]

theorem outerCoord_symm_div {z : ℂ} (hz : z ≠ 0) : outerCoord.symm (2 / z) = (z : OnePoint ℂ) := by
  change sphereInv (((2 : ℂ)⁻¹ * (2 / z) : ℂ) : OnePoint ℂ) = _
  rw [← mul_div_assoc, inv_mul_cancel₀ two_ne_zero, one_div, sphereInv_coe_of_ne (inv_ne_zero hz),
    inv_inv]

theorem mul_eq_two {w z : ℂ} (h : outerCoord.symm w = (z : OnePoint ℂ)) : w * z = 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [outerCoord_symm_zero] at h
    exact absurd h (infty_ne_coe z)
  · have h1 := outerCoord_symm_div (div_ne_zero two_ne_zero hw)
    rw [div_div_cancel₀ two_ne_zero, h, OnePoint.coe_eq_coe] at h1
    rw [h1, mul_div_cancel₀ _ hw]

variable (B : Set (Fin a))

/-- The coordinates at the holes: `2 / z` at infinity in each copy, and `z` at the origin in the
copies in `B`. -/
def holeCoord : Fin a ⊕ B → OpenPartialHomeomorph (Spheres a) ℂ :=
  Sum.elim (fun k => outerCoord.lift_openEmbedding (isOpenEmbedding_copy k)) fun k =>
    chartZero.lift_openEmbedding (isOpenEmbedding_copy k)

theorem holeCoord_target (s : Fin a ⊕ B) : (holeCoord B s).target = univ := by
  rcases s with k | k
  · simp [holeCoord, outerCoord, chartInfty_target]
  · simp [holeCoord, chartZero_target]

/-- The holes are disjoint. -/
theorem disjoint_holeCoord {s t : Fin a ⊕ B} (h : s ≠ t) :
    Disjoint ((holeCoord B s).symm '' Metric.closedBall 0 1)
      ((holeCoord B t).symm '' Metric.closedBall 0 1) := by
  have h1 : ∀ (k : Fin a) (l : B), Disjoint ((holeCoord B (.inl k)).symm '' Metric.closedBall 0 1)
      ((holeCoord B (.inr l)).symm '' Metric.closedBall 0 1) := fun k l => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    have h2 := congrArg norm (mul_eq_two (copy_eq_iff.1 h.symm).2)
    rw [mem_closedBall_zero_iff] at hz hw
    rw [norm_mul, Complex.norm_ofNat] at h2
    nlinarith [norm_nonneg z, norm_nonneg w]
  rcases s with k | k <;> rcases t with l | l
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h'⟩
    exact h (congrArg _ (copy_eq_iff.1 h').1.symm)
  · exact h1 k l
  · exact (h1 l k).symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h'⟩
    exact h (congrArg _ (Subtype.ext (copy_eq_iff.1 h').1.symm))

/-- The holes in the copies of the sphere. -/
def spheresCoords : BoundaryCoordinates (Spheres a) (Nat.card (Fin a ⊕ B)) where
  point i := (holeCoord B ((Finite.equivFin _).symm i)).symm 0
  coord i := holeCoord B ((Finite.equivFin _).symm i)
  coord_mem i := by
    rcases (Finite.equivFin _).symm i with k | k
    · exact lift_sigmaMk_mem_maximalAtlas outerCoord_mem_maximalAtlas
    · exact lift_sigmaMk_mem_maximalAtlas (IsManifold.subset_maximalAtlas chartZero_mem_atlas)
  point_mem i := (holeCoord B _).map_target (by rw [holeCoord_target]; trivial)
  coord_point i := (holeCoord B _).right_inv (by rw [holeCoord_target]; trivial)
  closedBall_subset i := (subset_univ _).trans (holeCoord_target B _).ge
  pairwise_disjoint _ _ h := disjoint_holeCoord B ((Finite.equivFin _).symm.injective.ne h)

/-- The copy with a given hole. -/
def copyOf : Fin a ⊕ B → Fin a := Sum.elim id Subtype.val

variable {B}

/-- The boundary circle of a hole. -/
theorem boundaryParam_spheresCoords (s : Fin a ⊕ B) (ζ : Circle) :
    (spheresCoords B).boundaryParam (Finite.equivFin _ s) ζ = (holeCoord B s).symm (ζ : ℂ)⁻¹ := by
  change (holeCoord B ((Finite.equivFin _).symm _)).symm _ = _
  rw [Equiv.symm_apply_apply]

theorem holeCoord_symm_mem (s : Fin a ⊕ B) (w : ℂ) {k : Fin a} {x : OnePoint ℂ} :
    (holeCoord B s).symm w ∈ connectedComponent (copy k x) ↔ copyOf B s = k := by
  rcases s with j | j <;> exact mem_connectedComponent_copy

/-- The point at the centre of a hole. -/
theorem exists_point_eq (s : Fin a ⊕ B) :
    ∃ x, (spheresCoords B).point (Finite.equivFin _ s) = copy (copyOf B s) x := by
  change ∃ x, (holeCoord B ((Finite.equivFin _).symm _)).symm 0 = _
  rw [Equiv.symm_apply_apply]
  rcases s with j | j <;> exact ⟨_, rfl⟩

theorem point_mem_connectedComponent (s : Fin a ⊕ B) {k : Fin a} {x : OnePoint ℂ} :
    (spheresCoords B).point (Finite.equivFin _ s) ∈ connectedComponent (copy k x) ↔
      copyOf B s = k := by
  obtain ⟨y, hy⟩ := exists_point_eq s
  rw [hy, mem_connectedComponent_copy]

theorem point_mem_iff (s t : Fin a ⊕ B) :
    (spheresCoords B).point (Finite.equivFin _ s) ∈
      connectedComponent ((spheresCoords B).point (Finite.equivFin _ t)) ↔
      copyOf B s = copyOf B t := by
  obtain ⟨y, hy⟩ := exists_point_eq t
  rw [hy, point_mem_connectedComponent]

/-- The holes of a copy in `B`. -/
theorem point_mem_ring_iff (k : B) (j : Fin (Nat.card (Fin a ⊕ B))) :
    (spheresCoords B).point j ∈
      connectedComponent ((spheresCoords B).point (Finite.equivFin _ (.inl (k : Fin a)))) ↔
      j = Finite.equivFin _ (.inl (k : Fin a)) ∨ j = Finite.equivFin _ (.inr k) := by
  obtain ⟨s, rfl⟩ := (Finite.equivFin (Fin a ⊕ B)).surjective j
  rw [point_mem_iff, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]
  rcases s with l | l
  · exact ⟨fun h => .inl (congrArg _ h),
      fun h => Sum.inl_injective (h.resolve_right Sum.inl_ne_inr)⟩
  · exact ⟨fun h => .inr (congrArg _ (Subtype.ext h)),
      fun h => congrArg Subtype.val (Sum.inr_injective (h.resolve_left Sum.inr_ne_inl))⟩

/-- The plane in a copy. -/
theorem mdifferentiable_copy_coe (k : Fin a) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ => copy k (z : OnePoint ℂ) := by
  have h := (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (IsManifold.subset_maximalAtlas chartZero_mem_atlas)).mdifferentiableOn (by simp)
  rw [chartZero_target, mdifferentiableOn_univ] at h
  exact (mdifferentiable_sigmaMk (X := fun _ : Fin a => OnePoint ℂ) k).comp h

/-- The surface is what the open discs of the holes leave. -/
theorem mem_surface_iff {x : Spheres a} : x ∈ (spheresCoords B).surface ↔
    ∀ s, ∀ w : ℂ, ‖w‖ < 1 → (holeCoord B s).symm w ≠ x := by
  constructor
  · intro h s w hw hx
    refine h (Finite.equivFin _ s) ⟨w, mem_ball_zero_iff.2 hw, ?_⟩
    change (holeCoord B ((Finite.equivFin _).symm _)).symm w = x
    rwa [Equiv.symm_apply_apply]
  · rintro h i ⟨w, hw, hx⟩
    exact h _ w (mem_ball_zero_iff.1 hw) hx

/-- The piece of a copy in `B` is the ring. -/
theorem piece_inr (k : B) : piece (spheresCoords B) (Finite.equivFin _ (.inr k)) =
    (fun z : ℂ => copy k (z : OnePoint ℂ)) '' ring := by
  obtain ⟨y, hy⟩ := exists_point_eq (.inr k)
  ext ⟨j, x⟩
  rw [piece, hy]
  constructor
  · rintro ⟨h1, h2⟩
    obtain rfl : j = k := mem_connectedComponent_copy.1 h1
    rw [mem_surface_iff] at h2
    induction x using OnePoint.rec with
    | infty => exact absurd (congrArg (copy _) outerCoord_symm_zero) (h2 (.inl k) 0 (by simp))
    | coe z =>
      refine ⟨z, ⟨not_lt.1 fun h => h2 (.inr k) z h rfl, not_lt.1 fun h => ?_⟩, rfl⟩
      have hz : z ≠ 0 := norm_pos_iff.1 (two_pos.trans h)
      refine h2 (.inl k) (2 / z) ?_ (congrArg (copy _) (outerCoord_symm_div hz))
      rwa [norm_div, Complex.norm_ofNat, div_lt_one (two_pos.trans h)]
  · rintro ⟨z, ⟨hz1, hz2⟩, h⟩
    rw [← h]
    refine ⟨mem_connectedComponent_copy.2 rfl, mem_surface_iff.2 fun s w hw h' => ?_⟩
    rcases s with l | l
    · have h2 := congrArg norm (mul_eq_two (copy_eq_iff.1 h').2)
      rw [norm_mul, Complex.norm_ofNat] at h2
      nlinarith [norm_nonneg w]
    · rw [OnePoint.coe_eq_coe.1 (copy_eq_iff.1 h').2] at hw
      exact hw.not_ge hz1

/-- The coordinate of the ring. -/
theorem pieceMap_copy (k : B) :
    PieceMap True ring (piece (spheresCoords B) (Finite.equivFin _ (.inr k)))
      (fun z : ℂ => copy k (z : OnePoint ℂ)) (invFun fun z : ℂ => copy k (z : OnePoint ℂ)) := by
  rw [piece_inr]
  exact .of_isOpenEmbedding (mdifferentiable_copy_coe _)
    ((isOpenEmbedding_copy _).comp OnePoint.isOpenEmbedding_coe) ring

theorem boundaryParam_inr_one (k : B) :
    (spheresCoords B).boundaryParam (Finite.equivFin _ (.inr k)) 1 =
      copy k ((1 : ℂ) : OnePoint ℂ) := by
  rw [boundaryParam_spheresCoords, Circle.coe_one, inv_one]
  rfl

theorem boundaryParam_inl_one (k : Fin a) :
    (spheresCoords B).boundaryParam (Finite.equivFin _ (.inl k)) 1 =
      copy k ((2 : ℂ) : OnePoint ℂ) := by
  rw [boundaryParam_spheresCoords, Circle.coe_one, inv_one, ← div_self (two_ne_zero (α := ℂ))]
  exact congrArg (copy _) (outerCoord_symm_div two_ne_zero)

theorem hasGenus_point (s : Fin a ⊕ B) :
    Surface.HasGenus (connectedComponent ((spheresCoords B).point (Finite.equivFin _ s))) 0 := by
  obtain ⟨y, hy⟩ := exists_point_eq s
  rw [hy]
  exact hasGenus_copy _ _

variable {L : Type*} {α β : OpenClosedBoundary L}

/-- **Surfaces from combinatorial data**: `a` components, those in `B` being rings and the others
discs, the ring of each closed boundary, the places `pos` of the special points on the outer
circles, and the branes on the outer circles and on the inner circles of the other rings. -/
theorem exists_surface (hα : α.numClosed = 0) {a n : ℕ} {B : Set (Fin a)}
    (ann : Fin β.numClosed ↪ B)
    {pos : Fin α.numOpen ⊕ Fin β.numOpen ⊕ Fin n × Bool → Fin a × Circle}
    (hpos : Injective pos) {outer : Fin a → Circle → L} {inner : B → L}
    (hlabel : ∀ k ζ, (k, ζ) ∉ range pos → ∀ᶠ η in 𝓝 ζ, outer k η = outer k ζ)
    (hin : ∀ o, Before (outer (pos (.inl o)).1) (pos (.inl o)).2 (α.src o) ∧
      After (outer (pos (.inl o)).1) (pos (.inl o)).2 (α.tgt o))
    (hout : ∀ o, Before (outer (pos (.inr (.inl o))).1) (pos (.inr (.inl o))).2 (β.tgt o) ∧
      After (outer (pos (.inr (.inl o))).1) (pos (.inr (.inl o))).2 (β.src o))
    (hnode : ∀ k b, ∃ l,
      Before (outer (pos (.inr (.inr (k, b)))).1) (pos (.inr (.inr (k, b)))).2 l ∧
      After (outer (pos (.inr (.inr (k, !b)))).1) (pos (.inr (.inr (k, !b)))).2 l)
    (hB : ∀ k : B, k ∉ range ann → ∀ s, (pos s).1 ≠ k)
    (hstable : ∀ k ∉ B, (∃ p, (pos (.inr (.inr p))).1 = k) → 3 ≤ Nat.card {s // (pos s).1 = k}) :
    ∃ (S : BorderedNodalSurface α β) (hole : Fin a ⊕ B ≃ Fin S.holes) (τ : Fin n ≃ Fin S.nodes),
      (∀ s, place S (Sum.map id (Sum.map id (Prod.map τ id)) s) =
        (hole (.inl (pos s).1), (pos s).2)) ∧
      (∀ k ζ, S.label (hole (.inl k), ζ) = outer k ζ) ∧
      (∀ k ζ, S.label (hole (.inr k), ζ) = inner k) ∧
      (∀ x, ∃! k, S.coords.point (hole (.inl k)) ∈ connectedComponent x) ∧
      (∀ c, S.closedOut c = hole (.inr (ann c)) ∧ IsCutEnd S c (hole (.inl (ann c))) 1) ∧
      (∀ k ∉ B, BoundsDisc S.coords (hole (.inl k))) ∧
      ∀ k : B, k ∉ range ann → S.IsExceptionalAnnulus (hole (.inl k)) ∧
        S.coords.point (hole (.inr k)) ∈ connectedComponent (S.coords.point (hole (.inl k))) := by
  let hole := Finite.equivFin (Fin a ⊕ B)
  let f := fun s => (hole (.inl (pos s).1), (pos s).2)
  have hf : Injective f := fun s t h => hpos (Prod.ext
    (Sum.inl_injective (hole.injective (Prod.ext_iff.1 h).1)) (Prod.ext_iff.1 h).2)
  have hspecial : BorderedNodalSurface.specialPoints (fun o => f (.inl o))
      (fun o => f (.inr (.inl o))) (fun k : Fin n => (f (.inr (.inr (k, false))),
        f (.inr (.inr (k, true))))) = f := by
    funext s
    rcases s with o | o | ⟨k, _ | _⟩ <;> rfl
  let lab : Fin (Nat.card (Fin a ⊕ B)) × Circle → L := fun p =>
    Sum.elim (fun k => outer k p.2) inner (hole.symm p.1)
  have hlab : ∀ s ζ, lab (hole s, ζ) = Sum.elim (fun k => outer k ζ) inner s := fun s ζ => by
    change Sum.elim _ _ (hole.symm (hole s)) = _
    rw [Equiv.symm_apply_apply]
  have hlab' : ∀ s ζ, lab ((f s).1, ζ) = outer (pos s).1 ζ := fun s ζ => hlab _ ζ
  let S : BorderedNodalSurface α β :=
    { numClosed_in_eq_zero := hα
      carrier := Spheres a
      holes := Nat.card (Fin a ⊕ B)
      coords := spheresCoords B
      nodes := n
      node k := (f (.inr (.inr (k, false))), f (.inr (.inr (k, true))))
      closedOut := (ann.trans .inr).trans hole.toEmbedding
      closedMark _ := 1
      openIn o := f (.inl o)
      openOut o := f (.inr (.inl o))
      label := lab
      injective_special := by
        rw [hspecial]
        exact hf
      special_not_closed s := by
        rw [hspecial]
        rintro ⟨c, hc⟩
        exact Sum.inr_ne_inl (hole.injective hc)
      label_locallyConstant i ζ hi hs := by
        rw [hspecial] at hs
        obtain ⟨k | k, rfl⟩ := hole.surjective i
        · simp only [hlab]
          refine hlabel k ζ ?_
          rintro ⟨s, hs'⟩
          exact hs ⟨s, Prod.ext (congrArg (fun p => hole (.inl p.1)) hs') (Prod.ext_iff.1 hs').2⟩
        · simp only [hlab]
          exact Eventually.of_forall fun _ => rfl
      label_openIn o := by
        simp only [hlab']
        exact (hin o).1.and (hin o).2
      label_openOut o := by
        simp only [hlab']
        exact (hout o).1.and (hout o).2
      label_node k := by
        simp only [hlab']
        obtain ⟨l, h1, h2⟩ := hnode k false
        obtain ⟨l', h3, h4⟩ := hnode k true
        filter_upwards [h1, h2, h3, h4] with t h1 h2 h3 h4
        exact ⟨h1.trans h2.symm, h3.trans h4.symm⟩
      free_boundary x := by
        obtain ⟨k, y⟩ := x
        have : Nontrivial Circle :=
          ⟨_, _, exp_ne_one (t := 1) ⟨one_pos, by linarith [Real.pi_gt_three]⟩⟩
        have : Infinite Circle := PreconnectedSpace.infinite
        obtain ⟨ζ, hζ⟩ := (finite_range fun s => (pos s).2).exists_notMem
        refine ⟨hole (.inl k), ζ, ?_, ?_, .rel _ _ (.inl ?_)⟩
        · rintro ⟨c, hc⟩
          exact Sum.inr_ne_inl (hole.injective hc)
        · rw [hspecial]
          rintro ⟨s, hs⟩
          exact hζ ⟨s, (Prod.ext_iff.1 hs).2⟩
        · rw [boundaryParam_spheresCoords]
          exact (holeCoord_symm_mem _ _).2 rfl
      stable i hg h1 hs := by
        rw [hspecial] at hs ⊢
        obtain ⟨s, rfl⟩ := hole.surjective i
        have h2 : ∀ t, copyOf B t = copyOf B s → t = s := fun t ht =>
          hole.injective (h1 _ ((point_mem_iff t s).2 ht))
        rcases s with k | k
        · have hk : k ∉ B := fun hk => Sum.inr_ne_inl (h2 (.inr ⟨k, hk⟩) rfl)
          have h3 : ∀ s, (f s).1 = hole (.inl k) ↔ (pos s).1 = k := fun s =>
            ⟨fun h => Sum.inl_injective (hole.injective h), fun h => congrArg (hole ∘ .inl) h⟩
          obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hs
          exact (hstable k hk ⟨p, (h3 _).1 hp⟩).trans_eq
            (Nat.card_congr (Equiv.subtypeEquivRight fun s => (h3 s).symm))
        · exact absurd (h2 (.inl k) rfl) Sum.inl_ne_inr }
  refine ⟨S, hole, Equiv.refl _, fun s => ?_, fun k ζ => hlab _ ζ, fun k ζ => hlab _ ζ, fun x => ?_,
    fun c => ⟨rfl, fun j => ?_, ?_, ?_⟩, fun k hk => ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rcases s with o | o | ⟨k, _ | _⟩ <;> rfl
  · obtain ⟨k, y⟩ := x
    exact ⟨k, (point_mem_connectedComponent _).2 rfl,
      fun j hj => (point_mem_connectedComponent _).1 hj⟩
  · exact point_mem_ring_iff (ann c) j
  · exact fun h => Sum.inl_ne_inr (hole.injective h)
  · refine ⟨fun z => copy (ann c) (z : OnePoint ℂ),
      ⟨⟨invFun fun z : ℂ => copy (ann c) (z : OnePoint ℂ), ?_⟩, ?_⟩, ?_⟩
    · exact pieceMap_copy (ann c)
    · exact (boundaryParam_inr_one (ann c)).symm
    · exact (boundaryParam_inl_one _).symm
  · refine ⟨hasGenus_point _, fun j hj => ?_⟩
    · obtain ⟨s, rfl⟩ := hole.surjective j
      have hs := (point_mem_iff s _).1 hj
      rcases s with j | j
      · exact congrArg (hole ∘ .inl) hs
      · exact absurd (Eq.mp (congrArg (· ∈ B) hs) j.2) hk
  · refine ⟨hasGenus_point _, ?_, fun j hj => ?_⟩
    · exact (Nat.card_congr (Equiv.subtypeEquivRight (point_mem_ring_iff k))).trans
        ((Nat.card_coe_set_eq _).trans
          (Set.ncard_pair fun h => Sum.inl_ne_inr (hole.injective h)))
    · rw [hspecial]
      rcases (point_mem_ring_iff k j).1 hj with rfl | rfl
      · exact ⟨fun ⟨c, hc⟩ => Sum.inr_ne_inl (hole.injective hc),
          fun s hs => hB k hk s (Sum.inl_injective (hole.injective hs))⟩
      · exact ⟨fun ⟨c, hc⟩ => hk ⟨c, Sum.inr_injective (hole.injective hc)⟩,
          fun s hs => Sum.inl_ne_inr (hole.injective hs)⟩
  · exact (point_mem_iff _ _).2 rfl

end FurtherNotions.SurfaceStrata
