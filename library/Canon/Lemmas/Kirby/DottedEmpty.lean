/-
Presentations without handles: two hollow balls glued along their boundaries; the framed link
without components and the 4-sphere.
-/
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Manifold.SphereBoost
import Canon.Lemmas.Kirby.DottedSphere
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SphereBall
import Canon.Manifold.Orientation.Sphere

/-!
# Presentations without handles

When no component is without a dot there are no handles, and the hollowed trace is a hollow
ball: the link presents the manifolds that are the union of two hollow balls meeting in their
boundaries.  With no component at all nothing is hollowed out, and the link presents the
manifolds that are the union of two closed 4-balls meeting in their boundary spheres.

* `Kirby.exists_maps_of_fin_zero`: the maps of a presentation without handles, from two maps of
  hollow balls whose images cover the manifold and meet exactly in the images of the boundaries.
* `Kirby.isDottedPresentation_fin_zero_of_charts`: a manifold covered by the images of the closed
  unit ball under two injective continuous maps, which meet exactly in the images of the unit
  sphere, is presented by the link without components, if the first map is smooth and preserves
  orientation in the open ball.
* `Manifold.sphereBall_image_closedBall_union`, `Manifold.sphereBall_image_closedBall_inter`: the
  two ball charts of a sphere map the closed unit ball onto two hemispheres, which cover the
  sphere and meet in the image of the unit sphere.
* `Kirby.IsHemispherePair`, `Kirby.exists_isHemispherePair`: two maps of `ℝ⁴` onto open subsets
  of the 4-sphere that map the closed unit ball onto two complementary hemispheres; for each
  orientation there is such a pair whose first map preserves it.
* `Kirby.isDottedPresentation_sphere_of_orientation`,
  `Kirby.isDottedPresentation_sphere_of_fin_zero`: the link without components presents the
  4-sphere with each of its orientations, in particular with the standard one.
-/

open scoped Manifold ContDiff
open Metric Set Topology Module

namespace Kirby

namespace Trace

/-- A point of the ball of a trace lies in the hollowed trace exactly if it lies in the hollow
ball. -/
theorem ball_mem_hollow_iff {m : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (S : Set ℂ) (ε : ℝ) (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ball t p ∈ hollow t S ε ↔ (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε :=
  ⟨fun h => h p rfl, fun h _ hp' => ball_injective t hp' ▸ h⟩

variable (t : Fin 0 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- With no handles, a point of the ball lies in the boundary of the hollowed trace exactly if
it lies in the boundary of the hollow ball. -/
theorem ball_mem_hollowBoundary_iff (S : Set ℂ) (ε : ℝ)
    (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ball t p ∈ hollowBoundary t S ε ↔ (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere S ε := by
  constructor
  · rintro ⟨h1, h | ⟨q, hq, hqp⟩⟩
    · refine ⟨(ball_mem_hollow_iff t S ε p).1 h1, Or.inl ?_⟩
      by_contra hne
      exact ball_notMem_boundary_of_norm_lt t
        (lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2) hne) h
    · rw [ball_injective t hqp] at hq
      exact ⟨(ball_mem_hollow_iff t S ε p).1 h1, Or.inr hq⟩
  · rintro ⟨h1, hp | hp⟩
    · refine ⟨(ball_mem_hollow_iff t S ε p).2 h1, Or.inl ?_⟩
      exact (ball_mem_boundary_iff t (fun i => i.elim0) ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩).2
        (mem_exterior_of_fin_zero t _)
    · exact ⟨(ball_mem_hollow_iff t S ε p).2 h1, Or.inr ⟨p, hp, rfl⟩⟩

end Trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W]

/-- The maps of a presentation without handles, from two maps of hollow balls: with no handles
the hollowed trace is a hollow ball.  If a Hausdorff manifold is the union of the images of two
hollow balls under maps that are continuous and injective on them, and the images meet exactly
in the image of the boundary of each hollow ball, then the maps give the data `φ`, `ψ`, `g`,
`η` of a presentation, provided the first map is smooth and carries the standard
orientation of `ℝ⁴` to the orientation of the manifold at every point of its hollow ball, and
the image of the second hollow ball is a smooth copy of it up to the rounding of corners. -/
theorem exists_maps_of_fin_zero [T2Space W]
    (t : Fin 0 → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (S : Set ℂ) (ε : ℝ) (S' : Set ℂ) (ε' : ℝ) (o : Manifold.Orientation I W)
    (i₁ i₂ : EuclideanSpace ℝ (Fin 4) → W)
    (h₁ : ContinuousOn i₁ (hollowBall S ε)) (h₁i : InjOn i₁ (hollowBall S ε))
    (h₂ : ContinuousOn i₂ (hollowBall S' ε')) (h₂i : InjOn i₂ (hollowBall S' ε'))
    (hun : i₁ '' hollowBall S ε ∪ i₂ '' hollowBall S' ε' = univ)
    (hin₁ : i₁ '' hollowBall S ε ∩ i₂ '' hollowBall S' ε' = i₁ '' hollowSphere S ε)
    (hin₂ : i₁ '' hollowBall S ε ∩ i₂ '' hollowBall S' ε' = i₂ '' hollowSphere S' ε')
    (hsm : ∀ p ∈ hollowBall S ε, ContMDiffAt (𝓡 4) I ∞ i₁ p)
    (hor : ∀ p ∈ hollowBall S ε, (Manifold.Orientation.euclidean 4).PreservesAt o i₁ p)
    (hC : IsSmoothCopy I (i₂ '' hollowBall S' ε') (hollowBall S' ε')) :
    ∃ (φ : Trace.hollow t S ε → W) (ψ : hollowBall S' ε' → W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 0 → ℂ × ℂ → W),
      IsClosedEmbedding φ ∧ IsClosedEmbedding ψ ∧ range φ ∪ range ψ = univ ∧
      range φ ∩ range ψ = φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε} ∧
      range φ ∩ range ψ = ψ '' {p | (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere S' ε'} ∧
      (∀ (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : Trace.hollow t S ε),
        (x : Trace t) = Trace.ball t p → g p = φ x) ∧
      (∀ p ∈ hollowBall S ε, ContMDiffAt (𝓡 4) I ∞ g p) ∧
      (∀ p ∈ hollowBall S ε, (Manifold.Orientation.euclidean 4).PreservesAt o g p) ∧
      (∀ (j : Fin 0) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) (x : Trace.hollow t S ε),
        (x : Trace t) = Trace.handle t j q → η j ((q.1 : ℂ), (q.2 : ℂ)) = φ x) ∧
      (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        ContMDiffAt 𝓘(ℝ, ℂ × ℂ) I ∞ (η j) q) ∧
      (∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) I (η j) q)) ∧
      IsSmoothCopy I (range ψ) (hollowBall S' ε') := by
  have hcX : CompactSpace ↥(Trace.hollow t S ε) :=
    isCompact_iff_compactSpace.1 (Trace.isCompact_hollow t S ε fun i => i.elim0)
  have hcY : CompactSpace ↥(hollowBall S' ε') :=
    isCompact_iff_compactSpace.1 (isCompact_hollowBall S' ε')
  have hxb : ∀ x : Trace t, Trace.ball t (Trace.emptyHomeomorph t x) = x := fun x =>
    (Trace.emptyHomeomorph t).injective (Trace.emptyHomeomorph_ball t _)
  have hX : ∀ x : ↥(Trace.hollow t S ε),
      ((Trace.emptyHomeomorph t x.1 : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε := fun x => x.2 _ (hxb x.1)
  have hcl : ∀ p ∈ hollowBall S ε, p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p hp => mem_closedBall_zero_iff.2 hp.1
  let φ : Trace.hollow t S ε → W := fun x => i₁ (Trace.emptyHomeomorph t x.1)
  let ψ : hollowBall S' ε' → W := fun q => i₂ q.1
  have hφc : Continuous φ := h₁.comp_continuous
    (continuous_subtype_val.comp ((Trace.emptyHomeomorph t).continuous.comp
      continuous_subtype_val)) hX
  have hψc : Continuous ψ := h₂.comp_continuous continuous_subtype_val fun q => q.2
  have hφi : Function.Injective φ := fun x y hxy =>
    Subtype.ext ((Trace.emptyHomeomorph t).injective (Subtype.ext (h₁i (hX x) (hX y) hxy)))
  have hψi : Function.Injective ψ := fun x y hxy => Subtype.ext (h₂i x.2 y.2 hxy)
  have hφb : ∀ (p : EuclideanSpace ℝ (Fin 4)) (hp : p ∈ hollowBall S ε),
      φ ⟨Trace.ball t ⟨p, hcl p hp⟩, (Trace.ball_mem_hollow_iff t S ε _).2 hp⟩ = i₁ p :=
    fun p hp => by
      change i₁ (Trace.emptyHomeomorph t (Trace.ball t ⟨p, hcl p hp⟩)) = i₁ p
      rw [Trace.emptyHomeomorph_ball]
  have hrφ : range φ = i₁ '' hollowBall S ε := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, hX x, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hφb p hp⟩
  have hrψ : range ψ = i₂ '' hollowBall S' ε' := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, q.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  have hbφ : φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε} =
      i₁ '' hollowSphere S ε := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [mem_ofPred_eq, ← hxb x.1] at hx
      exact (Trace.ball_mem_hollowBoundary_iff t S ε _).1 hx
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨Trace.ball t ⟨p, hcl p hp.1⟩, (Trace.ball_mem_hollow_iff t S ε _).2 hp.1⟩, ?_,
        hφb p hp.1⟩
      exact (Trace.ball_mem_hollowBoundary_iff t S ε ⟨p, hcl p hp.1⟩).2 hp
  have hbψ : ψ '' {q | (q : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere S' ε'} =
      i₂ '' hollowSphere S' ε' := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp.1⟩, hp, rfl⟩
  refine ⟨φ, ψ, i₁, fun j => j.elim0, hφc.isClosedEmbedding hφi, hψc.isClosedEmbedding hψi,
    ?_, ?_, ?_, ?_, hsm, hor, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, hrψ ▸ hC⟩
  · rw [hrφ, hrψ, hun]
  · rw [hrφ, hrψ, hbφ, hin₁]
  · rw [hrφ, hrψ, hbψ, hin₂]
  · intro p x hx
    have hp : (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε := x.2 p hx.symm
    have h : x = ⟨Trace.ball t ⟨p, hcl p hp⟩, (Trace.ball_mem_hollow_iff t S ε _).2 hp⟩ :=
      Subtype.ext hx
    rw [h, hφb p hp]

variable {n : ℕ}

/-- A smooth manifold without boundary which is the union of the images of the closed unit ball
of `ℝ⁴` under two maps that are continuous and injective on the ball, the two images meeting
exactly in the image of the unit sphere under each map, is presented by the framed link without
components, provided the first map is smooth and carries the standard orientation of `ℝ⁴` to
the orientation of the manifold at every point of the closed ball and the image of the closed
ball under the second one is a smooth copy of it. -/
theorem isDottedPresentation_fin_zero_of_charts [T2Space W] [IsManifold I ∞ W]
    [BoundarylessManifold I W]
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (d : Set (Fin 0))
    (o : Manifold.Orientation I W) (i₁ i₂ : EuclideanSpace ℝ (Fin 4) → W)
    (h₁ : ContinuousOn i₁ (closedBall 0 1)) (h₁i : InjOn i₁ (closedBall 0 1))
    (h₂ : ContinuousOn i₂ (closedBall 0 1)) (h₂i : InjOn i₂ (closedBall 0 1))
    (hun : i₁ '' closedBall 0 1 ∪ i₂ '' closedBall 0 1 = univ)
    (hin₁ : i₁ '' closedBall 0 1 ∩ i₂ '' closedBall 0 1 = i₁ '' sphere 0 1)
    (hin₂ : i₁ '' closedBall 0 1 ∩ i₂ '' closedBall 0 1 = i₂ '' sphere 0 1)
    (hsm : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiffAt (𝓡 4) I ∞ i₁ p)
    (hor : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt o i₁ p)
    (hC : IsSmoothCopy I (i₂ '' closedBall 0 1) (closedBall 0 1)) :
    IsDottedPresentation L d W o := by
  have T : Knot.Tube L.toLink := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hd : d = ∅ := Set.eq_empty_of_isEmpty d
  have hdot : ∀ ε : ℝ, 0 < ε → IsDotConfiguration (∅ : Set ℂ) ε := fun ε hε =>
    ⟨finite_empty, hε, fun _ ha => (notMem_empty _ ha).elim, fun _ ha => (notMem_empty _ ha).elim⟩
  subst hd
  refine IsDottedPresentation.of_closed ⟨T, fun i => i.elim0, 1, 0, Function.Embedding.refl _, ∅,
    1, ?_, hdot 1 one_pos, Subsingleton.elim _ _, fun i => i.elim0, fun i => i.elim0, ?_⟩
  · rw [image_empty]
    exact hdot 1 one_pos
  · rw [image_empty]
    refine exists_maps_of_fin_zero _ ∅ 1 ∅ 1 o i₁ i₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [DottedSphere.hollowBall_empty]
      exact h₁
    · rw [DottedSphere.hollowBall_empty]
      exact h₁i
    · rw [DottedSphere.hollowBall_empty]
      exact h₂
    · rw [DottedSphere.hollowBall_empty]
      exact h₂i
    · rw [DottedSphere.hollowBall_empty]
      exact hun
    · rw [DottedSphere.hollowBall_empty, DottedSphere.hollowSphere_empty]
      exact hin₁
    · rw [DottedSphere.hollowBall_empty, DottedSphere.hollowSphere_empty]
      exact hin₂
    · rw [DottedSphere.hollowBall_empty]
      exact hsm
    · rw [DottedSphere.hollowBall_empty]
      exact hor
    · rw [DottedSphere.hollowBall_empty]
      exact hC

end Kirby

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- On the unit sphere of Euclidean space the two ball charts of a sphere agree. -/
theorem sphereBall_eq_sphereBall'_of_norm_eq_one (v : sphere (0 : E) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) : sphereBall v x = sphereBall' v x := by
  have h0 : x ≠ 0 := fun h => by simp [h] at hx
  rw [sphereBall_eq_sphereBall'_inversion v h0, inversion_zero_one, hx]
  simp

/-- The images of the closed unit ball under the two ball charts of a sphere cover the
sphere. -/
theorem sphereBall_image_closedBall_union (v : sphere (0 : E) 1) :
    sphereBall (n := n) v '' closedBall 0 1 ∪ sphereBall' (n := n) v '' closedBall 0 1 =
      univ := by
  refine eq_univ_of_forall fun y => ?_
  by_cases hy : y = v
  · exact Or.inr ⟨0, mem_closedBall_self zero_le_one, by rw [sphereBall'_zero, hy]⟩
  · have hy' : y ∈ range (sphereBall (n := n) v) := by
      rw [range_sphereBall]
      exact hy
    obtain ⟨x, rfl⟩ := hy'
    by_cases hx : ‖x‖ ≤ 1
    · exact Or.inl ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩
    · have hx1 : 1 < ‖x‖ := not_le.1 hx
      have h0 : x ≠ 0 := fun h => by simp [h] at hx1; linarith
      refine Or.inr ⟨EuclideanGeometry.inversion 0 1 x, ?_,
        (sphereBall_eq_sphereBall'_inversion v h0).symm⟩
      rw [mem_closedBall_zero_iff, inversion_zero_one, norm_smul, norm_inv, norm_pow, norm_norm]
      have hpos : 0 < ‖x‖ := by linarith
      have h2 : (‖x‖ ^ 2)⁻¹ * ‖x‖ = ‖x‖⁻¹ := by field_simp
      rw [h2]
      exact inv_le_one_of_one_le₀ hx1.le

/-- The images of the closed unit ball under the two ball charts of a sphere meet in the image
of the unit sphere. -/
theorem sphereBall_image_closedBall_inter (v : sphere (0 : E) 1) :
    sphereBall (n := n) v '' closedBall 0 1 ∩ sphereBall' (n := n) v '' closedBall 0 1 =
      sphereBall (n := n) v '' sphere 0 1 := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩
    have h0 : x ≠ 0 := by
      rintro rfl
      have h1 : sphereBall' (n := n) v x' ∈ range (sphereBall' (n := n) v) := ⟨x', rfl⟩
      rw [range_sphereBall', hxx', sphereBall_zero] at h1
      exact h1 rfl
    rw [sphereBall_eq_sphereBall'_inversion v h0] at hxx'
    have h2 := injective_sphereBall' v hxx'
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 h0
    have h3 : ‖x'‖ = ‖x‖⁻¹ := by
      rw [h2, inversion_zero_one, norm_smul, norm_inv, norm_pow, norm_norm]
      field_simp
    have h4 : 1 ≤ ‖x‖ := by
      have h5 : ‖x‖⁻¹ ≤ 1 := h3 ▸ mem_closedBall_zero_iff.1 hx'
      exact (inv_le_one₀ hpos).1 h5
    exact ⟨x, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hx) h4), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    exact ⟨⟨x, sphere_subset_closedBall hx, rfl⟩, ⟨x, sphere_subset_closedBall hx,
      (sphereBall_eq_sphereBall'_of_norm_eq_one v hx1).symm⟩⟩

/-- The two ball charts of a sphere have the same image of the unit sphere. -/
theorem sphereBall_image_sphere (v : sphere (0 : E) 1) :
    sphereBall (n := n) v '' sphere 0 1 = sphereBall' (n := n) v '' sphere 0 1 :=
  image_congr fun _ hx => sphereBall_eq_sphereBall'_of_norm_eq_one v (mem_sphere_zero_iff_norm.1 hx)

end Manifold

namespace Kirby

/-- The maps `i₁` and `i₂` are local diffeomorphisms of `ℝ⁴` into the 4-sphere that are
injective, agree on the unit sphere, and map the closed unit ball onto two hemispheres: these
cover the 4-sphere and meet exactly in the image of the unit sphere. -/
structure IsHemispherePair
    (i₁ i₂ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) : Prop where
  /-- The first map is a local diffeomorphism. -/
  fst : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ i₁
  /-- The second map is a local diffeomorphism. -/
  snd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ i₂
  /-- The first map is injective. -/
  fst_injective : Function.Injective i₁
  /-- The second map is injective. -/
  snd_injective : Function.Injective i₂
  /-- The two maps agree on the unit sphere. -/
  eqOn : EqOn i₁ i₂ (sphere 0 1)
  /-- The two hemispheres cover the sphere. -/
  union : i₁ '' closedBall 0 1 ∪ i₂ '' closedBall 0 1 = univ
  /-- The two hemispheres meet in the image of the unit sphere. -/
  inter : i₁ '' closedBall 0 1 ∩ i₂ '' closedBall 0 1 = i₁ '' sphere 0 1
  /-- They are the inverse stereographic projections from opposite poles `u` and `-u`, the
  coordinates being taken in one orthonormal frame at right angles to `u`. -/
  axis : ∃ (u : EuclideanSpace ℝ (Fin 5))
      (L : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5)),
    ‖u‖ = 1 ∧ (∀ x, inner ℝ u (L x) = 0) ∧ ∀ x,
      (i₁ x : EuclideanSpace ℝ (Fin 5)) =
        (‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • L x + (‖x‖ ^ 2 - 1) • u) ∧
      (i₂ x : EuclideanSpace ℝ (Fin 5)) =
        (‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • L x + (1 - ‖x‖ ^ 2) • u)

namespace IsHemispherePair

variable {i₁ i₂ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
  (h : IsHemispherePair i₁ i₂)
include h

/-- The unit sphere has the same image under the two maps. -/
theorem image_sphere : i₁ '' sphere 0 1 = i₂ '' sphere 0 1 := image_congr h.eqOn

/-- The two maps exchanged again form a hemisphere pair. -/
theorem symm : IsHemispherePair i₂ i₁ :=
  ⟨h.snd, h.fst, h.snd_injective, h.fst_injective, h.eqOn.symm, (union_comm _ _).trans h.union,
    (inter_comm _ _).trans (h.inter.trans h.image_sphere), by
    obtain ⟨u, L, hu, hL, hi⟩ := h.axis
    refine ⟨-u, L, by rwa [norm_neg], fun x => by simp [hL x], fun x => ⟨?_, ?_⟩⟩
    · rw [(hi x).2, smul_neg, ← neg_smul, neg_sub]
    · rw [(hi x).1, smul_neg, ← neg_smul, neg_sub]⟩

omit h in
/-- The components of a point of the second hemisphere along the axis and along the images of
the coordinate directions. -/
theorem inner_snd {u : EuclideanSpace ℝ (Fin 5)}
    {L : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5)} (hu : ‖u‖ = 1)
    (hL : ∀ x, inner ℝ u (L x) = 0) {y : EuclideanSpace ℝ (Fin 5)}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hy : y = (‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • L x + (1 - ‖x‖ ^ 2) • u)) :
    inner ℝ u y = (1 - ‖x‖ ^ 2) / (‖x‖ ^ 2 + 1) ∧
      ∀ j, inner ℝ (L (EuclideanSpace.single j 1)) y = 2 * x j / (‖x‖ ^ 2 + 1) := by
  refine ⟨?_, fun j => ?_⟩ <;> rw [hy, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right]
  · rw [hL, real_inner_self_eq_norm_sq, hu]
    ring
  · rw [L.inner_map_map, real_inner_comm u, hL, EuclideanSpace.inner_single_left]
    simp [div_eq_inv_mul]

/-- The second hemisphere is the closed half of the sphere on the side of the axis. -/
theorem image_snd_closedBall {u : EuclideanSpace ℝ (Fin 5)}
    {L : EuclideanSpace ℝ (Fin 4) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5)} (hu : ‖u‖ = 1)
    (hL : ∀ x, inner ℝ u (L x) = 0)
    (hi : ∀ x, (i₁ x : EuclideanSpace ℝ (Fin 5)) =
        (‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • L x + (‖x‖ ^ 2 - 1) • u) ∧
      (i₂ x : EuclideanSpace ℝ (Fin 5)) =
        (‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • L x + (1 - ‖x‖ ^ 2) • u)) :
    i₂ '' closedBall 0 1 = {y : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 |
      0 ≤ inner ℝ u (y : EuclideanSpace ℝ (Fin 5))} := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ofPred_eq, (inner_snd hu hL (hi x).2).1]
    have hx1 := mem_closedBall_zero_iff.1 hx
    exact div_nonneg (by nlinarith [norm_nonneg x]) (by positivity)
  · rcases h.union.symm ▸ mem_univ y with ⟨x, hx, rfl⟩ | hy'
    · have hx1 := mem_closedBall_zero_iff.1 hx
      have hs : inner ℝ u (i₁ x : EuclideanSpace ℝ (Fin 5)) =
          (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
        rw [(hi x).1, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hL,
          real_inner_self_eq_norm_sq, hu]
        ring
      rw [mem_ofPred_eq, hs, le_div_iff₀ (by positivity), zero_mul] at hy
      have h1 : ‖x‖ = 1 := le_antisymm hx1 (by nlinarith [norm_nonneg x])
      exact ⟨x, hx, (h.eqOn (mem_sphere_zero_iff_norm.2 h1)).symm⟩
    · exact hy'

/-- The second hemisphere is a smooth copy of the closed ball: the sphere is pulled towards the
axis. -/
theorem isSmoothCopy_closedBall : IsSmoothCopy (𝓡 4) (i₂ '' closedBall 0 1) (closedBall 0 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨u, L, hu, hL, hi⟩ := h.axis
  refine IsSmoothCopy.of_image (θ := Manifold.spherePull hu)
    (fun p _ => h.snd.contMDiff.contMDiffAt) (fun p _ => (h.snd p).bijective_mfderiv (by simp))
    h.snd_injective.injOn (Manifold.contMDiff_spherePull hu) (Manifold.spherePull_zero hu)
    (Manifold.spherePull_add hu) fun t ht => ?_
  rw [h.image_snd_closedBall hu hL hi]
  intro y hy
  refine interior_maximal (t := {z : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 |
      0 < inner ℝ u (z : EuclideanSpace ℝ (Fin 5))}) (fun z hz => le_of_lt (α := ℝ) hz)
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)) ?_
  show 0 < inner ℝ u (Manifold.spherePull hu t y : EuclideanSpace ℝ (Fin 5))
  rw [Manifold.spherePull, Manifold.inner_sphereBoost]
  exact div_pos (add_pos_of_pos_of_nonneg (Real.sinh_pos_iff.2 ht)
    (mul_nonneg (Real.cosh_pos t).le hy))
    (Manifold.boost_denom_pos hu (Real.cosh_sq_sub_sinh_sq t) (Real.cosh_pos t) y)

/-- Two points of the closed ball have the same image under the two maps exactly if they are
one point of the unit sphere. -/
theorem eq_iff {p q : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    i₁ p = i₂ q ↔ p = q ∧ ‖p‖ = 1 := by
  refine ⟨fun he => ?_, fun ⟨hpq, h1⟩ => hpq ▸ h.eqOn (mem_sphere_zero_iff_norm.2 h1)⟩
  obtain ⟨p', hp', he'⟩ := h.inter.subset
    ⟨mem_image_of_mem i₁ (mem_closedBall_zero_iff.2 hp),
      he ▸ mem_image_of_mem i₂ (mem_closedBall_zero_iff.2 hq)⟩
  obtain rfl := h.fst_injective he'
  exact ⟨h.snd_injective ((h.eqOn hp').symm.trans he), mem_sphere_zero_iff_norm.1 hp'⟩

end IsHemispherePair

/-- For each orientation of the 4-sphere there is a hemisphere pair whose first map carries the
standard orientation of `ℝ⁴` to it at every point. -/
theorem exists_isHemispherePair
    (o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    ∃ i₁ i₂, IsHemispherePair i₁ i₂ ∧
      ∀ p, (Manifold.Orientation.euclidean 4).PreservesAt o i₁ p := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hd1 := Manifold.isLocalDiffeomorph_sphereBall (n := 4) v
  have hd2 := Manifold.isLocalDiffeomorph_sphereBall' (n := 4) v
  have hpair : IsHemispherePair (Manifold.sphereBall (n := 4) v)
      (Manifold.sphereBall' (n := 4) v) :=
    ⟨hd1, hd2, Manifold.injective_sphereBall v, Manifold.injective_sphereBall' v,
      fun x hx => Manifold.sphereBall_eq_sphereBall'_of_norm_eq_one v
        (mem_sphere_zero_iff_norm.1 hx),
      Manifold.sphereBall_image_closedBall_union v, Manifold.sphereBall_image_closedBall_inter v,
      v, (ℝ ∙ (v : EuclideanSpace ℝ (Fin 5)))ᗮ.subtypeₗᵢ.comp
        (Manifold.stereoIso (n := 4) v).symm.toLinearIsometry, mem_sphere_zero_iff_norm.1 v.2,
      fun x => Submodule.mem_orthogonal_singleton_iff_inner_right.1
        ((Manifold.stereoIso (n := 4) v).symm x).2,
      fun x => ⟨Manifold.sphereBall_coe v x, Manifold.sphereBall'_coe v x⟩⟩
  obtain ⟨oE, hoE⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hd1 o
  rcases _root_.Orientation.eq_or_eq_neg oE
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) (by simp) with h | h
  · subst h
    exact ⟨_, _, hpair, hoE⟩
  · subst h
    have hrev := Manifold.Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp) hd1 hd2
      (fun x hx => Manifold.sphereBall_eq_sphereBall'_inversion v hx) hoE
    refine ⟨_, _, hpair.symm, fun p => ?_⟩
    have h1 := (hrev p).neg
    rw [Manifold.Orientation.neg_neg, Manifold.Orientation.neg_ofModel] at h1
    have h2 : ∀ w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))), - -w = w := fun w => neg_neg w
    rw [h2] at h1
    exact h1

/-- The framed link without components presents the 4-sphere, with each of its orientations:
the sphere is the union of two hemispheres, the images of the closed unit ball under two ball
charts, and one of the two charts preserves the orientation. -/
theorem isDottedPresentation_sphere_of_orientation
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (d : Set (Fin 0))
    (o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    IsDottedPresentation L d (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o := by
  obtain ⟨i₁, i₂, h, hpres⟩ := exists_isHemispherePair o
  exact isDottedPresentation_fin_zero_of_charts L d o i₁ i₂
    h.fst.contMDiff.continuous.continuousOn h.fst_injective.injOn
    h.snd.contMDiff.continuous.continuousOn h.snd_injective.injOn h.union h.inter
    (h.inter.trans h.image_sphere) (fun p _ => h.fst.contMDiff.contMDiffAt) (fun p _ => hpres p)
    h.isSmoothCopy_closedBall

/-- The 4-sphere with its standard orientation is presented by the framed link without
components, no component carrying a dot: there are no handles, the trace is the closed 4-ball,
mapped onto a hemisphere, and the 3- and 4-handles form a second 4-ball, mapped onto the
complementary hemisphere. -/
theorem isDottedPresentation_sphere_of_fin_zero
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsDottedPresentation L ∅ (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (Manifold.sphereOrientation 4) :=
  isDottedPresentation_sphere_of_orientation L ∅ _

end Kirby
