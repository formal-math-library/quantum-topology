/-
A link is split if and only if a sphere in its complement separates two of its components.
-/
import Canon.Bridge.Proofs.Knot.Menasco.LinkComplement
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SplitIsotopy
import Canon.Lemmas.Links3.Manifold3.SphereSides
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Reflection
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Cap
import Canon.Published3.Knot.SplitLink

/-!
# Split links and spheres in their complements

A link of `ℝ³` is split, in the sense of `Knot.Link.IsSplitLink`, when some isotopy brings it into a
position where a round sphere has components inside and outside.  Without the isotopy the sphere
need not be round: the link is split if and only if a 2-sphere in its complement has components of
the link on both sides (`Published3.IsSplitLink`), in `ℝ³` or in the 3-sphere.  It is also split if
and only if a homeomorphism of `ℝ³` carries its components to the two sides of a plane.

Route: the complement of a link that is not split is irreducible, so a sphere in it bounds a ball
off the link; the rest of the 3-sphere is the interior of a ball, hence connected, and contains
the link.

## Main results

* `Knot.Link.isSplitLink_iff_carrier`: spheres in `ℝ³`;
* `Knot.Link.isSplitLink_iff_carrier_toSphere`: spheres in the 3-sphere;
* `Knot.Link.isSplitLink_iff_exists_homeomorph`: homeomorphisms of `ℝ³` and planes.
-/

noncomputable section

open Metric Module Set Topology
open scoped Manifold

/-- A compact set in an open half-space lies in a ball whose closure lies in the half-space. -/
theorem IsCompact.exists_ball_of_inner_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsCompact K) {v : E} (hv : v ≠ 0) {c : ℝ}
    (h : ∀ x ∈ K, inner ℝ v x < c) :
    ∃ (p : E) (r : ℝ), (∀ x ∈ K, dist x p < r) ∧
      ∀ x, c < inner ℝ v x → r < dist x p := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- a bound for the radius
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (f := fun x =>
    (‖x‖ ^ 2 * ‖v‖ ^ 2 - 2 * c * inner ℝ v x + c ^ 2) / (2 * (c - inner ℝ v x)))
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
      (mul_pos two_pos (sub_pos.2 (h x hx))).ne')).bddAbove
  set T := max M 0 + 1
  have hT : 0 < T := by positivity
  have hMT : M < T := (le_max_left M 0).trans_lt (lt_add_one _)
  have hp : inner ℝ v (((c - T) / ‖v‖ ^ 2) • v) = c - T := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨((c - T) / ‖v‖ ^ 2) • v, T / ‖v‖, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := hM (mem_image_of_mem _ hx)
    rw [div_le_iff₀ (mul_pos two_pos (sub_pos.2 (h x hx)))] at h1
    rw [lt_div_iff₀ hv']
    refine lt_of_pow_lt_pow_left₀ 2 hT.le ?_
    have h2 : (dist x (((c - T) / ‖v‖ ^ 2) • v) * ‖v‖) ^ 2 =
        ‖x‖ ^ 2 * ‖v‖ ^ 2 - 2 * (c - T) * inner ℝ v x + (c - T) ^ 2 := by
      rw [mul_pow, dist_eq_norm, norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
    rw [h2]
    nlinarith [mul_pos (sub_pos.2 (h x hx)) (sub_pos.2 hMT)]
  · rw [div_lt_iff₀ hv', dist_eq_norm, mul_comm]
    refine lt_of_lt_of_le ?_ (real_inner_le_norm v _)
    rw [inner_sub_right, hp]
    linarith

/-- A sphere that splits a link of `ℝ³` still does so when `ℝ³` is regarded as the 3-sphere without
a point. -/
theorem Published3.IsSplitLink.image_stereoInv {L : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSplitLink L) : IsSplitLink (Knot.stereoInv '' L) := by
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨c, hc, hL, a, ha, b, hb, hab'⟩ := h
  have hr : (range fun x => (Knot.stereoInv ∘ c) (x, 0)) =
      Knot.stereoInv '' range fun x => c (x, 0) := range_comp Knot.stereoInv fun x => c (x, 0)
  have hc' := Knot.isOpenEmbedding_stereoInv.comp hc
  refine ⟨Knot.stereoInv ∘ c, hc', hr ▸ (disjoint_image_iff Knot.stereoInv_injective).2 hL, _,
    mem_image_of_mem _ ha, _, mem_image_of_mem _ hb, fun hab => hab' ?_⟩
  -- the side of the sphere with the two points, without the pole
  set S := range fun x => (Knot.stereoInv ∘ c) (x, 0)
  have hS : IsClosed S := (isCompact_range (hc'.continuous.comp (by fun_prop))).isClosed
  have hW := isPathConnected_pathComponentIn hab.source_mem
  have hWo := hS.isOpen_compl.pathComponentIn (Knot.stereoInv a)
  have hne : ∀ x, Knot.stereoInv x ≠ Knot.spherePole := fun x hx => by
    simpa [hx] using (Knot.range_stereoInv_eq_compl_pole.subset (mem_range_self x))
  have hpre := Manifold.isPreconnected_diff_finite (I := 𝓡 3)
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hWo
    hW.isConnected.isPreconnected (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (finite_singleton Knot.spherePole)
  have hmem : Knot.stereoInv a ∈ pathComponentIn Sᶜ (Knot.stereoInv a) \ {Knot.spherePole} :=
    ⟨mem_pathComponentIn_self hab.source_mem, hne a⟩
  have hpath := (hWo.sdiff isClosed_singleton).isConnected_iff_isPathConnected.1 ⟨⟨_, hmem⟩, hpre⟩
  rw [← image_preimage_eq_of_subset (f := Knot.stereoInv)
    (s := pathComponentIn Sᶜ (Knot.stereoInv a) \ {Knot.spherePole}) fun x hx =>
      Knot.range_stereoInv_eq_compl_pole.ge hx.2,
    ← Knot.isEmbedding_stereoInv.isPathConnected_iff] at hpath
  refine (hpath.joinedIn a hmem b ⟨hab, hne b⟩).mono fun x hx hxS => ?_
  exact (pathComponentIn_subset hx.1 : Knot.stereoInv x ∉ S) (hr.ge (mem_image_of_mem _ hxS))

namespace Knot.Link

variable {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- A link is split if a sphere in its complement in the 3-sphere has components on both sides. -/
theorem isSplitLink_of_carrier_toSphere (h : Published3.IsSplitLink L.toSphere.carrier) :
    L.IsSplitLink := by
  by_contra hs
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨c, hc, hL, x, hx, y, hy, hsep⟩ := h
  -- the sphere bounds a ball off the link
  obtain ⟨c', hc', hU, hc0⟩ := NecksCaps.exists_thin_collar hc L.toSphere.complement.isOpen
    fun s => disjoint_right.1 hL (mem_range_self s)
  have hd : IsOpenEmbedding fun q => (⟨c' q, hU (mem_range_self q)⟩ : L.toSphere.complement) :=
    .of_comp _ L.toSphere.complement.isOpen.isOpenEmbedding_subtypeVal hc'
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  obtain ⟨f, hf, -, hfS⟩ := (L.isIrreducible_complement (Fin.pos i) hs).toManifold3 _ hd
  have h₁ : IsEmbedding (Subtype.val ∘ f) := IsEmbedding.subtypeVal.comp hf
  have hb₁ : (Subtype.val ∘ f) '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1} =
      range fun s => c (s, 0) := by
    rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext hc0)
  -- the rest of the 3-sphere is the interior of a ball
  obtain ⟨g, h₂, hb₂, hd₂⟩ := Schoenflies.exists_ball_sphere_disjoint (n := 3) (by norm_num) hc
    (FurtherNotions.ShadowDrawing.isPreconnected_image_ball h₁) ⟨_, ⟨0, by simp⟩, by simp, rfl⟩ (by
      rw [← hb₁, disjoint_image_iff h₁.injective, disjoint_left]
      exact fun q hq hq' => hq'.ne hq)
  have hcov := FurtherNotions.ShadowDrawing.range_union_range_eq_univ hc h₁ h₂ hb₁ hb₂
    (hd₂.mono_left (image_subset_range _ _)).symm
  have hin : L.toSphere.carrier ⊆ g '' {q | ‖(q : EuclideanSpace ℝ (Fin 3))‖ < 1} := fun z hz => by
    have h1 : z ∉ range (Subtype.val ∘ f) := by
      rintro ⟨q, rfl⟩
      exact (f q).2 hz
    have h2 := (hcov.ge (mem_univ z)).resolve_left h1
    rw [FurtherNotions.ShadowDrawing.range_eq_union, hb₂, ← hb₁] at h2
    exact h2.resolve_right fun h => h1 (image_subset_range _ _ h)
  have hpath := (FurtherNotions.ShadowDrawing.isOpen_image_ball h₂).isConnected_iff_isPathConnected.1
    ⟨⟨x, hin hx⟩, FurtherNotions.ShadowDrawing.isPreconnected_image_ball h₂⟩
  refine hsep ((hpath.joinedIn x (hin hx) y (hin hy)).mono ?_)
  rw [← hb₂]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
  rw [h₂.injective h] at hq'
  exact hq.ne hq'

/-- If a homeomorphism of `ℝ³` carries some components of a link into a ball and the others out of
it, then a 2-sphere splits the link. -/
theorem isSplitLink_carrier_of_homeomorph (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {S : Set (Fin n)} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (h1 : ∀ i ∈ S, ∀ t, dist (h (L i t)) p < r) (h2 : ∀ i ∉ S, ∀ t, r < dist (h (L i t)) p) :
    Published3.IsSplitLink L.carrier := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨j, hj⟩ := hS'
  have hr : 0 < r := dist_nonneg.trans_lt (h1 i hi 0)
  have hc : (range fun x => (h.symm ∘ Manifold3.roundCollar p r) (x, 0)) = h ⁻¹' sphere p r := by
    rw [← Manifold3.range_roundCollar p hr, ← h.image_symm, ← range_comp]
    rfl
  refine ⟨h.symm ∘ Manifold3.roundCollar p r,
    h.symm.isOpenEmbedding.comp (Manifold3.isOpenEmbedding_roundCollar p hr), ?_,
    L i 0, mem_iUnion.2 ⟨i, 0, rfl⟩, L j 0, mem_iUnion.2 ⟨j, 0, rfl⟩, ?_⟩
  · rw [hc, disjoint_left]
    intro x hx
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    by_cases hk : k ∈ S
    · exact (h1 k hk t).ne
    · exact (h2 k hk t).ne'
  · rw [hc]
    rintro ⟨γ, hγ⟩
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (f := fun t => dist (h (γ t)) p) (c := r)
      ((h.continuous.comp γ.continuous).dist continuous_const)
      ⟨0, by simpa using (h1 i hi 0).le⟩ ⟨1, by simpa using (h2 j hj 0).le⟩
    exact hγ t ht

/-- A link of `ℝ³` is split if and only if some 2-sphere in its complement has components of the
link on both sides. -/
theorem isSplitLink_iff_carrier : L.IsSplitLink ↔ Published3.IsSplitLink L.carrier := by
  constructor
  · rintro ⟨L', p, r, S, hL, hS, hS', h1, h2⟩
    obtain ⟨h, hh⟩ := hL.exists_homeomorph
    simp only [← hh] at h1 h2
    exact L.isSplitLink_carrier_of_homeomorph h hS hS' h1 h2
  · intro h
    refine L.isSplitLink_of_carrier_toSphere ?_
    rw [carrier_toSphere]
    exact h.image_stereoInv

/-- A link is split if and only if some 2-sphere in its complement in the 3-sphere has components
of the link on both sides. -/
theorem isSplitLink_iff_carrier_toSphere :
    L.IsSplitLink ↔ Published3.IsSplitLink L.toSphere.carrier := by
  refine ⟨fun h => ?_, L.isSplitLink_of_carrier_toSphere⟩
  rw [carrier_toSphere]
  exact (L.isSplitLink_iff_carrier.1 h).image_stereoInv

/-- A link is split if and only if a homeomorphism of `ℝ³` carries its components to the two sides
of a plane, with at least one component on each side. -/
theorem isSplitLink_iff_exists_homeomorph :
    L.IsSplitLink ↔ ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (S : Set (Fin n)), v ≠ 0 ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
        (∀ i ∈ S, ∀ t, inner ℝ v (h (L i t)) < c) ∧ ∀ i ∉ S, ∀ t, c < inner ℝ v (h (L i t)) := by
  refine ⟨fun h => h.exists_homeomorph_inner_lt, ?_⟩
  rintro ⟨h, v, c, S, hv, hS, hS', h1, h2⟩
  obtain ⟨p, r, h3, h4⟩ := ((S.toFinite.isCompact_biUnion fun k _ =>
    L.isCompact_range_component k).image h.continuous).exists_ball_of_inner_lt hv (c := c) (by
      rintro _ ⟨_, hx, rfl⟩
      obtain ⟨k, hk, t, rfl⟩ := mem_iUnion₂.1 hx
      exact h1 k hk t)
  exact L.isSplitLink_iff_carrier.2 (L.isSplitLink_carrier_of_homeomorph h hS hS'
    (fun k hk t => h3 _ (mem_image_of_mem h (mem_iUnion₂.2 ⟨k, hk, t, rfl⟩)))
    fun k hk t => h4 _ (h2 k hk t))

end Knot.Link

end
