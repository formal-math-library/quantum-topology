/-
The action of the isometries of hyperbolic space on the sphere at infinity.
-/
import Canon.Lemmas.Links.Hyperbolic.IsometryForm
import Canon.Published.Hyperbolic.BoundaryMap

/-!
# The action of the isometries on the sphere at infinity

The extension of an isometry of hyperbolic space to the sphere at infinity is the only map with the
limits of the isometry. The extensions are homeomorphisms and compose like the isometries.

## Main results

* `Published.Hyperbolic.boundaryMap_eq`: an isometry with the limit `q` at `p` sends `p` to `q`.
* `Published.Hyperbolic.boundaryMap_mul`: the extension of a product.
* `Published.Hyperbolic.continuous_boundaryMap`: the extension is continuous.
* `Published.Hyperbolic.boundaryMap_similarity_coe`, `boundaryMap_inversion_coe`: the extensions of
  similarities and inversions.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published.Hyperbolic

variable {n : ℕ}

/-- An isometry tends at each point at infinity to the image of this point. -/
theorem tendsto_boundaryMap (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    Tendsto g (nhdsAtInfinity p) (nhdsAtInfinity (boundaryMap g p)) :=
  (exists_tendsto_nhdsAtInfinity g p).choose_spec

/-- The image of a point at infinity is the only limit there, even along a smaller filter. -/
theorem boundaryMap_eq_of_le {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    {p q : OnePoint (EuclideanSpace ℝ (Fin n))} {l : Filter (HalfSpaceModel n)} [l.NeBot]
    (hl : l ≤ nhdsAtInfinity p) (h : Tendsto g l (nhdsAtInfinity q)) : boundaryMap g p = q :=
  eq_of_tendsto_nhdsAtInfinity ((tendsto_boundaryMap g p).mono_left hl) h

/-- An isometry with the limit `q` at the point `p` at infinity sends `p` to `q`. -/
theorem boundaryMap_eq {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    {p q : OnePoint (EuclideanSpace ℝ (Fin n))}
    (h : Tendsto g (nhdsAtInfinity p) (nhdsAtInfinity q)) : boundaryMap g p = q :=
  boundaryMap_eq_of_le le_rfl h

/-- The identity of hyperbolic space fixes each point at infinity. -/
theorem boundaryMap_one (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    boundaryMap (1 : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) p = p :=
  boundaryMap_eq tendsto_id

/-- The extension of a product of isometries is the composite of the extensions. -/
theorem boundaryMap_mul (g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) :
    boundaryMap (g * h) p = boundaryMap g (boundaryMap h p) :=
  boundaryMap_eq ((tendsto_boundaryMap g _).comp (tendsto_boundaryMap h p))

/-- The extension of the inverse of an isometry is inverse to its extension. -/
theorem boundaryMap_inv_eq_iff (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p q : OnePoint (EuclideanSpace ℝ (Fin n))) :
    boundaryMap g⁻¹ p = q ↔ boundaryMap g q = p := by
  constructor
  · rintro rfl
    rw [← boundaryMap_mul, mul_inv_cancel, boundaryMap_one]
  · rintro rfl
    rw [← boundaryMap_mul, inv_mul_cancel, boundaryMap_one]

/-- The sphere at infinity is embedded in the one-point compactification of `ℝⁿ⁺¹`. -/
theorem isEmbedding_map_vector : IsEmbedding fun p : OnePoint (EuclideanSpace ℝ (Fin n)) =>
    p.map fun a => vector a 0 := by
  have hi : Isometry fun a : EuclideanSpace ℝ (Fin n) => vector a 0 :=
    Isometry.of_dist_eq fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        norm_vector_sub_sq, sub_zero, zero_pow two_ne_zero, add_zero]
  refine (Continuous.isClosedEmbedding (OnePoint.continuous_map hi.continuous ?_)
    (Option.map_injective hi.injective)).isEmbedding
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact hi.isClosedEmbedding.tendsto_cocompact

/-- The extension of an isometry to the sphere at infinity is continuous. -/
theorem continuous_boundaryMap (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    Continuous (boundaryMap g) := by
  rw [isEmbedding_map_vector.continuous_iff, continuous_iff_continuousAt]
  intro p
  refine (closed_nhds_basis _).tendsto_right_iff.2 fun V ⟨hV, hc⟩ => ?_
  have h (q) := tendsto_comap_iff.1 ((tendsto_boundaryMap g q).trans (nhdsAtInfinity_eq _).le)
  obtain ⟨U, hU, hUV⟩ := mem_comap.1 ((nhdsAtInfinity_eq p).ge (h p hV))
  obtain ⟨W, hWU, hW, hpW⟩ := mem_nhds_iff.1 hU
  filter_upwards [isEmbedding_map_vector.continuous.continuousAt (hW.mem_nhds hpW)] with q hq
  refine hc.mem_of_tendsto (h q) ((nhdsAtInfinity_eq q).le ?_)
  exact mem_of_superset (preimage_mem_comap (hW.mem_nhds hq)) fun x hx => hUV (hWU hx)

/-- A similarity fixes the point `∞`. -/
theorem boundaryMap_similarity_infty {s : ℝ} (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)) :
    boundaryMap (similarity s hs L b) OnePoint.infty = OnePoint.infty :=
  boundaryMap_eq (tendsto_similarity_infty hs L b)

/-- A similarity sends the point `a` of the bounding plane to `s L a + b`. -/
theorem boundaryMap_similarity_coe {s : ℝ} (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (a b : EuclideanSpace ℝ (Fin n)) :
    boundaryMap (similarity s hs L b) a = ((s • L a + b : EuclideanSpace ℝ (Fin n)) : OnePoint _) :=
  boundaryMap_eq (tendsto_similarity_coe hs L a b)

/-- An inversion sends `∞` to the centre of its hemisphere. -/
theorem boundaryMap_inversion_infty (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    boundaryMap (inversion c R hR) OnePoint.infty = c :=
  boundaryMap_eq (tendsto_inversion_infty c hR)

/-- An inversion sends the centre of its hemisphere to `∞`. -/
theorem boundaryMap_inversion_center (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    boundaryMap (inversion c R hR) c = OnePoint.infty :=
  boundaryMap_eq (tendsto_inversion_center c hR)

/-- On the other points of the bounding plane an inversion is the inversion in a sphere. -/
theorem boundaryMap_inversion_coe (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ c) :
    boundaryMap (inversion c R hR) a =
      ((EuclideanGeometry.inversion c R a : EuclideanSpace ℝ (Fin n)) : OnePoint _) :=
  boundaryMap_eq (tendsto_inversion_coe c hR ha)

end Published.Hyperbolic

end
