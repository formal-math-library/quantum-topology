import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Chart

/-!
# Compact varieties have no boundary

A normal crossings divisor of a nonsingular variety contains no open set.  The points over infinity
of a level of a compactified hypercovering of a compact variety are both open and closed, and they
are a normal crossings divisor.  So there are none.

## Main results

* `FurtherNotions.IsNormalCrossing.interior_eq_empty`
* `FurtherNotions.CompactifiedHypercovering.toBase_ne_infty`
-/

open Module Module.Grassmannian Set Filter Topology

namespace FurtherNotions

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- A normal crossings divisor contains no nonempty open set. -/
theorem IsNormalCrossing.interior_eq_empty {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} {D : Set S}
    (hD : IsNormalCrossing D) : interior D = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨A, hA⟩ := exists_isRows x.1
  have hAS : A ∈ coframeSpace S := ⟨x.1, x.2, hA⟩
  obtain ⟨U, r, s, g, hU, hAU, hg, hsurj, hS, hDU⟩ := hD A hAS
  choose π hπS hπ using fun B : coframeSpace S => B.2
  replace hπ : ∀ B, IsRows (π B) B.1 := hπ
  have hc : Continuous fun B => (⟨π B, hπS B⟩ : S) :=
    continuous_of_isRows continuous_subtype_val hπ
  have hx' : (⟨π ⟨A, hAS⟩, hπS _⟩ : S) = x := Subtype.ext ((hπ ⟨A, hAS⟩).eq hA)
  -- near `A` the coframes of points of `S` are coframes of points of `D`
  obtain ⟨N, hN, hND⟩ := mem_nhds_subtype _ _ _ |>.1
    (hc.continuousAt.preimage_mem_nhds (hx'.symm ▸ mem_interior_iff_mem_nhds.1 hx))
  have hgA : HasStrictFDerivAt g (fderiv ℂ g A) A :=
    (hg.contDiffAt (hU.mem_nhds hAU)).hasStrictFDerivAt one_ne_zero
  have himage := image_mem_map (m := g) (inter_mem hN (hU.mem_nhds hAU))
  rw [hgA.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (hsurj A hAU))] at himage
  have h0 : (g A).1 = 0 := (hS.le ⟨hAS, hAU⟩).2
  have hw : (fun w : Fin s → ℂ => ((0 : Fin r → ℂ), w)) ⁻¹' (g '' (N ∩ U)) ∈ 𝓝 (g A).2 :=
    (Continuous.prodMk_right (0 : Fin r → ℂ)).continuousAt (h0 ▸ himage)
  obtain ⟨w, hw₀, B, ⟨hB, hBU⟩, hBw⟩ := (dense_pi univ fun (_ : Fin s) _ =>
    dense_compl_singleton (0 : ℂ)).inter_nhds_nonempty hw
  have hBS : B ∈ coframeSpace S := (hS.ge ⟨hBU, by rw [hBw]⟩).1
  have hBD : B ∈ coframeSpace (Subtype.val '' D) :=
    ⟨π ⟨B, hBS⟩, ⟨_, hND (a := ⟨B, hBS⟩) hB, rfl⟩, hπ ⟨B, hBS⟩⟩
  have := (hDU.le ⟨hBD, hBU⟩).2.2
  rw [hBw, Finset.prod_eq_zero_iff] at this
  obtain ⟨j, -, hj⟩ := this
  exact hw₀ j trivial hj

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}

/-- **A compact variety has no boundary**: no point of a level lies over infinity. -/
theorem CompactifiedHypercovering.toBase_ne_infty [CompactSpace M]
    (H : CompactifiedHypercovering X r) (p : Fin (r + 1)) (x : (H.levels.obj p).points) :
    H.toBase p x ≠ OnePoint.infty := fun hx => by
  have hopen : IsOpen ({OnePoint.infty} : Set (OnePoint M)) := by
    simpa using OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_univ (X := M), isCompact_univ⟩
  have := (H.isNormalCrossing p).interior_eq_empty
  rw [(hopen.preimage (H.continuous_toBase p)).interior_eq] at this
  exact this.le hx

end FurtherNotions
