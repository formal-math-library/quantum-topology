import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Conditions
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Seam
import Canon.Published2.ThreeManifold.BoundaryInjective

/-!
# Boundary π₁-injectivity of the sides of a band

A carving of a 3-manifold `W` has a compact surface with a band.  The condition
`Canon.Carving.IsBoundaryIncompressible` is about the two sides of the band, which are parallel
copies of the surface, in the manifold cut along the surface.  It says that they are boundary
π₁-injective, `Published2.ThreeManifold.IsBoundaryPi1Injective`, in what is left of `W` off the
surface.

## Main results

* `Published2.Links.ThreeManifold.mem_boundary_bandSides_iff`: the boundary of the two sides.
* `Published2.Links.ThreeManifold.carving_isBoundaryIncompressible_iff`
-/

open Canon Function Set Topology

namespace Published2.Links.ThreeManifold

/-- A map carries a homotopy of paths to one of the image paths. -/
theorem homotopic_of_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}
    {x' y' : Y} {p q : Path x y} {p' q' : Path x' y'} (h : p.Homotopic q) (f : C(X, Y))
    (hp : ∀ t, f (p t) = p' t) (hq : ∀ t, f (q t) = q' t) : p'.Homotopic q' := by
  obtain rfl : f x = x' := by simpa using hp 0
  obtain rfl : f y = y' := by simpa using hp 1
  obtain rfl : p.map f.continuous = p' := Path.ext (funext hp)
  obtain rfl : q.map f.continuous = q' := Path.ext (funext hq)
  exact h.map f

variable {W : Type} [TopologicalSpace W] (K : Carving W)

/-- What is left of the manifold off the surface of the carving. -/
def offSurface : Set W := (K.band '' {q | (q.2 : ℝ) = 0})ᶜ

variable {K}

theorem body_subset_offSurface : K.body ⊆ offSurface K := by
  rintro x hx ⟨q, hq, rfl⟩
  exact hx ⟨q, by simp [show (q.2 : ℝ) = 0 from hq], rfl⟩

variable [T2Space W]

/-- The boundary of the two sides of the band is the seam. -/
theorem mem_boundary_bandSides_iff (x : K.bandSides) :
    x ∈ TopManifold.boundary 2 K.bandSides ↔ (x : W) ∈ K.seam := by
  obtain ⟨_, ⟨g, t⟩, ht, rfl⟩ := x
  have hi := K.isEmbedding_band.injective
  -- a side is open in the two sides
  let f (g : K.surface) : K.bandSides := ⟨K.band (g, t), (g, t), ht, rfl⟩
  have hf : IsOpenEmbedding f := by
    refine ⟨IsEmbedding.of_comp ((K.isEmbedding_band.continuous.comp (by fun_prop)).subtype_mk _)
      continuous_subtype_val (K.isEmbedding_band.comp (isEmbedding_prodMkLeft t)), ?_⟩
    have h : range f = (Subtype.val ⁻¹' (K.band '' {q | (q.2 : ℝ) = -t}))ᶜ := by
      ext ⟨_, ⟨g', t'⟩, ht', rfl⟩
      constructor
      · rintro ⟨y, hy⟩ ⟨q, hq, h⟩
        obtain rfl := hi h
        obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (hi (congrArg Subtype.val hy))
        have h0 : (t : ℝ) = 0 := self_eq_neg.1 hq
        exact zero_ne_one (((congrArg _ h0).trans abs_zero).symm.trans ht)
      · intro h
        rcases abs_eq_abs.1 (ht'.trans ht.symm) with h' | h'
        · exact ⟨g', Subtype.ext (congrArg K.band (Prod.ext rfl (Subtype.ext h'.symm)))⟩
        · exact absurd ⟨_, h', rfl⟩ h
    rw [h]
    exact ((isClosed_eq (by fun_prop) continuous_const).isCompact.image
      K.isEmbedding_band.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val
  rw [show (⟨K.band (g, t), (g, t), ht, rfl⟩ : K.bandSides) = f g from rfl,
    TopManifold.mem_boundary_iff_of_isOpenEmbedding hf,
    TopManifold.boundary_eq_other_of_other K.isSurface]
  show _ ↔ K.band (g, t) ∈ K.seam
  rw [Carving.seam, hi.mem_set_image]
  exact (and_iff_right ht).symm

/-- The manifold off the surface retracts to the manifold off the band, and its boundary to the
boundary there. -/
theorem exists_retraction : ∃ r : C(offSurface K, K.body),
    (∀ x : offSurface K, (x : W) ∈ K.body → (r x : W) = x) ∧
    ∀ x : offSurface K, (x : W) ∈ manifoldBoundary 3 W → (r x : W) ∈ K.outer := by
  have hi := K.isEmbedding_band.injective
  -- the end of the band on the side of a height
  let e (t : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
    ⟨t / |(t : ℝ)|, abs_le.1 (by rw [abs_div, abs_abs]; exact div_self_le_one _)⟩
  have he {t : Icc (-1 : ℝ) 1} (ht : (t : ℝ) ≠ 0) : |(e t : ℝ)| = 1 := by
    rw [show (e t : ℝ) = t / |(t : ℝ)| from rfl, abs_div, abs_abs, div_self (abs_ne_zero.2 ht)]
  let r : W → W := extend K.band (fun q => K.band (q.1, e q.2)) id
  have hr (q) : r (K.band q) = K.band (q.1, e q.2) := hi.extend_apply _ _ q
  have hr' {x : W} (hx : x ∉ range K.band) : r x = x := extend_apply' _ _ _ hx
  have hrb {x : W} (hx : x ∈ K.body) : r x = x := by
    by_cases h : x ∈ range K.band
    · obtain ⟨⟨g, t⟩, rfl⟩ := h
      have ht := Carving.band_mem_body_iff.1 hx
      rw [hr]
      exact congrArg K.band (Prod.ext rfl (Subtype.ext ((congrArg _ ht).trans (div_one _))))
    · exact hr' h
  have hne {q} (hq : K.band q ∈ offSurface K) : (q.2 : ℝ) ≠ 0 := fun h => hq ⟨q, h, rfl⟩
  have hmem (x : offSurface K) : r x ∈ K.body := by
    by_cases h : (x : W) ∈ range K.band
    · obtain ⟨q, hq⟩ := h
      rw [← hq, hr]
      exact Carving.band_mem_body_iff.2 (he (hne (hq ▸ x.2)))
    · rw [hr' h]
      exact fun ⟨q, _, hq⟩ => h ⟨q, hq⟩
  have hc : Continuous fun x : offSurface K => r x := by
    have hcover : (Subtype.val ⁻¹' K.body : Set (offSurface K)) ∪
        Subtype.val ⁻¹' range K.band = univ :=
      eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => by
        obtain ⟨q, -, hq⟩ := not_not.1 hx
        exact ⟨q, hq⟩
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed
      (continuous_subtype_val.continuousOn.congr fun x hx => hrb hx) ?_
      (Carving.isClosed_body.preimage continuous_subtype_val)
      ((isCompact_range K.isEmbedding_band.continuous).isClosed.preimage continuous_subtype_val)
    let j (q : {q : K.surface × Icc (-1 : ℝ) 1 // (q.2 : ℝ) ≠ 0}) : offSurface K :=
      ⟨K.band q, by
        rintro ⟨q', hq', h⟩
        exact q.2 (hi h ▸ hq')⟩
    have hj : IsEmbedding j := IsEmbedding.of_comp
      ((K.isEmbedding_band.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (K.isEmbedding_band.comp IsEmbedding.subtypeVal)
    have hB : (Subtype.val ⁻¹' range K.band : Set (offSurface K)) = j '' univ := by
      rw [image_univ]
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨⟨q, hne hx⟩, rfl⟩
      · rintro ⟨q, hq⟩
        exact ⟨q, congrArg Subtype.val hq⟩
    rw [hB, hj.isInducing.continuousOn_image_iff, continuousOn_univ]
    have h : (fun x : offSurface K => r x) ∘ j = fun q => K.band (q.1.1, e q.1.2) :=
      funext fun q => hr q
    rw [h]
    refine K.isEmbedding_band.continuous.comp (Continuous.prodMk (by fun_prop) ?_)
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun q => ?_) _
    exact abs_ne_zero.2 q.2
  refine ⟨⟨fun x => ⟨r x, hmem x⟩, hc.subtype_mk _⟩, fun x hx => hrb hx, fun x hx => ⟨?_, hmem x⟩⟩
  show r x ∈ manifoldBoundary 3 W
  by_cases h : (x : W) ∈ range K.band
  · obtain ⟨q, hq⟩ := h
    rw [← hq, hr, K.band_mem_boundary_iff]
    exact (K.band_mem_boundary_iff q).1 (hq.symm ▸ hx)
  · rwa [hr' h]

/-- **The condition on a carving that its band is boundary incompressible says that the two sides of
the band are boundary π₁-injective in the manifold off the surface.** -/
theorem carving_isBoundaryIncompressible_iff (hW : IsTopologicalManifoldWithBoundary 3 W) :
    K.IsBoundaryIncompressible ↔ Published2.ThreeManifold.IsBoundaryPi1Injective
      (Subtype.val ⁻¹' K.bandSides : Set (offSurface K)) := by
  have hbd (x : offSurface K) :
      x ∈ TopManifold.boundary 3 (offSurface K) ↔ (x : W) ∈ manifoldBoundary 3 W := by
    rw [TopManifold.boundary_subtype_of_isOpen, TopManifold.boundary_eq_other_of_other hW]
    · rfl
    · exact ((isClosed_eq (by fun_prop) continuous_const).isCompact.image
        K.isEmbedding_band.continuous).isClosed.isOpen_compl
  -- the two sides as a subset of the manifold off the surface
  let φ : K.bandSides ≃ₜ (Subtype.val ⁻¹' K.bandSides : Set (offSurface K)) :=
    { toFun x := ⟨⟨x, body_subset_offSurface (Carving.bandSides_subset_body x.2)⟩, x.2⟩
      invFun x := ⟨x.1.1, x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hφ (x : (Subtype.val ⁻¹' K.bandSides : Set (offSurface K))) :
      x ∈ TopManifold.boundary 2 (Subtype.val ⁻¹' K.bandSides : Set (offSurface K)) ↔
        (x.1.1 : W) ∈ K.seam :=
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding φ.isOpenEmbedding (φ.symm x)).trans
      (mem_boundary_bandSides_iff _)
  constructor
  · rintro h x y α hx hy ⟨β, hβ, hH⟩
    obtain ⟨r, hr, hr'⟩ := exists_retraction (K := K)
    have hb {z : W} (hz : z ∈ K.bandSides) : z ∈ K.body := Carving.bandSides_subset_body hz
    obtain ⟨η, hη, hH'⟩ := h x.1.1 y.1.1 x.2 y.2 (hb x.2) (hb y.2) ((hφ x).1 hx) ((hφ y).1 hy)
      (α.map φ.symm.continuous)
      ((β.map r.continuous).cast (Subtype.ext (hr _ (hb x.2)).symm)
        (Subtype.ext (hr _ (hb y.2)).symm))
      ((α.map φ.symm.continuous).map (continuous_inclusion Carving.bandSides_subset_body))
      (fun t => hr' _ ((hbd _).1 (hβ t))) (fun t => rfl)
      (homotopic_of_map hH.symm r (fun t => rfl) fun t => Subtype.ext (hr _ (hb (α t).2)))
    exact ⟨η.map φ.continuous, fun t => (hφ _).2 (hη t),
      homotopic_of_map hH'.symm ⟨_, φ.continuous⟩ (fun t => rfl) fun t => rfl⟩
  · intro h x y hx hy hx' hy' hxs hys γ α γ' hα hγ hH
    obtain ⟨η, hη, hH'⟩ := h (φ ⟨x, hx⟩) (φ ⟨y, hy⟩) (γ.map φ.continuous) ((hφ _).2 hxs)
      ((hφ _).2 hys)
      ⟨α.map (continuous_inclusion body_subset_offSurface), fun t => (hbd _).2 (hα t).1,
        homotopic_of_map hH.symm ⟨_, continuous_inclusion body_subset_offSurface⟩
          (fun t => Subtype.ext (hγ t)) fun t => rfl⟩
    exact ⟨η.map φ.symm.continuous, fun t => (hφ _).1 (hη t),
      homotopic_of_map hH'.symm ⟨_, φ.symm.continuous⟩ (fun t => rfl) fun t => rfl⟩

end Published2.Links.ThreeManifold
