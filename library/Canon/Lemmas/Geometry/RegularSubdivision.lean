/-
The lower facets of a lifted point configuration subdivide its convex hull.
-/
import Canon.Geometry.RegularTriangulation
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Regular subdivisions

For a finite configuration that spans the space and any heights on its points, the projections
of the lower facets of the lifted configuration cover the convex hull of the configuration, and
two of them meet in the convex hull of their common points. For a regular triangulation these are
the axioms of a triangulation of the configuration.

The covering is proved by maximising the value at a given point among the affine functions that
are at most the heights: the maximum is attained at one of the finitely many functions whose
tight points span the space, and the tight points of a maximiser surround the given point.

## Main results

* `Geometry.exists_isLowerFacet_mem_convexHull`: covering.
* `Geometry.IsLowerFacet.convexHull_inter`: two facets meet in a common face.
* `Geometry.IsRegularTriangulation.biUnion_convexHull`,
  `Geometry.IsRegularTriangulation.convexHull_inter`,
  `Geometry.IsRegularTriangulation.nonempty`.
-/

noncomputable section

open Set

namespace Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E} {h : E → ℝ}

/-- An affine function that is at most `0` on a set and vanishes at a point of its convex hull
exhibits the point in the convex hull of its zeros in the set. -/
theorem mem_convexHull_sep_eq_zero {F : Set E} {d : E →ᵃ[ℝ] ℝ} (hd : ∀ p ∈ F, d p ≤ 0) {x : E}
    (hx : x ∈ convexHull ℝ F) (hx0 : d x = 0) : x ∈ convexHull ℝ {p ∈ F | d p = 0} := by
  set K := convexHull ℝ {p ∈ F | d p = 0} with hK
  have hKd : ∀ y ∈ K, d y = 0 := by
    have h0 : Convex ℝ (d ⁻¹' {0}) := (convex_singleton (0 : ℝ)).affine_preimage d
    exact fun y hy => convexHull_min (fun p hp => hp.2) h0 hy
  have hconv : Convex ℝ ({y | d y < 0} ∪ K) := by
    intro a ha b hb s t hs ht hst
    have hval : d (s • a + t • b) = s * d a + t * d b := Convex.combo_affine_apply hst
    have hda : d a ≤ 0 := ha.elim (fun h => le_of_lt (α := ℝ) h) fun h => (hKd a h).le
    have hdb : d b ≤ 0 := hb.elim (fun h => le_of_lt (α := ℝ) h) fun h => (hKd b h).le
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_add] at hst
      simpa [hst] using hb
    rcases ht.eq_or_lt with rfl | ht'
    · rw [add_zero] at hst
      simpa [hst] using ha
    rcases ha with ha | ha
    · left
      have : d a < 0 := ha
      show d (s • a + t • b) < 0
      rw [hval]
      nlinarith [mul_neg_of_pos_of_neg hs' this, mul_nonpos_of_nonneg_of_nonpos ht hdb]
    rcases hb with hb | hb
    · left
      have : d b < 0 := hb
      show d (s • a + t • b) < 0
      rw [hval]
      nlinarith [mul_neg_of_pos_of_neg ht' this, mul_nonpos_of_nonneg_of_nonpos hs hda]
    · exact Or.inr (convex_convexHull ℝ _ ha hb hs ht hst)
  have hF : F ⊆ {y | d y < 0} ∪ K := fun p hp =>
    (hd p hp).lt_or_eq.imp id fun he => subset_convexHull ℝ _ ⟨hp, he⟩
  exact (convexHull_min hF hconv hx).resolve_left fun hlt => (hlt : d x < 0).ne hx0

/-- Two lower facets meet in the convex hull of their common points. -/
theorem IsLowerFacet.convexHull_inter {F G : Set E} (hF : IsLowerFacet A h F)
    (hG : IsLowerFacet A h G) :
    convexHull ℝ F ∩ convexHull ℝ G = convexHull ℝ (F ∩ G) := by
  refine (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right)).antisymm' ?_
  obtain ⟨f, hf, rfl, -⟩ := hF
  obtain ⟨g, hg, rfl, -⟩ := hG
  rintro x ⟨hxF, hxG⟩
  have hle : ∀ p ∈ {p ∈ A | f p = h p}, (g - f) p ≤ 0 := fun p hp => by
    show g p - f p ≤ 0
    linarith [hg p hp.1, hp.2]
  have h1 : (g - f) x ≤ 0 :=
    convexHull_min hle ((convex_Iic (0 : ℝ)).affine_preimage (g - f)) hxF
  have h2 : 0 ≤ (g - f) x := by
    refine convexHull_min (fun p hp => ?_) ((convex_Ici (0 : ℝ)).affine_preimage (g - f)) hxG
    show (0 : ℝ) ≤ g p - f p
    linarith [hf p hp.1, hp.2]
  refine convexHull_mono ?_ (mem_convexHull_sep_eq_zero hle hxF (le_antisymm h1 h2))
  rintro p ⟨⟨hp, hfp⟩, hd⟩
  exact ⟨⟨hp, hfp⟩, hp, by rw [← hfp, ← sub_eq_zero]; exact hd⟩

/-- An affine function that vanishes on a subset of smaller affine span, but not on all of the
set. -/
theorem exists_affineMap_vanishing (hne : A.Nonempty) {T : Set E} (hTA : T ⊆ A)
    (hT : affineSpan ℝ T ≠ affineSpan ℝ A) :
    ∃ g : E →ᵃ[ℝ] ℝ, (∀ p ∈ T, g p = 0) ∧ ∃ q ∈ A, g q ≠ 0 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · obtain ⟨q, hq⟩ := hne
    exact ⟨AffineMap.const ℝ E 1, by simp, q, hq, by simp⟩
  obtain ⟨q, hq, hqT⟩ : ∃ q ∈ A, q ∉ affineSpan ℝ T := by
    by_contra! hall
    exact hT ((affineSpan_mono ℝ hTA).antisymm (affineSpan_le.2 hall))
  have hv : q - p₀ ∉ (affineSpan ℝ T).direction := fun h => hqT <| by
    simpa using AffineSubspace.vadd_mem_of_mem_direction h (mem_affineSpan ℝ hp₀)
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hv
  refine ⟨φ.toAffineMap - AffineMap.const ℝ E (φ p₀), fun p hp => ?_, q, hq, ?_⟩
  · have := LinearMap.mem_ker.1 (hker (AffineSubspace.vsub_mem_direction
      (mem_affineSpan ℝ hp) (mem_affineSpan ℝ hp₀)))
    simpa [vsub_eq_sub, map_sub] using this
  · simpa [map_sub] using hφ

/-- A point in the convex hull: the affine functions that are at most the heights are dominated
there by those of the lower facets. -/
theorem exists_isLowerFacet_ge (hA : A.Finite) {x : E}
    (hx : x ∈ convexHull ℝ A) (f : E →ᵃ[ℝ] ℝ) (hf : ∀ p ∈ A, f p ≤ h p) :
    ∃ f' : E →ᵃ[ℝ] ℝ, (∀ p ∈ A, f' p ≤ h p) ∧ affineSpan ℝ {p ∈ A | f' p = h p} = affineSpan ℝ A ∧
      f x ≤ f' x := by
  classical
  induction hn : (A \ {p ∈ A | f p = h p}).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  subst hn
  by_cases hT : affineSpan ℝ {p ∈ A | f p = h p} = affineSpan ℝ A
  · exact ⟨f, hf, hT, le_rfl⟩
  have hne : A.Nonempty := convexHull_nonempty_iff.1 ⟨x, hx⟩
  obtain ⟨g, hg, hg0, hgx⟩ : ∃ g : E →ᵃ[ℝ] ℝ, (∀ p ∈ {p ∈ A | f p = h p}, g p = 0) ∧
      (∃ q ∈ A, 0 < g q) ∧ 0 ≤ g x := by
    obtain ⟨g, hg, q, hq, hgq⟩ := exists_affineMap_vanishing hne (fun p hp => hp.1) hT
    have hpos : ∀ k : E →ᵃ[ℝ] ℝ, 0 < k x → ∃ q ∈ A, 0 < k q := fun k hk => by
      by_contra! hcon
      exact hk.not_ge (convexHull_min hcon ((convex_Iic (0 : ℝ)).affine_preimage k) hx)
    rcases lt_trichotomy (g x) 0 with hx' | hx' | hx'
    · refine ⟨-g, fun p hp => by simp [hg p hp], hpos _ (by simpa using hx'), ?_⟩
      simpa using hx'.le
    · rcases hgq.lt_or_gt with hq' | hq'
      · exact ⟨-g, fun p hp => by simp [hg p hp], ⟨q, hq, by simpa using hq'⟩, by simp [hx']⟩
      · exact ⟨g, hg, ⟨q, hq, hq'⟩, hx'.ge⟩
    · exact ⟨g, hg, hpos g hx', hx'.le⟩
  obtain ⟨r, hr', hmin⟩ := Finset.exists_min_image
    (hA.toFinset.filter fun q => 0 < g q) (fun q => (h q - f q) / g q)
    (by obtain ⟨q, hq, hgq⟩ := hg0; exact ⟨q, by simp [hA.mem_toFinset, hq, hgq]⟩)
  obtain ⟨hr, hgr⟩ := Finset.mem_filter.1 hr'
  rw [hA.mem_toFinset] at hr
  set t := (h r - f r) / g r with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hf r hr]) hgr.le
  have hf' : ∀ p ∈ A, (f + t • g) p ≤ h p := fun p hp => by
    show f p + t * g p ≤ h p
    rcases le_or_gt (g p) 0 with hgp | hgp
    · nlinarith [hf p hp]
    · have := (le_div_iff₀ hgp).1 (hmin p (by simp [hA.mem_toFinset, hp, hgp]))
      linarith
  have hlt : (A \ {p ∈ A | (f + t • g) p = h p}).ncard < (A \ {p ∈ A | f p = h p}).ncard := by
    have hsub : A \ {p ∈ A | (f + t • g) p = h p} ⊆ A \ {p ∈ A | f p = h p} := fun p hp =>
      ⟨hp.1, fun hfp => hp.2 ⟨hp.1, show f p + t * g p = h p by rw [hg p hfp, hfp.2]; simp⟩⟩
    refine Set.ncard_lt_ncard ((ssubset_iff_of_subset hsub).2 ⟨r, ⟨hr, fun hfr => ?_⟩,
      fun hr' => hr'.2 ⟨hr, ?_⟩⟩) hA.sdiff
    · exact hgr.ne' (hg r hfr)
    · show f r + t * g r = h r
      rw [ht, div_mul_cancel₀ _ hgr.ne']
      ring
  obtain ⟨f', h1, h2, h3⟩ := ih _ hlt (f + t • g) hf' rfl
  refine ⟨f', h1, h2, le_trans ?_ h3⟩
  show f x ≤ f x + t * g x
  nlinarith

/-- A point outside the convex hull of a finite set is separated from it by an affine function. -/
theorem exists_affineMap_neg_of_notMem {T : Set E} (hT : T.Finite) {x : E}
    (hx : x ∉ convexHull ℝ T) : ∃ g : E →ᵃ[ℝ] ℝ, (∀ p ∈ T, g p < 0) ∧ 0 < g x := by
  set W := Submodule.span ℝ (insert x T)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (hT.insert x)
  let e := (Module.finBasis ℝ W).equivFun
  have hW : ∀ p ∈ insert x T, p ∈ W := fun p hp => Submodule.subset_span hp
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend e.toLinearMap
  have hπe : ∀ p (hp : p ∈ insert x T), π p = e ⟨p, hW p hp⟩ := fun p hp =>
    LinearMap.congr_fun hπ ⟨p, hW p hp⟩
  have hne : π x ∉ convexHull ℝ (π '' T) := fun hm => by
    rw [← LinearMap.image_convexHull] at hm
    obtain ⟨y, hy, he⟩ := hm
    have hyW : y ∈ W :=
      convexHull_min (fun p hp => hW p (mem_insert_of_mem _ hp)) W.convex hy
    have : π y = e ⟨y, hyW⟩ := LinearMap.congr_fun hπ ⟨y, hyW⟩
    rw [this, hπe x (mem_insert _ _)] at he
    have hyx : y = x := congrArg Subtype.val (e.injective he)
    exact hx (hyx ▸ hy)
  obtain ⟨φ, u, hlo, hhi⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((hT.image π).isClosed_convexHull ℝ) hne
  refine ⟨(φ.toLinearMap ∘ₗ π).toAffineMap - AffineMap.const ℝ E u, fun p hp => ?_, ?_⟩
  · show φ (π p) - u < 0
    linarith [hlo (π p) (subset_convexHull ℝ _ (mem_image_of_mem π hp))]
  · show 0 < φ (π x) - u
    linarith

/-- **Covering.** Each point of the convex hull of a finite configuration lies over a lower
facet. -/
theorem exists_isLowerFacet_mem_convexHull (hA : A.Finite) (h : E → ℝ) {x : E}
    (hx : x ∈ convexHull ℝ A) : ∃ F, IsLowerFacet A h F ∧ x ∈ convexHull ℝ F := by
  classical
  have hne : A.Nonempty := convexHull_nonempty_iff.1 ⟨x, hx⟩
  set V : Set (E →ᵃ[ℝ] ℝ) :=
    {f | (∀ p ∈ A, f p ≤ h p) ∧ affineSpan ℝ {p ∈ A | f p = h p} = affineSpan ℝ A} with hV
  -- two of these functions with one facet agree at `x`, so they take finitely many values there
  have hVfin : ((fun f : E →ᵃ[ℝ] ℝ => f x) '' V).Finite := by
    refine (hA.finite_subsets.image fun F =>
      if hF : ∃ f ∈ V, {p ∈ A | f p = h p} = F then hF.choose x else 0).subset ?_
    rintro _ ⟨f, hf, rfl⟩
    have hex : ∃ g ∈ V, {p ∈ A | g p = h p} = {p ∈ A | f p = h p} := ⟨f, hf, rfl⟩
    refine ⟨{p ∈ A | f p = h p}, fun p hp => hp.1, ?_⟩
    dsimp only
    rw [dif_pos hex]
    refine AffineMap.eqOn_affineSpan (f := hex.choose) (g := f) (s := {p ∈ A | f p = h p})
      (fun p hp => ?_) (hf.2.symm ▸ convexHull_subset_affineSpan A hx)
    have hp' : p ∈ {p ∈ A | hex.choose p = h p} := hex.choose_spec.2.symm ▸ hp
    exact hp'.2.trans hp.2.symm
  obtain ⟨m, hm, hmin⟩ := hA.toFinset.exists_min_image h (by simpa using hne)
  have hVne : V.Nonempty := by
    obtain ⟨f, h1, h2, -⟩ := exists_isLowerFacet_ge hA hx (AffineMap.const ℝ E (h m))
      fun p hp => hmin p (hA.mem_toFinset.2 hp)
    exact ⟨f, h1, h2⟩
  obtain ⟨_, ⟨f, ⟨hf, hfs⟩, rfl⟩, hmax'⟩ :=
    Set.exists_max_image _ id hVfin (hVne.image fun f => f x)
  have hmax : ∀ f' ∈ V, f' x ≤ f x := fun f' hf' => hmax' _ (mem_image_of_mem _ hf')
  refine ⟨_, ⟨f, hf, rfl, hfs⟩, ?_⟩
  by_contra hxT
  obtain ⟨g, hg, hgx⟩ := exists_affineMap_neg_of_notMem
    (hA.subset fun p (hp : p ∈ {p ∈ A | f p = h p}) => hp.1) hxT
  -- a small step along `g` keeps the function below the heights and raises it at `x`
  obtain ⟨s, hs0, hfeas⟩ : ∃ s > (0 : ℝ), ∀ p ∈ A, f p + s * g p ≤ h p := by
    have : ∀ p ∈ A, ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), f p + s * g p ≤ h p := by
      intro p hp
      rcases (hf p hp).lt_or_eq with hlt | he
      · have hc : Continuous fun s : ℝ => f p + s * g p := by fun_prop
        exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (eventually_le_nhds (by simpa)))
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        nlinarith [hg p ⟨hp, he⟩]
    obtain ⟨s, h1, h2⟩ := ((Filter.eventually_all_finite hA).2 this |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
    exact ⟨s, h2, h1⟩
  obtain ⟨f', h1, h2, h3⟩ := exists_isLowerFacet_ge hA hx (f + s • g) hfeas
  have := hmax f' ⟨h1, h2⟩
  have : f x + s * g x ≤ f' x := h3
  nlinarith

/-- The hulls of the members of a regular triangulation cover the convex hull of the configuration,
and nothing more. -/
theorem IsRegularTriangulation.biUnion_convexHull {R : Set (Set E)}
    (hR : IsRegularTriangulation A R) :
    ⋃ F ∈ R, convexHull ℝ F = convexHull ℝ A := by
  obtain ⟨hA, h, -, rfl⟩ := hR
  refine Subset.antisymm (iUnion₂_subset fun F hF => convexHull_mono ?_) fun x hx => ?_
  · obtain ⟨f, -, rfl, -⟩ := hF
    exact fun p hp => hp.1
  · obtain ⟨F, hF, hxF⟩ := exists_isLowerFacet_mem_convexHull hA h hx
    exact mem_biUnion hF hxF

/-- Two members of a regular triangulation meet in their common face. -/
theorem IsRegularTriangulation.convexHull_inter {R : Set (Set E)}
    (hR : IsRegularTriangulation A R) {F G : Set E} (hF : F ∈ R) (hG : G ∈ R) :
    convexHull ℝ F ∩ convexHull ℝ G = convexHull ℝ (F ∩ G) := by
  obtain ⟨-, h, -, rfl⟩ := hR
  exact IsLowerFacet.convexHull_inter hF hG

/-- A regular triangulation of a nonempty configuration has a simplex. -/
theorem IsRegularTriangulation.nonempty {R : Set (Set E)}
    (hR : IsRegularTriangulation A R) (hne : A.Nonempty) : R.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  have := hR.biUnion_convexHull.ge (subset_convexHull ℝ A hx)
  obtain ⟨F, hF, -⟩ := mem_iUnion₂.1 this
  exact ⟨F, hF⟩

end Geometry

end
