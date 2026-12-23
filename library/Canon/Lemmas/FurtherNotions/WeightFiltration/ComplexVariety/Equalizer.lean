import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Basic
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Pairs
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Closure
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Regular
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Refinement

/-!
# Equalisers of regular maps to a complex variety

Two regular maps from smooth projective varieties to the one-point compactification of a complex
variety agree on a closed set of pairs of points.  So fibre products over the compactification are
projective varieties.

Inverse images of affine charts are Zariski open, because the functions that are `1` on the chart
and `0` outside of it are regular at its points.  Over a chart the equaliser is given by equations
between its coordinates.  The closure of this part is a closed set, and finitely many of them make
up the equaliser.

## Main results

* `FurtherNotions.ComplexVariety.weaklyLocallyCompactSpace`: a complex variety is locally compact.
* `FurtherNotions.ComplexVariety.IsRegularOver.isZariskiClosedPair_infty`: the points that go to
  infinity form a closed set.
* `FurtherNotions.ComplexVariety.isClosedLocus_eq`: equalisers are closed.
-/

open Module Module.Grassmannian MvPolynomial Set Topology

namespace FurtherNotions

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M]

/-- An affine chart is a closed embedding in the affine space. -/
theorem IsRegularChart.isClosedEmbedding {R : (M → ℂ) → M → Prop} {U : Set M} {n : ℕ}
    {f : M → Fin n → ℂ} (hf : IsRegularChart R U f) : IsClosedEmbedding (U.domRestrict f) := by
  refine ⟨hf.2.1, ?_⟩
  obtain ⟨P, hP⟩ := hf.2.2.1
  rw [range_domRestrict, hP]
  simp only [ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

/-- The coordinates of an affine chart are regular at its points. -/
theorem IsRegularChart.coordinate {R : (M → ℂ) → M → Prop} {U : Set M} {n : ℕ}
    {f : M → Fin n → ℂ} (hf : IsRegularChart R U f) {x : M} (hx : x ∈ U) (k : Fin n) :
    R (fun y => f y k) x :=
  (hf.2.2.2 x hx _).2 ⟨X k, 1, by simp, fun y _ => by simp⟩

/-- A union of finitely many closed loci is closed. -/
theorem WeightFiltration.isClosedLocus_biUnion {ι : Type} [Fintype ι] [DecidableEq ι]
    {Y : ι → SmoothProjectiveVariety} {κ : Type*} {C : Set κ} (hC : C.Finite)
    {R : κ → Set (∀ i, (Y i).points)} (hR : ∀ k ∈ C, IsClosedLocus Y (R k)) :
    IsClosedLocus Y (⋃ k ∈ C, R k) := by
  induction C, hC using Set.Finite.induction_on with
  | empty => simpa [IsClosedLocus] using isZariskiClosedPair_empty
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact (hR _ (mem_insert _ _)).union (ih fun k hk => hR k (mem_insert_of_mem _ hk))

namespace ComplexVariety

/-- A complex variety is locally compact. -/
theorem weaklyLocallyCompactSpace (X : ComplexVariety M) : WeaklyLocallyCompactSpace M := by
  refine ⟨fun x => ?_⟩
  obtain ⟨C, -, hC, hchart⟩ := X.exists_regularCover
  obtain ⟨U, hU, hxU⟩ := hC.ge (mem_univ x)
  obtain ⟨n, f, hf⟩ := hchart U hU
  have := hf.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds (⟨x, hxU⟩ : U)
  exact ⟨_, hK.image continuous_subtype_val,
    hf.1.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hxK⟩

section Pair

variable {X : ComplexVariety M} {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {ε : S → OnePoint M}

/-- The points that a regular map does not send to an affine chart form a closed set. -/
theorem IsRegularOver.isZariskiClosedPair_notMem (hε : X.IsRegularOver ε)
    (hS : IsZariskiClosedPair S) {U : Set M} {n : ℕ} {f : M → Fin n → ℂ}
    (hf : IsRegularChart X.IsRegularAt U f) :
    IsZariskiClosedPair (Subtype.val '' {y : S | ε y ∉ OnePoint.some '' U}) := by
  classical
  refine isZariskiClosedPair_of_separating fun W hW => ?_
  by_cases hWS : W ∈ S
  · obtain ⟨x, hx, hxW⟩ : ε ⟨W, hWS⟩ ∈ OnePoint.some '' U :=
      not_not.1 fun h => hW ⟨⟨W, hWS⟩, h, rfl⟩
    -- the function that is `1` on the chart and `0` outside
    obtain ⟨P, Q, hQ, h⟩ := hε ⟨W, hWS⟩ x hxW.symm
      ((OnePoint.some '' U).indicator fun _ => 1) ((hf.2.2.2 x hx _).2
        ⟨1, 1, by simp, fun y hy => by simp [hy]⟩)
    refine ⟨P, fun φ ψ hφ hψ => ?_, ?_⟩
    · have hmem : ε ⟨W, hWS⟩ ∈ OnePoint.some '' U := ⟨x, hx, hxW⟩
      rw [← h ⟨W, hWS⟩ φ ψ hφ hψ, Function.comp_apply, indicator_of_mem hmem, mul_one]
      exact hQ φ ψ hφ hψ
    · rintro _ ⟨y, hy, rfl⟩ φ ψ hφ hψ
      rw [← h y φ ψ hφ hψ, Function.comp_apply, indicator_of_notMem hy, mul_zero]
  · obtain ⟨q, -, -, -, hq, hq'⟩ := FurtherTheory.exists_bihomogeneous_separating hS hWS
    exact ⟨q, hq, fun U hU => hq' U (Subtype.coe_image_subset S _ hU)⟩

/-- The points that a regular map sends to infinity form a closed set. -/
theorem IsRegularOver.isZariskiClosedPair_infty (hε : X.IsRegularOver ε)
    (hS : IsZariskiClosedPair S) :
    IsZariskiClosedPair (Subtype.val '' {y : S | ε y = OnePoint.infty}) := by
  obtain ⟨C, -, hC, hchart⟩ := X.exists_regularCover
  choose! n f hf using hchart
  convert isZariskiClosedPair_inter hS (isZariskiClosedPair_iInter fun U : C =>
    hε.isZariskiClosedPair_notMem hS (hf U U.2)) using 1
  ext W
  rw [mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun U => ⟨y, ?_, rfl⟩⟩
    rintro ⟨x, -, hx⟩
    exact OnePoint.coe_ne_infty x (hx.trans hy)
  · rintro ⟨hW, h⟩
    refine ⟨⟨W, hW⟩, by_contra fun hne => ?_, rfl⟩
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 hne
    obtain ⟨U, hU, hxU⟩ := hC.ge (mem_univ x)
    obtain ⟨y, hy, hyW⟩ := h ⟨U, hU⟩
    obtain rfl : y = ⟨W, hW⟩ := Subtype.ext hyW
    exact hy ⟨x, hxU, hx⟩

end Pair

variable {X : ComplexVariety M} {ι : Type} [Fintype ι] [DecidableEq ι]
  {Y : ι → SmoothProjectiveVariety}

/-- A function regular at the image of a member of a family pulls back to a quotient of polynomials
on all families. -/
theorem IsRegularOver.isQuotientAt_family {i : ι} {ε : (Y i).points → OnePoint M}
    (hε : X.IsRegularOver ε) {y : ∀ i, (Y i).points} {x : M} (hy : ε (y i) = x)
    {z : OnePoint M → ℂ} (hz : X.IsRegularAt (fun y => z y) x) :
    IsQuotientAt (familyPoint Y) (fun u => z (ε (u i))) (familyPoint Y y) := by
  let E := coordinateEquiv fun i => (Y i).dim
  have hx : ∀ x, factor E (fun i => (Y i).points) ⟨familyPoint Y x, x, rfl⟩ = x :=
    factor_productPair E fun i => (Y i).points
  refine IsQuotientAt.comp (isRegularPairMap_factor E (fun i => (Y i).points) i)
    (ι := fun u => ⟨familyPoint Y u, u, rfl⟩) (x := ⟨familyPoint Y y, y, rfl⟩) ?_
  simp only [hx]
  obtain ⟨P, Q, hQ, h⟩ := hε (y i) x hy z hz
  exact ⟨P, Q, hQ, fun u => h (u i)⟩

/-- The families whose members at `i` and `j` have the same image, and those for which one of the
images is outside of a chart, form a closed set. -/
theorem isClosedLocus_eq_or_notMem (i j : ι) {ε : (Y i).points → OnePoint M}
    {ε' : (Y j).points → OnePoint M} (hε : X.IsRegularOver ε) (hε' : X.IsRegularOver ε')
    {U : Set M} {n : ℕ} {f : M → Fin n → ℂ} (hf : IsRegularChart X.IsRegularAt U f) :
    IsClosedLocus Y ({y | ε (y i) = ε' (y j)} ∪ ({y | ε (y i) ∉ OnePoint.some '' U} ∪
      {y | ε' (y j) ∉ OnePoint.some '' U})) := by
  have hD := (isClosedLocus_preimage i (hε.isZariskiClosedPair_notMem (Y i).isZariskiClosed
    hf)).union (isClosedLocus_preimage j (hε'.isZariskiClosedPair_notMem (Y j).isZariskiClosed hf))
  have hinj : Function.Injective (familyPoint Y) := productPair_injective _ _
  refine isZariskiClosedPair_of_separating fun W hW => ?_
  by_cases hWY : W ∈ familyPoint Y '' univ
  · obtain ⟨y, -, rfl⟩ := hWY
    rw [hinj.mem_set_image, mem_union, not_or] at hW
    obtain ⟨hne, hyD⟩ := hW
    obtain ⟨⟨p, hp, hpy⟩, q, hq, hqy⟩ := by
      simpa only [mem_union, mem_ofPred_eq, not_or, not_not] using hyD
    -- a coordinate of the chart tells the two images apart
    obtain ⟨k, hk⟩ : ∃ k, f p k ≠ f q k := Function.ne_iff.1 fun h => by
      obtain rfl : p = q :=
        congrArg Subtype.val (hf.2.1.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)
      exact hne (hpy.symm.trans hqy)
    let z (w : OnePoint M) : ℂ := w.elim 0 fun x => f x k
    obtain ⟨P, Q, hQ, h⟩ := hε.isQuotientAt_family hpy.symm (z := z) (hf.coordinate hp k)
    obtain ⟨P', Q', hQ', h'⟩ := hε'.isQuotientAt_family hqy.symm (z := z) (hf.coordinate hq k)
    beta_reduce at h h'
    obtain ⟨F, -, -, -, hF, hF'⟩ :=
      FurtherTheory.exists_bihomogeneous_separating hD (hinj.mem_set_image.not.2 hyD)
    refine ⟨F * (P * Q' - P' * Q), fun φ ψ hφ hψ => ?_, ?_⟩
    · rw [map_mul, map_sub, map_mul, map_mul, ← h y φ ψ hφ hψ, ← h' y φ ψ hφ hψ, ← hpy, ← hqy]
      refine mul_ne_zero (hF φ ψ hφ hψ) ?_
      rw [show eval (pairCoord φ ψ) Q * z p * eval (pairCoord φ ψ) Q' -
        eval (pairCoord φ ψ) Q' * z q * eval (pairCoord φ ψ) Q =
        eval (pairCoord φ ψ) Q * eval (pairCoord φ ψ) Q' * (f p k - f q k) by
          change _ * f p k * _ - _ * f q k * _ = _; ring]
      exact mul_ne_zero (mul_ne_zero (hQ φ ψ hφ hψ) (hQ' φ ψ hφ hψ)) (sub_ne_zero.2 hk)
    · rintro _ ⟨u, hu | hu, rfl⟩ φ ψ hφ hψ
      · rw [map_mul, map_sub, map_mul, map_mul, ← h u φ ψ hφ hψ, ← h' u φ ψ hφ hψ,
          show ε (u i) = ε' (u j) from hu]
        ring
      · rw [map_mul, hF' _ ⟨u, hu, rfl⟩ φ ψ hφ hψ, zero_mul]
  · obtain ⟨q, -, -, -, hq, hq'⟩ :=
      FurtherTheory.exists_bihomogeneous_separating isClosedLocus_univ hWY
    exact ⟨q, hq, fun U hU => hq' U (image_mono (subset_univ _) hU)⟩

/-- **Equalisers are closed**: two continuous regular maps to the one-point compactification of a
complex variety agree on a closed set of families. -/
theorem isClosedLocus_eq (X : ComplexVariety M) (i j : ι) {ε : (Y i).points → OnePoint M}
    {ε' : (Y j).points → OnePoint M} (hε : X.IsRegularOver ε) (hc : Continuous ε)
    (hε' : X.IsRegularOver ε') (hc' : Continuous ε') :
    IsClosedLocus Y {y | ε (y i) = ε' (y j)} := by
  have := X.t2Space
  have := X.weaklyLocallyCompactSpace
  have hclosed : IsClosed {y : ∀ i, (Y i).points | ε (y i) = ε' (y j)} :=
    isClosed_eq (hc.comp (continuous_apply i)) (hc'.comp (continuous_apply j))
  obtain ⟨C, hfin, hC, hchart⟩ := X.exists_regularCover
  -- the part over a chart
  let R (U : Set M) : Set (∀ i, (Y i).points) :=
    {y | ε (y i) = ε' (y j) ∧ ε (y i) ∈ OnePoint.some '' U}
  have hR : ∀ U ∈ C, IsClosedLocus Y (closure (R U)) := fun U hU => by
    obtain ⟨n, f, hf⟩ := hchart U hU
    convert (isClosedLocus_eq_or_notMem i j hε hε' hf).closure_diff
      ((isClosedLocus_preimage i (hε.isZariskiClosedPair_notMem (Y i).isZariskiClosed hf)).union
        (isClosedLocus_preimage j (hε'.isZariskiClosedPair_notMem (Y j).isZariskiClosed hf)))
      using 2
    ext y
    constructor
    · rintro ⟨h, hU⟩
      exact ⟨Or.inl h, fun h' => h'.elim (fun h' => h' hU) fun h' => h' (h ▸ hU)⟩
    · rintro ⟨h, h'⟩
      exact ⟨h.resolve_right h', not_not.1 fun h => h' (Or.inl h)⟩
  convert ((isClosedLocus_preimage i (hε.isZariskiClosedPair_infty (Y i).isZariskiClosed)).inter
    (isClosedLocus_preimage j (hε'.isZariskiClosedPair_infty (Y j).isZariskiClosed))).union
      (isClosedLocus_biUnion hfin hR) using 1
  refine subset_antisymm (fun y hy => ?_) (union_subset (fun y hy => hy.1.trans hy.2.symm)
    (iUnion₂_subset fun U _ => hclosed.closure_subset_iff.2 fun y hy => hy.1))
  by_cases h : ε (y i) = OnePoint.infty
  · exact Or.inl ⟨h, hy.symm.trans h⟩
  · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 h
    obtain ⟨U, hU, hxU⟩ := hC.ge (mem_univ x)
    exact Or.inr (mem_iUnion₂.2 ⟨U, hU, subset_closure ⟨hy, x, hxU, hx⟩⟩)

end ComplexVariety

end FurtherNotions
