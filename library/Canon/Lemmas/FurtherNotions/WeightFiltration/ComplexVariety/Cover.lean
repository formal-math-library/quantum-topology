/-
A smooth projective variety over the one-point compactification of a complex variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Regular
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.ChartClosure
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.SmoothCover

/-!
# Smooth covers of one-point compactifications

The one-point compactification of a complex variety `X` is the image of a smooth projective variety
under a continuous map that is regular over `X`.  The points that lie in given members of a finite
affine cover, and in no other ones, go to a product of projective spaces.  A smooth projective
variety covers the Zariski closure of their images, and a point of it goes to the point of `X` with
this image, or to infinity when it is at infinity in every chart.

## Main definitions

* `FurtherNotions.WeightFiltration.IsPointMap F g ε`: the map `ε` to the one-point compactification
  inverts the images in the charts.

## Main results

* `FurtherNotions.ComplexVariety.IsRegularOver.sumElim`: maps of disjoint unions.
* `FurtherNotions.ComplexVariety.exists_smoothCover`: the one-point compactification of a complex
  variety is covered by a smooth projective variety.
-/

open Module MvPolynomial Module.Grassmannian Set FurtherTheory Topology

namespace FurtherNotions

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- Let `S` be a regular retract of `N` such that the other points lie in a closed set.  A function
on `N` is regular at the points outside of this set where its restriction to `S` is regular. -/
theorem isRegularAt_of_retract {N S : SmoothProjectiveVariety} {i : S.points → N.points}
    {r : N.points → S.points} (hr : IsRegularPairMap _ _ r) (hri : ∀ x, r (i x) = x)
    {C : Set N.points} (hC : IsZariskiClosedPair (Subtype.val '' C))
    (hCi : ∀ z, z ∈ C ∨ z ∈ range i) {w : N.points → ℂ} {x : S.points} (hx : i x ∉ C)
    (h : IsRegularAt (w ∘ i) x) : IsRegularAt w (i x) := by
  have hmem : ∀ z : N.points, z.1 ∈ Subtype.val '' C ↔ z ∈ C := fun z =>
    Subtype.val_injective.mem_set_image
  obtain ⟨P, Q, hQ, hP⟩ := isRegularPairMap_iff_isRegularAt.1 hr (i x) (w ∘ i) (by rwa [hri])
  refine IsQuotientAt.of_notMem hC (mt (hmem _).1 hx) ⟨P, Q, hQ, fun z φ ψ hφ hψ => ?_⟩
  obtain ⟨y, hy⟩ := (hCi z.1).resolve_left (mt (hmem _).2 z.2)
  have hw : w z.1 = w (i (r z.1)) := by rw [← hy, hri]
  exact (congrArg _ hw).trans (hP z.1 φ ψ hφ hψ)

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M}

namespace ComplexVariety.IsRegularOver

/-- Regular maps to a variety can be composed with regular maps. -/
theorem comp {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {a b a' b' : ℕ} {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    {S' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} [FiniteDimensional ℂ V]
    {ε : S → OnePoint M} (hε : X.IsRegularOver ε) {f : S' → S} (hf : IsRegularPairMap S' S f) :
    X.IsRegularOver (ε ∘ f) := fun s x hx z hz =>
  isRegularPairMap_iff_isRegularAt.1 hf s _ (hε (f s) x hx z hz)

variable {S S' : SmoothProjectiveVariety} {ε : S.points → OnePoint M} {ε' : S'.points → OnePoint M}

/-- The map of a disjoint union given by two regular maps is regular. -/
theorem sumElim (hε : X.IsRegularOver ε) (hε' : X.IsRegularOver ε') :
    X.IsRegularOver (WeightFiltration.sumElim ε ε') := by
  intro s x hx z hz
  have h₀ : Function.Injective (Subtype.val : (sum S S').points → _) := Subtype.val_injective
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := sum_cases s
  · rw [sumElim_inl] at hx
    refine isRegularAt_of_retract (isRegularPairMap_sumElim isRegularPairMap_id
      (isRegularPairMap_const (t := y))) (sumElim_inl _ _) (C := range (sumInr S S')) ?_
      (fun z => (sum_cases z).symm) ?_ ?_
    · rw [← image_univ]
      exact isZariskiClosedPair_image_sumInr (by simpa using S'.isZariskiClosed)
    · rintro ⟨y, hy⟩
      exact sumInr_ne_sumInl hy
    · simpa [Function.comp_def] using hε y x hx z hz
  · rw [sumElim_inr] at hx
    refine isRegularAt_of_retract (isRegularPairMap_sumElim (isRegularPairMap_const (t := y))
      isRegularPairMap_id) (sumElim_inr _ _) (C := range (sumInl S S')) ?_ sum_cases ?_ ?_
    · rw [← image_univ]
      exact isZariskiClosedPair_image_sumInl (by simpa using S.isZariskiClosed)
    · rintro ⟨y, hy⟩
      exact sumInr_ne_sumInl hy.symm
    · simpa [Function.comp_def] using hε' y x hx z hz

end ComplexVariety.IsRegularOver

namespace WeightFiltration

section Regular

variable {ι : Type*} {c : ι → AffineChart X} {O : Set M} {V : Type} [AddCommGroup V] [Module ℂ V]
  {a b : ℕ} {T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {F : ∀ j, T → Grassmannian ℂ (Fin ((c j).rank + 1) → ℂ) 1} {S : SmoothProjectiveVariety}
  {g : S.points → T} {ε : S.points → OnePoint M}

/-- The map `ε` sends a point to the point of the variety with the image `F j (g z)` in the charts,
and to infinity when it is at infinity in all charts. -/
structure IsPointMap (F : ∀ j, T → Grassmannian ℂ (Fin ((c j).rank + 1) → ℂ) 1) (g : S.points → T)
    (ε : S.points → OnePoint M) : Prop where
  eq_of_isImage : ∀ z j p, (c j).IsImage (F j (g z)) p → ε z = p
  eq_infty : ∀ z, (∀ j, coordRatio (F j (g z)) 0 0 = 0) → ε z = OnePoint.infty

variable (hF : ∀ j, IsRegularMap (F j)) (hg : ∀ z, g z ∈ chartClosure O F)

include hF hg

/-- There is such a map `ε`. -/
theorem exists_isPointMap : ∃ ε, IsPointMap F g ε := by
  have h : ∀ z, ∃ P : OnePoint M, (∀ j p, (c j).IsImage (F j (g z)) p → P = p) ∧
      ((∀ j, coordRatio (F j (g z)) 0 0 = 0) → P = OnePoint.infty) := fun z => by
    by_cases h : ∃ j p, (c j).IsImage (F j (g z)) p
    · obtain ⟨j, p, hp⟩ := h
      exact ⟨p, fun k q hq => congrArg _ (eq_of_isImage hF (hg z) hp hq),
        fun h0 => absurd (h0 j) hp.1⟩
    · exact ⟨OnePoint.infty, fun j p hp => absurd ⟨j, p, hp⟩ h, fun _ => rfl⟩
  choose ε hε using h
  exact ⟨ε, fun z => (hε z).1, fun z => (hε z).2⟩

/-- A point that does not go to infinity is an image. -/
theorem IsPointMap.exists_isImage (hε : IsPointMap F g ε) {z : S.points} {p : M} (hp : ε z = p) :
    ∃ j, (c j).IsImage (F j (g z)) p := by
  obtain ⟨j, hj⟩ : ∃ j, coordRatio (F j (g z)) 0 0 ≠ 0 := by
    by_contra! h
    exact OnePoint.coe_ne_infty p (hp.symm.trans (hε.eq_infty z h))
  obtain ⟨q, hq⟩ := exists_isImage_of_mem_chartClosure hF (hg z) hj
  rw [OnePoint.coe_injective (hp.symm.trans (hε.eq_of_isImage z j q hq))]
  exact ⟨j, hq⟩

variable (hFg : ∀ j, IsRegularMap fun z => F j (g z))

include hFg

/-- Such a map is regular. -/
theorem IsPointMap.isRegularMap (hε : IsPointMap F g ε) : X.IsRegularOver ε := by
  intro y x hy w hw
  obtain ⟨j, hj⟩ := hε.exists_isImage hF hg hy
  obtain ⟨P, Q, hQ, hPQ⟩ := ((c j).isAffineChart.2.2.2 x hj.mem _).1 hw
  -- the functions `P` and `Q`, extended by zero to the points at infinity of the chart
  have he : ∀ G, IsQuotientAt Subtype.val (fun z : S.points => coordRatio (F j (g z)) 0 0 *
      eval (affineCoord (F j (g z))) G) y.1 := fun G =>
    (isQuotientAt_coordRatio (hFg j) hj.1 0).mul
      (isQuotientAt_eval (fun _ => isQuotientAt_coordRatio (hFg j) hj.1 _) G)
  refine IsQuotientAt.of_mul_eq (he Q) (he P) (mul_ne_zero hj.1 ?_) fun z => ?_
  · rwa [← hj.2.2]
  · by_cases h0 : coordRatio (F j (g z)) 0 0 = 0
    · simp only [h0, zero_mul]
    obtain ⟨p, hp⟩ := exists_isImage_of_mem_chartClosure hF (hg z) h0
    rw [← hp.2.2, mul_assoc, ← hPQ p hp.mem, Function.comp_apply, hε.eq_of_isImage z j p hp]

/-- Such a map is continuous where it is finite. -/
theorem IsPointMap.continuousAt_of_ne (hε : IsPointMap F g ε) {z₀ : S.points} {j : ι}
    (hj : coordRatio (F j (g z₀)) 0 0 ≠ 0) : ContinuousAt ε z₀ := by
  let N := {z | coordRatio (F j (g z)) 0 0 ≠ 0}
  have hc : ∀ z ∈ N, ∀ i, ContinuousAt (fun z => coordRatio (F j (g z)) 0 i) z := fun z hz i =>
    (isQuotientAt_coordRatio (hFg j) hz i).continuousAt continuous_subtype_val
  refine ContinuousOn.continuousAt (s := N) (continuousOn_iff_continuous_domRestrict.2 ?_)
    ((hc z₀ hj 0).eventually_ne hj)
  choose p hp using fun z : N => exists_isImage_of_mem_chartClosure hF (hg z.1) z.2
  have hpc : Continuous fun z => (⟨p z, (hp z).mem⟩ : (c j).domain) := by
    refine (c j).isAffineChart.2.1.continuous_iff.2 (continuous_pi fun i => ?_)
    refine Continuous.congr (f := fun z : N => coordRatio (F j (g z)) 0 i.succ) ?_ fun z =>
      (congrFun (hp z).2.2 i).symm
    exact continuous_iff_continuousAt.2 fun z =>
      (hc z.1 z.2 i.succ).comp continuous_subtype_val.continuousAt
  exact (OnePoint.continuous_coe.comp (continuous_subtype_val.comp hpc)).congr fun z =>
    (hε.eq_of_isImage z.1 j _ (hp z)).symm

/-- Such a map is continuous when the charts and the open set `O` cover the variety. -/
theorem IsPointMap.continuous (hε : IsPointMap F g ε)
    (hOr : ∀ x ∈ O, X.IsRegularAt (O.indicator 1) x) (hOo : IsOpen O)
    (hO : ∀ p, p ∈ O ∨ ∃ j, p ∈ (c j).domain) : Continuous ε := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  by_cases h : ∃ j, coordRatio (F j (g z₀)) 0 0 ≠ 0
  · exact hε.continuousAt_of_ne hF hg hFg h.choose_spec
  push Not at h
  refine continuousAt_iff_ultrafilter.2 fun G hG => ?_
  obtain ⟨P, -, hP⟩ := isCompact_univ.ultrafilter_le_nhds (G.map ε) (by simp)
  rw [hε.eq_infty z₀ h]
  suffices hP' : P = OnePoint.infty from hP' ▸ hP
  induction P using OnePoint.rec with
  | infty => rfl
  | coe p =>
    exfalso
    -- near `z₀` the map takes values near `p`
    have hev : ∀ B : Set M, IsOpen B → p ∈ B →
        ∀ᶠ z in (G : Filter S.points), ∃ q ∈ B, ε z = q := fun B hB hp => by
      filter_upwards [hP ((OnePoint.isOpen_image_coe.2 hB).mem_nhds ⟨p, hp, rfl⟩)]
        with z ⟨q, hq, hqz⟩
      exact ⟨q, hq, hqz.symm⟩
    rcases hO p with hp | ⟨k, hk⟩
    · obtain ⟨z, q, hq, hz⟩ := (hev _ hOo hp).exists
      obtain ⟨j, hj⟩ := hε.exists_isImage hF hg hz
      exact notMem_of_isImage hF (hg z) hOr hj hq
    -- the quotient `i / i` of coordinates is at most a constant times the quotient `0 / i`
    obtain ⟨i, hi⟩ := exists_coordRatio_ne_zero (F k (g z₀))
    have h0 : coordRatio (F k (g z₀)) i 0 = 0 :=
      by_contra fun h1 => coordRatio_self_ne_zero h1 (h k)
    have hlim : ∀ l, Filter.Tendsto (fun z => coordRatio (F k (g z)) i l) G
        (𝓝 (coordRatio (F k (g z₀)) i l)) := fun l =>
      ((isQuotientAt_coordRatio (hFg k) hi l).continuousAt
        continuous_subtype_val).tendsto.mono_left hG
    let v (q : M) : ℂ := eval ((c k).coord q) ((c k).polynomial i)
    have hv : ContinuousOn v (c k).domain := (MvPolynomial.continuous_eval _).comp_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 (c k).isAffineChart.2.1.continuous)
    have hle := le_of_tendsto_of_tendsto (hlim i).norm ((hlim 0).norm.mul_const (‖v p‖ + 1)) ?_
    · rw [h0, norm_zero, zero_mul] at hle
      exact hi (norm_le_zero_iff.1 hle)
    · filter_upwards [hev _ (hv.norm.isOpen_inter_preimage (c k).isAffineChart.1
        (isOpen_Iio (a := ‖v p‖ + 1))) ⟨hk, by simp⟩] with z ⟨q, ⟨hqk, hq⟩, hz⟩
      obtain ⟨j, hj⟩ := hε.exists_isImage hF hg hz
      rw [(isImage_of_mem hF (hg z) hj hqk).coordRatio_eq i i, norm_mul]
      exact mul_le_mul_of_nonneg_left (mem_Iio.1 hq).le (norm_nonneg _)

end Regular

/-- Families of points of projective spaces are the points of one projective variety. -/
theorem exists_projectiveProduct {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    ∃ (a b : ℕ) (T : Set (Grassmannian ℂ (∀ j, Fin (n j) → ℂ) a ×
        Grassmannian ℂ (∀ j, Fin (n j) → ℂ) b)) (F : ∀ j, T → Grassmannian ℂ (Fin (n j) → ℂ) 1),
      IsZariskiClosedPair T ∧ (∀ j, IsRegularMap (F j)) ∧
        ∀ H : ∀ j, Grassmannian ℂ (Fin (n j) → ℂ) 1, ∃ W, ∀ j, F j W = H j := by
  let E := LinearEquiv.refl ℂ (∀ j, Fin (n j) → ℂ)
  let Y (j : ι) : Set (Grassmannian ℂ (Fin (n j) → ℂ) 1 × Grassmannian ℂ (Fin (n j) → ℂ) 0) := univ
  refine ⟨_, _, range (productPair E Y), fun j W => (factor E Y W j).1.1,
    isZariskiClosedPair_range_productPair E Y fun _ => isZariskiClosedPair_univ,
    fun j => (isRegularPairMap_iff.1 (isRegularPairMap_factor E Y j)).1, fun H => ?_⟩
  choose P _ using fun j =>
    exists_toSubmodule_eq (l := 0) (⊤ : Submodule ℂ (Fin (n j) → ℂ)) (by simp)
  refine ⟨⟨productPair E Y fun j => ⟨(H j, P j), mem_univ _⟩, _, rfl⟩, fun j => ?_⟩
  show (factor E Y _ j).1.1 = _
  rw [factor_productPair]

/-- The points that lie in all of finitely many charts, and outside of an open set that covers the
variety together with them, are covered by a smooth projective variety. -/
theorem exists_smoothCover_charts {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → AffineChart X)
    {O : Set M} (hOr : ∀ x ∈ O, X.IsRegularAt (O.indicator 1) x) (hOo : IsOpen O)
    (hO : ∀ p, p ∈ O ∨ ∃ j, p ∈ (c j).domain) :
    ∃ (S : SmoothProjectiveVariety) (ε : S.points → OnePoint M), X.IsRegularOver ε ∧ Continuous ε ∧
      ∀ p ∉ O, (∀ j, p ∈ (c j).domain) → ↑p ∈ range ε := by
  obtain ⟨a, b, T, F, hT, hF, hFH⟩ := exists_projectiveProduct fun j => (c j).rank + 1
  obtain ⟨S, g, hg, -, hsurj⟩ :=
    exists_smoothCover (isZariskiClosedPair_chartClosure (O := O) (F := F) hT)
  have hsub : Subtype.val '' chartClosure O F ⊆ T := by
    rintro _ ⟨W, -, rfl⟩
    exact W.2
  have hgW : ∀ z, inclusion hsub (g z) ∈ chartClosure O F := fun z => by
    obtain ⟨W, hW, hWz⟩ := (g z).2
    rwa [show inclusion hsub (g z) = W from Subtype.ext hWz.symm]
  have hFg : ∀ j, IsRegularMap fun z => F j (inclusion hsub (g z)) := fun j =>
    (hF j).comp (isRegularPairMap_comp (isRegularPairMap_inclusion hsub) hg)
  obtain ⟨ε, hε⟩ := exists_isPointMap hF hgW
  refine ⟨S, ε, hε.isRegularMap hF hgW hFg, hε.continuous hF hgW hFg hOr hOo hO, fun p hp hpc => ?_⟩
  choose H hH using fun j => AffineChart.exists_image (hpc j)
  obtain ⟨W, hW⟩ := hFH H
  have hWA : W ∈ chartImages O F := ⟨p, hp, fun j => by rw [hW]; exact hH j⟩
  obtain ⟨z, hz⟩ := hsurj ⟨W.1, W, fun C _ hC => hC ⟨W, hWA, rfl⟩, rfl⟩
  have hzW : (g z).1 = W.1 := congrArg Subtype.val hz
  obtain ⟨j, -⟩ := (hO p).resolve_left hp
  refine ⟨z, hε.eq_of_isImage z j p ?_⟩
  rw [show inclusion hsub (g z) = W from Subtype.ext hzW, hW]
  exact hH j

end WeightFiltration

/-- **The one-point compactification of a complex variety is covered by a smooth projective
variety**, by a continuous map that is regular over the variety. -/
theorem ComplexVariety.exists_smoothCover (X : ComplexVariety M) :
    ∃ (S : SmoothProjectiveVariety) (ε : S.points → OnePoint M),
      X.IsRegularOver ε ∧ Continuous ε ∧ Function.Surjective ε := by
  classical
  obtain ⟨C, hfin, hcov, hC⟩ := X.exists_regularCover
  have := hfin.fintype
  choose n f hf using fun U : C => hC U U.2
  let c (U : C) : AffineChart X := ⟨U, n U, f U, hf U⟩
  -- the points that lie in the charts of `J` and in no others, for `J` in a set `s`
  have key : ∀ s : Finset (Finset C), ∃ (S : SmoothProjectiveVariety) (ε : S.points → OnePoint M),
      X.IsRegularOver ε ∧ Continuous ε ∧ OnePoint.infty ∈ range ε ∧
        ∀ J ∈ s, ∀ p : M, (∀ U : C, p ∈ U.1 ↔ U ∈ J) → ↑p ∈ range ε := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨S, g, -, -, hg⟩ := WeightFiltration.exists_smoothCover (V := Fin 0 → ℂ) (a := 0)
        (b := 0) isZariskiClosedPair_univ
      obtain ⟨P, -⟩ := exists_toSubmodule_eq (l := 0) (⊤ : Submodule ℂ (Fin 0 → ℂ)) (by simp)
      obtain ⟨z, -⟩ := hg ⟨(P, P), mem_univ _⟩
      exact ⟨S, fun _ => OnePoint.infty, fun _ x hx => absurd hx.symm (OnePoint.coe_ne_infty x),
        continuous_const, ⟨z, rfl⟩, by simp⟩
    | insert J s _ ih =>
      obtain ⟨S, ε, hε, hεc, ⟨y, hy⟩, hs⟩ := ih
      obtain ⟨S', ε', hε', hεc', hJ⟩ := exists_smoothCover_charts (fun U : J => c U.1)
        (O := ⋃ U : {U // U ∉ J}, U.1.1) (fun x hx => by
          obtain ⟨U, hU⟩ := mem_iUnion.1 hx
          exact (hf U).isRegularAt_indicator hU (subset_iUnion_of_subset U subset_rfl))
        (isOpen_iUnion fun U => (hf U).1) fun p => by
          obtain ⟨U, hU, hpU⟩ := hcov.ge (mem_univ p)
          by_cases hUJ : ⟨U, hU⟩ ∈ J
          · exact Or.inr ⟨⟨_, hUJ⟩, hpU⟩
          · exact Or.inl (mem_iUnion.2 ⟨⟨_, hUJ⟩, hpU⟩)
      refine ⟨sum S S', sumElim ε ε', hε.sumElim hε', continuous_sumElim hεc hεc',
        ⟨sumInl S S' y, by rw [sumElim_inl, hy]⟩, fun J' hJ' p hp => ?_⟩
      rcases Finset.mem_insert.1 hJ' with rfl | hJ'
      · obtain ⟨z, hz⟩ := hJ p (fun h => by
          obtain ⟨U, hU⟩ := mem_iUnion.1 h
          exact U.2 ((hp U).1 hU)) fun U => (hp U).2 U.2
        exact ⟨sumInr S S' z, by rw [sumElim_inr, hz]⟩
      · obtain ⟨z, hz⟩ := hs J' hJ' p hp
        exact ⟨sumInl S S' z, by rw [sumElim_inl, hz]⟩
  obtain ⟨S, ε, hε, hεc, hinf, hs⟩ := key Finset.univ
  refine ⟨S, ε, hε, hεc, fun P => ?_⟩
  induction P using OnePoint.rec with
  | infty => exact hinf
  | coe p =>
    exact hs (Finset.univ.filter fun U => p ∈ U.1) (Finset.mem_univ _) p fun U => by simp

end FurtherNotions
