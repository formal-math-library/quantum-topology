/-
The walk of the cocore of the dent past a relative framed link: the values differ by slides.
-/
import Canon.Lemmas.FurtherNotions.Column.Slide.Crossing
import Canon.Lemmas.FurtherNotions.Column.Slide.GeneralPosition
import Canon.Lemmas.FurtherNotions.Column.Slide.Transport
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.SlideInverse

/-!
# Two cocores differ by slides

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, `FurtherNotions.Column.outer Φ` the
complement of the open cylinder over the unit disc and `FurtherNotions.Column.dented Φ` its union with
the handle.  For a point `w` of the open unit disc the relative skein module of the complement of
the cocore over `w` in `dented Φ` is isomorphic to that of `outer Φ`, by an isomorphism `e_w` which
fixes the classes of the relative framed links of `outer Φ`
(`FurtherNotions.Column.IsColumn.exists_linearEquiv_diff_cocore`).  This file compares the values
`e_w [K]` of one relative framed link `K` for different points `w`, while the cocore walks past the
link (`FurtherNotions.Column.IsCocoreStep`):

* `FurtherNotions.Column.IsColumn.apply_mk_eq_of_isPreconnected`: the value does not change while the
  cocore moves in a connected set of points whose cocores miss the link;
* `FurtherNotions.Column.IsColumn.sub_mem_arcSlideIdeal_of_isCrossingPosition`: it changes by an element
  of the arc-slide ideal of the handle when the cocore crosses one strand in crossing position;
* `FurtherNotions.Column.IsColumn.sub_mem_arcSlideIdeal_of_reflTransGen`: hence along a walk in finitely
  many steps the value changes by an element of the arc-slide ideal;
* `FurtherNotions.Column.IsColumn.sub_mem_arcSlideIdeal_of_linearEquiv`: so the inverses of the
  inclusions of two cocore complements differ by slides, since every link can be put in general
  position between the two cocores (`FurtherNotions.Column.IsColumn.exists_reflTransGen_isCocoreStep`).
  -/

open Set Function Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Column

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
  (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ)

/-- Subsets joined by a chain of isotopies of bands have the same class in the relative skein
module. -/
theorem mk_eq_mk_of_eqvGen {L L' : Set W}
    (h : Relation.EqvGen (Directed.RelBandIsotopic I N ξ) L L') :
    Directed.RelSkeinModule.mk o N ξ R A L = Directed.RelSkeinModule.mk o N ξ R A L' := by
  induction h with
  | rel L L' hs => exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A hs
  | refl L => rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

end General

section Column

variable {E H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H₀} {W : Type*} [TopologicalSpace W] [ChartedSpace H₀ W]
  [T2Space W] [IsManifold I ∞ W] (o : Manifold.Orientation I W)
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  (R : Type*) [CommRing R] (A : Rˣ)

namespace IsColumn

/-- The lift of a diffeomorphism `H` of the plane which is the identity outside a disc of radius
less than `1` carries chains of isotopies of bands in the complement of the cocore over `w` to
chains of isotopies of bands in the complement of the cocore over `H w`. -/
theorem eqvGen_planeLift_image (hΦ : IsColumn I Φ)
    {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) {r : ℝ}
    (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u) (w : EuclideanSpace ℝ (Fin 2))
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {K L : Set W}
    (h : Relation.EqvGen (Directed.RelBandIsotopic I (dented Φ \ cocore Φ w) ξ) K L) :
    Relation.EqvGen (Directed.RelBandIsotopic I (dented Φ \ cocore Φ (H w)) ξ)
      (planeLift Φ (fun p => H p.1) '' K) (planeLift Φ (fun p => H p.1) '' L) := by
  induction h with
  | rel K L hs =>
    exact Relation.EqvGen.rel _ _
      (hΦ.relBandIsotopic_planeLift_image hH hH₁ hH₁H hHH₁ hr hid w hc hs)
  | refl K => exact Relation.EqvGen.refl _
  | symm K L _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans K L M _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- **Cocores over a segment, values.**  If a relative framed link `K` of the region with a
dent misses the cocores over all the points of the segment from `w` to `w'` in the open
disc, then maps from the relative skein modules of the complements of the cocores over `w`
and `w'` to that of the complement of the open cylinder which fix the classes of the links of
the latter take the same value on the class of `K`. -/
theorem apply_mk_eq_of_segment (hΦ : IsColumn I Φ)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {w w' : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw' : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {K : Set W}
    (hK : Directed.IsRelLink I (dented Φ) ξ K)
    (hmiss : ∀ q ∈ segment ℝ w w', Disjoint K (cocore Φ q))
    {e : Directed.RelSkeinModule o (dented Φ \ cocore Φ w) ξ R A →
      Directed.RelSkeinModule o (outer Φ) ξ R A}
    (he : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L)
    {e' : Directed.RelSkeinModule o (dented Φ \ cocore Φ w') ξ R A →
      Directed.RelSkeinModule o (outer Φ) ξ R A}
    (he' : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w') ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L) :
    e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w) ξ R A K) =
      e' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w') ξ R A K) := by
  obtain ⟨L, hL, h1, h2⟩ := hΦ.exists_isRelLink_mk_eq_of_segment o hw hw' hξ hc R A hK hmiss
  rw [h1, h2, he L hL, he' L hL]

/-- **A free step.**  If a relative framed link `K` of the region with a dent misses the
cocores over all the points of a preconnected subset `C` of the open disc, then for two points
`v`, `v'` of `C` maps from the relative skein modules of the complements of the cocores over
`v` and `v'` to that of the complement of the open cylinder which fix the classes of the
links of the latter take the same value on the class of `K`. -/
theorem apply_mk_eq_of_isPreconnected (hΦ : IsColumn I Φ)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {K : Set W} (hK : Directed.IsRelLink I (dented Φ) ξ K)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPreconnected C)
    (hCb : C ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hmiss : ∀ q ∈ C, Disjoint K (cocore Φ q)) {v v' : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ C)
    (hv' : v' ∈ C)
    {e : Directed.RelSkeinModule o (dented Φ \ cocore Φ v) ξ R A →
      Directed.RelSkeinModule o (outer Φ) ξ R A}
    (he : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L)
    {e' : Directed.RelSkeinModule o (dented Φ \ cocore Φ v') ξ R A →
      Directed.RelSkeinModule o (outer Φ) ξ R A}
    (he' : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v') ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L) :
    e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v) ξ R A K) =
      e' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v') ξ R A K) := by
  -- the relation `P x y`: all admissible maps at `x` and at `y` take the same value on `[K]`
  have key := hC.induction₂ (fun x y : EuclideanSpace ℝ (Fin 2) =>
      ∀ (f : Directed.RelSkeinModule o (dented Φ \ cocore Φ x) ξ R A →
        Directed.RelSkeinModule o (outer Φ) ξ R A)
        (f' : Directed.RelSkeinModule o (dented Φ \ cocore Φ y) ξ R A →
          Directed.RelSkeinModule o (outer Φ) ξ R A),
        (∀ L, Directed.IsRelLink I (outer Φ) ξ L →
          f (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ x) ξ R A L) =
            Directed.RelSkeinModule.mk o (outer Φ) ξ R A L) →
        (∀ L, Directed.IsRelLink I (outer Φ) ξ L →
          f' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ y) ξ R A L) =
            Directed.RelSkeinModule.mk o (outer Φ) ξ R A L) →
        f (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ x) ξ R A K) =
          f' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ y) ξ R A K))
    (fun x hx => ?_) (fun x y z _ hy _ hxy hyz f f' hf hf' => ?_)
    (fun x y _ _ hxy f f' hf hf' => (hxy f' f hf' hf).symm) hv hv'
  · exact key e e' he he'
  · -- nearby points: the segment between them consists of free points
    have hopen : IsOpen ({q : EuclideanSpace ℝ (Fin 2) | Disjoint K (cocore Φ q)} ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (hΦ.isOpen_setOf_disjoint_cocore hK.isCompact_of_isRelLink).inter
        Metric.isOpen_ball
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x ⟨hmiss x hx, hCb hx⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)] with y hy f f' hf hf'
    exact hΦ.apply_mk_eq_of_segment o R A hξ hc (hCb hx) (hball hy).2 hK
      (fun q hq => (hball ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy hq)).1)
      hf hf'
  · -- transitivity, through an isomorphism at the middle point
    obtain ⟨g, hg⟩ := hΦ.exists_linearEquiv_diff_cocore o (hCb hy) hξ hc R A
    exact (hxy f g hf hg).trans (hyz g f' hg hf')

/-- **A crossing step.**  Let a diffeomorphism `H` of the plane, the identity outside a disc of
radius less than `1`, carry the relative framed link `K` of the region with a dent to a
link in crossing position and the points `v`, `v'` to the two points beside its strip.  Then
maps from the relative skein modules of the complements of the cocores over `v` and `v'` to
that of the complement of the open cylinder which fix the classes of the links of the latter
take on the class of `K` values which differ by an element of the arc-slide ideal of the handle:
by the crossing lemma the carried link is joined, in the complements of the two cocores beside
its strip, to two links of the complement of the open cylinder which differ by a slide, and the
lift of the inverse of `H` carries these isotopies back. -/
theorem sub_mem_arcSlideIdeal_of_isCrossingPosition (hΦ : IsColumn I Φ)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hp : IsRelLinkParam I (dented Φ) ξ b a)
    {c e₀ : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ) (he₀ : ‖e₀‖ = 1)
    (hcρ : ‖c‖ + 9 * ρ < 1)
    {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) {r : ℝ}
    (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u)
    (hpos : IsCrossingPosition Φ c e₀ ρ (planeLift Φ (fun p => H p.1) '' (bandSet b ∪ arcSet a))
      (planeLift Φ (fun p => H p.1) '' relCoreSet b a))
    {v v' : EuclideanSpace ℝ (Fin 2)} (hv : H v = c + (3 * ρ / 4) • turn e₀)
    (hv' : H v' = c - (3 * ρ / 4) • turn e₀)
    {e : Directed.RelSkeinModule o (dented Φ \ cocore Φ v) ξ R A →
      Directed.RelSkeinModule o (outer Φ) ξ R A}
    (he : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L)
    {e' : Directed.RelSkeinModule o (dented Φ \ cocore Φ v') ξ R A →
      Directed.RelSkeinModule o (outer Φ) ξ R A}
    (he' : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v') ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L) :
    e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v) ξ R A (bandSet b ∪ arcSet a)) -
        e' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v') ξ R A (bandSet b ∪ arcSet a)) ∈
      Directed.arcSlideIdeal o (outer Φ)
        (handle Φ) (attachingCircle Φ) ξ R A := by
  have hinj : Injective Φ := hΦ.injective
  have hid₁ : ∀ u, r ≤ ‖u‖ → H₁ u = u := fun u hu => by
    have h := hH₁H u
    rwa [hid u hu] at h
  rw [image_bandSet_union_arcSet, ← relCoreSet_comp] at hpos
  obtain ⟨X, Y, hslide, hX, hY⟩ := hΦ.exists_isArcSlide_of_isCrossingPosition o hρ he₀ hcρ
    hξ hc (hΦ.isRelLinkParam_planeLift hH hH₁ hH₁H hHH₁ hr hid hc hp) hpos
  rw [← image_bandSet_union_arcSet] at hX hY
  set K : Set W := bandSet b ∪ arcSet a
  -- the link is carried back by the lift of the inverse diffeomorphism
  have hback : planeLift Φ (fun p => H₁ p.1) '' (planeLift Φ (fun p => H p.1) '' K) = K := by
    rw [image_image]
    exact (image_congr fun x _ => planeLift_planeLift hinj (fun p => hH₁H p.1) x).trans
      (image_id' K)
  have hXY : Directed.IsRelLink I (outer Φ) ξ X ∧
      Directed.IsRelLink I (outer Φ) ξ Y := ⟨hslide.2.1, hslide.2.2.1⟩
  have hXv : Relation.EqvGen (Directed.RelBandIsotopic I (dented Φ \ cocore Φ v) ξ)
      K X := by
    have h1 := hΦ.eqvGen_planeLift_image hH₁ hH hHH₁ hH₁H hr hid₁ _ hc hX
    rwa [hback, planeLift_image_eq_self hinj hr hid₁ hXY.1.subset_of_isRelLink, ← hv,
      hH₁H] at h1
  have hYv : Relation.EqvGen (Directed.RelBandIsotopic I (dented Φ \ cocore Φ v') ξ)
      K Y := by
    have h1 := hΦ.eqvGen_planeLift_image hH₁ hH hHH₁ hH₁H hr hid₁ _ hc hY
    rwa [hback, planeLift_image_eq_self hinj hr hid₁ hXY.2.subset_of_isRelLink, ← hv',
      hH₁H] at h1
  rw [mk_eq_mk_of_eqvGen o _ ξ R A hXv,
    mk_eq_mk_of_eqvGen o _ ξ R A hYv, he X hXY.1, he' Y hXY.2]
  exact Submodule.subset_span ⟨X, Y, hslide, rfl⟩

/-- **The walk of the cocore.**  If the cocore walks from `v` to `v'` past the relative framed
link `K` of the region with a dent in finitely many steps, then maps from the relative
skein modules of the complements of the cocores over `v` and `v'` to that of the complement
of the open cylinder which fix the classes of the links of the latter take on the class of `K`
values which differ by an element of the arc-slide ideal of the handle. -/
theorem sub_mem_arcSlideIdeal_of_reflTransGen (hΦ : IsColumn I Φ)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hp : IsRelLinkParam I (dented Φ) ξ b a)
    {v v' : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hKv : Disjoint (bandSet b ∪ arcSet a) (cocore Φ v))
    (hwalk : Relation.ReflTransGen (IsCocoreStep Φ (bandSet b ∪ arcSet a) (relCoreSet b a)) v v')
    {e : Directed.RelSkeinModule o (dented Φ \ cocore Φ v) ξ R A →
      Directed.RelSkeinModule o (outer Φ) ξ R A}
    (he : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L)
    {e' : Directed.RelSkeinModule o (dented Φ \ cocore Φ v') ξ R A →
      Directed.RelSkeinModule o (outer Φ) ξ R A}
    (he' : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v') ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L) :
    e (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v) ξ R A (bandSet b ∪ arcSet a)) -
        e' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ v') ξ R A (bandSet b ∪ arcSet a)) ∈
      Directed.arcSlideIdeal o (outer Φ)
        (handle Φ) (attachingCircle Φ) ξ R A := by
  have hK : Directed.IsRelLink I (dented Φ) ξ (bandSet b ∪ arcSet a) :=
    ⟨n, m, b, a, hp, rfl⟩
  induction hwalk with
  | refl =>
    rw [hΦ.apply_mk_eq_of_segment o R A hξ hc hv hv hK (fun q hq => by
      rw [segment_same] at hq
      rwa [mem_singleton_iff.1 hq]) he he', sub_self]
    exact zero_mem _
  | @tail u u' _ hstep ih =>
    obtain ⟨g, hg⟩ := hΦ.exists_linearEquiv_diff_cocore o hstep.1 hξ hc R A
    have h1 := ih (e' := g) hg
    have h2 : g (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ u) ξ R A
        (bandSet b ∪ arcSet a)) -
        e' (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ u') ξ R A (bandSet b ∪ arcSet a)) ∈
        Directed.arcSlideIdeal o (outer Φ)
          (handle Φ) (attachingCircle Φ) ξ R A := by
      obtain ⟨-, -, hfree | hcr⟩ := hstep
      · obtain ⟨C, hC, huC, hu'C, hCb, hmiss⟩ := hfree
        rw [hΦ.apply_mk_eq_of_isPreconnected o R A hξ hc hK hC hCb hmiss huC hu'C hg he',
          sub_self]
        exact zero_mem _
      · obtain ⟨c, e₀, ρ, H, H₁, hρ, he₀, hcρ, hH, hH₁, hH₁H, hHH₁, ⟨r, hr, hid⟩, hpos, hu,
          hu'⟩ := hcr
        exact hΦ.sub_mem_arcSlideIdeal_of_isCrossingPosition o R A hξ hc hp hρ he₀ hcρ hH hH₁
          hH₁H hHH₁ hr hid hpos hu hu' hg he'
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- **The inverses of the inclusions of two cocore complements differ by slides.**  Let `w₁`,
`w₂` be points of the open unit disc.  Two linear equivalences from the relative skein modules
of the complements of the cocores over `w₁` and `w₂` in the region with a dent to that
of the complement of the open cylinder which fix the classes of the links of the latter take, on
the class of a relative framed link of both cocore complements, values which differ by an
element of the arc-slide ideal of the handle: the link is put in general position between the
two cocores, and the cocore walks past it from `w₁` to `w₂`. -/
theorem sub_mem_arcSlideIdeal_of_linearEquiv (hΦ : IsColumn I Φ)
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hw₁ : w₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw₂ : w₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (e₁ : Directed.RelSkeinModule o (dented Φ \ cocore Φ w₁) ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o (outer Φ) ξ R A)
    (he₁ : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e₁ (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w₁) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L)
    (e₂ : Directed.RelSkeinModule o (dented Φ \ cocore Φ w₂) ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o (outer Φ) ξ R A)
    (he₂ : ∀ L, Directed.IsRelLink I (outer Φ) ξ L →
      e₂ (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w₂) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer Φ) ξ R A L)
    {K : Set W}
    (hK₁ : Directed.IsRelLink I (dented Φ \ cocore Φ w₁) ξ K)
    (hK₂ : Directed.IsRelLink I (dented Φ \ cocore Φ w₂) ξ K) :
    e₁ (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w₁) ξ R A K) -
        e₂ (Directed.RelSkeinModule.mk o (dented Φ \ cocore Φ w₂) ξ R A K) ∈
      Directed.arcSlideIdeal o (outer Φ)
        (handle Φ) (attachingCircle Φ) ξ R A := by
  have hcl₁ : IsClosed (cocore Φ w₁) := hΦ.isClosed_cocore w₁
  have hcl₂ : IsClosed (cocore Φ w₂) := hΦ.isClosed_cocore w₂
  have hcl : IsClosed (cocore Φ w₁ ∪ cocore Φ w₂) := hcl₁.union hcl₂
  obtain ⟨hKd, hd₁⟩ := (isRelLink_diff_iff hcl₁).1 hK₁
  have hd₂ := ((isRelLink_diff_iff hcl₂).1 hK₂).2
  have hK : Directed.IsRelLink I (dented Φ \ (cocore Φ w₁ ∪ cocore Φ w₂)) ξ K :=
    (isRelLink_diff_iff hcl).2 ⟨hKd, disjoint_union_right.2 ⟨hd₁, hd₂⟩⟩
  obtain ⟨n, m, b, a, hp', hiso, hwalk⟩ := hΦ.exists_reflTransGen_isCocoreStep hw₁ hw₂ hc hK
  obtain ⟨-, hd'⟩ := (isRelLink_diff_iff hcl).1 ((isRelLink_iff_of_eqvGen hiso).1 hK)
  have h1 : Relation.EqvGen (Directed.RelBandIsotopic I (dented Φ \ cocore Φ w₁) ξ)
      K (bandSet b ∪ arcSet a) :=
    Relation.EqvGen.mono (fun _ _ h => h.diff_mono hcl hcl₁ subset_union_left) _ _ hiso
  have h2 : Relation.EqvGen (Directed.RelBandIsotopic I (dented Φ \ cocore Φ w₂) ξ)
      K (bandSet b ∪ arcSet a) :=
    Relation.EqvGen.mono (fun _ _ h => h.diff_mono hcl hcl₂ subset_union_right) _ _ hiso
  rw [mk_eq_mk_of_eqvGen o _ ξ R A h1,
    mk_eq_mk_of_eqvGen o _ ξ R A h2]
  exact hΦ.sub_mem_arcSlideIdeal_of_reflTransGen o R A hξ hc hp' hw₁
    (hd'.mono_right subset_union_left) hwalk he₁ he₂

end IsColumn

end Column

end FurtherNotions.Column
