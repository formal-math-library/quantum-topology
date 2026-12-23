/-
Pushing the surface of a planar handlebody off its rim.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.CollarTwist

/-!
# Pushing a surface off its rim

The collar of a planar handlebody, horizontal along the rim, is over the rim a collar of the surface
`0 ≤ ρ`.  The surface is pushed inwards along it, a little and near the rim only.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.levelZero`: the rim, in the boundary surface.
* `FurtherTheorems.GraphLikeBasis.shadow`: the collar seen in the surface.
* `FurtherTheorems.GraphLikeBasis.IsRimPush`: the map which pushes the surface off its rim.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isRimPush`: there is such a map.
* `FurtherTheorems.GraphLikeBasis.IsRimPush.image_inter`: a part of the surface meets a closed set
  after the push as before, if near the rim no line of the collar meets both.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Function Filter Topology

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] {S E : ExtendedSurface} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ}

/-- The point of depth `r` on the line of the collar which starts at `y`, seen in the surface. -/
abbrev shadow (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) (r : ℝ)
    (y : S.surface.carrier) : F :=
  (κ (H.toBordismB.outCollar (Manifold.halfLineMk r, y))).1

/-- The points of the boundary surface at level zero: the rim. -/
def levelZero (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) :
    Set S.surface.carrier :=
  {y | (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, y))).2 = 0}

/-- The collar, in terms of the depth, is continuous. -/
theorem continuous_outCollar_mk (H : ExtendedBordismB E S) :
    Continuous fun q : ℝ × S.surface.carrier =>
      H.toBordismB.outCollar (Manifold.halfLineMk q.1, q.2) :=
  H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)

/-- Near a horizontal rim the collar is at level zero over the rim only. -/
theorem exists_level_eq_zero_iff (hκ : Continuous κ)
    (hlev : ∃ d : ℝ, 0 < d ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < d →
      |(κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, q.2))).2| < d →
        (κ (H.toBordismB.outCollar q)).2 =
          (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, q.2))).2) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < d →
        ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ) := by
  obtain ⟨d, hd, h⟩ := hlev
  have hc := continuous_snd.comp (hκ.comp (continuous_outCollar_mk H))
  have key := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (K := (univ : Set S.surface.carrier)) (P := fun r y =>
      |(κ (H.toBordismB.outCollar (Manifold.halfLineMk r, y))).2 -
        (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, y))).2| < d) fun y _ =>
    (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).abs.continuousAt.eventually_lt
      continuousAt_const (by simpa using hd)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨min d η, lt_min hd hη, fun q hq => ?_⟩
  have h1 := hball (y := Manifold.halfLineCoord q.1) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
    exact hq.trans_le (min_le_right _ _)) q.2 (mem_univ _)
  rw [Manifold.halfLineMk_coord] at h1
  have h2 := h q (hq.trans_le (min_le_left _ _))
  constructor
  · intro h0
    rw [h0, zero_sub, abs_neg] at h1
    exact (h2 h1).symm.trans h0
  · intro h0
    exact (h2 (by rw [show (κ _).2 = 0 from h0, abs_zero]; exact hd)).trans h0

/-- Near the rim the lines of the collar through a compact set miss a closed set which the compact
set does not meet on the rim. -/
theorem exists_shadow_notMem [T2Space F] (hκ : Continuous κ) {B K : Set F} (hB : IsCompact B)
    (hK : IsClosed K) (hBK : ∀ y ∈ levelZero H κ, shadow H κ 0 y ∈ B → shadow H κ 0 y ∉ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 η, ∀ r' ∈ Ico 0 η, shadow H κ r y ∈ B →
      shadow H κ r' y ∉ K := by
  have hc : Continuous fun q : ℝ × S.surface.carrier => shadow H κ q.1 q.2 :=
    continuous_fst.comp (hκ.comp (continuous_outCollar_mk H))
  have hrim : IsCompact (levelZero H κ) := (isClosed_singleton.preimage (continuous_snd.comp
    (hκ.comp ((continuous_outCollar_mk H).comp (Continuous.prodMk_right (0 : ℝ)))))).isCompact
  have key := hrim.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun η y =>
    ∀ r, |r| ≤ η → ∀ r', |r'| ≤ η → shadow H κ r y ∈ B → shadow H κ r' y ∉ K) fun y hy => by
      have h1 : ∀ {U : Set F}, IsOpen U → shadow H κ 0 y ∈ U → ∀ᶠ q : ℝ × S.surface.carrier in
          𝓝 (0, y), ∀ r, |r| ≤ q.1 → shadow H κ r q.2 ∈ U := fun {U} hU h => by
        obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hc.continuousAt (x := (0, y))
          (hU.mem_nhds h))
        obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hu
        filter_upwards [prod_mem_nhds (Iio_mem_nhds hη) hv] with q hq r hr
        exact huv (show (r, q.2) ∈ u ×ˢ v from
          ⟨hball (by simpa using hr.trans_lt hq.1), hq.2⟩)
      by_cases h : shadow H κ 0 y ∈ B
      · filter_upwards [h1 hK.isOpen_compl (hBK y hy h)] with q hq r _ r' hr' _
        exact hq r' hr'
      · filter_upwards [h1 hB.isClosed.isOpen_compl h] with q hq r hr r' _ hr'
        exact absurd hr' (hq r hr)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 key
  have h0 : dist (η / 2) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  refine ⟨η / 2, half_pos hη, fun y hy r hr r' hr' => hball h0 y hy r ?_ r' ?_⟩
  exacts [(abs_of_nonneg hr.1).trans_le hr.2.le, (abs_of_nonneg hr'.1).trans_le hr'.2.le]

/-- The map `f` **pushes the surface `0 ≤ ρ` off its rim**, down to depth `δ`: it moves the points
of depth less than `ε` along the lines of the collar, as the function `β` moves their depths. -/
structure IsRimPush (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) (ρ : F → ℝ)
    (ε δ : ℝ) (β : ℝ → ℝ) (f : F → F) : Prop where
  /-- The new rim is inside. -/
  pos : 0 < δ
  /-- The new depth depends continuously on the old one. -/
  continuous : Continuous β
  /-- It increases with it. -/
  strictMono : StrictMono β
  /-- The rim moves to depth `δ`. -/
  zero : β 0 = δ
  /-- From depth `ε` on nothing moves. -/
  eq_self : ∀ r, ε ≤ r → β r = r
  /-- The map is continuous on the surface. -/
  continuousOn : ContinuousOn f {x | 0 ≤ ρ x}
  /-- It is injective there. -/
  injOn : InjOn f {x | 0 ≤ ρ x}
  /-- It moves the points near the rim along the lines of the collar. -/
  apply_shadow : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, f (shadow H κ r y) = shadow H κ (β r) y
  /-- It fixes the other points of the surface. -/
  apply_eq_self : ∀ x, 0 ≤ ρ x → (∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, shadow H κ r y ≠ x) → f x = x
  /-- Afterwards no point has a depth less than `δ`. -/
  le_depth : ∀ x, 0 ≤ ρ x → ∀ y ∈ levelZero H κ, ∀ r, 0 ≤ r → shadow H κ r y = f x → δ ≤ r

/-- **The surface can be pushed off its rim.** -/
theorem exists_isRimPush [T2Space F] (hκ : Continuous κ) (hκi : Injective κ) {ρ : F → ℝ}
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) {d : ℝ}
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ)) {ε δ : ℝ} (hδ : 0 < δ)
    (hδε : δ < ε) (hεd : ε < d) : ∃ β f, IsRimPush H κ ρ ε δ β f := by
  have hε : 0 < ε := hδ.trans hδε
  obtain ⟨β, hβ, hβd, hβ0, hβ1⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := 0)
    (b := ε) (α₀ := 1) (β₀ := δ) (α₁ := 1) (β₁ := 0) hε one_pos one_pos (by linarith)
  have hm : StrictMono β := strictMono_of_deriv_pos hβd
  replace hβ0 : β 0 = δ := by rw [hβ0 0 le_rfl, mul_zero, zero_add]
  replace hβ1 : ∀ t, ε ≤ t → β t = t := fun t ht => by rw [hβ1 t ht, one_mul, add_zero]
  have hnn : ∀ t, 0 ≤ t → 0 ≤ β t := fun t ht => hδ.le.trans (hβ0 ▸ hm.monotone ht)
  set c := H.toBordismB.outCollar with hc
  have hci : Injective c := H.toBordismB.injective_outCollar
  let T := Manifold.collarTwist c β
  have hTc : Continuous T := (Manifold.contMDiff_collarTwist
    H.toBordismB.isLocalDiffeomorph_outCollar hci hβ hnn hβ1).continuous
  have hTi : Injective T := Manifold.injective_collarTwist hci hnn hm.injective.injOn
  have hTm : ∀ r, 0 ≤ r → ∀ y,
      T (c (Manifold.halfLineMk r, y)) = c (Manifold.halfLineMk (β r), y) := fun r hr y => by
    show Manifold.collarTwist c β _ = _
    rw [Manifold.collarTwist_apply hci, Manifold.halfLineMap,
      Manifold.halfLineCoord_mk_of_nonneg hr]
  -- every point is on the moved part of the collar or fixed
  have hcases : ∀ z, (∃ r ∈ Ico 0 ε, ∃ y, c (Manifold.halfLineMk r, y) = z) ∨ T z = z := fun z => by
    by_cases hz : z ∈ range c
    · obtain ⟨q, rfl⟩ := hz
      rcases lt_or_ge (Manifold.halfLineCoord q.1) ε with h | h
      · exact Or.inl ⟨_, ⟨Manifold.halfLineCoord_nonneg _, h⟩, q.2, by
          rw [Manifold.halfLineMk_coord]⟩
      · exact Or.inr (Manifold.collarTwist_apply_of_eq hci (hβ1 _ h))
    · exact Or.inr (Manifold.collarTwist_of_notMem_range hz β)
  have hl : ∀ r ∈ Ico 0 ε, ∀ y, (κ (c (Manifold.halfLineMk r, y))).2 = 0 ↔ y ∈ levelZero H κ :=
    fun r hr y => hlev (Manifold.halfLineMk r, y) (by
      rw [Manifold.halfLineCoord_mk_of_nonneg hr.1]
      exact hr.2.trans hεd)
  have hT0 : ∀ z, (κ z).2 = 0 → (κ (T z)).2 = 0 := fun z hz => by
    rcases hcases z with ⟨r, hr, y, rfl⟩ | h
    · rw [hTm r hr.1, hl _ ⟨hnn r hr.1, (hm hr.2).trans_eq (hβ1 ε le_rfl)⟩]
      exact (hl r hr y).1 hz
    · rwa [h]
  let u : {z // (κ z).2 = 0} → F := fun z => (κ z).1
  let v : {z // (κ z).2 = 0} → F := fun z => (κ (T z)).1
  have hAc : CompactSpace {z // (κ z).2 = 0} := isCompact_iff_compactSpace.1
    (isClosed_eq (continuous_snd.comp hκ) continuous_const).isCompact
  have hu : IsClosedEmbedding u := (by fun_prop : Continuous u).isClosedEmbedding fun z z' h =>
    Subtype.ext (hκi (Prod.ext h (z.2.trans z'.2.symm)))
  have hv : Injective v := fun z z' h =>
    Subtype.ext (hTi (hκi (Prod.ext h ((hT0 _ z.2).trans (hT0 _ z'.2).symm))))
  have huv : ∀ z h, extend u v id (κ z).1 = (κ (T z)).1 := fun z h =>
    hu.injective.extend_apply v id ⟨z, h⟩
  have hur : {x | 0 ≤ ρ x} = range u := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := hr.superset (show ((x, 0) : F × ℝ).2 ^ 2 ≤ ρ ((x, 0) : F × ℝ).1 by
        simpa using hx)
      exact ⟨⟨z, congrArg Prod.snd hz⟩, congrArg Prod.fst hz⟩
    · rintro ⟨z, rfl⟩
      exact (sq_nonneg (κ z).2).trans (hr.subset (mem_range_self z.1))
  refine ⟨β, extend u v id, hδ, hβ.continuous, hm, hβ0, hβ1, ?_, ?_, fun y hy r hr => ?_,
    fun x hx h => ?_, fun x hx y hy r hr h => not_lt.1 fun hrδ => ?_⟩
  · rw [hur]
    refine continuousOn_iff_continuous_domRestrict.2
      (hu.isEmbedding.toHomeomorph.comp_continuous_iff'.1 ?_)
    exact (by fun_prop : Continuous v).congr fun z => (huv z z.2).symm
  · rw [hur]
    rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    exact congrArg u (hv ((huv z z.2).symm.trans (h.trans (huv z' z'.2))))
  · rw [huv _ ((hl r hr y).2 hy), hTm r hr.1]
  · obtain ⟨z, rfl⟩ := hur.subset hx
    rcases hcases z with ⟨r, hr, y, hy⟩ | h1
    · exact absurd (congrArg (fun z => (κ z).1) hy)
        (h y ((hl r hr y).1 (hy ▸ z.2)) r hr)
    · rw [huv z z.2, h1]
  · obtain ⟨z, rfl⟩ := hur.subset hx
    rw [huv z z.2] at h
    have h1 : T z = c (Manifold.halfLineMk r, y) := hκi (Prod.ext h.symm ((hT0 z z.2).trans
      ((hl r ⟨hr, hrδ.trans hδε⟩ y).2 hy).symm))
    have h2 : ∃ r', 0 ≤ r' ∧ ∃ y', T z = c (Manifold.halfLineMk (β r'), y') := by
      rcases hcases z with ⟨r', hr', y', hz⟩ | h2
      · exact ⟨r', hr'.1, y', hz ▸ hTm r' hr'.1 y'⟩
      · exact ⟨r, hr, y, (congrArg T (h2.symm.trans h1)).trans (hTm r hr y)⟩
    obtain ⟨r', hr', y', h2⟩ := h2
    have h3 := congrArg (fun q => Manifold.halfLineCoord q.1) (hci (h1.symm.trans h2))
    simp only [Manifold.halfLineCoord_mk_of_nonneg hr,
      Manifold.halfLineCoord_mk_of_nonneg (hnn r' hr')] at h3
    exact (h3 ▸ hrδ).not_ge (hβ0 ▸ hm.monotone hr')

namespace IsRimPush

variable {ρ : F → ℝ} {ε δ : ℝ} {β : ℝ → ℝ} {f : F → F}

/-- Small depths stay small. -/
theorem depth_mem (h : IsRimPush H κ ρ ε δ β f) {r : ℝ} (hr : r ∈ Ico 0 ε) : β r ∈ Ico δ ε :=
  ⟨h.zero ▸ h.strictMono.monotone hr.1, (h.strictMono hr.2).trans_eq (h.eq_self ε le_rfl)⟩

/-- A part of the surface meets a closed set after the push as before, if near the rim no line of
the collar meets both. -/
theorem image_inter (h : IsRimPush H κ ρ ε δ β f) {B K : Set F} (hB : ∀ x ∈ B, 0 ≤ ρ x)
    (hBK : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, ∀ r' ∈ Ico 0 ε,
      shadow H κ r y ∈ B → shadow H κ r' y ∉ K) :
    f '' B ∩ K = B ∩ K := by
  have key : ∀ x ∈ B, (f x ∈ K ∨ x ∈ K) → f x = x := fun x hx hK => by
    refine h.apply_eq_self x (hB x hx) fun y hy r hr he => ?_
    subst he
    rw [h.apply_shadow y hy r hr] at hK
    exact hK.elim (hBK y hy r hr _ ⟨h.pos.le.trans (h.depth_mem hr).1, (h.depth_mem hr).2⟩ hx)
      (hBK y hy r hr r hr hx)
  ext x
  refine and_congr_left fun hxK => ⟨?_, fun hx => ⟨x, hx, key x hx (Or.inr hxK)⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [key x hx (Or.inl hxK)]

end IsRimPush

end FurtherTheorems.GraphLikeBasis
