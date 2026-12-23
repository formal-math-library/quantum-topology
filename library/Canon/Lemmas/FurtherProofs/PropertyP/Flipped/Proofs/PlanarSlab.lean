/-
Thick planar surfaces whose discs have a radius that depends on the height.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.PlanarProduct

/-!
# Thick planar surfaces with discs of varying radius

A part of the product of a sphere and an interval is the complement of discs whose radius depends on
the height.  Radial maps of the discs carry it to the product of a planar surface and the interval.

## Main definitions

* `FurtherProofs.PropertyP.shrink`: the radial maps of the discs.
* `FurtherProofs.PropertyP.thickPart`, `FurtherProofs.PropertyP.thickRim`

## Main results

* `FurtherProofs.PropertyP.exists_isThickPlanar`
* `FurtherProofs.PropertyP.IsThickPlanar.hasEdgeSutures`
-/

noncomputable section

open Set Function Topology Metric Canon Canon.Sutured GaugeAnalysis.Closure unitInterval
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

section Radial

/-- The factor by which the radial map of the plane shrinks the vectors of length `r`: it is `R` up
to the length `1` and one from the length `2` on. -/
def radialFactor (R r : ℝ) : ℝ := 1 - (1 - R) * max 0 (min 1 (2 - r))

/-- The radial map of the plane that carries the unit circle to the circle of radius `R` and fixes
the points outside the circle of radius `2`. -/
def radial (R : ℝ) (u : ℂ) : ℂ := radialFactor R ‖u‖ * u

variable {R : ℝ}

/-- The factor is positive. -/
private theorem radialFactor_pos (hR : R ∈ Ioc (0 : ℝ) 1) (r : ℝ) : 0 < radialFactor R r := by
  have h1 : max 0 (min 1 (2 - r)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h2 : 0 ≤ max 0 (min 1 (2 - r)) := le_max_left _ _
  unfold radialFactor
  nlinarith [hR.1, hR.2]

/-- The factor is continuous. -/
private theorem continuous_radialFactor :
    Continuous fun p : ℝ × ℝ => radialFactor p.1 p.2 := by
  unfold radialFactor
  fun_prop

/-- The length of the image. -/
private theorem norm_radial (hR : R ∈ Ioc (0 : ℝ) 1) (u : ℂ) :
    ‖radial R u‖ = radialFactor R ‖u‖ * ‖u‖ := by
  rw [radial, norm_mul, Complex.norm_real, Real.norm_of_nonneg (radialFactor_pos hR _).le]

/-- The length grows along the rays. -/
private theorem strictMonoOn_norm (hR : R ∈ Ioc (0 : ℝ) 1) :
    StrictMonoOn (fun r => radialFactor R r * r) (Ici 0) := fun r hr s _ h => by
  have h1 : radialFactor R r ≤ radialFactor R s := by
    unfold radialFactor
    have : max 0 (min 1 (2 - s)) ≤ max 0 (min 1 (2 - r)) := by gcongr
    nlinarith [hR.2]
  exact mul_lt_mul' h1 h hr (radialFactor_pos hR s)

/-- The unit circle shrinks by the factor `R`. -/
private theorem radialFactor_one : radialFactor R 1 = R := by
  norm_num [radialFactor]

/-- Far out nothing moves. -/
private theorem radial_of_two_le {u : ℂ} (hu : 2 ≤ ‖u‖) : radial R u = u := by
  have h : min 1 (2 - ‖u‖) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [radial, radialFactor, max_eq_left h]
  simp

/-- The radial map is injective. -/
private theorem injective_radial (hR : R ∈ Ioc (0 : ℝ) 1) : Injective (radial R) := fun u v h => by
  have h1 := congrArg norm h
  rw [norm_radial hR, norm_radial hR] at h1
  have h2 := (strictMonoOn_norm hR).injOn (norm_nonneg u) (norm_nonneg v) h1
  rw [radial, radial, h2] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (radialFactor_pos hR _).ne') h

/-- The radial map carries the outside of the unit circle to the outside of the circle of radius
`R`. -/
private theorem le_norm_radial_iff (hR : R ∈ Ioc (0 : ℝ) 1) (u : ℂ) :
    (R ≤ ‖radial R u‖ ↔ 1 ≤ ‖u‖) ∧ (‖radial R u‖ = R ↔ ‖u‖ = 1) := by
  have h := strictMonoOn_norm hR
  rw [norm_radial hR]
  have h1 : radialFactor R 1 * 1 = R := by rw [radialFactor_one, mul_one]
  have h2 : (1 : ℝ) ∈ Ici 0 := mem_Ici.2 zero_le_one
  exact ⟨by simpa [h1] using h.le_iff_le (a := 1) (b := ‖u‖) h2 (norm_nonneg u),
    by simpa [h1] using h.eq_iff_eq (a := ‖u‖) (b := 1) (norm_nonneg u) h2⟩

/-- The radial map is surjective. -/
private theorem surjective_radial : Surjective (radial R) := fun v => by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp [radial]⟩
  have hc : Continuous fun r => radialFactor R r * r :=
    (continuous_radialFactor.comp (Continuous.prodMk_right R)).mul continuous_id
  have h2 : radialFactor R (‖v‖ + 2) = 1 := by
    rw [radialFactor, max_eq_left ((min_le_right _ _).trans (by linarith [norm_nonneg v]))]
    simp
  obtain ⟨r, hr, h : radialFactor R r * r = ‖v‖⟩ := intermediate_value_Icc
    (show 0 ≤ ‖v‖ + 2 by positivity) hc.continuousOn
    (show ‖v‖ ∈ Icc _ _ from ⟨by simp, by simp only [h2]; linarith⟩)
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hu : ‖((r / ‖v‖ : ℝ) : ℂ) * v‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr.1 (norm_nonneg v)),
      div_mul_cancel₀ _ hv']
  refine ⟨((r / ‖v‖ : ℝ) : ℂ) * v, ?_⟩
  rw [radial, hu, ← mul_assoc, ← Complex.ofReal_mul, mul_div_assoc', h, div_self hv',
    Complex.ofReal_one, one_mul]

end Radial

section Shrink

variable {g n : ℕ} (d : Discs g n) {R : ℝ}

/-- The radial maps of the discs, and the identity outside. -/
def shrink (R : ℝ) : Surface.standard g → Surface.standard g :=
  extend (fun p : Fin n × ℂ => d.disc p.1 p.2) (fun p => d.disc p.1 (radial R p.2)) id

/-- The map on a disc. -/
private theorem shrink_disc (R : ℝ) (i : Fin n) (u : ℂ) :
    shrink d R (d.disc i u) = d.disc i (radial R u) :=
  Injective.extend_apply (f := fun p : Fin n × ℂ => d.disc p.1 p.2)
    (fun _ _ h => Prod.ext (d.eq_of_disc_eq h).1 (d.eq_of_disc_eq h).2) _ _ (i, u)

/-- The map outside the discs. -/
private theorem shrink_of_notMem {q : Surface.standard g} (hq : ∀ i u, d.disc i u ≠ q) (R : ℝ) :
    shrink d R q = q :=
  extend_apply' _ _ _ fun ⟨p, hp⟩ => hq p.1 p.2 hp

/-- The map is continuous, also in the radius. -/
private theorem continuous_shrink :
    Continuous fun p : ℝ × Surface.standard g => shrink d p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨R, q⟩ => ?_
  by_cases hq : ∃ i u, d.disc i u = q
  · obtain ⟨i, u, rfl⟩ := hq
    have he : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) (d.disc i)) :=
      IsOpenEmbedding.id.prodMap (d.isOpenEmbedding i)
    refine (he.continuousAt_iff (x := (R, u))).1 (Continuous.continuousAt ?_)
    have h1 : (fun p : ℝ × Surface.standard g => shrink d p.1 p.2) ∘ Prod.map id (d.disc i) =
        fun p : ℝ × ℂ => d.disc i (radial p.1 p.2) := funext fun p => shrink_disc d _ _ _
    rw [h1]
    refine (d.isOpenEmbedding i).continuous.comp ?_
    unfold radial radialFactor
    fun_prop
  · push Not at hq
    have hD : IsClosed (⋃ i, d.disc i '' closedBall 0 2) := isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall _ _).image (d.isOpenEmbedding i).continuous).isClosed
    have hqD : q ∉ ⋃ i, d.disc i '' closedBall 0 2 := fun h => by
      obtain ⟨i, u, -, h⟩ := mem_iUnion.1 h
      exact hq i u h
    refine continuousAt_snd.congr ?_
    filter_upwards [(hD.isOpen_compl.preimage continuous_snd).mem_nhds hqD] with p hp
    by_cases h : ∃ i u, d.disc i u = p.2
    · obtain ⟨i, u, h⟩ := h
      rw [← h, shrink_disc, radial_of_two_le]
      by_contra! h2
      exact hp (mem_iUnion.2 ⟨i, u, mem_closedBall_zero_iff.2 h2.le, h⟩)
    · push Not at h
      exact (shrink_of_notMem d h _).symm

/-- The map is bijective. -/
private theorem bijective_shrink (hR : R ∈ Ioc (0 : ℝ) 1) : Bijective (shrink d R) := by
  refine ⟨fun q q' h => ?_, fun q => ?_⟩
  · by_cases hq : ∃ i u, d.disc i u = q <;> by_cases hq' : ∃ i u, d.disc i u = q'
    · obtain ⟨i, u, rfl⟩ := hq
      obtain ⟨j, v, rfl⟩ := hq'
      rw [shrink_disc, shrink_disc] at h
      obtain ⟨rfl, h1⟩ := d.eq_of_disc_eq h
      rw [injective_radial hR h1]
    · obtain ⟨i, u, rfl⟩ := hq
      push Not at hq'
      rw [shrink_disc, shrink_of_notMem d hq'] at h
      exact absurd h (hq' _ _)
    · obtain ⟨i, u, rfl⟩ := hq'
      push Not at hq
      rw [shrink_disc, shrink_of_notMem d hq] at h
      exact absurd h.symm (hq _ _)
    · push Not at hq hq'
      rwa [shrink_of_notMem d hq, shrink_of_notMem d hq'] at h
  · by_cases hq : ∃ i u, d.disc i u = q
    · obtain ⟨i, v, rfl⟩ := hq
      obtain ⟨u, rfl⟩ := surjective_radial (R := R) v
      exact ⟨d.disc i u, shrink_disc d R i u⟩
    · push Not at hq
      exact ⟨q, shrink_of_notMem d hq R⟩

/-- The radial maps carry the body to the complement of the discs of radius `R`, and the rims to
their boundary circles. -/
private theorem shrink_mem_iff (hR : R ∈ Ioc (0 : ℝ) 1) (q : Surface.standard g) :
    ((∀ i u, d.disc i u = shrink d R q → R ≤ ‖u‖) ↔ q ∈ d.body) ∧
      ((∃ i u, d.disc i u = shrink d R q ∧ ‖u‖ = R) ↔ ∃ i u, d.disc i u = q ∧ ‖u‖ = 1) := by
  rw [d.mem_body]
  by_cases hq : ∃ i u, d.disc i u = q
  · obtain ⟨i, v, rfl⟩ := hq
    have h := le_norm_radial_iff hR v
    rw [shrink_disc]
    refine ⟨⟨fun h1 j u hu => ?_, fun h1 j u hu => ?_⟩, ⟨?_, ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ := d.eq_of_disc_eq hu
      exact h.1.1 (h1 _ _ rfl)
    · obtain ⟨rfl, rfl⟩ := d.eq_of_disc_eq hu
      exact h.1.2 (h1 _ _ rfl)
    · rintro ⟨j, u, hu, h1⟩
      obtain ⟨rfl, rfl⟩ := d.eq_of_disc_eq hu
      exact ⟨_, _, rfl, h.2.1 h1⟩
    · rintro ⟨j, u, hu, h1⟩
      obtain ⟨rfl, rfl⟩ := d.eq_of_disc_eq hu
      exact ⟨_, _, rfl, h.2.2 h1⟩
  · push Not at hq
    rw [shrink_of_notMem d hq]
    exact ⟨⟨fun _ i u hu => absurd hu (hq i u), fun _ i u hu => absurd hu (hq i u)⟩,
      ⟨fun ⟨i, u, hu, _⟩ => absurd hu (hq i u), fun ⟨i, u, hu, _⟩ => absurd hu (hq i u)⟩⟩

end Shrink

section Slab

variable {g n : ℕ} (d : Discs g n) (a b : ℝ) (R : ℝ → ℝ)

/-- The part of a product with an interval outside the discs of radius `R t` at the height `t`. -/
def thickPart : Set (Surface.standard g × ℝ) :=
  {p | p.2 ∈ Icc a b ∧ ∀ i u, d.disc i u = p.1 → R p.2 ≤ ‖u‖}

/-- The boundary of the discs. -/
def thickRim : Set (Surface.standard g × ℝ) := {p | ∃ i u, d.disc i u = p.1 ∧ ‖u‖ = R p.2}

variable {a b} (hab : a < b) {R} (hR : ContinuousOn R (Icc a b))
  (hR1 : ∀ t ∈ Icc a b, R t ∈ Ioc (0 : ℝ) 1)

/-- The part outside the discs is a product. -/
def slabMap (R : ℝ → ℝ) (p : d.body × I) : Surface.standard g × ℝ :=
  (shrink d (R ((iccHomeoI a b hab).symm p.2)) p.1, (iccHomeoI a b hab).symm p.2)

include hR in
/-- The map from the product is continuous. -/
private theorem continuous_slabMap : Continuous (slabMap d hab R) := by
  have h : Continuous fun p : d.body × I => R ((iccHomeoI a b hab).symm p.2) :=
    hR.comp_continuous (by fun_prop) fun p => ((iccHomeoI a b hab).symm p.2).2
  exact ((continuous_shrink d).comp (h.prodMk (by fun_prop))).prodMk (by fun_prop)

include hR1 in
/-- The map from the product is injective. -/
private theorem injective_slabMap : Injective (slabMap d hab R) := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 : p.2 = q.2 := (iccHomeoI a b hab).symm.injective (Subtype.ext h2)
  rw [h3] at h1
  exact Prod.ext (Subtype.ext ((bijective_shrink d (hR1 _ (Subtype.prop _))).1 h1)) h3

include hR1 in
/-- The part outside the discs is its image. -/
private theorem range_slabMap : range (slabMap d hab R) = thickPart d a b R := by
  refine Subset.antisymm (range_subset_iff.2 fun p => ⟨Subtype.prop _, ?_⟩) ?_
  · exact (shrink_mem_iff d (hR1 _ (Subtype.prop _)) _).1.2 p.1.2
  · rintro ⟨q, t⟩ ⟨ht, hq⟩
    obtain ⟨q, rfl⟩ := (bijective_shrink d (hR1 t ht)).2 q
    refine ⟨(⟨q, (shrink_mem_iff d (hR1 t ht) q).1.1 hq⟩, iccHomeoI a b hab ⟨t, ht⟩), ?_⟩
    simp [slabMap]

include hab hR hR1 in
/-- The part outside the discs is connected. -/
theorem isConnected_thickPart : IsConnected (thickPart d a b R) := by
  have := d.isOfType_body.connectedSpace
  rw [← range_slabMap d hab hR1]
  exact isConnected_range (continuous_slabMap d hab hR)

/-- The parameter of the interval grows. -/
private theorem strictMono_iccHomeoI_symm :
    StrictMono fun s => ((iccHomeoI a b hab).symm s : ℝ) := fun s s' h => by
  simpa using mul_lt_mul_of_pos_left (show (s : ℝ) < s' from h) (sub_pos.2 hab)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {j : Surface.standard 0 × ℝ → N} {P : Piece N} {τ : Fin 3 → ℝ}

include hab hR hR1 in
/-- **A thick planar surface with discs whose radius depends on the height.** -/
theorem exists_isThickPlanar {d : Discs 0 n} (hj : ContinuousOn j (thickPart d a b R))
    (hji : InjOn j (thickPart d a b R)) (hside : P.side = j '' thickPart d a b R)
    (h0 : ∀ p ∈ thickPart d a b R,
      P.height (j p) = 0 ↔ p.2 = a ∨ p.2 = b ∨ p ∈ thickRim d R)
    (ha : ∀ q, (q, a) ∈ thickPart d a b R → 0 < P.sign (j (q, a)))
    (hb : ∀ q, (q, b) ∈ thickPart d a b R → P.sign (j (q, b)) < 0) (hτ : StrictMono τ)
    (hτm : ∀ m, τ m ∈ Icc a b) (hs : ∀ p ∈ thickRim d R, p.2 ∈ Icc a b →
      (0 < P.sign (j p) ↔ p.2 < τ 0 ∨ p.2 ∈ Ioo (τ 1) (τ 2)) ∧
        (P.sign (j p) = 0 ↔ p.2 ∈ range τ)) : ∃ f t, IsThickPlanar P d f t := by
  have hm := fun p => range_slabMap d hab hR1 ▸ mem_range_self (f := slabMap d hab R) p
  have hrim : ∀ p, slabMap d hab R p ∈ thickRim d R ↔ p.1 ∈ ⋃ i, range (d.rim i) := fun p => by
    refine (shrink_mem_iff d (hR1 _ (Subtype.prop _)) _).2.trans ?_
    have h1 : ∀ i z, (d.rim i z : Surface.standard 0) = d.disc i z := fun i z => by
      simp [Discs.band, GaugeAnalysis.Closure.bandPolar]
    rw [mem_iUnion]
    refine exists_congr fun i => ⟨fun ⟨u, hu, h⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
    · exact ⟨⟨u, mem_sphere_zero_iff_norm.2 h⟩, Subtype.ext ((h1 _ _).trans hu)⟩
    · exact ⟨z, (h1 i z).symm.trans (congrArg Subtype.val hz), z.norm_coe⟩
  let e : I → ℝ := fun s => (iccHomeoI a b hab).symm s
  have he : StrictMono e := strictMono_iccHomeoI_symm hab
  have he0 : e 0 = a := by simp [e]
  have he1 : e 1 = b := by simp [e]
  let t : Fin 3 → I := fun m => iccHomeoI a b hab ⟨τ m, hτm m⟩
  have ht : ∀ m, e (t m) = τ m := fun m =>
    congrArg Subtype.val ((iccHomeoI a b hab).symm_apply_apply ⟨τ m, hτm m⟩)
  refine ⟨j ∘ slabMap d hab R, t,
    hj.comp_continuous (continuous_slabMap d hab hR) hm,
    fun p q h => injective_slabMap d hab hR1 (hji (hm p) (hm q) h), ?_, fun p => ?_, fun q => ?_,
    fun q => ?_, fun m m' h => ?_, fun q hq s => ?_, fun q hq s => ?_⟩
  · rw [range_comp, range_slabMap d hab hR1, hside]
  · rw [comp_apply, h0 _ (hm p), hrim, ← he.injective.eq_iff, ← he.injective.eq_iff, he0, he1]
    rfl
  · have h1 : slabMap d hab R (q, 0) = ((slabMap d hab R (q, 0)).1, a) := Prod.ext rfl he0
    rw [comp_apply, h1]
    exact ha _ (h1 ▸ hm _)
  · have h1 : slabMap d hab R (q, 1) = ((slabMap d hab R (q, 1)).1, b) := Prod.ext rfl he1
    rw [comp_apply, h1]
    exact hb _ (h1 ▸ hm _)
  · rw [← he.lt_iff_lt, ht, ht]
    exact hτ h
  · refine (hs _ ((hrim (q, s)).2 hq) (Subtype.prop _)).1.trans ?_
    change e s < _ ∨ e s ∈ _ ↔ _
    rw [← ht, ← ht, ← ht]
    simp only [mem_Ioo, he.lt_iff_lt]
  · refine (hs _ ((hrim (q, s)).2 hq) (Subtype.prop _)).2.trans (exists_congr fun m => ?_)
    rw [← he.injective.eq_iff, ht]
    rfl

end Slab

section Edge

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N}
  {n : ℕ} {d : Discs 0 n} {f : d.body × I → N} {t : Fin 3 → I}

/-- Every component of the edge of a thick planar surface has sutures. -/
theorem IsThickPlanar.hasEdgeSutures (h : IsThickPlanar P d f t) (hn : 0 < n) :
    P.HasEdgeSutures ∧ P.edge.Nonempty := by
  have := d.isOfType_body.connectedSpace
  let R : Set d.body := ⋃ i, range (d.rim i)
  obtain ⟨q₀, hq₀⟩ : R.Nonempty := ⟨d.rim ⟨0, hn⟩ 1, mem_iUnion_of_mem _ (mem_range_self _)⟩
  have key : ∀ V : Set (d.body × I), IsPreconnected V → (∀ p ∈ V, P.height (f p) = 0) →
      (∃ q ∈ R, (q, t 0) ∈ V) → ∀ p ∈ V,
        (connectedComponentIn P.edge (f p) ∩ P.sutures).Nonempty := by
    rintro V hV hV0 ⟨q, hq, hqV⟩ p hp
    have h1 : f '' V ⊆ P.edge := image_subset_iff.2 hV0
    exact ⟨f (q, t 0), (hV.image f h.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f hp) h1 (mem_image_of_mem f hqV), hV0 _ hqV,
      (h.sign_eq_zero_iff q hq _).2 (mem_range_self 0)⟩
  have hline : ∀ q ∈ R, ∀ p ∈ ({q} ×ˢ univ : Set (d.body × I)), P.height (f p) = 0 :=
    fun q hq p hp => (h.height_eq_zero_iff p).2 (.inr (.inr (mem_singleton_iff.1 hp.1 ▸ hq)))
  have hlevel : ∀ s : I, s = 0 ∨ s = 1 → ∀ q,
      (connectedComponentIn P.edge (f (q, s)) ∩ P.sutures).Nonempty := fun s hs q => by
    refine key (univ ×ˢ {s} ∪ {q₀} ×ˢ univ) ((isPreconnected_univ.prod
      isPreconnected_singleton).union (q₀, s) ⟨trivial, rfl⟩ ⟨rfl, trivial⟩
      (isPreconnected_singleton.prod isPreconnected_univ)) (fun p hp => ?_)
      ⟨q₀, hq₀, .inr ⟨rfl, trivial⟩⟩ _ (.inl ⟨trivial, rfl⟩)
    rcases hp with ⟨-, hp⟩ | hp
    · rw [mem_singleton_iff] at hp
      exact (h.height_eq_zero_iff p).2 (hp ▸ hs.imp_right .inl)
    · exact hline q₀ hq₀ p hp
  refine ⟨fun x hx => ?_, f (q₀, 0), (h.height_eq_zero_iff _).2 (.inl rfl)⟩
  obtain ⟨⟨q, s⟩, rfl⟩ := h.range_eq.superset (show x ∈ P.side from Eq.ge hx)
  rcases (h.height_eq_zero_iff _).1 hx with h1 | h1 | h1
  · exact hlevel s (.inl h1) q
  · exact hlevel s (.inr h1) q
  · exact key ({q} ×ˢ univ) (isPreconnected_singleton.prod isPreconnected_univ) (hline q h1)
      ⟨q, h1, rfl, trivial⟩ _ ⟨rfl, trivial⟩

end Edge

end FurtherProofs.PropertyP

end
