/-
Necks about tubes in orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Ring
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks

/-!
# Necks about tubes

In polar coordinates a ring about the middle of a tube is a neck over the product of the closed
two-orbifold and the circle.  The radius may grow or shrink with the time.

## Main definition

* `FurtherProofs.Orbifold.Join.polar o k`: polar coordinates.

## Main results

* `FurtherProofs.Orbifold.Join.IsRing.exists_neck`: necks.
* `FurtherProofs.Orbifold.Join.IsRing.isCut`: an orbifold is cut along the boundary of a tube.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Function Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (IsCut)
open SliceType

variable {S : Type*}

/-- Polar coordinates of the plane, in which the radius grows with the time for `true` and shrinks
for `false`. -/
def polar {X : Type*} (o : Bool) (k : X → S × Circle) (p : ℝ × X) : ℝ × ℝ × S :=
  planeMap (fun w => bif o then w else -w⁻¹) (ring k p)

section

variable {X : Type*} {o : Bool} {k : X → S × Circle} {p : ℝ × X}

theorem polar_true : polar true k p = ring k p := rfl

theorem norm_toPlane_polar :
    ‖toPlane (polar o k p)‖ = exp (2 * π * (bif o then p.1 else -p.1)) := by
  cases o
  · show ‖-(toPlane (ring k p))⁻¹‖ = exp (2 * π * -p.1)
    rw [norm_neg, norm_inv, norm_toPlane_ring, mul_neg, exp_neg]
  · exact norm_toPlane_ring

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace S]
  [OrbifoldSpace J S] {T : MetricFrame J S 2} {𝒮 : Type*} [SliceType 𝒮] {η : Type} {K : η → 𝒮}
  {G : QuaternionBundle T} {k : ∀ j, (datum (K j)).Slice → S × Circle}
  {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F₀ : QuaternionBundle T₀}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ × S) M}

namespace IsRing

variable (h : IsRing K G k n)
include h

theorem polar_injective (o : Bool) :
    Injective fun p : Σ j, ℝ × (datum (K j)).Slice => polar o (k p.1) p.2 := fun p q h1 => by
  refine h.injective_ring (?_ : ring (k p.1) p.2 = ring (k q.1) q.2)
  have h2 : toPlane (ring (k p.1) p.2) = toPlane (ring (k q.1) q.2) := by
    have h3 := congrArg toPlane h1
    cases o
    · exact inv_injective (neg_injective h3)
    · exact h3
  exact Prod.ext (congrArg Complex.im h2) (Prod.ext (congrArg Complex.re h2)
    (congrArg (fun p => p.2.2) h1))

theorem exists_polar_eq (o : Bool) {q : ℝ × ℝ × S} (hq : toPlane q ≠ 0) :
    ∃ j p, polar o (k j) p = q := by
  cases o
  · obtain ⟨j, p, hp⟩ := h.exists_ring_eq (q := planeMap (fun w => -w⁻¹) q)
      (neg_ne_zero.2 (inv_ne_zero hq))
    refine ⟨j, p, ?_⟩
    have h1 : -(toPlane (ring (k j) p))⁻¹ = toPlane q := by
      rw [hp, toPlane_planeMap, inv_neg, inv_inv, neg_neg]
    exact Prod.ext (congrArg Complex.im h1) (Prod.ext (congrArg Complex.re h1)
      (congrArg (fun p => p.2.2) hp))
  · exact h.exists_ring_eq hq

theorem isCoveredAt_polar (o : Bool) (j : η) (p : ℝ × (datum (K j)).Slice) :
    (datum (K j)).bundle.cylinder.IsCoveredAt G.cylinder.cylinder.toMetricBundle (polar o (k j))
      (fun p => n j p.2) p := by
  refine MetricBundle.AgreesAt.comp_isCoveredAt (a := ring (k j)) (w := p) ?_
    (h.isCoveredAt_ring j p)
  have h0 : toPlane (ring (k j) p) ≠ 0 := toPlane_ring_ne_zero
  cases o
  · refine G.toMetricBundle.agreesAt_planeMap_of_analyticAt (f := fun w => -w⁻¹)
      (analyticAt_inv h0).neg ?_
    have h1 : HasDerivAt (fun w : ℂ => -w⁻¹) _ (toPlane (ring (k j) p)) := (hasDerivAt_inv h0).neg
    rw [h1.deriv, neg_neg]
    exact inv_ne_zero (pow_ne_zero 2 h0)
  · refine G.toMetricBundle.agreesAt_planeMap_of_analyticAt (f := id) analyticAt_id ?_
    rw [deriv_id]
    exact one_ne_zero

/-- **Necks** about tubes. -/
theorem exists_neck [∀ j, Nonempty (datum (K j)).Slice] (o : Bool)
    (hΦ : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle Φ)
    (hs : {p | toPlane p ≠ 0} ⊆ Φ.source) :
    ∃ c : ∀ j, OpenPartialHomeomorph (ℝ × (datum (K j)).Slice) M,
      (∀ j p, c j p = Φ (polar o (k j) p)) ∧ (∀ j, (c j).source = Ioo (-1) 1 ×ˢ univ) ∧
      (∀ j, IsMark F₀ (K j) (c j) fun p => n j p.2) ∧
      Pairwise (onFun Disjoint fun j => (c j).target) := by
  have h0 (j) (p : ℝ × (datum (K j)).Slice) : polar o (k j) p ∈ Φ.source :=
    hs (norm_pos_iff.1 ((exp_pos _).trans_eq norm_toPlane_polar.symm))
  have hi {j j'} {p : ℝ × (datum (K j)).Slice} {p' : ℝ × (datum (K j')).Slice}
      (h1 : Φ (polar o (k j) p) = Φ (polar o (k j') p')) :
      (⟨j, p⟩ : Σ j, ℝ × (datum (K j)).Slice) = ⟨j', p'⟩ :=
    h.polar_injective o (Φ.injOn (h0 j p) (h0 j' p') h1)
  choose c hc hc' hcp hcm using fun j => MetricBundle.exists_isCovered_of_isCoveredAt
    (S := Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (datum (K j)).Slice)) (f := fun p => Φ (polar o (k j) p))
    (isOpen_Ioo.prod isOpen_univ) (fun p _ p' _ h1 => eq_of_heq (Sigma.mk.inj_iff.1 (hi h1)).2)
    fun p _ => MetricBundle.AgreesAt.comp_isCoveredAt (a := polar o (k j)) (w := p)
      (hΦ.agreesAt (h0 j p)) (h.isCoveredAt_polar o j p)
  refine ⟨c, hc', hc, fun j => ⟨hcp j, fun p => h.map_mul j p.2, hcm j⟩,
    fun j j' hj => disjoint_left.2 fun z hz hz' => hj ?_⟩
  obtain ⟨p, -, rfl⟩ := (c j).image_source_eq_target.ge hz
  obtain ⟨p', -, h1⟩ := (c j').image_source_eq_target.ge hz'
  rw [hc', hc'] at h1
  exact congrArg Sigma.fst (hi h1).symm

omit [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] in
/-- **An orbifold is cut along the boundary of a tube** into its inside and its outside. -/
theorem isCut [T2Space M] [CompactSpace S] (o : Bool) (hs : Φ.source = univ)
    {c : ∀ j, OpenPartialHomeomorph (ℝ × (datum (K j)).Slice) M}
    (hc : ∀ j p, c j p = Φ (polar o (k j) p)) (hc' : ∀ j, (c j).source = Ioo (-1) 1 ×ˢ univ)
    {η' : Type} [IsEmpty η'] {K' : η' → Type} [∀ k, TopologicalSpace (K' k)]
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × K' k) M) :
    IsCut c c' (bif o then Φ '' {p | ‖toPlane p‖ < 1} else (Φ '' {p | ‖toPlane p‖ ≤ 1})ᶜ)
      (bif o then (Φ '' {p | ‖toPlane p‖ ≤ 1})ᶜ else Φ '' {p | ‖toPlane p‖ < 1}) := by
  have hi {p p' : ℝ × ℝ × S} (h1 : Φ p = Φ p') : p = p' :=
    Φ.injOn (hs.ge (mem_univ p)) (hs.ge (mem_univ p')) h1
  have hA : IsOpen (Φ '' {p | ‖toPlane p‖ < 1}) := Φ.isOpen_image_of_subset_source
    (isOpen_lt continuous_toPlane.norm continuous_const) (hs.ge.trans' (subset_univ _))
  have hB : IsOpen (Φ '' {p | ‖toPlane p‖ ≤ 1})ᶜ := by
    have h1 : {p : ℝ × ℝ × S | ‖toPlane p‖ ≤ 1} = toPlane ⁻¹' Metric.closedBall 0 1 := by
      ext p
      simp
    rw [h1]
    exact ((isCompact_preimage_toPlane (isCompact_closedBall 0 1)).image_of_continuousOn
      (Φ.continuousOn.mono (hs.ge.trans' (subset_univ _)))).isClosed.isOpen_compl
  have hAB : Disjoint (Φ '' {p | ‖toPlane p‖ < 1}) (Φ '' {p | ‖toPlane p‖ ≤ 1})ᶜ :=
    disjoint_compl_right_iff_subset.2 (image_mono fun p (hp : ‖toPlane p‖ < 1) => hp.le)
  have hcompl : (Φ '' {p | ‖toPlane p‖ < 1} ∪ (Φ '' {p | ‖toPlane p‖ ≤ 1})ᶜ)ᶜ =
      (⋃ j, range fun x => c j (0, x)) ∪ ⋃ k, range fun x => c' k (0, x) := by
    rw [iUnion_of_empty (ι := η'), union_empty]
    ext z
    rw [mem_compl_iff, mem_union, mem_compl_iff, not_or, not_not]
    constructor
    · rintro ⟨h1, p, hp, rfl⟩
      have h2 : ‖toPlane p‖ = 1 := le_antisymm hp (not_lt.1 fun h2 => h1 ⟨p, h2, rfl⟩)
      obtain ⟨j, ⟨t, x⟩, rfl⟩ := h.exists_polar_eq o (norm_pos_iff.1 (h2.symm ▸ one_pos))
      rw [norm_toPlane_polar, exp_eq_one_iff] at h2
      obtain rfl : t = 0 := by
        cases o <;> simpa [pi_ne_zero] using h2
      exact mem_iUnion.2 ⟨j, x, hc j _⟩
    · intro h1
      obtain ⟨j, x, rfl⟩ := mem_iUnion.1 h1
      have h2 : ‖toPlane (polar o (k j) (0, x))‖ = 1 := by
        rw [norm_toPlane_polar]
        cases o <;> simp
      refine ⟨?_, _, h2.le, (hc j _).symm⟩
      rintro ⟨p, hp, h3⟩
      obtain rfl := hi (h3.trans (hc j _))
      exact h2.not_lt hp
  have hlt {j t x} (ht : (bif o then t else -t) < 0) : c j (t, x) ∈ Φ '' {p | ‖toPlane p‖ < 1} :=
    ⟨_, by
      show ‖_‖ < 1
      rw [norm_toPlane_polar, exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg two_pi_pos ht, (hc j _).symm⟩
  have hgt {j t x} (ht : 0 < bif o then t else -t) :
      c j (t, x) ∈ (Φ '' {p | ‖toPlane p‖ ≤ 1})ᶜ := by
    rintro ⟨p, hp, h3⟩
    obtain rfl := hi (h3.trans (hc j _))
    refine (show 1 < ‖_‖ from ?_).not_ge hp
    rw [norm_toPlane_polar, one_lt_exp_iff]
    exact mul_pos two_pi_pos ht
  cases o
  · exact ⟨hB, hA, hAB.symm, by rwa [union_comm] at hcompl, hc', isEmptyElim,
      fun j t x _ ht => hgt (neg_pos.2 ht), fun j t x ht _ => hlt (neg_neg_of_pos ht), isEmptyElim,
      isEmptyElim⟩
  · exact ⟨hA, hB, hAB, hcompl, hc', isEmptyElim, fun j t x _ ht => hlt ht,
      fun j t x ht _ => hgt ht, isEmptyElim, isEmptyElim⟩

end IsRing

end FurtherProofs.Orbifold.Join
