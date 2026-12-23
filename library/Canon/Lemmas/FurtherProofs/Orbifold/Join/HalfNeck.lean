/-
Necks on one side of the unit circle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Polar

/-!
# Necks on one side of the unit circle

A four-orbifold is cut along the boundary of a compact part of a tube.  The necks here lie on one
side of the unit circle, so that a tube has room for one on each side.

## Main definition

* `FurtherProofs.Orbifold.Join.halfPolar o k`: polar coordinates on one side of the unit circle.

## Main results

* `FurtherProofs.Orbifold.Join.isCut_of_level`: the cut.
* `FurtherProofs.Orbifold.Join.IsRing.exists_halfNeck`: the necks.
-/

open scoped Manifold Quaternion
open Set Function Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (IsCut)
open SliceType

/-- **A space is cut along the boundary of a compact part**, which is given by a function. -/
theorem isCut_of_level {P M : Type*} [TopologicalSpace P] [TopologicalSpace M] [T2Space M]
    {Φ : OpenPartialHomeomorph P M} {g : P → ℝ} (hg : Continuous g) (hc : IsCompact {p | g p ≤ 0})
    (hs : {p | g p ≤ 0} ⊆ Φ.source) {η η' : Type*} [IsEmpty η'] {K : η → Type*} {K' : η' → Type*}
    [∀ k, TopologicalSpace (K k)] [∀ k, TopologicalSpace (K' k)]
    {c : ∀ k, OpenPartialHomeomorph (ℝ × K k) M} (hcs : ∀ k, (c k).source = Ioo (-1) 1 ×ˢ univ)
    {f : ∀ k, ℝ × K k → P} (hf : ∀ k p, c k p = Φ (f k p)) (hfs : ∀ k p, f k p ∈ Φ.source)
    (hneg : ∀ k t x, t < 0 → 0 < g (f k (t, x)))
    (hpos : ∀ k t x, 0 < t → t < 1 → g (f k (t, x)) < 0)
    (h0 : ∀ p, g p = 0 ↔ ∃ k x, f k (0, x) = p) (c' : ∀ k, OpenPartialHomeomorph (ℝ × K' k) M) :
    IsCut c c' (Φ '' {p | g p ≤ 0})ᶜ (Φ '' {p | g p < 0}) := by
  have hi {k p p'} (hp : p' ∈ Φ.source) (h : Φ p' = Φ (f k p)) : p' = f k p :=
    Φ.injOn hp (hfs k p) h
  have hlt : {p | g p < 0} ⊆ Φ.source := fun p (hp : g p < 0) => hs hp.le
  refine ⟨(hc.image_of_continuousOn (Φ.continuousOn.mono hs)).isClosed.isOpen_compl,
    Φ.isOpen_image_of_subset_source (isOpen_lt hg continuous_const) hlt,
    disjoint_compl_left_iff_subset.2 (image_mono fun p (hp : g p < 0) => hp.le), ?_, hcs,
    isEmptyElim, fun k t x _ ht h => ?_, fun k t x ht ht' => ⟨_, hpos k t x ht ht', (hf k _).symm⟩,
    isEmptyElim, isEmptyElim⟩
  · rw [iUnion_of_empty (ι := η'), union_empty, compl_union, compl_compl]
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      obtain ⟨k, x, rfl⟩ := (h0 p).1 (le_antisymm hp (not_lt.1 fun h1 => h ⟨p, h1, rfl⟩))
      exact mem_iUnion.2 ⟨k, x, hf k _⟩
    · intro h
      obtain ⟨k, x, rfl⟩ := mem_iUnion.1 h
      have h1 := (h0 _).2 ⟨k, x, rfl⟩
      refine ⟨⟨_, h1.le, (hf k _).symm⟩, ?_⟩
      rintro ⟨p, hp, h2⟩
      obtain rfl := hi (hlt hp) (h2.trans (hf k _))
      exact h1.not_lt hp
  · obtain ⟨p, hp, h1⟩ := h
    obtain rfl := hi (hs hp) (h1.trans (hf k _))
    exact (hneg k t x ht).not_ge hp

/-- The first half of the times between `-1` and `1`. -/
private def halfTime : OpenPartialHomeomorph ℝ ℝ where
  toFun t := (t - 1) / 2
  invFun s := 2 * s + 1
  source := Ioo (-1) 1
  target := Ioo (-1) 0
  map_source' t ht := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  map_target' s hs := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  left_inv' t _ := by ring
  right_inv' s _ := by ring
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

variable {S : Type*}

/-- Polar coordinates of the plane, in which the circle about the origin runs to the unit circle
until the time one, from the inside for `true` and from the outside for `false`. -/
def halfPolar {X : Type*} (o : Bool) (k : X → S × Circle) (p : ℝ × X) : ℝ × ℝ × S :=
  polar o k ((p.1 - 1) / 2, p.2)

theorem norm_toPlane_halfPolar {X : Type*} {o : Bool} {k : X → S × Circle} {p : ℝ × X} :
    ‖toPlane (halfPolar o k p)‖ = exp (π * (bif o then p.1 - 1 else 1 - p.1)) := by
  refine norm_toPlane_polar.trans (congrArg exp ?_)
  cases o
  · show 2 * π * -((p.1 - 1) / 2) = π * (1 - p.1)
    ring
  · show 2 * π * ((p.1 - 1) / 2) = π * (p.1 - 1)
    ring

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

theorem halfPolar_injective (o : Bool) :
    Injective fun p : Σ j, ℝ × (datum (K j)).Slice => halfPolar o (k p.1) p.2 := by
  rintro ⟨j, t, x⟩ ⟨j', t', x'⟩ h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (h.polar_injective o h1)
  obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 (eq_of_heq h2)
  obtain rfl : t = t' := by linarith [show (t - 1) / 2 = (t' - 1) / 2 from h3]
  rfl

theorem exists_halfPolar_eq (o : Bool) {q : ℝ × ℝ × S} (hq : toPlane q ≠ 0) :
    ∃ j p, halfPolar o (k j) p = q := by
  obtain ⟨j, p, hp⟩ := h.exists_polar_eq o hq
  refine ⟨j, (2 * p.1 + 1, p.2), ?_⟩
  rwa [halfPolar, show (2 * p.1 + 1 - 1) / 2 = p.1 by ring]

/-- **Necks on one side of the unit circle.** -/
theorem exists_halfNeck [∀ j, Nonempty (datum (K j)).Slice] (o : Bool)
    (hΦ : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle Φ)
    (hs : {p | toPlane p ≠ 0} ⊆ Φ.source) :
    ∃ c : ∀ j, OpenPartialHomeomorph (ℝ × (datum (K j)).Slice) M,
      (∀ j p, c j p = Φ (halfPolar o (k j) p)) ∧ (∀ j, (c j).source = Ioo (-1) 1 ×ˢ univ) ∧
        ∀ j, IsMark F₀ (K j) (c j) fun p => n j p.2 := by
  obtain ⟨c, hc, hcs, hcm, -⟩ := h.exists_neck o hΦ hs
  have h1 (j) : (datum (K j)).bundle.cylinder.AgreesAlong
      (datum (K j)).bundle.cylinder.toMetricBundle (halfTime.prod (.refl (datum (K j)).Slice)) := by
    refine (MetricBundle.AgreesAlong.refl (datum (K j)).bundle.toMetricBundle).prod
      ((contDiff_id.sub contDiff_const).div_const 2).contDiffOn
      ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn fun t _ => ?_
    have h2 : HasDerivAt halfTime (1 / 2) t := ((hasDerivAt_id t).sub_const 1).div_const 2
    rw [h2.deriv]
    positivity
  refine ⟨fun j => (halfTime.prod (.refl _)).trans (c j), fun j p => hc j _, fun j => ?_, fun j =>
    ⟨(h1 j).isPositive.trans (hcm j).isPositive, fun p => h.map_mul j p.2,
      (h1 j).isCovered.trans (hcm j).isCovered⟩⟩
  refine inter_eq_left.2 fun p hp => (hcs j).ge ⟨?_, trivial⟩
  have h2 := halfTime.map_source hp.1
  exact ⟨h2.1, h2.2.trans one_pos⟩

end IsRing

end FurtherProofs.Orbifold.Join
