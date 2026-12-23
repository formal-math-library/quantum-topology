/-
Bundles on the halves of a long neck are identified on the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LateTime

/-!
# Bundles on long necks

The halves of a manifold with a long neck overlap in the neck, where they are identified with parts
of one cylinder.  So bundles on the halves are identified there if they come from one bundle on the
slices.

## Main definition

* `FurtherProofs.InstantonKnot.endShift Φ Φ' g r k`: the map from one half to the other on a neck.

## Main results

* `FurtherProofs.InstantonKnot.IsStretched.isIdentification`: the identification of the bundles.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isEndTime`: the time on some of the ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T₁ : MetricFrame I₁ L (n + 1)}
  {T₂ : MetricFrame I₂ R (n + 1)} {K : Type*} {Φ : K → T₁.End J} {Φ' : K → T₂.End J}
  {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice} {a : L → M} {a' : R → M}
  {c : ∀ k, ℝ × (Φ k).Slice → M} {r : ℝ}

/-- The points of an end at the times of the sign of the end. -/
theorem MetricFrame.End.mem_source_sign_mul (e : T₁.End J) {t : ℝ} (y : e.Slice) :
    (e.sign * t, y) ∈ e.map.source ↔ 0 < t := by
  rw [e.mem_source_map, ← mul_assoc, e.sign_mul_self, one_mul]

/-- The map from the left to the right half on a neck: a shift of the time. -/
def endShift (Φ : K → T₁.End J) (Φ' : K → T₂.End J) (g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice) (r : ℝ)
    (k : K) : OpenPartialHomeomorph L R :=
  (Φ k).map.symm.trans ((translate (Φ k).Slice (-(Φ k).sign * (2 * r + 6))).trans
    (((OpenPartialHomeomorph.refl ℝ).prod (g k).toOpenPartialHomeomorph).trans (Φ' k).map))

/-- Near each point where the halves overlap, the change from one to the other is a shift. -/
theorem IsStretched.exists_eventuallyEq {j : OpenPartialHomeomorph L M}
    {j' : OpenPartialHomeomorph R M} {b : ℝ → ℝ} (h : IsStretched Φ Φ' g a a' c r j j' b)
    (hΦ : AreOpposite Φ Φ' g) {x : L} (hx : x ∈ (j.trans j'.symm).source) :
    ∃ k, x ∈ (endShift Φ Φ' g r k).source ∧ j.trans j'.symm =ᶠ[𝓝 x] endShift Φ Φ' g r k := by
  obtain ⟨k, t, ht, y, rfl⟩ := h.exists_of_mem_source x hx
  have hs {t : ℝ} (ht : t ∈ Ioo 3 (2 * r + 3)) (y : (Φ k).Slice) :
      ((Φ k).sign * t, y) ∈ (Φ k).map.source :=
    ((Φ k).mem_source_sign_mul y).2 (by linarith [ht.1])
  have he {t : ℝ} : (Φ k).sign * t + -(Φ k).sign * (2 * r + 6) =
    (Φ k).sign * (t - (2 * r + 6)) := by ring
  have hi {t : ℝ} (ht : t ∈ Ioo 3 (2 * r + 3)) (y : (Φ k).Slice) :
      endShift Φ Φ' g r k ((Φ k).map ((Φ k).sign * t, y)) =
        (Φ' k).map ((Φ k).sign * (t - (2 * r + 6)), g k y) := by
    show (Φ' k).map (((Φ k).map.symm ((Φ k).map ((Φ k).sign * t, y))).1 +
      -(Φ k).sign * (2 * r + 6), g k ((Φ k).map.symm ((Φ k).map ((Φ k).sign * t, y))).2) = _
    rw [(Φ k).map.left_inv (hs ht y), he]
  refine ⟨k, ⟨(Φ k).map.map_source (hs ht y), trivial, ⟨trivial, trivial⟩, ?_⟩, ?_⟩
  · show (((Φ k).map.symm ((Φ k).map ((Φ k).sign * t, y))).1 + -(Φ k).sign * (2 * r + 6),
      g k ((Φ k).map.symm ((Φ k).map ((Φ k).sign * t, y))).2) ∈ (Φ' k).map.source
    rw [(Φ k).map.left_inv (hs ht y), he, (Φ' k).mem_source_map, hΦ.sign_eq, neg_mul, ← mul_assoc,
      (Φ k).sign_mul_self]
    linarith [ht.2]
  · filter_upwards [(j.trans j'.symm).open_source.mem_nhds hx,
      (Φ k).map.open_target.mem_nhds ((Φ k).map.map_source (hs ht y))] with z hz hz'
    obtain ⟨l, s, hs, w, rfl⟩ := h.exists_of_mem_source z hz
    obtain rfl : k = l := by
      by_contra hlk
      exact disjoint_left.1 (hΦ.disjoint_left hlk) hz' ((Φ l).map.map_source
        (((Φ l).mem_source_sign_mul w).2 (by linarith [hs.1])))
    have h1 := (h.apply_map_left k s w ⟨by linarith [hs.1], hs.2⟩).2
    obtain ⟨h2, h3⟩ := h.apply_map_right k s w ⟨hs.1, by linarith [hs.2]⟩
    rw [hi hs]
    show j'.symm (j _) = _
    rw [h1, ← h3, j'.left_inv h2]

/-- **Bundles on the halves whose slices are identified are identified on the necks.** -/
theorem IsStretched.isIdentification {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {F₁ : MetricBundle T₁ V} {F₂ : MetricBundle T₂ V} {B : ∀ k, MetricBundle (Φ k).frame V}
    {B' : ∀ k, MetricBundle (Φ' k).frame V} {j : OpenPartialHomeomorph L M}
    {j' : OpenPartialHomeomorph R M} {b : ℝ → ℝ} (h : IsStretched Φ Φ' g a a' c r j j' b)
    (hΦ : AreOpposite Φ Φ' g)
    (hB : ∀ k, (B k).cylinder.IsIdentification F₁ (Φ k).map)
    (hB' : ∀ k, (B' k).cylinder.IsIdentification F₂ (Φ' k).map)
    (hg : ∀ k, (B k).IsIdentification (B' k) (g k).toOpenPartialHomeomorph) :
    F₁.IsIdentification F₂ (j.trans j'.symm) := by
  refine .of_forall_exists fun x hx => ?_
  obtain ⟨k, hk⟩ := h.exists_eventuallyEq hΦ hx
  exact ⟨_, (hB k).symm.trans (((B k).isIdentification_translate _).trans
    ((hg k).cylinder.trans (hB' k))), hk⟩

omit [TopologicalSpace M] in
/-- The time on some of the ends exists. -/
theorem IsEndSystem.exists_isEndTime {ι : Type*} {τ : L → ℝ} {Ψ : ι → T₁.End J}
    (h : IsEndSystem τ Ψ) (f : K → ι) : ∃ s, IsEndTime (fun k => Ψ (f k)) s :=
  ⟨lateTimeOn τ Ψ (range f),
    { toIsNeckTime := h.isNeckTime_lateTimeOn _
      apply_map := fun k _ hp => h.lateTimeOn_map (mem_range_self k) hp
      eq_neg_one := fun x hx => by
        rw [lateTimeOn, indicator_of_notMem (by simpa using hx), zero_sub] }⟩

end FurtherProofs.InstantonKnot
