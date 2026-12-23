/-
Isomorphisms of bundles over four-orbifolds with a common end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LocalAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticLines

/-!
# Isomorphisms on a common end

Two bundles over a four-orbifold have the same cylindrical end.  There an isomorphism of the bundles
is an automorphism of one slice, up to a gauge transformation of the cylinder.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.EndAt.slice_mem_automorphisms_of_eventuallyEq`: the
  slices of isomorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.EndAt.exists_eq_conj`: **isomorphisms on the end**.
* `FurtherProofs.Orbifold.QuaternionBundle.EndAt.carry_map`: connections on the end.
-/

open scoped ContDiff Quaternion Topology
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.EndAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T₁ T₂ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁}
  {F₂ : QuaternionBundle T₂} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : SliceDatum J} {ε : ℝ} {e₁ : F₁.EndAt N ε}
  {e₂ : F₂.EndAt N ε} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} {r : ℝ}

/-- On the end an isomorphism of the bundles is an automorphism of the bundle over the cylinder. -/
theorem isAutomorphismAt_comp_map {p : ℝ × N.Slice} (he : ∀ᶠ q in 𝓝 p, e₁.map q = e₂.map q)
    (h : F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b) (hp : 0 < ε * p.1) :
    N.bundle.cylinder.IsAutomorphismAt (U ∘ e₁.map) p := by
  obtain ⟨O, he, hO, hpO⟩ := eventually_nhds_iff.1 he
  have hs (q : ℝ × N.Slice) (hq : q ∈ e₁.map.source ∩ O) : e₂.map.symm (e₁.map q) = q := by
    rw [he q hq.2]
    exact e₂.map.left_inv ((e₂.mem_source_map q).2 ((e₁.mem_source_map q).1 hq.1))
  have hp' : e₁.map p ∈ e₂.map.target := by
    rw [he p hpO]
    exact e₂.map.map_source ((e₂.mem_source_map p).2 hp)
  have h1 := ((h.comp_isIdentification (F'' := N.bundle.cylinder)
    e₁.isIdentification).trans_isIdentification (F'' := N.bundle.cylinder)
      e₂.isIdentification.symm).restrOpen hO
  obtain ⟨e, V, C, c, he'⟩ := h1.exists_lift (x := p)
    ⟨⟨⟨(e₁.mem_source_map p).2 hp, trivial⟩, hp'⟩, hpO⟩
  have h2 := MetricBundle.IsCoveredLift.congr (F' := N.bundle.cylinder.toMetricBundle)
    (F := N.bundle.cylinder.toMetricBundle) (U := U ∘ e₁.map) ⟨he'.toIsLift,
      he'.isBundleMap.isCovered, fun hy hy' => (he'.apply_eq hy hy').1⟩ (g := .refl _)
      (U' := U ∘ e₁.map) fun y hy => ⟨trivial, (hs _ ((he'.proj_mem_source hy).imp_left fun h =>
        h.1.1)).symm, rfl⟩
  obtain ⟨s, hs, h3⟩ := h2.exists_ofSet (h2.toIsLift.eventuallyEq_id he'.derivMatrix_eq)
  exact ⟨h.map_mul _, s, hs, V, h3⟩

/-- **The slices of an isomorphism** of bundles with the same end are automorphisms. -/
theorem slice_mem_automorphisms_of_eventuallyEq {t : ℝ}
    (he : ∀ y, ∀ᶠ q in 𝓝 (t, y), e₁.map q = e₂.map q)
    (h : F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b) (ht : 0 < ε * t) :
    (fun y => U (e₁.map (t, y))) ∈ N.bundle.automorphisms :=
  Orbifold.QuaternionBundle.slice_mem_automorphisms (j := .refl _) (t := 0)
    (MetricBundle.isIdentification_refl _).isCovered (fun _ => trivial)
      (mem_automorphisms_iff.2 fun p => (isAutomorphismAt_comp_map (he p.2) h ht).comp_time
        (f := fun _ => t) (by fun_prop))

/-- A smooth function with positive values which is the identity from `r` on. -/
private theorem exists_contDiff_pos (hr : 0 < r) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < φ t) ∧
    ∀ t, r ≤ t → φ t = t := by
  refine ⟨fun t => r + Real.smoothTransition (t / r) * (t - r), by fun_prop, fun t => ?_,
    fun t ht => ?_⟩
  · have h1 := Real.smoothTransition.nonneg (t / r)
    have h2 := Real.smoothTransition.le_one (t / r)
    rcases le_or_gt t 0 with ht | ht
    · simp [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hr.le), hr]
    · rcases le_total r t with h3 | h3 <;> nlinarith
  · simp [Real.smoothTransition.one_of_one_le ((one_le_div hr).2 ht)]

/-- **Isomorphisms on the end** are automorphisms of the slice, up to a gauge transformation of the
cylinder. -/
theorem exists_eq_conj (hε : ε * ε = 1) (he : e₁.map = e₂.map)
    (h : F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b) (hr : 0 < r) :
    ∃ g ∈ N.bundle.cylinder.gaugeGroup, ∃ u ∈ N.bundle.automorphisms, ∀ p q, r < ε * p.1 →
      U (e₁.map p) q = g p * u p.2 q * (g p)⁻¹ := by
  obtain ⟨φ, hφ, hφ0, hφr⟩ := exists_contDiff_pos hr
  have h1 (t : ℝ) : ε * (ε * φ (ε * t)) = φ (ε * t) := by rw [← mul_assoc, hε, one_mul]
  have hV : (fun p : ℝ × N.Slice => U (e₁.map (ε * φ (ε * p.1), p.2))) ∈
      N.bundle.cylinder.automorphisms := mem_automorphisms_iff.2 fun p =>
    (isAutomorphismAt_comp_map (.of_forall fun q => by rw [he]) h (p := (ε * φ (ε * p.1), p.2)) (by
      rw [h1]; exact hφ0 _)).comp_time (f := fun t => ε * φ (ε * t)) (by fun_prop)
  obtain ⟨g, hg, hgV⟩ := exists_eq_conj_zero hV
  refine ⟨g, hg, _, slice_mem_automorphisms (j := .refl _) (t := 0)
    (MetricBundle.isIdentification_refl _).isCovered (fun _ => trivial) hV, fun p q hp => ?_⟩
  have h2 := hgV p.1 p.2 q
  rw [hφr _ hp.le, ← mul_assoc, hε, one_mul] at h2
  exact h2

omit [I.Boundaryless] in
/-- The slices of an isomorphism are in a group if the automorphism of the slice is. -/
theorem slice_mem_iff {g : ℝ × N.Slice → ℍ[ℝ]} (hg : g ∈ N.bundle.cylinder.gaugeGroup)
    {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ p q, r < ε * p.1 → U (e₁.map p) q = g p * u p.2 q * (g p)⁻¹)
    {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : N.bundle.innerAutomorphisms ≤ G) {t : ℝ}
    (ht : r < ε * t) : (fun y => U (e₁.map (t, y))) ∈ G ↔ u ∈ G := by
  obtain ⟨K, hK, hKg⟩ := N.bundle.exists_mem_innerAutomorphisms (v := fun y => g (t, y))
    ⟨hg.1.slice t, fun y => hg.2 (t, y)⟩
  have h1 : (fun y => U (e₁.map (t, y))) = K * u :=
    funext fun y => LinearIsometryEquiv.ext fun q => (hU (t, y) q ht).trans (hKg y _).symm
  rw [h1, mul_mem_cancel_left (hG hK)]

/-- **The slices of an isomorphism** are automorphisms. -/
theorem slice_mem_automorphisms (hε : ε * ε = 1) (he : e₁.map = e₂.map)
    (h : F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b) {t : ℝ} (ht : 0 < ε * t) :
    (fun y => U (e₁.map (t, y))) ∈ N.bundle.automorphisms := by
  obtain ⟨g, hg, u, hu, hU⟩ := exists_eq_conj hε he h (half_pos ht)
  exact (slice_mem_iff hg hU N.bundle.innerAutomorphisms_le (half_lt_self ht)).2 hu

/-- **Connections on the end** are carried by the automorphism of the slice, after the gauge
transformation. -/
theorem carry_map (he : e₁.map = e₂.map) (h : F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b)
    {g : ℝ × N.Slice → ℍ[ℝ]} (hg : g ∈ N.bundle.cylinder.gaugeGroup)
    {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hu : N.bundle.IsTurn N.bundle u c) (hr : 0 ≤ r)
    (hU : ∀ p q, r < ε * p.1 → U (e₁.map p) q = g p * u p.2 q * (g p)⁻¹) {A : M → FormSpace}
    (hA : F₂.IsConnection A) {p : ℝ × N.Slice} (hp : r < ε * p.1) :
    formMap 1 ((U (e₁.map p)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (e₁.map p)) + b (e₁.map p) =
      hu.cylinder.carry (N.bundle.cylinder.gaugeTransform g (A ∘ e₂.map)) p := by
  have hs : IsOpen {p : ℝ × N.Slice | r < ε * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  have h0 := ne_zero_of_mem_gaugeGroup hg
  have hp' {p : ℝ × N.Slice} (hp : r < ε * p.1) : p ∈ e₁.map.source :=
    (e₁.mem_source_map p).2 (hr.trans_lt hp)
  have hp₂ {p : ℝ × N.Slice} (hp : r < ε * p.1) : p ∈ e₂.map.source := he ▸ hp' hp
  obtain ⟨K, -, hK⟩ := N.bundle.cylinder.exists_mem_innerAutomorphisms hg
  have hK' (x : ℝ × N.Slice) (q : ℍ[ℝ]) : (K x).symm q = (g x)⁻¹ * q * g x :=
    (K x).symm_apply_eq.2 (by simp [hK, mul_assoc, h0])
  have h1 := (hu.cylinder.isBundleMap.trans (isBundleMap_of_mem_gaugeGroup hg hK')).restrOpen hs
  have h2 := ((h.comp_isIdentification (F'' := N.bundle.cylinder)
    e₁.isIdentification).trans_isIdentification (F'' := N.bundle.cylinder)
      e₂.isIdentification.symm).restrOpen hs
  have h3 := (h2.of_eqOnSource (i := ((OpenPartialHomeomorph.refl (ℝ × N.Slice)).trans
    (.refl _)).restrOpen _ hs) ⟨?_, fun x hx => ?_⟩).formMap_add_eq h1 (fun y hy _ =>
      LinearIsometryEquiv.ext fun q => ?_) (A := A ∘ e₂.map) (x := p) ⟨⟨trivial, trivial⟩, hp⟩
        ((e₂.isIdentification.forms.isSmoothAt_comp_iff (hp₂ hp)).2 (hA.1.isSmoothAt _))
  · refine Eq.trans ?_ (h3.trans (PiLp.ext fun i => ?_))
    · show _ = formMap 1 _ (A (e₂.map p)) + _
      rw [← he]
      rfl
    · rw [hu.cylinder.carry_apply]
      simp only [PiLp.add_apply, formMap_one_apply, mul_one, gaugeTransform_apply]
      show (u p.2).symm ((K p).symm (A (e₂.map p) i)) + (InstantonKnot.headForm 3 ℍ[ℝ] (c p.2) i +
        (u p.2).symm ((g p)⁻¹ * 0 * g p + (g p)⁻¹ * N.bundle.cylinder.deriv i g p)) =
          (u p.2).symm ((g p)⁻¹ * A (e₂.map p) i * g p + _) + _
      rw [hK', mul_zero, zero_mul, zero_add, map_add (u p.2).symm, add_assoc,
        add_comm (InstantonKnot.headForm 3 ℍ[ℝ] (c p.2) i)]
  · ext x
    refine ⟨fun hx => ⟨⟨⟨hp' hx.2, trivial⟩, ?_⟩, hx.2⟩, fun hx => ⟨⟨trivial, trivial⟩, hx.2⟩⟩
    exact he ▸ e₁.map.map_source (hp' hx.2)
  · show x = e₂.map.symm (e₁.map x)
    rw [he, e₂.map.left_inv (hp₂ hx.2)]
  · exact (hU y q hy.2).trans (hK y _).symm

end FurtherProofs.Orbifold.QuaternionBundle.EndAt
