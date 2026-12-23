/-
Isomorphisms of bundles over an orbifold with ends which do not change with the time far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegluedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ExtendGauge

/-!
# Isomorphisms which do not change with the time

Two bundles over an orbifold with cylindrical ends are isomorphic, and at late times the isomorphism
is a gauge transformation of a third bundle.  Then it may be replaced by one which is that of the
slices far out.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.exists_static`: gauge transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.AreIsomorphicAlong.exists_static`: isomorphisms.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]
  {T T₁ T₂ : MetricFrame I M 4} {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁}
  {F₂ : QuaternionBundle T₂} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {r : ℝ}

/-- **Sections which are gauge transformations far out** are those of the slices there, up to a
gauge transformation of a bundle which is the same far out. -/
theorem QuaternionBundle.IsRelative.exists_static (hr : 0 < r)
    (h₂ : F₂.IsRelative F {x | r ≤ W.time x}) {g : M → ℍ[ℝ]}
    (hg : ∀ᶠ x in 𝓝ˢ {x | r ≤ W.time x}, F.IsSmoothAt g x ∧ ‖g x‖ = 1) :
    ∃ v ∈ F₂.gaugeGroup, ∃ u : ∀ k, (N k).Slice → ℍ[ℝ],
      (∀ᶠ x in 𝓝ˢ {x | r ≤ W.time x}, F.IsSmoothAt (g * v) x ∧ ‖(g * v) x‖ = 1) ∧
        (∀ k, u k ∈ (N k).bundle.gaugeGroup) ∧ ∀ k (p : ℝ × (N k).Slice), r + 2 ≤ ε k * p.1 →
          (g * v) ((W.endAt k).map p) = u k p.2 := by
  have hτ := W.isEndSystem.contMDiff.continuous
  obtain ⟨O, hO, hrO, hgO⟩ := eventually_nhdsSet_iff_exists.1 hg
  replace hgO {x : M} (hx : x ∈ O) := hgO x hx
  have h0 {x : M} (hx : x ∈ O) : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hgO hx).2])
  obtain ⟨u, hu, hug, hu'⟩ := exists_section_held (W.late hr.le).isEndSystem (c := fun _ => 2)
    (fun _ => le_rfl) (K := {x | W.time x ≤ r}) (fun x hx => sub_nonpos.2 hx) (w := g)
    fun x hx _ => hgO (hrO (show r ≤ W.time x from le_of_not_ge hx))
  replace hug {x : M} (hx : W.time x < r + 1) : u x = g x := hug x (sub_lt_iff_lt_add'.2 hx)
  have hlt {x : M} (hx : W.time x < r + 1) : ∀ᶠ y in 𝓝 x, W.time y < r + 1 :=
    (isOpen_lt hτ continuous_const).mem_nhds hx
  have huO {x : M} (hx : x ∈ O) : F.IsSmoothAt u x ∧ ‖u x‖ = 1 := by
    rcases lt_or_ge (W.time x) (r + 1) with h1 | h1
    · exact ⟨(hgO hx).1.congr_of_eventuallyEq ((hlt h1).mono fun _ => hug), hug h1 ▸ (hgO hx).2⟩
    · exact hu x (not_le.2 ((lt_add_one r).trans_le h1))
  classical
  let v (x : M) : ℍ[ℝ] := if W.time x < r + 1 then 1 else (g x)⁻¹ * u x
  have hv {x : M} (hx : x ∈ O) : v x = (g x)⁻¹ * u x := by
    by_cases h1 : W.time x < r + 1
    · simp only [v, if_pos h1, hug h1, inv_mul_cancel₀ (h0 hx)]
    · simp only [v, if_neg h1]
  have hgv {x : M} (hx : x ∈ O) : (g * v) x = u x := by
    rw [Pi.mul_apply, hv hx, mul_inv_cancel_left₀ (h0 hx)]
  have hv' (x : M) : F₂.IsSmoothAt v x ∧ ‖v x‖ = 1 := by
    rcases lt_or_ge (W.time x) (r + 1) with h1 | h1
    · exact ⟨(isSmooth_one.isSmoothAt x).congr_of_eventuallyEq
        ((hlt h1).mono fun _ hy => if_pos hy), by simp [v, h1]⟩
    · have h2 : r ≤ W.time x := (lt_add_one r).le.trans h1
      obtain ⟨K, hK, -, hKC, e⟩ := h₂.exists_isIdentification
      refine ⟨(e.isSmoothAt_comp_iff (f := v) fun h => disjoint_left.1 hKC h h2).2
        ((isSmoothAt_mul (isSmoothAt_inv (hgO (hrO h2)).1 (h0 (hrO h2)))
          (huO (hrO h2)).1).congr_of_eventuallyEq ?_),
            by simp [hv (hrO h2), (huO (hrO h2)).2, (hgO (hrO h2)).2]⟩
      filter_upwards [hO.mem_nhds (hrO h2)] with y hy using hv hy
  refine ⟨v, ⟨MetricBundle.isSmooth_iff.2 fun x => (hv' x).1, fun x => (hv' x).2⟩,
    fun k y => g (((W.late hr.le).endAt k).map (ε k * 2, y)), ?_, fun k => (hu' k).1,
      fun k p hp => ?_⟩
  · filter_upwards [hO.mem_nhdsSet.2 hrO] with x hx
    refine ⟨(huO hx).1.congr_of_eventuallyEq ?_, by rw [hgv hx, (huO hx).2]⟩
    filter_upwards [hO.mem_nhds hx] with y hy using hgv hy
  · have h2 : ((W.late hr.le).endAt k).map (p.1 - ε k * r, p.2) = (W.endAt k).map p := by
      rw [W.late_map hr.le, sub_add_cancel]
    have h3 : r ≤ W.time ((W.endAt k).map p) := by
      rw [W.time_map k (by linarith)]
      linarith
    refine (hgv (hrO h3)).trans ((congrArg u h2).symm.trans ((hu' k).2 (p.1 - ε k * r) p.2 ?_))
    show 2 ≤ ε k * (p.1 - ε k * r)
    rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
    linarith

/-- **Isomorphisms which are gauge transformations far out** may be those of the slices there. -/
theorem QuaternionBundle.AreIsomorphicAlong.exists_static (hr : 0 < r)
    (h : F.AreIsomorphicAlong {x | r ≤ W.time x} F₁ F₂)
    (h₂ : F₂.IsRelative F {x | r ≤ W.time x}) :
    ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace) (g : M → ℍ[ℝ])
      (u : ∀ k, (N k).Slice → ℍ[ℝ]), F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b ∧
        (∀ᶠ x in 𝓝ˢ {x | r ≤ W.time x}, (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧
          ∀ q, U x q = (g x)⁻¹ * q * g x) ∧
        (∀ k, u k ∈ (N k).bundle.gaugeGroup) ∧ ∀ k (p : ℝ × (N k).Slice), r + 2 ≤ ε k * p.1 →
          g ((W.endAt k).map p) = u k p.2 := by
  obtain ⟨U, b, g, hU, hg⟩ := h
  obtain ⟨v, hv, u, hgv, hu⟩ := h₂.exists_static hr (hg.mono fun _ h => h.1)
  obtain ⟨V, c, hV, hVv⟩ := exists_isBundleMap_conj (F := F₂) isOpen_univ fun x _ =>
    ⟨hv.1.isSmoothAt x, hv.2 x⟩
  have h1 := hU.trans hV
  rw [OpenPartialHomeomorph.ofSet_univ_eq_refl, OpenPartialHomeomorph.refl_trans] at h1
  refine ⟨_, _, g * v, u, by simpa using h1, ?_, hu⟩
  filter_upwards [hg, hgv] with x h2 h3
  refine ⟨h3, fun q => ?_⟩
  show V x (U x q) = _
  rw [hVv _ trivial, h2.2]
  simp [mul_assoc]

end FurtherProofs.Orbifold
