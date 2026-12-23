/-
Radial deformations of a punctured normed space.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Gauge

/-!
# Radial deformations of a punctured normed space

Let `a` be a point of a real normed space `E`.  Moving the points of `E ∖ {a}` along the rays from
`a` shows that some subsets of `E ∖ {a}` are homotopy equivalent to it by the inclusion:

* the complement of a bounded set that contains `a` and is star-shaped about `a`;
* the frontier of a bounded convex set with `a` in its interior.

A map between contractible spaces, such as the inclusion of a convex set in `E`, is a homotopy
equivalence as well.

## Main results

* `Published2.RadialHomotopy.exists_homotopyEquiv`: the general form.
* `Published2.RadialHomotopy.exists_homotopyEquiv_compl`: the complement of a star-shaped set.
* `Published2.RadialHomotopy.exists_homotopyEquiv_frontier`: the frontier of a convex set.
* `Published2.RadialHomotopy.exists_homotopyEquiv_of_contractibleSpace`: maps between contractible
  spaces.
-/

open Set Topology

namespace Published2.RadialHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}

/-- Let `c` be a positive continuous function on `E ∖ {a}` such that stretching by the factor `c`
from the centre `a` carries `E ∖ {a}` into a subset `B`, and such that the points of `B` stay in
`B` while they are stretched.  Then the inclusion of `B` in `E ∖ {a}` is a homotopy equivalence. -/
theorem exists_homotopyEquiv {B : Set E} (hB : B ⊆ {a}ᶜ) (c : E → ℝ) (hc : ContinuousOn c {a}ᶜ)
    (hpos : ∀ p, p ≠ a → 0 < c p) (hmem : ∀ p, p ≠ a → a + c p • (p - a) ∈ B)
    (hstay : ∀ p ∈ B, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + (1 + t * (c p - 1)) • (p - a) ∈ B) :
    ∃ e : ContinuousMap.HomotopyEquiv B ↥({a}ᶜ : Set E), ∀ p, (e p : E) = p := by
  have hcc : Continuous fun p : ↥({a}ᶜ : Set E) => c p := continuousOn_iff_continuous_domRestrict.1 hc
  have hne : ∀ p : E, p ≠ a → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      a + (1 + t * (c p - 1)) • (p - a) ∈ ({a}ᶜ : Set E) := by
    intro p hp t ht0 ht1 h
    have h0 : (1 + t * (c p - 1)) • (p - a) = 0 := by simpa using h
    rcases smul_eq_zero.1 h0 with h1 | h1
    · have h2 := hpos p hp
      nlinarith [mul_nonneg ht0 h2.le]
    · exact hp (sub_eq_zero.1 h1)
  let incl : C(B, ↥({a}ᶜ : Set E)) := ⟨Set.inclusion hB, continuous_inclusion hB⟩
  let f : C(↥({a}ᶜ : Set E), B) :=
    ⟨fun p => ⟨a + c p • ((p : E) - a), hmem p p.2⟩,
      (continuous_const.add (hcc.smul (continuous_subtype_val.sub continuous_const))).subtype_mk _⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id ↥({a}ᶜ : Set E)) (incl.comp f) :=
    { toFun := fun x => ⟨a + (1 + (x.1 : ℝ) * (c x.2 - 1)) • ((x.2 : E) - a),
        hne x.2 x.2.2 _ x.1.2.1 x.1.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_ ?_)) _
        · exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
            ((hcc.comp continuous_snd).sub continuous_const))
        · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const
      map_zero_left := fun p => Subtype.ext (by simp)
      map_one_left := fun p => Subtype.ext (by simp [incl, f]) }
  let H₂ : ContinuousMap.Homotopy (ContinuousMap.id B) (f.comp incl) :=
    { toFun := fun x => ⟨a + (1 + (x.1 : ℝ) * (c x.2 - 1)) • ((x.2 : E) - a),
        hstay x.2 x.2.2 _ x.1.2.1 x.1.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_ ?_)) _
        · exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
            ((hcc.comp (incl.continuous.comp continuous_snd)).sub continuous_const))
        · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const
      map_zero_left := fun p => Subtype.ext (by simp)
      map_one_left := fun p => Subtype.ext (by simp [incl, f]) }
  exact ⟨{ toFun := incl, invFun := f, left_inv := ⟨H₂.symm⟩, right_inv := ⟨H₁.symm⟩ },
    fun p => rfl⟩

/-- The complement of a bounded set that contains the point `a` and is star-shaped about `a` is
homotopy equivalent to the complement of `a`, by the inclusion. -/
theorem exists_homotopyEquiv_compl {K : Set E} (haK : a ∈ K) (hK : StarConvex ℝ a K)
    (hKb : Bornology.IsBounded K) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥Kᶜ ↥({a}ᶜ : Set E), ∀ p, (e p : E) = p := by
  obtain ⟨ρ, hρ⟩ := hKb.subset_ball a
  have hρ0 : 0 < ρ := by
    have h := hρ haK
    rwa [Metric.mem_ball, dist_self] at h
  have hpush : ∀ p : E, p ∉ K → ∀ c : ℝ, 1 ≤ c → a + c • (p - a) ∉ K := by
    intro p hp c hc hmem
    have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
    refine hp ?_
    have h := hK hmem (a := 1 - c⁻¹) (b := c⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ hc))
      (inv_nonneg.2 hc0.le) (by ring)
    have h2 : (1 - c⁻¹) • a + c⁻¹ • (a + c • (p - a)) = p := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul, sub_smul, one_smul]
      abel
    rwa [h2] at h
  refine exists_homotopyEquiv (fun p hp h => hp (h ▸ haK)) (fun p => max 1 (ρ / ‖p - a‖)) ?_ ?_ ?_ ?_
  · exact continuousOn_const.sup (continuousOn_const.div
      (continuousOn_id.sub continuousOn_const).norm fun p hp => norm_ne_zero_iff.2 (sub_ne_zero.2 hp))
  · exact fun p _ => lt_of_lt_of_le one_pos (le_max_left _ _)
  · intro p hp h
    have hne : 0 < ‖p - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    have h1 := hρ h
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h1
    have h2 : ρ ≤ max 1 (ρ / ‖p - a‖) * ‖p - a‖ :=
      calc ρ = ρ / ‖p - a‖ * ‖p - a‖ := by rw [div_mul_cancel₀ _ hne.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    linarith
  · intro p hp t ht0 _
    refine hpush p hp _ ?_
    have := le_max_left 1 (ρ / ‖p - a‖)
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 this)]

/-- The frontier of a bounded convex set with the point `a` in its interior is homotopy equivalent
to the complement of `a`, by the inclusion. -/
theorem exists_homotopyEquiv_frontier {D : Set E} (hD : Convex ℝ D) (hDb : Bornology.IsBounded D)
    (ha : a ∈ interior D) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(frontier D) ↥({a}ᶜ : Set E), ∀ p, (e p : E) = p := by
  set S : Set E := Homeomorph.addLeft a ⁻¹' D with hS
  have hSc : Convex ℝ S := hD.translate_preimage_right a
  have hS0 : S ∈ 𝓝 (0 : E) :=
    (Homeomorph.addLeft a).continuous.continuousAt (by
      simpa using mem_interior_iff_mem_nhds.1 ha)
  have hSb : Bornology.IsVonNBounded ℝ S := by
    obtain ⟨ρ, hρ⟩ := hDb.subset_ball a
    refine (NormedSpace.isVonNBounded_ball ℝ E ρ).subset fun v hv => ?_
    have h := hρ hv
    rw [Metric.mem_ball, dist_eq_norm] at h
    simpa using h
  have hg : ∀ p : E, p ≠ a → 0 < gauge S (p - a) := fun p hp =>
    (gauge_pos (absorbent_nhds_zero hS0) hSb).2 (sub_ne_zero.2 hp)
  have hfr : ∀ p : E, p ∈ frontier D ↔ gauge S (p - a) = 1 := fun p => by
    rw [gauge_eq_one_iff_mem_frontier hSc hS0, hS, ← (Homeomorph.addLeft a).preimage_frontier]
    simp
  refine exists_homotopyEquiv (fun p hp h => ?_) (fun p => (gauge S (p - a))⁻¹) ?_ ?_ ?_ ?_
  · rw [mem_singleton_iff.1 h] at hp
    exact hp.2 ha
  · exact ((continuous_gauge hSc hS0).comp (continuous_id.sub continuous_const)).continuousOn.inv₀
      fun p hp => (hg p hp).ne'
  · exact fun p hp => inv_pos.2 (hg p hp)
  · intro p hp
    rw [hfr, add_sub_cancel_left, gauge_smul_of_nonneg (inv_nonneg.2 (hg p hp).le), smul_eq_mul,
      inv_mul_cancel₀ (hg p hp).ne']
  · intro p hp t _ _
    rw [(hfr p).1 hp]
    simpa using hp

/-- A continuous map between contractible spaces is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_contractibleSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) :
    ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X Y
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have h : ∀ g : C(X, Y), g.Homotopic (ContinuousMap.const X y) := fun g =>
    hy.comp (ContinuousMap.Homotopic.refl g)
  have hfe : f.Homotopic e.toFun := (h f).trans (h e.toFun).symm
  exact ⟨{ toFun := f
           invFun := e.invFun
           left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp hfe).trans e.left_inv
           right_inv := (hfe.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv }, rfl⟩

end Published2.RadialHomotopy
