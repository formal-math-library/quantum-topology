/-
Conical points of the group left when some planes of a reflection group are forgotten.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Hyperbolic.Reflection.TileBoundary
import Canon.Lemmas.Hyperbolic.Reflection.TileLocallyFinite
import Canon.Lemmas.Hyperbolic.Reflection.Volume
import Canon.Lemmas.Kleinian.ConicalCriterion

/-!
# Conical points after forgetting planes

Let a locally finite right-angled family of planes be permuted by a group `π`, let `H` be the
group of `π` and the reflections in some kept planes, and let the tile be the union of the
translates of the chamber under `H`.  The tile is cut out by the translates of the forgotten
planes, and in it no translate of the base point under the whole group is nearer than all the
translates under `H`.  So a conical point of the whole group that lies in no translate of a cap of
a forgotten plane, hence is the end of a ray in the tile, is a conical point of `H`.

## Main results

* `Hyperbolic.RightAngledWalls.IsPermutedBy.value_apply_nonneg`: the tile is cut out by the
  translates of the forgotten planes.
* `Hyperbolic.RightAngledWalls.IsPermutedBy.exists_dist_apply_base_le`: the nearest translates.
* `Hyperbolic.RightAngledWalls.IsPermutedBy.isConical_of_isConical`: the inheritance of conical
  points.
-/

open Set Metric
open scoped OnePoint MatrixGroups

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- Up to a bounded distance the orbit of a point under a group of isometries is that of its
orientation-preserving elements. -/
theorem exists_orientationPreserving_dist_le (H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (o : UpperHalfSpace) :
    ∃ D, ∀ h ∈ H, ∃ h' ∈ H, h' ∈ orientationPreserving ∧ dist (h' o) (h o) ≤ D := by
  by_cases hodd : ∃ h₁ ∈ H, h₁ ∉ orientationPreserving
  · obtain ⟨h₁, hh₁, hodd⟩ := hodd
    refine ⟨dist (h₁ o) o, fun h hh => ?_⟩
    by_cases heven : h ∈ orientationPreserving
    · exact ⟨h, hh, heven, by rw [dist_self]; exact dist_nonneg⟩
    · exact ⟨h * h₁, mul_mem hh hh₁, mul_mem_orientationPreserving_iff.2 (iff_of_false heven hodd),
        by rw [IsometryEquiv.mul_apply, h.dist_eq]⟩
  · push Not at hodd
    exact ⟨0, fun h hh => ⟨h, hh, hodd h hh, (dist_self _).le⟩⟩

namespace Wall

/-- A plane that is nonnegative at `∞` and at a point is nonnegative above the point. -/
theorem value_nonneg_of_le {u : Wall} (ha : 0 ≤ u.a) {p q : UpperHalfSpace} (hz : q.z = p.z)
    (ht : p.t ≤ q.t) (h : 0 ≤ u.value p) : 0 ≤ u.value q := by
  have h1 := mul_value u p
  have h2 := mul_value u q
  rw [hz] at h2
  have h3 : 0 ≤ p.t * u.value p := mul_nonneg p.t_pos.le h
  have h4 : u.a * p.t ^ 2 ≤ u.a * q.t ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.t_pos.le ht 2) ha
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ q.t * u.value q) q.t_pos

/-- The reflection in the unit circle about `z` exchanges the heights on the vertical line
there. -/
theorem circle_refl_mk (z : ℂ) {s : ℝ} (hs : 0 < s) :
    (circle z).refl (UpperHalfSpace.mk z s hs) =
      UpperHalfSpace.mk z s⁻¹ (inv_pos.2 hs) := by
  have hΦ : s * (circle z).value (UpperHalfSpace.mk z s hs) = s ^ 2 - 1 := by
    have := mul_value (circle z) (UpperHalfSpace.mk z s hs)
    simp only [mk_z, mk_t] at this
    rw [this]
    simp [circle, boundaryValue, Complex.normSq_apply]
    ring
  refine UpperHalfSpace.ext ?_ ?_
  · rw [refl_z, mk_z, mk_t, hΦ, mk_z, show (circle z).a = 1 from rfl,
      show (circle z).b = -z from rfl, one_mul, add_sub_cancel]
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 (pow_pos hs 2).ne')]
    push_cast
    ring
  · rw [refl_t, mk_t, hΦ, mk_t, show (circle z).a = 1 from rfl, one_mul, add_sub_cancel]
    field_simp

end Wall

namespace RightAngledWalls

variable {ι : Type*} {P : RightAngledWalls ι} {K : Set ι}
  {π : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- An isometry of the reflection group pulls planes back to planes. -/
theorem exists_wall_value_eq {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ P.group)
    (u : Wall) : ∃ v : Wall, ∀ p, u.value (g p) = v.value p := by
  have key : ∀ g ∈ P.group, (∀ u : Wall, ∃ v : Wall, ∀ p, u.value (g p) = v.value p) ∧
      ∀ u : Wall, ∃ v : Wall, ∀ p, u.value (g⁻¹ p) = v.value p := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | one => exact ⟨fun u => ⟨u, fun p => rfl⟩, fun u => ⟨u, fun p => by rw [inv_one]; rfl⟩⟩
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      refine ⟨fun u => ⟨(P.wall i).reflect u, fun p => (Wall.value_reflect _ _ p).symm⟩,
        fun u => ⟨(P.wall i).reflect u, fun p => ?_⟩⟩
      rw [inv_eq_of_mul_eq_one_right (P.wall i).refl_mul_refl]
      exact (Wall.value_reflect _ _ p).symm
    | inv g _ ih => exact ⟨ih.2, by rw [inv_inv]; exact ih.1⟩
    | mul g h _ _ ihg ihh =>
      refine ⟨fun u => ?_, fun u => ?_⟩
      · obtain ⟨v, hv⟩ := ihg.1 u
        obtain ⟨w, hw⟩ := ihh.1 v
        exact ⟨w, fun p => by rw [IsometryEquiv.mul_apply, hv, hw]⟩
      · obtain ⟨v, hv⟩ := ihh.2 u
        obtain ⟨w, hw⟩ := ihg.2 v
        exact ⟨w, fun p => by rw [mul_inv_rev, IsometryEquiv.mul_apply, hv, hw]⟩
  exact (key g hg).1 u

/-- A product of kept reflections keeps the chamber on the positive side of every forgotten
plane. -/
theorem value_restrict_apply_nonneg {w : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hw : w ∈ (P.restrict K).group) {p : UpperHalfSpace} (hp : p ∈ P.closedChamber) {i : ι}
    (hi : i ∉ K) : 0 ≤ (P.wall i).value (w p) := by
  obtain ⟨n, hn⟩ := (P.restrict K).isFamily_closed.exists_hasWord hw
  induction n using Nat.strong_induction_on generalizing w i with
  | h n ih =>
    rcases n with _ | n
    · rw [hn.eq_one]
      exact hp i
    obtain hn' | ⟨j, v, hv, rfl⟩ := hn.cases
    · exact ih n (Nat.lt_succ_self n) hw hi hn'
    have hvmem : v ∈ (P.restrict K).group := by
      have := mul_mem (P.refl_mem_restrict_group j.2) hw
      rwa [← mul_assoc, show (P.wall j).refl * ((P.restrict K).wall j).refl = 1 from
        (P.wall j).refl_mul_refl, one_mul] at this
    rcases (P.restrict K).isFamily_closed.smul_mem_or n v hv j with hvj | ⟨hl, -, -⟩
    · have h1 : 0 ≤ (P.wall j).value (v p) := hvj p fun k => hp k
      have h2 := ih n (Nat.lt_succ_self n) hvmem hi hv
      rw [IsometryEquiv.mul_apply, show ((P.restrict K).wall j).refl = (P.wall j).refl from rfl,
        Wall.value_refl]
      rcases P.inner_eq_zero_or_le j i (fun he : (j : ι) = i => hi (he ▸ j.2)) with h | h
      · rw [h, mul_zero, zero_mul, sub_zero]
        exact h2
      · nlinarith
    · exact ih (n - 1) (by omega) hw hi hl

namespace IsPermutedBy

variable (hπ : P.IsPermutedBy π) (hK : (P.restrict K).IsPermutedBy π)
include hπ

/-- An element of the extended group pulls planes back to planes. -/
theorem exists_wall_value_eq {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ π ⊔ P.group)
    (i : ι) : ∃ v : Wall, ∀ p, (P.wall i).value (g p) = v.value p := by
  obtain ⟨a, ha, w, hw, rfl⟩ := hπ.exists_eq_mul hg
  obtain ⟨j, hj⟩ := hπ a⁻¹ (inv_mem ha) i
  obtain ⟨v, hv⟩ := P.exists_wall_value_eq hw (P.wall j)
  refine ⟨v, fun p => ?_⟩
  rw [← hv, ← hj, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]

include hK

/-- **The tile is cut out by the translates of the forgotten planes.** -/
theorem value_apply_nonneg {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ π ⊔ (P.restrict K).group) {p : UpperHalfSpace} (hp : p ∈ P.closedChamber) {i : ι}
    (hi : i ∉ K) : 0 ≤ (P.wall i).value (g p) := by
  obtain ⟨a, ha, w, hw, rfl⟩ := hK.exists_eq_mul hg
  obtain ⟨j, hj⟩ := hπ a⁻¹ (inv_mem ha) i
  rw [← hj, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  refine value_restrict_apply_nonneg hw hp fun hjK => hi ?_
  obtain ⟨k, hk⟩ := hK a ha ⟨j, hjK⟩
  have : i = k := eq_of_value_eq fun q => by
    obtain ⟨q, rfl⟩ := a.surjective q
    rw [← hj, IsometryEquiv.inv_apply_self]
    exact hk q
  exact this ▸ k.2

omit hK in
/-- **In the tile the translates under the smaller group are the nearest ones.** -/
theorem exists_dist_apply_base_le (hP : P.IsLocallyFinite) {p : UpperHalfSpace}
    (hp : ∀ h ∈ π ⊔ (P.restrict K).group, ∀ i ∉ K, 0 ≤ (P.wall i).value (h p))
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ π ⊔ P.group) :
    ∃ h ∈ π ⊔ (P.restrict K).group, dist (h P.base) p ≤ dist (g P.base) p := by
  obtain ⟨h₀, hh₀, hh₀C, -⟩ := (hP.restrict K).exists_apply_mem_closedChamber p
  have hq : h₀ p ∈ P.closedChamber := fun i => by
    by_cases hi : i ∈ K
    · exact hh₀C ⟨i, hi⟩
    · exact hp h₀ (Subgroup.mem_sup_right hh₀) i hi
  obtain ⟨a, ha, w, hw, e⟩ :=
    hπ.exists_eq_mul (mul_mem (Subgroup.mem_sup_right (P.restrict_group_le K hh₀)) hg)
  refine ⟨h₀⁻¹ * a, mul_mem (Subgroup.mem_sup_right (inv_mem hh₀)) (Subgroup.mem_sup_left ha), ?_⟩
  have h1 := hP.dist_base_le (hπ.apply_mem_closedChamber (inv_mem ha) hq) (inv_mem hw)
  calc dist ((h₀⁻¹ * a) P.base) p = dist (a P.base) (h₀ p) := by
        rw [← h₀.dist_eq, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]
    _ = dist P.base (a⁻¹ (h₀ p)) := by rw [← a.dist_eq P.base, IsometryEquiv.apply_inv_self]
    _ ≤ dist P.base (w⁻¹ (a⁻¹ (h₀ p))) := h1
    _ = dist ((h₀ * g) P.base) (h₀ p) := by
        rw [e, ← w.dist_eq, IsometryEquiv.apply_inv_self, ← a.dist_eq (w P.base),
          IsometryEquiv.apply_inv_self, IsometryEquiv.mul_apply]
    _ = dist (g P.base) p := by rw [IsometryEquiv.mul_apply, h₀.dist_eq]

/-- **Conical points are inherited.** A conical point of the whole group in no translate of a cap
of a forgotten plane is a conical point of the group of the kept planes and the symmetries. -/
theorem isConical_of_isConical (hP : P.IsLocallyFinite) {z : ℂ}
    (hcap : ∀ h ∈ π ⊔ (P.restrict K).group, ∀ i ∉ K,
      sphereMap h (z : OnePoint ℂ) ∉ (P.wall i).cap)
    (hz : Kleinian.IsConical ((π ⊔ P.group).comap moebius) z) :
    Kleinian.IsConical ((π ⊔ (P.restrict K).group).comap moebius) z := by
  set H := π ⊔ (P.restrict K).group
  set c := (Wall.circle z).refl
  set o := c P.base with ho
  -- the ray from the base point to `z` stays in the tile
  have htile : ∀ s (hs : 0 < s), o.t ≤ s → ∀ h ∈ H, ∀ i ∉ K,
      0 ≤ (P.wall i).value (h (c (UpperHalfSpace.mk o.z s hs))) := by
    intro s hs hle h hh i hi
    obtain ⟨v, hv⟩ :=
      hπ.exists_wall_value_eq ((sup_le_sup_left (P.restrict_group_le K) π) hh) i
    have hvz : 0 ≤ v.idealValue z :=
      (Wall.idealValue_sphereMap_nonneg_iff hv _).1 (not_lt.1 (hcap h hh i hi))
    rw [hv, ← Wall.value_reflect]
    refine Wall.value_nonneg_of_le (p := o) ?_ rfl hle ?_
    · rw [(Wall.reflect_circle v z).1]
      exact hvz
    · rw [Wall.value_reflect, ho, Wall.refl_refl, ← hv]
      exact hπ.value_apply_nonneg hK hh (P.openChamber_subset P.base_mem_openChamber) hi
  -- a bounded change corrects the orientation
  obtain ⟨D, hD⟩ := exists_orientationPreserving_dist_le H P.base
  obtain ⟨C, hC⟩ := hz
  set D₀ := dist (UpperHalfSpace.mk o.z 1 one_pos) (UpperHalfSpace.mk z 1 one_pos)
  refine Kleinian.isConical_of_dist_axis (g := Kleinian.rescale z 1 one_pos)
    (C := dist basePoint P.base + D + (2 * C ^ 2 + dist basePoint P.base + D₀) + D₀) ?_
    fun ε hε => ?_
  · rw [Kleinian.rescale_smul, mul_zero, add_zero]
  obtain ⟨r, hr, hrε, γ, hγ, hb⟩ := hC (min ε (min 1 o.t⁻¹))
    (lt_min hε (lt_min one_pos (inv_pos.2 o.t_pos)))
  rw [lt_min_iff, lt_min_iff] at hrε
  set p := UpperHalfSpace.mk z r hr
  set q := c (UpperHalfSpace.mk o.z r⁻¹ (inv_pos.2 hr))
  have hpq : dist q p ≤ D₀ := by
    have e : c (UpperHalfSpace.mk z r⁻¹ (inv_pos.2 hr)) = p := by
      rw [Wall.circle_refl_mk]
      exact UpperHalfSpace.ext rfl (by simp [p])
    rw [← e, c.dist_eq]
    refine (le_abs_self _).trans ((Real.cosh_le_cosh.1 ?_).trans_eq (abs_of_nonneg dist_nonneg))
    rw [cosh_dist, cosh_dist]
    simp only [mk_z, mk_t, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_one]
    have h1 : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.2 hrε.2.1.le
    gcongr
    · exact Complex.normSq_nonneg _
    · nlinarith
  have hdγ : dist ((moebius γ)⁻¹ P.base) q ≤ 2 * C ^ 2 + dist basePoint P.base + D₀ := by
    have h1 : dist basePoint (γ • p) ≤ 2 * C ^ 2 := by
      have := Kleinian.dist_le_of_norm_entry_le hb
      rwa [mul_smul, Kleinian.rescale_smul_basePoint] at this
    have h2 : dist ((moebius γ)⁻¹ P.base) p ≤ 2 * C ^ 2 + dist basePoint P.base := by
      rw [← (moebius γ).dist_eq, IsometryEquiv.apply_inv_self]
      have := dist_triangle P.base basePoint (γ • p)
      rw [dist_comm P.base basePoint] at this
      show dist P.base (γ • p) ≤ _
      linarith
    have := dist_triangle ((moebius γ)⁻¹ P.base) p q
    rw [dist_comm p] at this
    linarith
  obtain ⟨h, hh, hle⟩ := hπ.exists_dist_apply_base_le hP
    (htile _ _ ((le_inv_comm₀ o.t_pos hr).2 hrε.2.2.le)) (inv_mem hγ)
  obtain ⟨_, hh', ⟨A, rfl⟩, hd'⟩ := hD h hh
  refine ⟨r, hr, hrε.1, A, hh', ?_⟩
  have e : Kleinian.rescale z 1 one_pos • UpperHalfSpace.mk 0 r hr = p := by
    have h : ∀ i j, Kleinian.rescale z 1 one_pos i j =
        !![(Real.sqrt 1 : ℂ), z / Real.sqrt 1; 0, (Real.sqrt 1 : ℂ)⁻¹] i j := fun _ _ => rfl
    refine UpperHalfSpace.ext ?_ ?_ <;> simp [p, smul_z, smul_t, denom, h]
  rw [e]
  have h1 := dist_triangle (A • basePoint) (A • P.base) p
  have h2 := dist_triangle (A • P.base) (h P.base) p
  have h3 := dist_triangle (h P.base) q p
  rw [dist_smul] at h1
  have h4 : dist (A • P.base) (h P.base) ≤ D := hd'
  linarith [hle.trans hdγ]

end IsPermutedBy

end RightAngledWalls

end Hyperbolic
