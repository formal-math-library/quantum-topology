/-
The four seams that end at a tetrahedral point.
-/
import Canon.Lemmas.FurtherNotions.FoamSeams.Arcs
import Canon.Lemmas.FurtherNotions.FoamSeams.Planes

/-!
# The seams of a tetrahedral point

The cone on six arcs that join four points of the sphere has a seam along the ray of each of the
four points, and every other point of it except the apex lies on a facet.  So four seams end at a
tetrahedral point of a foam.

## Main results

* `FurtherNotions.FoamSeams.hasLocalModel_seam_tetrahedral`: the seams along the four rays.
* `FurtherNotions.FoamSeams.offFacets_tetrahedralModel`: there are no others.
-/

open Set Filter Topology InstantonWeb
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherNotions.FoamSeams

/-- The middle of the arc between two of four points, in either order. -/
def middle (mid : Fin 4 → Fin 4 → Space) (i k : Fin 4) : Space :=
  mid (min i k) (max i k)

/-- The sector between two of four points, in either order. -/
def sector (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) (i k : Fin 4) : Set Space :=
  arcSector (v i) (v k) (middle mid i k)

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}

/-- A sector does not depend on the order of its two ends. -/
theorem arcSector_comm (a b m : Space) : arcSector a b m = arcSector b a m := by
  ext x
  constructor <;>
  · rintro ⟨s, t, u, hs, ht, hu, rfl⟩
    exact ⟨t, s, u, ht, hs, hu, by module⟩

theorem sector_comm (i k : Fin 4) : sector v mid i k = sector v mid k i := by
  rw [sector, arcSector_comm, middle, min_comm, max_comm]
  rfl

/-- The points of the cone are those of the sectors. -/
theorem mem_tetrahedralModel {q : SpaceTime} : q ∈ tetrahedralModel v mid ↔
    q.1 = 0 ∧ ∃ i k, i ≠ k ∧ q.2 ∈ sector v mid i k := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨i, k, hik, h⟩
    exact ⟨i, k, hik.ne, by rwa [sector, middle, min_eq_left hik.le, max_eq_right hik.le]⟩
  · rintro ⟨i, k, hik, h⟩
    rcases hik.lt_or_gt with hlt | hlt
    · exact ⟨i, k, hlt, by rwa [sector, middle, min_eq_left hlt.le, max_eq_right hlt.le] at h⟩
    · rw [sector_comm] at h
      exact ⟨k, i, hlt, by rwa [sector, middle, min_eq_left hlt.le, max_eq_right hlt.le] at h⟩

/-- Two of four points with the middle between them are an arc. -/
theorem isArc_of_middle (h1 : ∀ i, ‖v i‖ = 1) (h2 : Function.Injective v)
    (h3 : ∀ j k, j < k → ‖mid j k‖ = 1 ∧ ⟪v j - v k, mid j k⟫ = 0 ∧
      v j + v k = ‖v j + v k‖ • mid j k) {i k : Fin 4} (hik : i ≠ k) :
    IsArc (v i) (v k) (middle mid i k) (‖v i + v k‖ / 2) := by
  have key : ∀ i k, i < k → IsArc (v i) (v k) (mid i k) (‖v i + v k‖ / 2) ∧
      IsArc (v k) (v i) (mid i k) (‖v i + v k‖ / 2) := by
    intro i k hik
    obtain ⟨hm, h4, h5⟩ := h3 i k hik
    rw [inner_sub_left, sub_eq_zero] at h4
    have h6 : ⟪v i, mid i k⟫ + ⟪v k, mid i k⟫ = ‖v i + v k‖ := by
      rw [← inner_add_left, h5, real_inner_smul_left, real_inner_self_eq_norm_sq, hm, ← h5]
      ring
    have hne : v i ≠ v k := fun e => hik.ne (h2 e)
    have h7 : (2 * (‖v i + v k‖ / 2)) • mid i k = v i + v k := by
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), ← h5]
    refine ⟨⟨h1 i, hm, by linarith, by positivity, ?_, hne⟩,
      ⟨h1 k, hm, by linarith, by positivity, ?_, hne.symm⟩⟩ <;> rw [h7] <;> abel
  rcases hik.lt_or_gt with hlt | hlt
  · rw [middle, min_eq_left hlt.le, max_eq_right hlt.le]
    exact (key i k hlt).1
  · rw [middle, min_eq_right hlt.le, max_eq_left hlt.le, add_comm]
    exact (key k i hlt).2

variable (h : IsTetrahedralData v mid)
include h

/-- Two of the four points with the middle between them are an arc. -/
theorem isArc {i k : Fin 4} (hik : i ≠ k) :
    IsArc (v i) (v k) (middle mid i k) (‖v i + v k‖ / 2) :=
  isArc_of_middle h.1 h.2.1 h.2.2.1 hik

/-- Common points of two different sectors lie on the ray of a common end. -/
theorem exists_common_end {i k j l : Fin 4} (hik : i ≠ k) (hjl : j ≠ l)
    (hne : (min i k, max i k) ≠ (min j l, max j l)) {x : Space} (h0 : x ≠ 0)
    (hx : x ∈ sector v mid i k) (hx' : x ∈ sector v mid j l) :
    ∃ n, (n = i ∨ n = k) ∧ (n = j ∨ n = l) ∧ x = ‖x‖ • v n := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have cone : ∀ {a b m : Space}, x ∈ arcSector a b m → ‖x‖⁻¹ • x ∈ arcSector a b m := by
    rintro a b m ⟨s, t, u, hs, ht, hu, e⟩
    refine ⟨‖x‖⁻¹ * s, ‖x‖⁻¹ * t, ‖x‖⁻¹ * u, by positivity, by positivity, by positivity, ?_⟩
    rw [congrArg (‖x‖⁻¹ • ·) e]
    module
  -- the ends in the order of their indices
  have sorted : ∀ {i k : Fin 4}, x ∈ sector v mid i k →
      ‖x‖⁻¹ • x ∈ arcSector (v (min i k)) (v (max i k)) (mid (min i k) (max i k)) := by
    intro i k hx
    rcases le_total i k with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      rw [sector, middle, min_eq_left hle, max_eq_right hle] at hx
      exact cone hx
    · rw [sector_comm, sector, middle, min_eq_left hle, max_eq_right hle] at hx
      rw [min_eq_right hle, max_eq_left hle]
      exact cone hx
  have ends : ∀ i k : Fin 4, ‖x‖⁻¹ • x ∈ ({v (min i k), v (max i k)} : Set Space) →
      ∃ n, (n = i ∨ n = k) ∧ ‖x‖⁻¹ • x = v n := by
    rintro i k (e | e)
    · exact ⟨min i k, min_choice i k, e⟩
    · exact ⟨max i k, max_choice i k, e⟩
  have key := h.2.2.2 _ _ _ _ (min_lt_max.2 hik) (min_lt_max.2 hjl) hne _ ⟨sorted hx, sorted hx'⟩
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  obtain ⟨n, hn1, e1⟩ := ends i k key.1
  obtain ⟨n', hn2, e2⟩ := ends j l key.2
  obtain rfl : n = n' := h.2.1 (e1.symm.trans e2)
  exact ⟨n, hn1, hn2, by rw [← e1, smul_inv_smul₀ hn]⟩

/-- The ray of one of the four points is in the sectors of this point only. -/
theorem smul_mem_sector_iff {i j l : Fin 4} (hjl : j ≠ l) {r : ℝ} (hr : 0 < r) :
    r • v i ∈ sector v mid j l ↔ i = j ∨ i = l := by
  have hv : ∀ n, v n ≠ 0 := fun n e => by simpa [e] using h.1 n
  constructor
  · intro hm
    by_contra hn
    rw [not_or] at hn
    obtain ⟨k, hk⟩ : ∃ k, i ≠ k := ⟨if i = 0 then 1 else 0, by split_ifs with e <;> simp [e]⟩
    have hne : ∀ i k j l : Fin 4, i ≠ k → i ≠ j → i ≠ l →
        (min i k, max i k) ≠ (min j l, max j l) := by decide
    have hmem : r • v i ∈ sector v mid i k := ⟨r, 0, 0, hr.le, le_rfl, le_rfl, by simp⟩
    obtain ⟨n, -, hn2, e⟩ := exists_common_end h hk hjl (hne i k j l hk hn.1 hn.2)
      (smul_ne_zero hr.ne' (hv i)) hmem hm
    rw [norm_smul, h.1, mul_one, Real.norm_of_nonneg hr.le] at e
    have e' := h.2.1 (smul_right_injective Space hr.ne' e)
    exact hn2.elim (fun h' => hn.1 (e'.trans h')) fun h' => hn.2 (e'.trans h')
  · rintro (rfl | rfl)
    · exact ⟨r, 0, 0, hr.le, le_rfl, le_rfl, by simp⟩
    · exact ⟨0, r, 0, le_rfl, hr.le, le_rfl, by simp⟩

/-- Near a point of the ray of one of the four points the cone consists of three half-planes with
this ray in their common boundary. -/
theorem eventually_mem_iff_ray {i : Fin 4} {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), r • v i), q ∈ tetrahedralModel v mid ↔
      q.1 = 0 ∧ ∃ k, i ≠ k ∧ ∃ s t : ℝ, s • v i + t • middle mid i k = q.2 ∧ 0 ≤ t := by
  have h1 : ∀ k, i ≠ k → ∀ᶠ q : SpaceTime in 𝓝 (0, r • v i), q.2 ∈ sector v mid i k ↔
      ∃ s t : ℝ, s • v i + t • middle mid i k = q.2 ∧ 0 ≤ t := fun k hk =>
    (continuous_snd.tendsto ((0 : ℝ), r • v i)).eventually ((isArc h hk).eventually_mem_iff_half hr)
  have h2 : ∀ j l, j ≠ l ∧ i ≠ j ∧ i ≠ l → ∀ᶠ q : SpaceTime in 𝓝 (0, r • v i),
      q.2 ∉ sector v mid j l := by
    rintro j l ⟨hjl, hj, hl⟩
    refine ((isArc h hjl).isClosed_arcSector.preimage continuous_snd).isOpen_compl.mem_nhds
      fun hm => ?_
    exact ((smul_mem_sector_iff h hjl hr).1 hm).elim hj hl
  filter_upwards [eventually_all.2 fun k => eventually_imp_distrib_left.2 (h1 k),
    eventually_all.2 fun j => eventually_all.2 fun l => eventually_imp_distrib_left.2 (h2 j l)]
    with q h1 h2
  rw [mem_tetrahedralModel]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, l, hjl, hm⟩
    by_cases hj : i = j
    · subst hj
      exact ⟨l, hjl, (h1 l hjl).1 hm⟩
    by_cases hl : i = l
    · subst hl
      exact ⟨j, hj, (h1 j hj).1 (sector_comm j i ▸ hm)⟩
    · exact (h2 j l ⟨hjl, hj, hl⟩ hm).elim
  · rintro ⟨k, hk, hm⟩
    exact ⟨i, k, hk, (h1 k hk).2 hm⟩

/-- The half-planes at the ray of a point are different. -/
theorem middle_ne {i k l : Fin 4} (hk : i ≠ k) (hl : i ≠ l) (hkl : k ≠ l) {s t : ℝ} (ht : 0 ≤ t) :
    middle mid i l ≠ s • v i + t • middle mid i k := by
  intro e
  have hA := isArc h hk
  have hB := isArc h hl
  have hpos : 0 < 1 + |s| := by positivity
  set ε : ℝ := (1 + |s|)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hs : 0 ≤ 1 + ε * s := by
    have h1 : -(|s|) ≤ s := neg_abs_le s
    have h2 : ε * (1 + |s|) = 1 := inv_mul_cancel₀ hpos.ne'
    nlinarith
  -- a point near the ray on both sectors
  have hx : (1 : ℝ) • v i + ε • middle mid i l ∈ sector v mid i l :=
    hB.mem_arcSector_iff.2 ⟨1, ε, rfl, hε0.le, by have := hB.nonneg; positivity⟩
  have hx' : (1 : ℝ) • v i + ε • middle mid i l ∈ sector v mid i k := by
    refine hA.mem_arcSector_iff.2 ⟨1 + ε * s, ε * t, ?_, by positivity, ?_⟩
    · rw [e]
      module
    · have := hA.nonneg
      positivity
  have hind := LinearIndependent.pair_iff.1 hB.linearIndependent
  have hne : ∀ i k l : Fin 4, i ≠ k → i ≠ l → k ≠ l →
      (min i k, max i k) ≠ (min i l, max i l) := by decide
  obtain ⟨n, h1, h2, e1⟩ := exists_common_end h hk hl (hne i k l hk hl hkl)
    (fun h0 => one_ne_zero (hind 1 ε h0).1) hx' hx
  have hn : n = i := h1.elim id fun h1 => h2.elim id fun h2 => (hkl (h1.symm.trans h2)).elim
  rw [hn, ← sub_eq_zero] at e1
  refine hε0.ne' (hind (1 - ‖(1 : ℝ) • v i + ε • middle mid i l‖) ε ?_).2
  refine Eq.trans ?_ e1
  module

/-- **Seams end at tetrahedral points:** along the ray of each of the four points the cone has a
seam. -/
theorem hasLocalModel_seam_tetrahedral (i : Fin 4) {r : ℝ} (hr : 0 < r) :
    ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
      HasLocalModel (tetrahedralModel v mid) ((0 : ℝ), r • v i) (seamModel d) := by
  have hv : ((0 : ℝ), v i) ≠ 0 := fun e => by
    simpa [show v i = 0 from congrArg Prod.snd e] using h.1 i
  have ht : ((1 : ℝ), (0 : Space)) ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  -- linear coordinates in which the ray is the time axis
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((LinearEquiv.toSpanNonzeroSingleton ℝ SpaceTime _ hv).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton ℝ SpaceTime _ ht))
  have hg1 : g (0, v i) = (1, 0) := by
    have := hg (LinearEquiv.toSpanNonzeroSingleton ℝ SpaceTime _ hv 1)
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at this
    simpa using this.symm
  have hline : ∀ x : Space, (g (0, x)).2 = 0 → ∃ s : ℝ, x = s • v i := fun x hx => by
    refine ⟨(g (0, x)).1, ?_⟩
    have : g (0, x) = g ((g (0, x)).1 • (0, v i)) := by
      rw [map_smul, hg1]
      exact Prod.ext (by simp) (by simp [hx])
    exact congrArg Prod.snd (g.injective this)
  let d : Fin 3 → Space := fun l => (g (0, middle mid i (i.succAbove l))).2
  have hi : ∀ l, i ≠ i.succAbove l := fun l => (Fin.succAbove_ne i l).symm
  have hd : ∀ l, d l ≠ 0 := fun l e => by
    obtain ⟨s, hs⟩ := hline _ e
    have := LinearIndependent.pair_iff.1 (isArc h (hi l)).linearIndependent s (-1) (by
      rw [hs]
      module)
    norm_num at this
  refine ⟨d, hd, fun k l hkl hray => ?_, hasLocalModel_of_eventually g.toContinuousLinearEquiv ?_⟩
  · obtain ⟨t, ht, e⟩ := hray.exists_pos_left (hd k) (hd l)
    obtain ⟨s, hs⟩ := hline (middle mid i (i.succAbove l) - t • middle mid i (i.succAbove k)) (by
      have e' : ((0 : ℝ), middle mid i (i.succAbove l) - t • middle mid i (i.succAbove k)) =
          (0, middle mid i (i.succAbove l)) - t • (0, middle mid i (i.succAbove k)) :=
        Prod.ext (by simp) rfl
      rw [e', map_sub, map_smul]
      exact sub_eq_zero.2 e.symm)
    exact middle_ne h (hi k) (hi l) (fun e => hkl (Fin.succAbove_right_injective e)) ht.le
      (sub_eq_iff_eq_add.1 hs)
  · filter_upwards [eventually_mem_iff_ray h hr] with q hq
    rw [hq]
    constructor
    · rintro ⟨h0, k, hk, s, t, e, ht⟩
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk.symm
      refine ⟨l, t, ht, ?_⟩
      have e' : q - (0, r • v i) = (s - r) • (0, v i) + t • (0, middle mid i (i.succAbove l)) := by
        refine Prod.ext (by simp [h0]) ?_
        change q.2 - r • v i = (s - r) • v i + t • middle mid i (i.succAbove l)
        rw [← e]
        module
      change (g (q - (0, r • v i))).2 = t • d l
      rw [e', map_add, map_smul, map_smul, hg1]
      simp [d]
    · rintro ⟨l, t, ht, e⟩
      change (g (q - (0, r • v i))).2 = t • d l at e
      set z := q - (0, r • v i) - t • ((0 : ℝ), middle mid i (i.succAbove l)) with hz
      have hz2 : g z = g ((g z).1 • (0, v i)) := by
        rw [map_smul, hg1]
        refine Prod.ext (by simp) ?_
        rw [hz, map_sub, map_smul]
        simpa [d, sub_eq_zero] using e
      have hz3 := g.injective hz2
      have h1 := congrArg Prod.fst hz3
      have h2 := congrArg Prod.snd hz3
      simp only [hz, Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero, Prod.snd_sub,
        Prod.smul_snd] at h1 h2
      refine ⟨h1, _, hi l, r + (g z).1, t, ?_, ht⟩
      rw [add_smul, ← h2]
      abel

/-- A point of the cone on none of the four rays lies on a facet. -/
theorem hasLocalModel_facet_tetrahedral {q : SpaceTime} (hq : q ∈ tetrahedralModel v mid)
    (hn : ∀ i, ∀ r : ℝ, 0 ≤ r → q.2 ≠ r • v i) :
    HasLocalModel (tetrahedralModel v mid) q facetModel := by
  obtain ⟨h0, i, k, hik, hm⟩ := mem_tetrahedralModel.1 hq
  have hA := isArc h hik
  have hx0 : q.2 ≠ 0 := fun e => hn 0 0 le_rfl (by simp [e])
  have hind : LinearIndependent ℝ ![((0 : ℝ), v i), (0, middle mid i k)] := by
    refine LinearIndependent.pair_iff.2 fun s t e => ?_
    refine LinearIndependent.pair_iff.1 hA.linearIndependent s t ?_
    simpa using congrArg Prod.snd e
  refine hasLocalModel_facet_of_plane hind ?_
  have h1 : ∀ᶠ z : SpaceTime in 𝓝 q, z.2 ∈ sector v mid i k ↔
      ∃ s t : ℝ, s • v i + t • middle mid i k = z.2 :=
    (continuous_snd.tendsto q).eventually (hA.eventually_mem_iff_plane hm (hn i) (hn k))
  have h2 : ∀ j l, j ≠ l ∧ (min i k, max i k) ≠ (min j l, max j l) → ∀ᶠ z : SpaceTime in 𝓝 q,
      z.2 ∉ sector v mid j l := by
    rintro j l ⟨hjl, hne⟩
    refine ((isArc h hjl).isClosed_arcSector.preimage continuous_snd).isOpen_compl.mem_nhds
      fun hm' => ?_
    obtain ⟨n, -, -, e⟩ := exists_common_end h hik hjl hne hx0 hm hm'
    exact hn n _ (norm_nonneg _) e
  obtain ⟨a, b, hab⟩ := h1.self_of_nhds.1 hm
  filter_upwards [h1,
    eventually_all.2 fun j => eventually_all.2 fun l => eventually_imp_distrib_left.2 (h2 j l)]
    with z h1 h2
  have same : ∀ i k j l : Fin 4, i ≠ k → j ≠ l → (min i k, max i k) = (min j l, max j l) →
      i = j ∧ k = l ∨ i = l ∧ k = j := by decide
  rw [mem_tetrahedralModel]
  constructor
  · rintro ⟨hz, j, l, hjl, hm'⟩
    have hz' : z.2 ∈ sector v mid i k := by
      by_contra hzn
      refine h2 j l ⟨hjl, fun e => hzn ?_⟩ hm'
      rcases same i k j l hik hjl e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hm'
      · rwa [sector_comm]
    obtain ⟨s, t, e⟩ := h1.1 hz'
    refine ⟨s - a, t - b, Prod.ext (by simp [hz, h0]) ?_⟩
    change z.2 - q.2 = (s - a) • v i + (t - b) • middle mid i k
    rw [← e, ← hab]
    module
  · rintro ⟨s, t, e⟩
    have e1 := congrArg Prod.fst e
    have e2 : z.2 - q.2 = s • v i + t • middle mid i k := congrArg Prod.snd e
    simp only [Prod.fst_sub, h0, sub_zero, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] at e1
    refine ⟨e1, i, k, hik, h1.2 ⟨a + s, b + t, ?_⟩⟩
    rw [sub_eq_iff_eq_add.1 e2, ← hab]
    module

/-- **Four seams end at a tetrahedral point:** the points of the cone on no facet are those of the
four rays. -/
theorem offFacets_tetrahedralModel : offFacets (tetrahedralModel v mid) =
    {q | q.1 = 0 ∧ ∃ i, ∃ r : ℝ, 0 ≤ r ∧ q.2 = r • v i} := by
  have ray : ∀ i, ∀ r : ℝ, 0 ≤ r → ((0 : ℝ), r • v i) ∈ tetrahedralModel v mid := fun i r hr => by
    obtain ⟨k, hk⟩ : ∃ k, i ≠ k := ⟨if i = 0 then 1 else 0, by split_ifs with e <;> simp [e]⟩
    exact mem_tetrahedralModel.2 ⟨rfl, i, k, hk, r, 0, 0, hr, le_rfl, le_rfl, by simp⟩
  have seam : ∀ i, ∀ r : ℝ, 0 < r →
      ¬ HasLocalModel (tetrahedralModel v mid) ((0 : ℝ), r • v i) facetModel := fun i r hr => by
    obtain ⟨d, hd, hne, hm⟩ := hasLocalModel_seam_tetrahedral h i hr
    exact FurtherTheorems.DottedFoams.not_hasLocalModel_facet_of_seam hd hne hm
  ext q
  constructor
  · rintro ⟨hq, hn⟩
    by_contra hne
    refine hn (hasLocalModel_facet_tetrahedral h hq fun i r hr e => hne ?_)
    exact ⟨hq.1, i, r, hr, e⟩
  · rintro ⟨h0, i, r, hr, e⟩
    obtain rfl : q = (0, r • v i) := Prod.ext h0 e
    refine ⟨ray i r hr, ?_⟩
    rcases hr.eq_or_lt with rfl | hr
    · -- the apex is a limit of points on no facet
      intro hf
      rw [zero_smul] at hf
      have hv : Tendsto (fun t : ℝ => ((0 : ℝ), t • v i)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          (Continuous.tendsto' (by fun_prop) 0 0 (by simp))
      obtain ⟨t, ht, ht0⟩ := ((hv.eventually (eventually_facet hf)).and self_mem_nhdsWithin).exists
      exact seam i t ht0 (ht (ray i t (le_of_lt ht0)))
    · exact seam i r hr

end FurtherNotions.FoamSeams
