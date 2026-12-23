/-
Disjoint curves which do not separate together are not isotopic.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.Annuli
import Canon.Lemmas.Topology.CircleDegree
import Canon.Surface.Intersection

/-!
# Disjoint isotopic curves separate together

Let `c` and `d` be disjoint curves whose common complement is connected.  A map of the surface to
the circle that winds once across a collar of `d` is not the exponential of a function on the
complement of `c`.  If `c` were isotopic to `d` it would be one, since its composite with the last
map of the isotopy misses a point there.

## Main results

* `FurtherTheory.CutPieces.not_isotopicWithCompactSupport`: such curves are not isotopic.
-/

open Set Function Topology Real

noncomputable section

namespace FurtherTheory.CutPieces

open Surface

/-- The angle across an annulus, one full turn over `[-1, 1]`. -/
def turn (t : ℝ) : Circle :=
  Circle.exp (π * (max (-1) (min t 1) + 1))

/-- Beyond `±1` the turn is complete. -/
theorem turn_eq_one {t : ℝ} (h : 1 ≤ |t|) : turn t = 1 := by
  rcases le_abs.1 h with h | h
  · rw [turn, min_eq_right h, max_eq_right (by norm_num), show π * (1 + 1) = 2 * π by ring,
      Circle.exp_two_pi]
  · rw [turn, min_eq_left (by linarith), max_eq_left (by linarith), neg_add_cancel, mul_zero,
      Circle.exp_zero]

/-- Inside `[-1, 1]` the angle grows evenly. -/
theorem turn_of_mem {t : ℝ} (h : t ∈ Icc (-1 : ℝ) 1) : turn t = Circle.exp (π * (t + 1)) := by
  rw [turn, min_eq_left h.2, max_eq_right h.1]

/-- Only the core is at half a turn. -/
theorem eq_zero_of_turn_eq {t : ℝ} (h : turn t = Circle.exp π) : t = 0 := by
  have ht : t ∈ Icc (-1 : ℝ) 1 := by
    by_contra h'
    rw [turn_eq_one (le_of_not_gt fun h1 => h' ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩)] at h
    exact Circle.exp_pi_ne_one h.symm
  rw [turn_of_mem ht, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have h1 : t = 2 * m := by
    have := mul_left_cancel₀ pi_ne_zero (show π * (t + 1) = π * (1 + m * 2) by rw [hm]; ring)
    linarith
  have h3 : (-1 : ℝ) < m := by linarith [ht.1]
  have h4 : (m : ℝ) < 1 := by linarith [ht.2]
  have h2 : m = 0 := by
    have h5 : -1 < m := by exact_mod_cast h3
    have h6 : m < 1 := by exact_mod_cast h4
    omega
  rw [h1, h2, Int.cast_zero, mul_zero]

/-- The angle across an annulus extends by one to the surface. -/
theorem continuous_extend_turn {S : Type*} [TopologicalSpace S] [T2Space S] {b : Circle × ℝ → S}
    (hb : IsOpenEmbedding b) : Continuous (extend b (fun p => turn p.2) 1) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range b
  · obtain ⟨p, rfl⟩ := hx
    rw [hb.continuousAt_iff.symm, show extend b (fun p => turn p.2) 1 ∘ b = fun p => turn p.2 from
      funext fun p => hb.injective.extend_apply _ _ _]
    unfold turn
    fun_prop
  · have hK : IsClosed (b '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
      ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed
    refine (continuousAt_const (y := (1 : Circle))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩] with y hy
    by_cases hyr : ∃ p, b p = y
    · obtain ⟨p, rfl⟩ := hyr
      rw [hb.injective.extend_apply, turn_eq_one]
      by_contra! h
      exact hy ⟨p, ⟨mem_univ _, (abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, rfl⟩
    · exact (extend_apply' (fun p : Circle × ℝ => turn p.2) (1 : S → Circle) _ hyr).symm

/-- **Disjoint isotopic curves separate together.**  A subset `c` disjoint from an annulus, whose
complement together with the core of the annulus is connected, is not isotopic to the core. -/
theorem not_isotopicWithCompactSupport {S : Type*} [TopologicalSpace S] [T2Space S]
    {b : Circle × ℝ → S} (hb : IsOpenEmbedding b) {c : Set S} (hcb : Disjoint c (range b))
    (hconn : IsPreconnected (c ∪ range fun z => b (z, 0))ᶜ) :
    ¬ IsotopicWithCompactSupport c (range fun z => b (z, 0)) := by
  rintro ⟨h, hh, h0, -, h1⟩
  let θ : S → Circle := extend b (fun p => turn p.2) 1
  have hθ : Continuous θ := continuous_extend_turn hb
  have hθb : ∀ p, θ (b p) = turn p.2 := fun p => hb.injective.extend_apply _ _ _
  have hθ1 : ∀ x, θ x = Circle.exp π → x ∈ range fun z => b (z, 0) := fun x hx => by
    by_cases hxr : ∃ p, b p = x
    · obtain ⟨p, rfl⟩ := hxr
      exact ⟨p.1, congrArg b (Prod.ext rfl (eq_zero_of_turn_eq ((hθb p).symm.trans hx)).symm)⟩
    · have h2 : θ x = 1 := extend_apply' (fun p : Circle × ℝ => turn p.2) (1 : S → Circle) _ hxr
      exact absurd (hx.symm.trans h2) Circle.exp_pi_ne_one
  -- the quotient of the map and its composite with the isotopy has a logarithm
  let H : C(unitInterval × S, Circle) := ⟨fun q => θ (h q.1 q.2) / θ q.2, by fun_prop⟩
  have hH0 : ∀ x, H (0, x) = Circle.exp ((0 : C(S, ℝ)) x) := fun x => by
    simp [H, h0]
  let L := Circle.isCoveringMap_exp.liftHomotopy H 0 hH0
  have hL : ∀ x, Circle.exp (L (1, x)) = θ (h 1 x) / θ x := fun x =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 hH0) (1, x)
  -- so the map itself has one on the complement of `c`
  let A : S → ℝ := fun x => Complex.arg (θ (h 1 x)) - L (1, x)
  have hA : ∀ x, Circle.exp (A x) = θ x := fun x => by
    rw [Circle.exp_sub, Circle.exp_arg, hL, div_div_cancel]
  have hAc : ∀ x ∉ c, ContinuousAt A x := fun x hx => by
    have hne : θ (h 1 x) ≠ Circle.exp π := fun he => by
      obtain ⟨y, hy, hyx⟩ := h1 ▸ hθ1 _ he
      exact hx ((h 1).injective hyx ▸ hy)
    have hs : (θ (h 1 x) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      exact ⟨fun he => hne (by rw [← he, Circle.exp_arg]), Circle.coe_ne_zero _⟩
    exact ((Complex.continuousAt_arg hs).comp (f := fun x => (θ (h 1 x) : ℂ))
      (continuous_subtype_val.comp (hθ.comp (h 1).continuous)).continuousAt).sub
        (L.continuous.comp (by fun_prop : Continuous fun x => ((1 : unitInterval), x))).continuousAt
  -- across the annulus it grows by a full turn
  have hbc : ∀ p, b p ∉ c := fun p hp => disjoint_left.1 hcb hp (mem_range_self p)
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc (-1 : ℝ) 1)
    (F := fun t => A (b (1, t))) (G := fun t => π * ((t : ℝ) + 1))
    (continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := A)
      (f := fun t : Icc (-1 : ℝ) 1 => b (1, t)) (hAc _ (hbc _))
      (hb.continuous.comp (by fun_prop)).continuousAt) (by fun_prop)
    fun t => by rw [hA, hθb, turn_of_mem t.2]
  have hlow := hm ⟨-1, by norm_num⟩
  have hupp := hm ⟨1, by norm_num⟩
  have hW : ∀ t : ℝ, t ≠ 0 → b (1, t) ∈ (c ∪ range fun z => b (z, 0))ᶜ := fun t ht hmem =>
    hmem.elim (hbc _) fun ⟨z, hz⟩ => ht (congrArg Prod.snd (hb.injective hz)).symm
  -- but on the complement of the two curves it misses the angle of the core
  obtain ⟨x, hx, hxA⟩ := hconn.intermediate_value (hW (-1) (by norm_num)) (hW 1 one_ne_zero)
    (fun x hx => (hAc x fun h => hx (Or.inl h)).continuousWithinAt)
    (show π + m * (2 * π) ∈ Icc (A (b (1, -1))) (A (b (1, 1))) by
      constructor <;> simp only at hlow hupp <;> nlinarith [pi_pos])
  refine hx (Or.inr (hθ1 x ?_))
  rw [← hA, hxA, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

end FurtherTheory.CutPieces

end
