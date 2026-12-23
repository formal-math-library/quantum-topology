/-
The fundamental cycles of the closed disc and the simplex over the disc.
-/
import Canon.Lemmas.Duality.DirectedUnion
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Lemmas.FurtherProofs.SkeinCount.Zeros

/-!
# The fundamental cycles of the closed disc

The fundamental cycles of the closed disc, for its complex orientation, are homologous relative to
the circle to the simplex which runs once over the disc.  So the class of a disc may be computed
with any of them.

## Main results

* `SkeinCount.homologousRel_discMap`: the fundamental cycles and the simplex.
* `SkeinCount.relChainClass_push_disc`: the class of a disc.
-/

open AlgebraicTopology Metric Opposite Set Simplicial
open Canon.Models.CayleyDisc JHolomorphic
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

/-- The simplex which runs once over the disc. -/
def discMap : C(stdSimplex ℝ (Fin 3), Surface) :=
  ⟨fun t => ⟨discSimplex t, discSimplex_mem_closedBall t⟩, continuous_discSimplex.subtype_mk _⟩

/-- Shortened to length at most one, a vector lies in the disc. -/
theorem inv_smul_mem_closedBall {r : ℝ} {w : ℂ} (h0 : 0 < r) (h : ‖w‖ ≤ r) :
    r⁻¹ • w ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
    inv_mul_le_iff₀ h0, mul_one]
  exact h

/-- The radial retraction of the plane onto the disc. -/
def discRetraction : C(ℂ, Surface) :=
  ⟨fun w => ⟨(max 1 ‖w‖)⁻¹ • w,
    inv_smul_mem_closedBall (zero_lt_one.trans_le (le_max_left _ _)) (le_max_right _ _)⟩,
    (((continuous_const.max continuous_norm).inv₀ fun _ =>
      (zero_lt_one.trans_le (le_max_left _ _)).ne').smul continuous_id).subtype_mk _⟩

/-- The retraction onto the disc fixes the points of the disc. -/
theorem discRetraction_val (p : Surface) : discRetraction (val p) = p := val_injective <| by
  show (max 1 ‖val p‖)⁻¹ • val p = val p
  rw [max_eq_left (norm_val_le p), inv_one, one_smul]

/-- The faces of the simplex lie in the circle. -/
theorem singularChainBoundary_discMap : singularChainBoundary Surface 2
    (Finsupp.single (SingularSimplex.ofMap discMap) 1) ∈
      singularChainsIn Surface ((𝓡∂ 2).boundary Surface) 1 := by
  refine singularChainsIn_mono ?_ 1 (singularChainBoundary_single_mem (n := 2) _ 1)
  rintro _ ⟨t, ht, rfl⟩
  rw [SingularSimplex.toMap_ofMap, mem_boundary_iff]
  exact norm_discSimplex_eq_one ht

/-- The image in the plane of a chain of the disc with boundary in the circle has its boundary away
from zero. -/
theorem push_val_mem {y : singularChain Surface 2}
    (hy : singularChainBoundary Surface 2 y ∈
      singularChainsIn Surface ((𝓡∂ 2).boundary Surface) 1) :
    singularChainBoundary ℂ 2 (singularChainPush 2 ⟨val, continuous_val⟩ y) ∈
      singularChainsIn ℂ {0}ᶜ 1 := by
  rw [singularChainBoundary_singularChainPush]
  refine singularChainPush_mem_singularChainsIn _ (⟨val, continuous_val⟩ : C(Surface, ℂ))
    (S := (𝓡∂ 2).boundary Surface) (fun p hp => ?_) hy
  rw [mem_boundary_iff] at hp
  exact norm_ne_zero_iff.1 (hp.trans_ne one_ne_zero)

/-- **The fundamental cycles of the disc.** -/
theorem homologousRel_discMap {z : singularChain Surface 2}
    (hz : Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation Surface) z) :
    HomologousRel ((𝓡∂ 2).boundary Surface) z
      (Finsupp.single (SingularSimplex.ofMap discMap) 1) := by
  -- in the plane
  have h1 : HomologousRel ({0}ᶜ : Set ℂ) (singularChainPush 2 ⟨val, continuous_val⟩ z)
      (singularChainPush 2 ⟨val, continuous_val⟩
        (Finsupp.single (SingularSimplex.ofMap discMap) 1)) := by
    refine homologousRel_of_relChainClass_eq (push_val_mem hz.2.1)
      (push_val_mem singularChainBoundary_discMap) ?_
    have h0 : ∀ p ∈ ({discRetraction 0} : Finset Surface), ‖val p‖ < 1 := fun p hp => by
      rw [Finset.mem_singleton.1 hp, show val (discRetraction 0) = 0 from smul_zero _, norm_zero]
      exact one_pos
    refine (relChainClass_push_zeros continuous_val (P := {discRetraction 0}) (fun p => ?_)
      (fun p hp => ?_) (fun p hp => exists_hasDerivAt_chart (f := id) (h0 p hp) (hasDerivAt_id _)
        one_ne_zero) hz).trans ?_
    · rw [Finset.mem_singleton, ← val_injective.eq_iff, show val (discRetraction 0) = 0 from
        smul_zero _]
    · rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun h => (h0 p hp).ne ((mem_boundary_iff p).1 h)
    · rw [Finset.card_singleton, Nat.cast_one, one_zsmul, discClass_eq, singularChainPush_single]
      rfl
  -- in the disc
  have hid : ∀ y : singularChain Surface 2, singularChainPush 2 discRetraction
      (singularChainPush 2 ⟨val, continuous_val⟩ y) = y := fun y => by
    rw [← singularChainPush_comp, show discRetraction.comp ⟨val, continuous_val⟩ =
      ContinuousMap.id Surface from ContinuousMap.ext discRetraction_val, singularChainPush,
      show singularSimplexMap 2 (ContinuousMap.id Surface) = id from
        funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.lmapDomain_id,
      LinearMap.id_apply]
  have h2 := h1.push discRetraction (T := {p | val p ≠ 0}) fun w hw =>
    smul_ne_zero (inv_ne_zero (zero_lt_one.trans_le (le_max_left _ _)).ne') hw
  rw [hid, hid] at h2
  -- off a small disc
  obtain ⟨ε, hε, h3⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, HomologousRel {p | ε < ‖val p‖} z
      (Finsupp.single (SingularSimplex.ofMap discMap) 1) := by
    obtain ⟨w, u, hu, hw⟩ := h2
    have hdir : DirectedOn (· ⊆ ·) ((fun ε : ℝ => {p | ε < ‖val p‖}) '' Ioc 0 1) := by
      rintro _ ⟨ε, hε, rfl⟩ _ ⟨δ, hδ, rfl⟩
      exact ⟨_, ⟨min ε δ, ⟨lt_min hε.1 hδ.1, min_le_of_left_le hε.2⟩, rfl⟩,
        fun p hp => lt_of_le_of_lt (min_le_left ε δ) hp,
        fun p hp => lt_of_le_of_lt (min_le_right ε δ) hp⟩
    have hcov : {p | val p ≠ 0} ⊆ ⋃₀ ((fun ε : ℝ => {p | ε < ‖val p‖}) '' Ioc 0 1) := fun p hp => by
      have h := norm_pos_iff.2 (show val p ≠ 0 from hp)
      exact ⟨_, ⟨‖val p‖ / 2, ⟨half_pos h, (half_le_self h.le).trans (norm_val_le p)⟩, rfl⟩,
        half_lt_self h⟩
    obtain ⟨_, ⟨ε, hε, rfl⟩, hW⟩ := exists_mem_singularChainsIn_of_directedOn
      ((nonempty_Ioc.2 one_pos).image _) hdir (forall_mem_image.2 fun ε _ =>
        isOpen_lt continuous_const continuous_val.norm) (singularChainsIn_mono hcov _ hu)
    exact ⟨ε, hε, w, u, hW, hw⟩
  -- the ring goes to the circle
  let r : unitInterval × Surface → ℝ := fun q => 1 - q.1 + q.1 * max ε ‖val q.2‖
  have hr : ∀ q, 0 < r q ∧ ‖val q.2‖ ≤ r q := fun q => by
    have h0 := q.1.2.1
    have h1 := q.1.2.2
    have h2 := norm_val_le q.2
    have h3 := le_max_left ε ‖val q.2‖
    have h4 := le_max_right ε ‖val q.2‖
    have h5 := hε.1
    refine ⟨?_, ?_⟩
    · show 0 < 1 - (q.1 : ℝ) + q.1 * max ε ‖val q.2‖
      rcases h0.lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1) (mul_pos h (h5.trans_le h3))
      · rw [← h]
        norm_num
    · show _ ≤ 1 - (q.1 : ℝ) + q.1 * max ε ‖val q.2‖
      nlinarith
  have hrc : Continuous r := by
    have := continuous_val
    fun_prop
  let G : C(unitInterval × Surface, Surface) :=
    ⟨fun q => ⟨(r q)⁻¹ • val q.2, inv_smul_mem_closedBall (hr q).1 (hr q).2⟩,
      ((hrc.inv₀ fun q => (hr q).1.ne').smul (continuous_val.comp continuous_snd)).subtype_mk _⟩
  refine HomologousRel.of_collapse G (fun p => val_injective ?_) (fun t p hp => ?_) (fun p hp => ?_)
    hz.2.1 singularChainBoundary_discMap h3
  · show (1 - ((0 : unitInterval) : ℝ) + ((0 : unitInterval) : ℝ) * max ε ‖val p‖)⁻¹ • val p = val p
    simp
  · rw [mem_boundary_iff] at hp ⊢
    show ‖(1 - (t : ℝ) + t * max ε ‖val p‖)⁻¹ • val p‖ = 1
    rw [hp, max_eq_right hε.2, mul_one, sub_add_cancel, inv_one, one_smul, hp]
  · rw [mem_boundary_iff]
    show ‖(1 - ((1 : unitInterval) : ℝ) + ((1 : unitInterval) : ℝ) * max ε ‖val p‖)⁻¹ • val p‖ = 1
    have hp' : 0 < ‖val p‖ := hε.1.trans hp
    rw [max_eq_right (le_of_lt hp), Icc.coe_one, sub_self, zero_add, one_mul, norm_smul,
      norm_inv, norm_norm, inv_mul_cancel₀ hp'.ne']

/-- **The class of a disc** is that of the image of every fundamental cycle. -/
theorem relChainClass_push_disc {X : Type} [TopologicalSpace X] {L : Set X} {u : ℂ → X}
    (hu : Continuous fun p : Surface => u (val p)) (hL : MapsTo u (sphere 0 1) L)
    {z : singularChain Surface 2}
    (hz : Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation Surface) z) :
    relChainClass L 2 (singularChainPush 2 ⟨fun p => u (val p), hu⟩ z) = discClass L u := by
  have hL' : MapsTo (fun p : Surface => u (val p)) ((𝓡∂ 2).boundary Surface) L := fun p hp =>
    hL (mem_sphere_zero_iff_norm.2 ((mem_boundary_iff p).1 hp))
  refine (relChainClass_eq_of_homologousRel (n := 2) ?_
    ((homologousRel_discMap hz).push ⟨fun p => u (val p), hu⟩ hL')).trans ?_
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ (⟨_, hu⟩ : C(Surface, X)) hL' hz.2.1
  · rw [discClass, dif_pos ⟨hu.comp discMap.continuous, hL⟩,
      SpineCalculus.ofSimplex_univ_eq_relChainClass, singularChainPush_single]
    rfl

end SkeinCount
