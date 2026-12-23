/-
The map of a closure to the circle that turns along the product piece.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.InclT

/-!
# The angle of a closure

Outside the core of `M` a closure is filled by the band of surfaces and the product piece.  There
the angle `2 u` of the band and the angle `-2 θ` of the product piece are one map to the circle
without critical points, which is `1` on the seam.

## Main definitions

* `MonopoleKnot.Sides.outer`: the band and the product piece.
* `MonopoleKnot.Sides.turn`: the map, `-1` elsewhere.

## Main results

* `MonopoleKnot.Sides.contMDiffAt_turn`: it is smooth on the band and the product piece.
* `MonopoleKnot.Sides.turn_eq_one_iff`, `MonopoleKnot.Sides.exists_of_turn_eq_neg_one`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Complex (exp I)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M}

/-- Where an end meets the product piece, the angles agree. -/
theorem eq_angle_of_endMap_eq_jB {ε : ℝ} {P : Set M} (B : Bulk K γ d) (E : EndSurface γ ε P d)
    (hP : γ.IsSide ε P) {s : ℝ} (hs : s ∈ Ioo 0 (π / 2)) {x : E.S} {q : Surface.standard g × ℝ}
    (hq : q ∈ d.slab) (h : endMap B E (s, x) = B.jB q) : q.2 = angle ε s := by
  rcases E.cover x with ⟨y, hy, rfl⟩ | ⟨q', hq', rfl⟩
  · rw [endMap_kA B E hy] at h
    exact (eq_angle_of_jA_eq_jB B E hP hy hs hq h).1
  · rw [endMap_kB B E hP hq' hs] at h
    exact (Prod.mk.inj (B.injOn_jB ⟨hq', angle_mem hP.sq_eq_one hs⟩ hq h)).2.symm

variable {B : Bulk K γ d} {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} (S : Seam B E E' h)

/-- The band and the product piece. -/
def outer : Set S.Y := S.jS '' bandOpens E.S ∪ (fun q => S.jW (B.jB q)) '' d.slab

/-- The band and the product piece fill an open set. -/
theorem isOpen_outer : IsOpen (outer S) :=
  (Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt (bandOpens E.S).isOpen
    fun u hu => S.isLocalDiffeomorphAt_jS u hu).union
  (Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt d.slab.isOpen fun q hq =>
    (B.isLocalDiffeomorphAt_jB q hq).comp _ _ (S.isLocalDiffeomorph_jW _))

/-- The angle `2 u` of the band and `-2 θ` of the product piece, and `-1` elsewhere. -/
def turn : S.Y → ℂ :=
  extend (fun u : bandOpens E.S => S.jS u) (fun u => exp ((2 * u.1.1 : ℝ) * I))
    (extend (fun q : d.slab => S.jW (B.jB q)) (fun q => exp ((-2 * q.1.2 : ℝ) * I)) fun _ => -1)

/-- The angle on the band. -/
theorem turn_jS {u : ℝ × E.S} (hu : u ∈ bandOpens E.S) :
    turn S (S.jS u) = exp ((2 * u.1 : ℝ) * I) :=
  Injective.extend_apply (f := fun u : bandOpens E.S => S.jS u)
    (fun a b e => Subtype.ext (S.injOn_jS a.2 b.2 e)) _ _ ⟨u, hu⟩

/-- The angle on the product piece. -/
theorem turn_jB {q : Surface.standard g × ℝ} (hq : q ∈ d.slab) :
    turn S (S.jW (B.jB q)) = exp ((-2 * q.2 : ℝ) * I) := by
  have hinj := S.isOpenEmbedding_jW.injective
  by_cases hu : ∃ u : bandOpens E.S, S.jS u = S.jW (B.jB q)
  · obtain ⟨⟨⟨u, x⟩, hu⟩, e⟩ := hu
    have hu' := mem_bandOpens.1 hu
    rw [← e, turn_jS S hu]
    rcases lt_trichotomy u 0 with h0 | rfl | h0
    · have hs : -u ∈ Ioo 0 (π / 2) := ⟨neg_pos.2 h0, by linarith [hu'.1]⟩
      have h1 := S.jS_neg _ hs x
      rw [neg_neg, e] at h1
      rw [eq_angle_of_endMap_eq_jB B E γ.isSide_rPlus hs hq (hinj h1).symm, angle_one,
        neg_mul_neg]
    · exact absurd e (S.jS_zero_ne _ _)
    · have hs : u ∈ Ioo 0 (π / 2) := ⟨h0, hu'.2⟩
      rw [eq_angle_of_endMap_eq_jB B E' γ.isSide_rMinus hs hq
        (hinj (e.symm.trans (S.jS_pos _ hs x))).symm, angle_neg_one,
        show ((-2 * (π - u) : ℝ) : ℂ) * I = (2 * u : ℝ) * I - 2 * π * I by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  · rw [turn, extend_apply' _ _ _ hu]
    exact Injective.extend_apply (f := fun q : d.slab => S.jW (B.jB q))
      (fun a b e => Subtype.ext (B.injOn_jB a.2 b.2 (hinj e))) _ _ ⟨q, hq⟩

/-- The angle is `-1` outside the band and the product piece. -/
theorem turn_of_notMem {y : S.Y} (hy : y ∉ outer S) : turn S y = -1 := by
  rw [turn, extend_apply' _ _ _ (by exact fun ⟨u, e⟩ => hy (Or.inl ⟨u, u.prop, e⟩)),
    extend_apply' _ _ _ (by exact fun ⟨q, e⟩ => hy (Or.inr ⟨q, q.prop, e⟩))]

/-- The angle has values in the circle. -/
theorem norm_turn (y : S.Y) : ‖turn S y‖ = 1 := by
  rw [turn, extend]
  split_ifs
  · exact Complex.norm_exp_ofReal_mul_I _
  · rw [extend]
    split_ifs
    · exact Complex.norm_exp_ofReal_mul_I _
    · rw [norm_neg, norm_one]

/-- The angle is smooth on the band and on the product piece. -/
theorem contMDiffAt_turn {y : S.Y} (hy : y ∈ outer S) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (turn S) y := by
  have he : ∀ k : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => exp ((k * t : ℝ) * I) := fun k =>
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp.contMDiff
  rcases hy with ⟨u, hu, rfl⟩ | ⟨q, hq, rfl⟩
  · refine (S.isLocalDiffeomorphAt_jS u hu).contMDiffAt_comp_iff.1 ?_
    refine ((he 2 u.1).comp u contMDiffAt_fst).congr_of_eventuallyEq ?_
    filter_upwards [(bandOpens E.S).isOpen.mem_nhds hu] with v hv
    exact turn_jS S hv
  · refine ((B.isLocalDiffeomorphAt_jB q hq).comp _ _
      (S.isLocalDiffeomorph_jW _)).contMDiffAt_comp_iff.1 ?_
    refine ((he (-2) q.2).comp q contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [d.slab.isOpen.mem_nhds hq] with v hv
    exact turn_jB S hv

/-- The angle is `1` on the seam only. -/
theorem turn_eq_one_iff {y : S.Y} : turn S y = 1 ↔ ∃ x, S.jS (0, x) = y := by
  have hmid : ∀ x : E.S, ((0, x) : ℝ × E.S) ∈ bandOpens E.S := fun x =>
    mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨fun hy => ?_, ?_⟩
  · have h1 := congrArg Complex.re hy
    by_cases ho : y ∈ outer S
    · rcases ho with ⟨⟨u, x⟩, hu, rfl⟩ | ⟨q, hq, rfl⟩
      · have hu' := mem_bandOpens.1 hu
        rw [turn_jS S hu, Complex.exp_ofReal_mul_I_re, Complex.one_re,
          Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hu'.1, Real.pi_pos])
            (by linarith [hu'.2, Real.pi_pos])] at h1
        exact ⟨x, by rw [show u = 0 by linarith]⟩
      · have hq' := hq.2
        rw [turn_jB S hq, Complex.exp_ofReal_mul_I_re, Complex.one_re,
          Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hq'.2])
            (by linarith [hq'.1, Real.pi_pos])] at h1
        linarith [hq'.1]
    · rw [turn_of_notMem S ho] at h1
      norm_num at h1
  · rintro ⟨x, rfl⟩
    rw [turn_jS S (hmid x)]
    simp

/-- The angle is `-1` in the middle of the product piece. -/
theorem turn_middle {q : Surface.standard g} (hq : q ∈ d.punctured) :
    turn S (S.jW (B.jB (q, π / 2))) = -1 := by
  rw [turn_jB S ⟨hq, div_pos Real.pi_pos two_pos, half_lt_self Real.pi_pos⟩,
    show -2 * (π / 2) = -π by ring, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

/-- The angle is `-1` only in the middle of the product piece and outside. -/
theorem exists_of_turn_eq_neg_one {y : S.Y} (ho : y ∈ outer S) (hy : turn S y = -1) :
    ∃ q ∈ d.punctured, S.jW (B.jB (q, π / 2)) = y := by
  have h1 := congrArg Complex.re hy
  rcases ho with ⟨u, hu, rfl⟩ | ⟨⟨q, θ⟩, ⟨hq, hθ⟩, rfl⟩
  · have hu' := Real.cos_pos_of_mem_Ioo (mem_bandOpens.1 hu)
    rw [turn_jS S hu, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, Complex.neg_re,
      Complex.one_re] at h1
    nlinarith
  · rw [turn_jB S ⟨hq, hθ⟩, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg, Real.cos_two_mul,
      Complex.neg_re, Complex.one_re] at h1
    have h2 : Real.cos θ = Real.cos (π / 2) := by
      rw [Real.cos_pi_div_two]
      nlinarith
    obtain rfl := Real.injOn_cos ⟨hθ.1.le, hθ.2.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h2
    exact ⟨q, hq, rfl⟩

/-- Through each point of the band and of the product piece there is a line along which the angle
turns. -/
theorem exists_line {y : S.Y} (hy : y ∈ outer S) : ∃ κ : ℝ → S.Y,
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ κ 0 ∧ κ 0 = y ∧
      ∀ᶠ t in 𝓝 0, turn S (κ t) = exp ((2 * t : ℝ) * I) * turn S y := by
  rcases hy with ⟨⟨u, x⟩, hu, rfl⟩ | ⟨⟨q, θ⟩, hq, rfl⟩
  · have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ fun t : ℝ => (u + t, x) :=
      (contDiff_const.add contDiff_id).contMDiff.prodMk contMDiff_const
    refine ⟨fun t => S.jS (u + t, x), (S.isLocalDiffeomorphAt_jS _ hu).contMDiffAt.comp_of_eq
      hc.contMDiffAt (by rw [add_zero]), by simp only [add_zero], ?_⟩
    filter_upwards [hc.continuous.continuousAt.eventually ((bandOpens E.S).isOpen.mem_nhds
      (show (u + 0, x) ∈ bandOpens E.S by rwa [add_zero]))] with t ht
    rw [turn_jS S ht, turn_jS S hu, ← Complex.exp_add]
    push_cast
    ring_nf
  · have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun t : ℝ => (q, θ - t) :=
      contMDiff_const.prodMk (contDiff_const.sub contDiff_id).contMDiff
    refine ⟨fun t => S.jW (B.jB (q, θ - t)), ((B.isLocalDiffeomorphAt_jB _ hq).comp _ _
      (S.isLocalDiffeomorph_jW _)).contMDiffAt.comp_of_eq hc.contMDiffAt (by rw [sub_zero]),
      by simp only [sub_zero], ?_⟩
    filter_upwards [hc.continuous.continuousAt.eventually (d.slab.isOpen.mem_nhds
      (show (q, θ - 0) ∈ d.slab by rwa [sub_zero]))] with t ht
    rw [turn_jB S ht, turn_jB S hq, ← Complex.exp_add]
    push_cast
    ring_nf

/-- The boundary of `M` is in the band and in the product piece. -/
theorem inclM_mem_outer (hT : γ.tori = ∅) {m : M} (hm : m ∈ (𝓡∂ 3).boundary M) :
    S.inclM m ∈ outer S := by
  have hmid : ∀ x : E.S, S.jS (0, x) ∈ outer S := fun x => Or.inl ⟨_, mem_bandOpens.2
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩
  rcases Seam.point_cases hT m with hi | hp | hp | ⟨i, z, t, ht, rfl⟩
  · exact absurd rfl (((𝓡∂ 3).disjoint_interior_boundary (M := M)).ne_of_mem hi hm)
  · exact S.inclM_rPlus (y := ⟨m, hm⟩) hp ▸ hmid _
  · exact S.inclM_rMinus (y := ⟨m, hm⟩) hp ▸ hmid _
  · exact Or.inr ⟨_, ⟨d.band_mem_punctured i (by norm_num), Real.arccos_pos.2 ht.2,
      Real.arccos_lt_pi.2 ht.1⟩, (S.inclM_annulus_jB i z ht).symm⟩

end FurtherProofs.MonopoleKnot.Sides
