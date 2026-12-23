/-
A closed curve that crosses a sphere in a closure by a disc once.
-/
import Canon.Lemmas.InstantonFloer.Admissible.StandardCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Arcs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.TwoArcs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.CrossingCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LoopCurve
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.Annulus
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.Copy
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.Strip
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.SphereMap
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Sutured.ClosureSurface
import Canon.Models.RiemannSphereOnePoint
import Mathlib.Analysis.Complex.Tietze

/-!
# A closed curve that crosses a sphere once

The piece of the flip manifold is closed up by a disc.  Two copies of this disc and the annulus in
the piece are a map of a sphere to the closure.  Since they do not separate the closure, a closed
curve crosses the sphere once and the surface of the closure once.

## Main results

* `FurtherProofs.DiscClosure.Hole.exists_sphere`: the map of the sphere.
* `FurtherProofs.DiscClosure.Hole.exists_oddCurve`: the curve.
-/

open Set Metric Function Filter Topology Complex Sutured FurtherProofs.InstantonKnot
open InstantonFloer.Admissible
open Canon.Models.RiemannSphereOnePoint (chartZero chartZero_coe)
open scoped Manifold ContDiff Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FurtherProofs.DiscClosure.Hole

variable {g : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] {h : Hole g A}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {o₀ : Manifold.Orientation (𝓡 3) h.flip} {e : M → h.flip}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY}

/-- **A map of the sphere** from the annulus in the piece and two copies of the disc that closes it
up. -/
theorem exists_sphere (hc : γ.IsSideCopy o₀ h.height h.sign e) (hT : C.genusT = 0) :
    ∃ (a : Circle → Circle) (f : C(OnePoint ℂ, Y)), Continuous a ∧ Injective a ∧
      (∀ v : ℂ, ‖v‖ ∈ Ioo (1 : ℝ) 2 → f v = strip C e (0, ‖v‖ - 1, a (circleArg v))) ∧
      ∀ q, f q ∈ C.inclT '' {p | (p.1 : ℝ) = 0} ∨ ∃ v : ℂ, q = v ∧ ‖v‖ ∈ Ioo (1 : ℝ) 2 := by
  let i : Fin γ.numAnnuli := ⟨0, (numAnnuli_eq_one hc).symm ▸ one_pos⟩
  obtain ⟨a, ha, hae⟩ := exists_suture_eq hc i
  -- the disc
  have hT' := C.isOfType
  rw [hT, numAnnuli_eq_one hc] at hT'
  obtain ⟨ε⟩ := hT'.nonempty_homeomorph_closedBall
  have : TietzeExtension.{0} C.T := .of_homeo ε
  obtain ⟨D, hD⟩ := ContinuousMap.exists_extension (e := fun z : Circle => (z : ℂ))
    (Continuous.isClosedEmbedding (X := Circle) continuous_subtype_val Subtype.val_injective)
    (C.edge i)
  let D' : C(ℂ, Y) := ⟨fun v => C.inclT (⟨0, by norm_num⟩, D v),
    C.inclT.continuous.comp (continuous_const.prodMk D.continuous)⟩
  let H : C(ℝ × Circle, Y) := ⟨fun q => strip C e (0, q.1, a q.2),
    (continuousOn_strip hc).comp_continuous (by fun_prop) fun _ => .inl rfl⟩
  have hH {t : ℝ} (ht : Circle.exp (2 * Real.pi * t) = 1) (z : Circle) : H (t, z) = D' z := by
    change sideMap C e (h.stripSpot (0, t, a z)) = C.inclT (⟨0, by norm_num⟩, D z)
    rw [stripSpot_end ht, ← hae, sideMap_apply hc, show D z = C.edge i z from
      ContinuousMap.congr_fun hD z, C.glue]
  obtain ⟨f, hf, hf'⟩ := exists_sphereMap D' H (hH (by simp)) (hH (by simp))
  refine ⟨a, f, a.continuous, ha.1, hf, fun q => (hf' q).imp_left ?_⟩
  rintro ⟨v, hv⟩
  exact ⟨_, rfl, hv⟩

/-- The middle of the strip. -/
theorem exp_half : Circle.exp (2 * Real.pi * (0 + 1 / 2)) = -1 := by
  rw [zero_add, mul_one_div, mul_div_cancel_left₀ _ two_ne_zero]
  exact Subtype.ext (by simp [Complex.exp_pi_mul_I])

variable [T2Space Y]

/-- **An arc that crosses the surface of the closure** and misses the sphere, and an arc that
crosses the sphere and misses the surface, are parts of one closed curve. -/
theorem exists_isCoreSystem (hc : γ.IsSideCopy o₀ h.height h.sign e) {w : Set Y}
    (hw : IsStandardCurve C w) (z : Circle) :
    ∃ (α : ℝ → Y) (κ : C(Circle, Y)), ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ α ∧ α 0 ∈ C.surface ∧
      Manifold.angularForm (𝓡 3) C.dual (α 0)
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α 0 (1 : ℝ)) ≠ 0 ∧
      Skein.Fibred.IsCoreSystem (𝓡 3)
        (fun (_ : Fin 1) t => κ (Circle.exp (2 * Real.pi * t))) ∧
      (∀ᶠ s in 𝓝 0, κ (Circle.exp (2 * Real.pi * s)) = α s) ∧
      (∀ᶠ s in 𝓝 0, κ (Circle.exp (2 * Real.pi * (s + 1 / 2))) = strip C e (s, 1 / 2, z)) ∧
      (∀ u, κ u ∈ C.surface ↔ u = 1) ∧ ∀ u, κ u ∈ middle C h.height e h.torus ↔ u = -1 := by
  have hm := isClosed_middle (C := C) hc isClosed_torus
  have hV := (C.isCompact_surface.isClosed.union hm).isOpen_compl
  have hVc := isConnected_compl (C := C) hc isClosed_torus (fun _ => sign_eq_zero_of_mem_torus)
    isConnected_diff ⟨0, (numAnnuli_eq_one hc).symm ▸ one_pos⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  -- the first arc
  obtain ⟨t₀, ht₀⟩ := hw.exists_inter_surface
  have h0 := ht₀.superset rfl
  obtain ⟨α, hα, hαe, hα0, hαw, -, hαv⟩ := exists_arc_of_isTransverseCurve hw.1 h0.1
  have hα0' : α 0 ∈ C.surface := hα0 ▸ h0.2
  have hα1 : α 0 ∉ middle C h.height e h.torus := by
    rw [hα0]
    rintro (⟨p, hp, hpt⟩ | ⟨y, ⟨hy, -⟩, hyt⟩)
    · have hp : (p.1 : ℝ) = 0 := hp
      have h1 := congrArg (fun p => (p.1 : ℝ)) (eq_of_inclT_eq (by rw [hp]; norm_num) hpt.symm)
      exact one_ne_zero (h1.trans hp)
    · obtain ⟨x, -, hx⟩ := exists_sideMap_eq (C := C) hc hy
      exact disjoint_left.1 (IsStandardCurve.disjoint_inclM hw) h0.1 ⟨x, hx.symm.trans hyt⟩
  have hαV : ∀ᶠ s in 𝓝[≠] 0, α s ∈ (C.surface ∪ middle C h.height e h.torus)ᶜ := by
    filter_upwards [nhdsWithin_le_nhds (hα.continuous.continuousAt.eventually
      (hm.isOpen_compl.mem_nhds hα1)), self_mem_nhdsWithin] with s h1 h2
    rintro (h3 | h3)
    · exact h2 (hαe.injective ((ht₀.subset ⟨hαw ⟨s, rfl⟩, h3⟩).trans hα0.symm))
    · exact h1 h3
  -- the second arc
  have hcos : Real.cos (2 * Real.pi * (1 / 2)) < 0 := cos_neg (by norm_num)
  have hβ (s : ℝ) : strip C e (s, 1 / 2, z) ∉ C.surface ∧
      (strip C e (s, 1 / 2, z) ∈ middle C h.height e h.torus ↔
        Circle.exp (Real.pi / 2 + s) = Circle.exp (Real.pi / 2)) := by
    have h1 := height_stripSpot_pos (h := h) (q := (s, 1 / 2, z)) hcos
    obtain ⟨x, hx, hxs⟩ := exists_sideMap_eq (C := C) hc h1.le
    rw [← hx, ← isInteriorPoint_iff hc] at h1
    rw [strip, hxs, inclM_mem_middle_iff hc h1, hx]
    exact ⟨inclM_notMem_surface h1, stripSpot_mem_torus_iff
      (strip_pos (h := h) (q := (s, 1 / 2, z)) (.inr hcos)).1⟩
  have hβV : ∀ᶠ s in 𝓝[≠] 0, strip C e (s, 1 / 2, z) ∈
      (C.surface ∪ middle C h.height e h.torus)ᶜ := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos one_pos) one_pos),
      self_mem_nhdsWithin] with s h1 h2
    rintro (h3 | h3)
    · exact (hβ s).1 h3
    · exact h2 (by simpa using eq_of_circleExp_eq ((hβ s).2.1 h3) (by
        rw [add_sub_cancel_left]
        linarith [abs_lt.2 h1, Real.pi_gt_three]))
  have hβ0 : strip C e (0, 1 / 2, z) ∈ middle C h.height e h.torus := (hβ 0).2.2 (by rw [add_zero])
  obtain ⟨κ, hκ, hκα, hκβ, hκV⟩ := exists_isCoreSystem_of_arcs hV
    (hV.isConnected_iff_isPathConnected.1 hVc)
    (.of_forall fun s => ⟨hα s, fun h1 => (hαv s).1 (by rw [h1]; rfl)⟩)
    ((Real.continuous_cos.continuousAt.eventually_ne (by simp)).mono fun s hs =>
      contMDiffAt_strip (C := C) hc hcos z hs) hαV hβV fun h1 => hα1 (h1 ▸ hβ0)
  have hκ1 : κ 1 = α 0 := by simpa using hκα.self_of_nhds
  have hκ2 : κ (-1) = strip C e (0, 1 / 2, z) := by
    rw [← exp_half]
    exact hκβ.self_of_nhds
  refine ⟨α, κ, hα, hα0', (hαv 0).2 ((C.dual_eq_one _).2 hα0'), hκ, hκα, hκβ, fun u => ?_,
    fun u => ?_⟩
  · refine ⟨fun hu => by_contra fun h1 => ?_, fun hu => hu ▸ hκ1 ▸ hα0'⟩
    by_cases h2 : u = -1
    · exact (hβ 0).1 (hκ2 ▸ h2 ▸ hu)
    · exact hκV u h1 h2 (.inl hu)
  · refine ⟨fun hu => by_contra fun h1 => ?_, fun hu => hu ▸ hκ2 ▸ hβ0⟩
    by_cases h2 : u = 1
    · exact hα1 (hκ1 ▸ h2 ▸ hu)
    · exact hκV u h2 h1 (.inr hu)

/-- **A closed curve that crosses a sphere once**, and the surface of the closure once. -/
theorem exists_oddCurve [CompactSpace Y] (hc : γ.IsSideCopy o₀ h.height h.sign e)
    (hT : C.genusT = 0) {w : Set Y} (hw : IsStandardCurve C w) :
    ∃ (c : C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯) (f : C(OnePoint ℂ, Y)) (q : OnePoint ℂ), IsEmbedding c ∧
      IsTransverseCurve (𝓡 3) C.dual (range c) ∧ (range c ∩ C.surface).ncard = 1 ∧
      (∀ p, f p ∈ range c ↔ p = q) ∧ CrossesAt (range c) f q := by
  obtain ⟨a, f, ha, hai, hf, hf'⟩ := exists_sphere hc hT
  obtain ⟨α, κ, hα, hα0, hαv, hκ, hκα, hκβ, hκS, hκV⟩ := exists_isCoreSystem hc hw (a 1)
  obtain ⟨c, hcc, hcκ⟩ := exists_isCircles_of_isCoreSystem hκ
  obtain rfl : κ = c := hcκ.symm
  have hci : Injective c := (hcc.isEmbedding 0).injective
  -- the crossing with the surface of the closure
  have hS : range c ∩ C.surface = {α 0} := by
    have h1 : c 1 = α 0 := by simpa using hκα.self_of_nhds
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨1, h1⟩, hα0⟩)
    rintro _ ⟨⟨u, rfl⟩, hu⟩
    rw [(hκS u).1 hu]
    exact h1
  have htr : IsTransverseCurve (𝓡 3) C.dual (range c) := by
    refine ⟨1, fun _ => c, hcc.isEmbedding, hcc.pairwise_disjoint, hcc.eq_iUnion, fun _ t =>
      ⟨hcc.mfderiv_ne_zero 0 t, fun h1 h2 => ?_⟩⟩
    have h3 : α 0 = c (Circle.exp t) :=
      (hS.subset ⟨mem_range_self _, (C.dual_eq_one _).1 h1⟩).symm
    obtain ⟨r, hr⟩ := hcc.isLocalCurve.exists_smul_eq (γ' := α) (t' := 0)
      ((c.contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp) t)
      (hα.mdifferentiable (by simp) 0) (.of_forall fun s => mem_range_self (Circle.exp s))
      (hκα.mono fun s hs => ⟨_, hs⟩) h3 (hcc.mfderiv_ne_zero 0 t)
    generalize (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = v at hαv hr
    rw [h3, ← hr] at hαv
    exact hαv ((angularForm_smul _ r).trans (mul_eq_zero_of_right r h2))
  -- the crossing with the sphere
  have h3 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  have h4 : circleArg (3 / 2) = 1 := by
    simpa using circleArg_ofReal_mul_coe (r := 3 / 2) (by norm_num) 1
  have hq : f ((3 / 2 : ℂ) : OnePoint ℂ) = strip C e (0, 1 / 2, a 1) := by
    rw [hf _ (by rw [h3]; norm_num), h3, h4]
    norm_num
  have h2 : c (-1) = strip C e (0, 1 / 2, a 1) := by
    rw [← exp_half]
    exact hκβ.self_of_nhds
  have hv {v : ℂ} (hv : ‖v‖ = 3 / 2) (h1 : circleArg v = 1) : v = 3 / 2 := by
    rw [← norm_mul_circleArg v, hv, h1]
    norm_num
  refine ⟨c, f, ((3 / 2 : ℂ) : OnePoint ℂ), hcc.isEmbedding 0, htr, ?_, fun p => ⟨?_, ?_⟩, ?_⟩
  · rw [hS, ncard_singleton]
  · rintro ⟨u, hu⟩
    have h5 (hp : f p ∈ middle C h.height e h.torus) : f p = strip C e (0, 1 / 2, a 1) := by
      rw [← hu, (hκV u).1 (hu ▸ hp)]
      exact h2
    rcases hf' p with hp | ⟨v, rfl, hv'⟩
    · have h6 := h5 (.inl hp)
      obtain ⟨x, -, hx⟩ := hp
      exact absurd (hx.trans h6) (inclT_ne_strip hc (by norm_num))
    · rw [hf v hv'] at h5
      have h6 := strip_pos (h := h) (q := (0, ‖v‖ - 1, a (circleArg v))) (.inl rfl)
      obtain ⟨-, h7, h8⟩ := eq_of_strip_eq hc (by norm_num)
        (.inl ⟨rfl, by linarith [hv'.1], by linarith [hv'.2]⟩) (by simp [Real.pi_pos])
        (h5 (.inr ⟨_, ⟨h6.2, (stripSpot_mem_torus_iff h6.1).2 (by rw [add_zero])⟩, rfl⟩)).symm
      rw [hv (by linarith) (hai h8).symm]
  · rintro rfl
    exact ⟨-1, h2.trans hq.symm⟩
  · have hb {p : ℝ × ℂ} (hp : p ∈ ball 0 (1 / 4)) :
        |p.1| < 1 / 4 ∧ ‖3 / 2 + p.2‖ - 1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp
      have h5 := abs_lt.1 ((abs_norm_sub_norm_le (3 / 2 + p.2) (3 / 2)).trans_lt
        ((add_sub_cancel_left (3 / 2) p.2).symm ▸ hp.2))
      exact ⟨hp.1, by constructor <;> linarith [h5.1, h5.2]⟩
    refine crossesAt_of_injOn (κ := c) hci (ε := 1 / 4) (b := 1 / 2) (J := fun p =>
      strip C e (p.1, ‖3 / 2 + p.2‖ - 1, a (circleArg (3 / 2 + p.2)))) (by norm_num) ?_ ?_ ?_ ?_
    · refine (continuousOn_strip hc).comp (fun p hp => ContinuousAt.continuousWithinAt ?_)
        fun p hp => .inr (cos_neg (hb hp).2)
      have h5 : 3 / 2 + p.2 ≠ 0 := norm_pos_iff.1 (by linarith [(hb hp).2.1])
      have h6 : Continuous fun p : ℝ × ℂ => 3 / 2 + p.2 := by fun_prop
      exact continuousAt_fst.prodMk ((h6.norm.sub continuous_const).continuousAt.prodMk
        (ha.continuousAt.comp (ContinuousAt.comp (f := fun p : ℝ × ℂ => 3 / 2 + p.2)
          (continuousAt_circleArg h5) h6.continuousAt)))
    · intro p hp p' hp' hpp'
      obtain ⟨h5, h6, h7⟩ := eq_of_strip_eq hc (hb hp).2 (.inr (hb hp').2) (by
        have h5 := abs_lt.1 (hb hp).1
        have h6 := abs_lt.1 (hb hp').1
        exact abs_lt.2 (by constructor <;> linarith [Real.pi_gt_three])) hpp'
      refine Prod.ext h5 (add_left_cancel (a := (3 / 2 : ℂ)) ?_)
      rw [← norm_mul_circleArg (3 / 2 + p.2), hai h7, sub_left_inj.1 h6, norm_mul_circleArg]
    · filter_upwards [hκβ] with s hs
      rw [add_zero, h3, h4]
      refine hs.trans ?_
      norm_num
    · filter_upwards [ball_mem_nhds 0 (show (0 : ℝ) < 1 / 4 by norm_num)] with v hv
      have h5 := (hb (p := (0, v)) (by simpa using hv)).2
      refine (hf (3 / 2 + v) ⟨by linarith [h5.1], by linarith [h5.2]⟩).symm.trans (congrArg f ?_)
      change _ = ((chartZero ((3 / 2 : ℂ) : OnePoint ℂ) + v : ℂ) : OnePoint ℂ)
      rw [chartZero_coe]

end FurtherProofs.DiscClosure.Hole

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
