/-
The twist at a crossing circle, carried into a three-manifold by a chart at two antiparallel
strands of a link.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Kirby.CrossingCircle.Model
import Canon.Lemmas.Manifold.LocalRightInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The twist in a box at two antiparallel strands

A box of a link `L` is an embedding `Φ` of the window `|u| < 2`, `‖z‖ < 5` that meets `L` in the
two segments `z = 1` and `z = -1` alone, the first run backwards and the second forwards.  Its
crossing circle `Φ (0, 3 e^{iθ})` goes round both.  The twist of the window, extended by the
identity, is a bijection of the manifold that fixes the circle and is smooth with injective
differential off it, so it carries `L` to a link, the twisted link, and the complement of the
circle of the one onto that of the other.  Both links can be completed by the crossing circle.

## Main definitions

* `Kirby.CrossingCircle.window`: the domain of a box.
* `Kirby.CrossingCircle.IsBox`: the boxes of a link at two strands.
* `Kirby.CrossingCircle.twistMap`: the twist of the manifold.

## Main results

* `Kirby.CrossingCircle.IsBox.bijective_twistMap`, `Kirby.CrossingCircle.IsBox.contMDiffAt_twistMap`,
  `Kirby.CrossingCircle.IsBox.mfderiv_twistMap_injective`: the twist is a diffeomorphism off the
  crossing circle.
* `Kirby.CrossingCircle.IsBox.exists_twistedLink`: the twisted link.
* `Kirby.CrossingCircle.IsBox.exists_snoc`: the link with the crossing circle.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby.CrossingCircle

/-- The domain of a box. -/
def window : Set (ℝ × ℂ) := {p | |p.1| < 2 ∧ ‖p.2‖ < 5}

theorem isOpen_window : IsOpen window :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

/-- The part of the window that the twist moves. -/
def core : Set (ℝ × ℂ) := Icc (-1) 1 ×ˢ Metric.closedBall (0 : ℂ) 4

theorem isCompact_core : IsCompact core := isCompact_Icc.prod (isCompact_closedBall _ _)

theorem core_subset_window : core ⊆ window := fun p ⟨h1, h2⟩ =>
  ⟨by rcases h1 with ⟨h, h'⟩; rw [abs_lt]; constructor <;> linarith,
    by rw [mem_closedBall_zero_iff] at h2; linarith⟩

theorem crossingCircle_subset_core : crossingCircle ⊆ core := fun _ ⟨h1, h2⟩ =>
  ⟨by simp [h1], mem_closedBall_zero_iff.2 (h2.le.trans (by norm_num))⟩

theorem twist_of_notMem_core {p : ℝ × ℂ} (h : p ∉ core) : twist p = p := by
  by_cases h1 : |p.1| ≤ 1
  · refine twist_of_le_norm (le_of_lt ?_)
    by_contra h2
    exact h ⟨abs_le.1 h1, mem_closedBall_zero_iff.2 (not_lt.1 h2)⟩
  · exact twist_of_one_le (not_le.1 h1).le

theorem twist_mem_window_iff {p : ℝ × ℂ} : twist p ∈ window ↔ p ∈ window := by
  simp only [window, mem_ofPred_eq, twist_fst, and_congr_right_iff]
  intro _
  rcases lt_or_ge ‖p.2‖ 5 with h | h
  · exact iff_of_true ((norm_twist_le p).trans_lt h) h
  · rw [twist_of_le_norm (by linarith)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- An embedding `Φ` of the window meets the link `L` in the segments `z = 1`, in the component
`b` and against its direction, and `z = -1`, in the component `a` and along its direction,
alone. -/
structure IsBox {n : ℕ} (L : Knot.Link (𝓡 3) M n) (a b : Fin n) (Φ : ℝ × ℂ → M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ window
  injOn : InjOn Φ window
  bijective : ∀ p ∈ window, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p)
  inter : ∀ k t, ∀ p ∈ window, L k t = Φ p → (k = b ∧ p.2 = 1) ∨ (k = a ∧ p.2 = -1)
  segment_one : ∃ s r : ℝ, 0 < r ∧ ∀ u, |u| < 2 → Φ (u, 1) = L b (s - r * u)
  segment_neg_one : ∃ s r : ℝ, 0 < r ∧ ∀ u, |u| < 2 → Φ (u, -1) = L a (s + r * u)

open Classical in
/-- The twist of the window, extended by the identity. -/
def twistMap (Φ : ℝ × ℂ → M) (x : M) : M :=
  if x ∈ Φ '' window then Φ (twist (invFunOn Φ window x)) else x

namespace IsBox

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {a b : Fin n} {Φ : ℝ × ℂ → M} (h : IsBox L a b Φ)
include h

theorem invFunOn_apply {p : ℝ × ℂ} (hp : p ∈ window) : invFunOn Φ window (Φ p) = p :=
  h.injOn.leftInvOn_invFunOn hp

/-- Near the image of a point of the window the inverse of the box is smooth. -/
theorem exists_contMDiffAt_invFunOn {p : ℝ × ℂ} (hp : p ∈ window) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (invFunOn Φ window) (Φ p) ∧
      ∀ᶠ y in 𝓝 (Φ p), y ∈ Φ '' window := by
  obtain ⟨g, hg, hgs, hgr⟩ := Manifold.exists_contMDiffAt_rightInverse (by simp)
    (h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hp)) (h.bijective p hp)
  have hwin : ∀ᶠ y in 𝓝 (Φ p), g y ∈ window :=
    hgs.continuousAt.preimage_mem_nhds (by rw [hg]; exact isOpen_window.mem_nhds hp)
  refine ⟨hgs.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hgr, hwin] with y hy hy'
    conv_lhs => rw [← hy]
    exact h.invFunOn_apply hy'
  · filter_upwards [hgr, hwin] with y hy hy'
    exact ⟨g y, hy', hy⟩

theorem twistMap_apply {p : ℝ × ℂ} (hp : p ∈ window) : twistMap Φ (Φ p) = Φ (twist p) := by
  rw [twistMap, if_pos (mem_image_of_mem Φ hp), h.invFunOn_apply hp]

theorem twistMap_of_notMem {x : M} (hx : x ∉ Φ '' core) : twistMap Φ x = x := by
  by_cases hx' : x ∈ Φ '' window
  · obtain ⟨p, hp, rfl⟩ := hx'
    rw [h.twistMap_apply hp, twist_of_notMem_core fun hc => hx (mem_image_of_mem Φ hc)]
  · exact if_neg hx'

/-- The image of the moved part is closed. -/
theorem isClosed_image_core [T2Space M] : IsClosed (Φ '' core) :=
  (isCompact_core.image_of_continuousOn (h.contMDiffOn.continuousOn.mono core_subset_window)).isClosed

theorem bijective_twistMap : Bijective (twistMap Φ) := by
  have hin : ∀ x, twistMap Φ x ∈ Φ '' window ↔ x ∈ Φ '' window := fun x => by
    by_cases hx : x ∈ Φ '' window
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [h.twistMap_apply hp]
      exact iff_of_true (mem_image_of_mem Φ (twist_mem_window_iff.2 hp)) (mem_image_of_mem Φ hp)
    · rw [twistMap, if_neg hx]
  refine ⟨fun x y e => ?_, fun y => ?_⟩
  · by_cases hx : x ∈ Φ '' window
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := (hin y).1 (e ▸ (hin (Φ p)).2 (mem_image_of_mem Φ hp))
      rw [h.twistMap_apply hp, h.twistMap_apply hq] at e
      rw [twist_injective (h.injOn (twist_mem_window_iff.2 hp) (twist_mem_window_iff.2 hq) e)]
    · have hy : y ∉ Φ '' window := fun hy => hx ((hin x).1 (e ▸ (hin y).2 hy))
      rwa [twistMap, if_neg hx, twistMap, if_neg hy] at e
  · by_cases hy : y ∈ Φ '' window
    · obtain ⟨q, hq, rfl⟩ := hy
      obtain ⟨p, rfl⟩ := twist_surjective q
      exact ⟨Φ p, h.twistMap_apply (twist_mem_window_iff.1 hq)⟩
    · exact ⟨y, if_neg hy⟩

theorem twistMap_eventuallyEq_id [T2Space M] {x : M} (hx : x ∉ Φ '' core) :
    twistMap Φ =ᶠ[𝓝 x] id := by
  filter_upwards [h.isClosed_image_core.isOpen_compl.mem_nhds hx] with y hy
  exact h.twistMap_of_notMem hy

theorem twistMap_eventuallyEq_conj {p : ℝ × ℂ} (hp : p ∈ window) :
    twistMap Φ =ᶠ[𝓝 (Φ p)] Φ ∘ twist ∘ invFunOn Φ window := by
  filter_upwards [(h.exists_contMDiffAt_invFunOn hp).2] with y hy
  exact if_pos hy

/-- The twist is smooth off the crossing circle. -/
theorem contMDiffAt_twistMap [T2Space M] {x : M} (hx : x ∉ Φ '' crossingCircle) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (twistMap Φ) x := by
  by_cases hc : x ∈ Φ '' core
  · obtain ⟨p, hpc, rfl⟩ := hc
    have hp := core_subset_window hpc
    have ht : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ twist p :=
      (contDiffAt_twist fun hb => hx (mem_image_of_mem Φ hb)).contMDiffAt
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (h.twistMap_eventuallyEq_conj hp)
    refine ContMDiffAt.comp (g := Φ) (I' := 𝓘(ℝ, ℝ × ℂ)) (Φ p) ?_ ?_
    · rw [comp_apply, h.invFunOn_apply hp]
      exact h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds (twist_mem_window_iff.2 hp))
    · refine ContMDiffAt.comp (g := twist) (I' := 𝓘(ℝ, ℝ × ℂ)) (Φ p) ?_
        (h.exists_contMDiffAt_invFunOn hp).1
      rwa [h.invFunOn_apply hp]
  · exact contMDiffAt_id.congr_of_eventuallyEq (h.twistMap_eventuallyEq_id hc)

/-- The twist has injective differential off the crossing circle. -/
theorem mfderiv_twistMap_injective [T2Space M] {x : M} (hx : x ∉ Φ '' crossingCircle) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (twistMap Φ) x) := by
  by_cases hc : x ∈ Φ '' core
  · obtain ⟨p, hpc, rfl⟩ := hc
    have hp := core_subset_window hpc
    have hb : p ∉ crossingCircle := fun hb => hx (mem_image_of_mem Φ hb)
    obtain ⟨hinv, himg⟩ := h.exists_contMDiffAt_invFunOn hp
    have hi := h.invFunOn_apply hp
    have hi' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (invFunOn Φ window) (Φ p) :=
      hinv.mdifferentiableAt (by simp)
    have hΦ : ∀ q ∈ window, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ q := fun q hq =>
      (h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hq)).mdifferentiableAt (by simp)
    have ht : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) twist p :=
      ((contDiffAt_twist hb).differentiableAt (by simp)).mdifferentiableAt
    have h1 : Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (invFunOn Φ window) (Φ p)) := by
      have heq : Φ ∘ invFunOn Φ window =ᶠ[𝓝 (Φ p)] id := by
        filter_upwards [himg] with y hy
        exact invFunOn_eq hy
      have hid := (mfderiv_comp (Φ p) (hi.symm ▸ hΦ p hp) hi').symm.trans
        (heq.mfderiv_eq.trans mfderiv_id)
      exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ (invFunOn Φ window (Φ p)))
        fun v w e => (DFunLike.congr_fun hid v).symm.trans
          (Eq.trans e (DFunLike.congr_fun hid w))
    rw [(h.twistMap_eventuallyEq_conj hp).mfderiv_eq,
      mfderiv_comp (g := Φ) (I' := 𝓘(ℝ, ℝ × ℂ)) (Φ p) (by
        rw [comp_apply, hi]; exact hΦ _ (twist_mem_window_iff.2 hp))
        (MDifferentiableAt.comp (g := twist) (I' := 𝓘(ℝ, ℝ × ℂ)) (Φ p) (hi.symm ▸ ht) hi'),
      mfderiv_comp (g := twist) (I' := 𝓘(ℝ, ℝ × ℂ)) (Φ p) (hi.symm ▸ ht) hi',
      mfderiv_eq_fderiv]
    rw [comp_apply, hi]
    exact (h.bijective _ (twist_mem_window_iff.2 hp)).1.comp ((fderiv_twist_injective hb).comp h1)
  · rw [(h.twistMap_eventuallyEq_id hc).mfderiv_eq, mfderiv_id]
    exact injective_id

/-- The crossing circle misses the link. -/
theorem notMem_crossingCircle (k : Fin n) (t : ℝ) : L k t ∉ Φ '' crossingCircle := by
  rintro ⟨p, hp, e⟩
  rcases h.inter k t p (core_subset_window (crossingCircle_subset_core hp)) e.symm with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
    · have := hp.2
      rw [h2] at this
      norm_num at this

/-- The first strand goes to the switched position. -/
theorem twistMap_segment_one {u : ℝ} (hu : |u| < 2) :
    twistMap Φ (Φ (u, 1)) = Φ (u, twistFactor u) := by
  rw [h.twistMap_apply ⟨hu, by norm_num⟩, twist_strand u (by norm_num), one_mul]

/-- The second strand goes to the switched position. -/
theorem twistMap_segment_neg_one {u : ℝ} (hu : |u| < 2) :
    twistMap Φ (Φ (u, -1)) = Φ (u, -twistFactor u) := by
  rw [h.twistMap_apply ⟨hu, by norm_num⟩, twist_strand u (by norm_num), neg_one_mul]

/-- The twist carries a link that misses the crossing circle to a link. -/
theorem exists_twistedLink_of_notMem [T2Space M] {m : ℕ} {L₁ : Knot.Link (𝓡 3) M m}
    (hL₁ : ∀ k t, L₁ k t ∉ Φ '' crossingCircle) :
    ∃ L' : Knot.Link (𝓡 3) M m, ∀ k t, L' k t = twistMap Φ (L₁ k t) := by
  have := L₁.isManifold
  refine ⟨{ toFun := fun k t => twistMap Φ (L₁ k t)
            contMDiff' := fun k t =>
              (h.contMDiffAt_twistMap (hL₁ k t)).comp t (L₁.contMDiff' k t)
            periodic' := fun k t => congrArg _ (L₁.periodic' k t)
            mfderiv_ne_zero' := fun k t e => ?_
            injective' := fun i j s t e => L₁.injective' i j s t (h.bijective_twistMap.1 e) },
    fun _ _ => rfl⟩
  refine L₁.mfderiv_ne_zero' k t (ContinuousLinearMap.ext fun v =>
    h.mfderiv_twistMap_injective (hL₁ k t) ?_)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (L₁ k) t :=
    (L₁.contMDiff' k t).mdifferentiableAt (by simp)
  rw [show (fun s => twistMap Φ (L₁ k s)) = twistMap Φ ∘ L₁ k from rfl, mfderiv_comp t
    ((h.contMDiffAt_twistMap (hL₁ k t)).mdifferentiableAt (by simp)) h2] at e
  exact (DFunLike.congr_fun e v).trans
    (map_zero (mfderiv (𝓡 3) (𝓡 3) (twistMap Φ) (L₁ k t))).symm

/-- The twist carries the link to a link. -/
theorem exists_twistedLink [T2Space M] :
    ∃ L' : Knot.Link (𝓡 3) M n, ∀ k t, L' k t = twistMap Φ (L k t) :=
  h.exists_twistedLink_of_notMem h.notMem_crossingCircle

/-- The twist keeps the box. -/
theorem twistMap_mem_image_window {x : M} (hx : x ∈ Φ '' window) :
    twistMap Φ x ∈ Φ '' window := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [h.twistMap_apply hp]
  exact mem_image_of_mem Φ (twist_mem_window_iff.2 hp)

/-- The twist fixes the crossing circle. -/
theorem twistMap_of_mem_crossingCircle {x : M} (hx : x ∈ Φ '' crossingCircle) :
    twistMap Φ x = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [h.twistMap_apply (core_subset_window (crossingCircle_subset_core hp)),
    twist_of_mem_crossingCircle hp]

/-- The crossing circle completes a link that misses it, as its last component. -/
theorem exists_snoc {L' : Knot.Link (𝓡 3) M n} (hL' : ∀ k t, L' k t ∉ Φ '' crossingCircle) :
    ∃ K : Knot.Link (𝓡 3) M (n + 1), (∀ k t, K k.castSucc t = L' k t) ∧
      ∀ t : ℝ, K (Fin.last n) t = Φ (0, 3 * Complex.exp (t * Complex.I)) := by
  have := L.isManifold
  have := L.t2Space
  let c : ℝ → ℝ × ℂ := fun t => (0, 3 * Complex.exp (t * Complex.I))
  have hcb : ∀ t, c t ∈ crossingCircle := fun t => ⟨rfl, by simp [c, Complex.norm_exp_ofReal_mul_I]⟩
  have hcw : ∀ t, c t ∈ window := fun t => core_subset_window (crossingCircle_subset_core (hcb t))
  have hc : ∀ t : ℝ, HasDerivAt c (0, 3 * (Complex.exp (t * Complex.I) * Complex.I)) t := fun t =>
    (hasDerivAt_const t (0 : ℝ)).prodMk (by
      have h1 := ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp.const_mul (3 : ℂ)
      simpa using h1)
  have hcs : ContDiff ℝ ∞ c := contDiff_const.prodMk (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
  refine ⟨{ toFun := Fin.snoc (α := fun _ => ℝ → M) (fun k => L' k) (Φ ∘ c)
            contMDiff' := fun k => ?_
            periodic' := fun k => ?_
            mfderiv_ne_zero' := fun k => ?_
            injective' := fun i j => ?_ }, fun k t => by simp, fun t => by simp [c]⟩
  · cases k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact h.contMDiffOn.comp_contMDiff hcs.contMDiff hcw
    | cast k => rw [Fin.snoc_castSucc]; exact L'.contMDiff' k
  · cases k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      intro t
      simp only [comp_apply, c]
      congr 3
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      simp [Complex.exp_two_pi_mul_I]
    | cast k => rw [Fin.snoc_castSucc]; exact L'.periodic' k
  · cases k using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      intro t e
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) c t :=
        (hc t).differentiableAt.mdifferentiableAt
      rw [mfderiv_comp t ((h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds (hcw t)))
        |>.mdifferentiableAt (by simp)) h2] at e
      have h3 := (h.bijective _ (hcw t)).1
        ((congrArg (fun f => f (1 : ℝ)) e).trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ (c t))).symm)
      rw [mfderiv_eq_fderiv] at h3
      have h4 : fderiv ℝ c t (1 : ℝ) = 0 := h3
      rw [(hc t).hasFDerivAt.fderiv] at h4
      simpa using congrArg Prod.snd h4
    | cast k => rw [Fin.snoc_castSucc]; exact L'.mfderiv_ne_zero' k
  · intro s t
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, comp_apply]
        intro e
        have h1 := congrArg Prod.snd (h.injOn (hcw s) (hcw t) e)
        simp only [c, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at h1
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
        refine ⟨trivial, m, ?_⟩
        have := congrArg Complex.im hm
        simp at this
        linarith
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, comp_apply]
        intro e
        exact absurd ⟨c s, hcb s, e⟩ (hL' j t)
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, comp_apply]
        intro e
        exact absurd ⟨c t, hcb t, e.symm⟩ (hL' i s)
      | cast j =>
        simp only [Fin.snoc_castSucc]
        intro e
        obtain ⟨rfl, hm⟩ := L'.injective' i j s t e
        exact ⟨rfl, hm⟩

/-- The twisted link misses the crossing circle. -/
theorem twistMap_notMem_crossingCircle (k : Fin n) (t : ℝ) : twistMap Φ (L k t) ∉ Φ '' crossingCircle := by
  rintro ⟨p, hp, e⟩
  have hp' := core_subset_window (crossingCircle_subset_core hp)
  exact h.notMem_crossingCircle k t ⟨p, hp, h.bijective_twistMap.1
    (((h.twistMap_apply hp').trans (congrArg Φ (twist_of_mem_crossingCircle hp))).trans e)⟩

end IsBox

end Kirby.CrossingCircle

end
