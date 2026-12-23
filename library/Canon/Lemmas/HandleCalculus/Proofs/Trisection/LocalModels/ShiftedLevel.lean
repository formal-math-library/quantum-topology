/-
Built pieces seen from a shifted level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Built

/-!
# Shifted levels

At small scales the pieces built from a corner are carried to those built from the level moved down
by the multiple of the side given by the scale.  In the latter the first wall is the old level.

## Main results

* `HandleCalculus.Trisect.eventually_isCarried_shifted`: this, for all small scales and radii.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {A : Corner M}

/-- The level moved down by `δ` times the side. -/
def Corner.shifted (A : Corner M) (δ : ℝ) : Corner M :=
  ⟨fun x => A.level x - δ * A.side x, A.side, A.upper⟩

omit [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- The walls seen from the shifted level. -/
theorem Corner.walls_shifted (A : Corner M) (δ η : ℝ) :
    ((A.shifted δ).walls δ η).left = A.level ∧
      ((A.shifted δ).walls δ η).right = (fun x => A.level x - δ * A.side x) ∧
      ((A.shifted δ).walls δ η).top =
        fun x => roundMin η (A.level x + δ * A.side x) (A.upper x) := by
  refine ⟨funext fun x => ?_, rfl, funext fun x => ?_⟩
  · simp [Corner.walls, Corner.shifted, builtWalls]
  · simp only [Corner.walls, Corner.shifted, builtWalls]
    ring_nf

/-- At small scales and radii the built pieces are carried to those of the shifted level, and both
come from wall systems. -/
theorem eventually_isCarried_shifted (hA : A.IsOf X φ) (o : Manifold.Orientation (𝓡 4) M) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsBuilt X φ A (A.walls δ η).piece ∧
      IsWallSystem X φ ((A.shifted δ).walls δ η) ∧
      IsCarried o (A.walls δ η).piece ((A.shifted δ).walls δ η).piece := by
  have hflow := hA.flow ()
  have hh : IsFlowCut X A.level := hA.cut_level.isFlowCut ()
  have hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ A.side := hA.rated_side.contMDiff ()
  obtain ⟨δ₀, hδ₀, hthin⟩ := IsCornerFamily.exists_isThinScale hA
  have hcut := hA.cut_level.eventually_add_mul hA.rated_side fun _ => hflow.isFlow
  have htop : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set M),
      A.level x + c * A.side x = 0 → 0 ≤ A.side x → 0 < A.upper x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hl : Continuous fun z : ℝ × M => A.level z.2 + z.1 * A.side z.2 :=
      (hh.contMDiff.continuous.comp continuous_snd).add
        (continuous_fst.mul (hν.continuous.comp continuous_snd))
    have hsv : Continuous fun z : ℝ × M => A.upper z.2 :=
      ((hA.cut_top.contMDiff ()).continuous).comp continuous_snd
    rcases eq_or_ne (A.level x) 0 with h0 | h0
    · rcases le_or_gt 0 (A.side x) with hn | hn
      · filter_upwards [(hsv.tendsto ((0 : ℝ), x)).eventually
          (eventually_gt_nhds (hA.top_pos () x h0 hn))] with z hz
        exact fun _ _ => hz
      · filter_upwards [((hν.continuous.comp continuous_snd).tendsto ((0 : ℝ), x)).eventually
          (eventually_lt_nhds hn)] with z hz
        exact fun _ hz' => absurd hz' hz.not_ge
    · filter_upwards [(hl.tendsto ((0 : ℝ), x)).eventually
        (eventually_ne_nhds (by simpa using h0))] with z hz
      exact fun hz' => absurd hz' hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hcut.and htop)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ (half_pos hr))] with δ hδ
  have hδ1 : δ < δ₀ := hδ.2.trans_le (min_le_left _ _)
  have hδ2 : 2 * δ < r := by linarith [hδ.2.trans_le (min_le_right δ₀ (r / 2))]
  have hc : ∀ {c : ℝ}, |c| ≤ 2 * δ → IsFlowCut X (fun x => A.level x + c * A.side x) ∧
      (∀ x, X x = 0 → (A.level x + c * A.side x < 0 ↔ A.level x < 0)) ∧
      ∀ x, A.level x + c * A.side x = 0 → 0 ≤ A.side x → 0 < A.upper x := fun hc =>
    let h := hball (by simpa [Real.dist_eq] using hc.trans_lt hδ2)
    ⟨(h.1 ()).1, (h.1 ()).2, fun x => h.2 x trivial⟩
  have habs : ∀ (p : Icc (0 : ℝ) 1) {a : ℝ}, a ∈ Icc (0 : ℝ) 2 →
      |a * δ - p * δ| ≤ 2 * δ := fun p a ha => by
    rw [abs_le]
    constructor <;> nlinarith [p.2.1, p.2.2, ha.1, ha.2, hδ.1]
  have habs0 : ∀ p : Icc (0 : ℝ) 1, |-(p : ℝ) * δ| ≤ 2 * δ := fun p => by
    simpa [zero_mul, zero_sub] using habs p (a := 0) (by simp)
  set H : ℝ → M → ℝ := fun t x => A.level x + (-t * δ) * A.side x with hHdef
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => H q.1 q.2 :=
    (hh.contMDiff.comp contMDiff_snd).add
      (((contDiff_neg.mul contDiff_const).contMDiff.comp contMDiff_fst).mul
        (hν.comp contMDiff_snd))
  have hcomap := hA.comap (f := fun _ : Icc (0 : ℝ) 1 => ()) continuous_const
  have hfam : IsCornerFamily (fun _ : Icc (0 : ℝ) 1 => X) (fun _ => φ) (fun p => H p)
      (fun _ => A.side) fun _ => A.upper :=
    { hcomap with
      cut_level := ⟨hcomap.cut_level.add_mul hcomap.rated_side (fun _ => hflow.isFlow)
        ((continuous_subtype_val.neg).mul continuous_const), fun p =>
          ((hc (habs0 p)).1).pos⟩
      level_neg_iff := fun p q i hq =>
        ((hc (habs0 p)).2.1 q
          hq.field_eq_zero).trans (hA.level_neg_iff () q i hq)
      indep := fun p x hx hn => by
        have h0 : A.level x = 0 := by simpa [hHdef, hn] using hx
        have hi := LinearIndependent.pair_iff.1 (hA.indep () x h0 hn)
        rw [hHdef, differential_add_const_mul hh.contMDiff hν, LinearIndependent.pair_iff]
        intro s t hst
        obtain ⟨hs, ht⟩ := hi s (s * (-(p : ℝ) * δ) + t) (by rw [← hst]; module)
        exact ⟨hs, by simpa [hs] using ht⟩
      top_pos := fun p x hx hn =>
        (hc (habs0 p)).2.2 x hx hn }
  have hthin' : ∀ p : Icc (0 : ℝ) 1, IsThinScale X (H p) A.side A.upper δ := fun p => by
    have e1 : ∀ x, H p x + δ * A.side x = A.level x + (1 * δ - p * δ) * A.side x := fun x => by
      simp only [hHdef]; ring
    have e2 : ∀ x, H p x + 2 * δ * A.side x = A.level x + (2 * δ - p * δ) * A.side x :=
      fun x => by simp only [hHdef]; ring
    obtain ⟨h1, h2, h3⟩ := hc (habs p (a := 1) (by simp))
    obtain ⟨h4, h5, -⟩ := hc (habs p (a := 2) (by simp))
    have h0 := (hc (habs0 p)).2.1
    exact ⟨hδ.1, funext e1 ▸ h1, fun x hx => by rw [e1, h2 x hx]; exact (h0 x hx).symm,
      funext e2 ▸ h4, fun x hx => by rw [e2, h5 x hx]; exact (h0 x hx).symm,
      fun x hx => by rw [e1] at hx; exact h3 x hx⟩
  have hev := hfam.eventually_isWallSystem (δ := fun _ => δ) continuous_const hthin'
  obtain ⟨η₀, hη₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη
  have hsub' : ∀ η' ∈ Ioc 0 η, ∀ t ∈ Icc (0 : ℝ) 1,
      IsWallSystem X φ (builtWalls (H t) A.side A.upper δ η') := fun η' h' t ht =>
    hsub ⟨h'.1, h'.2.trans hη.2⟩ ⟨t, ht⟩
  have h0 : H 0 = A.level := funext fun x => by simp [hHdef]
  have h1 : H 1 = fun x => A.level x - δ * A.side x := funext fun x => by simp [hHdef]; ring
  have hW := hsub' η ⟨hη.1, le_rfl⟩
  refine ⟨⟨hA, δ, η, ⟨hη.1, hδ.1, fun δ' h' => hthin δ' ⟨h'.1, h'.2.trans hδ1.le⟩ (),
    fun η' h' => ?_⟩, rfl⟩, ?_, ?_⟩
  · have := hsub' η' h' 0 (by simp)
    rwa [h0] at this
  · have := hW 1 (by simp)
    rwa [h1] at this
  · have := isCarried_of_family (H := H) (N := fun _ => A.side) (V := fun _ => A.upper)
      (d := fun _ => δ) (e := fun _ => η) hH (hν.comp contMDiff_snd)
      ((hA.cut_top.contMDiff ()).comp contMDiff_snd) contDiff_const contDiff_const
      (fun _ => hη.1.ne') hW o
    rwa [h0, h1] at this

end HandleCalculus.Trisect

end
