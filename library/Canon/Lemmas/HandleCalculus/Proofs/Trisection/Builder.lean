/-
Walls built from a level, a side in it and an upper cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Walls
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutSlide

/-!
# Walls built from a level and a side

A level `{h = 0}` of a field above the zeros of index at most one, a function `ν` whose zero level
cuts a surface out of it, and a cut `v` above the zeros of index at most two which is positive on
`{h = 0, 0 ≤ ν}` give walls `h + δ ν`, `h` and the rounded minimum of `h + 2 δ ν` and `v`.  For
small `δ` and still smaller radius of rounding they form a wall system, with surface
`{h = 0, ν = 0}` and side `{h = 0, ν < 0}`; this is uniform along compact families.

## Main definitions and results

* `HandleCalculus.Trisect.IsCornerFamily X φ h ν v`: families of levels, sides and upper cuts.
* `HandleCalculus.Trisect.builtWalls h ν v δ η`: the walls.
* `HandleCalculus.Trisect.IsCornerFamily.exists_isThinScale`: small multiples `δ` are thin.
* `HandleCalculus.Trisect.IsCornerFamily.eventually_isWallSystem`: thin scales give wall systems.
* `HandleCalculus.Trisect.exists_isCornerFamily`: upper cuts completing levels and sides.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {P : Type*} [TopologicalSpace P]

/-- Along a family of convergent flows: levels `h` with the zeros of index at most one below,
sides `ν` transverse in them, and cuts `v` with the zeros of index at most two below which are
positive on the levels off the open sides. -/
structure IsCornerFamily (X : P → M → EuclideanSpace ℝ (Fin 4)) (φ : P → ℝ → M → M)
    (h ν v : P → M → ℝ) : Prop where
  /-- The flows converge. -/
  flow : ∀ p, IsConvergentFlow (X p) (φ p)
  /-- The levels are cuts. -/
  cut_level : IsCutFamily X h
  /-- The functions cutting out the sides. -/
  rated_side : IsRatedFamily X ν
  /-- The upper cuts. -/
  cut_top : IsCutFamily X v
  /-- The zeros below the levels have index at most one. -/
  level_neg_iff : ∀ p q i, IsLinearZero (X p) q i → (h p q < 0 ↔ i ≤ 1)
  /-- The zeros below the upper cuts have index at most two. -/
  top_neg_iff : ∀ p q i, IsLinearZero (X p) q i → (v p q < 0 ↔ i ≤ 2)
  /-- The surface is cut out transversely. -/
  indep : ∀ p x, h p x = 0 → ν p x = 0 → LinearIndependent ℝ
    ![differential (𝓡 4) 𝓘(ℝ, ℝ) (h p) x, differential (𝓡 4) 𝓘(ℝ, ℝ) (ν p) x]
  /-- The levels off the open sides are above the upper cuts. -/
  top_pos : ∀ p x, h p x = 0 → 0 ≤ ν p x → 0 < v p x

/-- The walls built from a level, a side and an upper cut at the scale `δ`, rounded at `η`. -/
def builtWalls (h ν v : M → ℝ) (δ η : ℝ) : WallTriple M where
  left x := h x + δ * ν x
  right := h
  top x := roundMin η (h x + 2 * δ * ν x) (v x)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The surface of built walls is where the level meets the zero level of the side. -/
theorem surface_builtWalls {h ν v : M → ℝ} {δ η : ℝ} (hδ : δ ≠ 0) :
    (builtWalls h ν v δ η).surface = {x | h x = 0 ∧ ν x = 0} := by
  ext x
  constructor
  · rintro ⟨h1 : h x + δ * ν x = 0, h2 : h x = 0⟩
    exact ⟨h2, by simpa [h2, hδ] using h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨show h x + δ * ν x = 0 by simp [h1, h2], h1⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The side of built walls is the given one. -/
theorem side_builtWalls {h ν v : M → ℝ} {δ η : ℝ} (hδ : 0 < δ) :
    (builtWalls h ν v δ η).side = {x | h x = 0 ∧ ν x < 0} := by
  ext x
  constructor
  · rintro ⟨h2 : h x = 0, h1 : h x + δ * ν x < 0⟩
    exact ⟨h2, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, show h x + δ * ν x < 0 by nlinarith⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- The differential of a perturbed function. -/
theorem differential_add_const_mul {u w : M → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u)
    (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w) (c : ℝ) (x : M) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => u y + c * w y) x =
      differential (𝓡 4) 𝓘(ℝ, ℝ) u x + c • differential (𝓡 4) 𝓘(ℝ, ℝ) w x := by
  have h1 := ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((hw x).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (h1.add (h2.const_smul c)).mfderiv

/-- A scale `δ` is thin: `h + δ ν` and `h + 2 δ ν` are cuts with the zeros of `h` below them and
the first level off the open side is above the upper cut. -/
structure IsThinScale (X : M → EuclideanSpace ℝ (Fin 4)) (h ν v : M → ℝ) (δ : ℝ) : Prop where
  /-- The scale is positive. -/
  pos : 0 < δ
  /-- The first wall is a cut. -/
  cut_left : IsFlowCut X fun x => h x + δ * ν x
  /-- The first wall has the zeros of the level below it. -/
  left_neg_iff : ∀ x, X x = 0 → (h x + δ * ν x < 0 ↔ h x < 0)
  /-- The wall before rounding is a cut. -/
  cut_double : IsFlowCut X fun x => h x + 2 * δ * ν x
  /-- The wall before rounding has the zeros of the level below it. -/
  double_neg_iff : ∀ x, X x = 0 → (h x + 2 * δ * ν x < 0 ↔ h x < 0)
  /-- The first wall off the open side is above the upper cut. -/
  top_pos : ∀ x, h x + δ * ν x = 0 → 0 ≤ ν x → 0 < v x

namespace IsCornerFamily

variable {X : P → M → EuclideanSpace ℝ (Fin 4)} {φ : P → ℝ → M → M} {h ν v : P → M → ℝ}
  [CompactSpace P] [CompactSpace M] (hc : IsCornerFamily X φ h ν v)
include hc

/-- All small scales are thin, uniformly along the family. -/
theorem exists_isThinScale :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ p, IsThinScale (X p) (h p) (ν p) (v p) δ := by
  have hflow := fun p => (hc.flow p).isFlow
  have hcut := hc.cut_level.eventually_add_mul hc.rated_side hflow
  have htop : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set (P × M)),
      h q.1 q.2 + δ * ν q.1 q.2 = 0 → 0 ≤ ν q.1 q.2 → 0 < v q.1 q.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    have hl : Continuous fun z : ℝ × P × M => h z.2.1 z.2.2 + z.1 * ν z.2.1 z.2.2 :=
      (hc.cut_level.continuous.comp continuous_snd).add
        (continuous_fst.mul (hc.rated_side.continuous.comp continuous_snd))
    rcases eq_or_ne (h q.1 q.2) 0 with h0 | h0
    · rcases le_or_gt 0 (ν q.1 q.2) with hn | hn
      · filter_upwards [((hc.cut_top.continuous.comp continuous_snd).tendsto
          ((0 : ℝ), q)).eventually (eventually_gt_nhds (hc.top_pos _ _ h0 hn))] with z hz
        exact fun _ _ => hz
      · filter_upwards [((hc.rated_side.continuous.comp continuous_snd).tendsto
          ((0 : ℝ), q)).eventually (eventually_lt_nhds hn)] with z hz
        exact fun _ hz' => absurd hz' hz.not_ge
    · filter_upwards [(hl.tendsto ((0 : ℝ), q)).eventually
        (eventually_ne_nhds (by simpa using h0))] with z hz
      exact fun hz' => absurd hz' hz
  have h2 : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (by simp)
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hcut.and ((h2.eventually hcut).and htop)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  refine ⟨δ₀, hδ₀, fun δ hδ p => ?_⟩
  obtain ⟨h1, hd, hv⟩ := hsub hδ
  exact ⟨hδ.1, (h1 p).1, (h1 p).2, (hd p).1, (hd p).2, fun x => hv (p, x) trivial⟩

/-- Thin scales and a small radius of rounding give wall systems. -/
theorem eventually_isWallSystem {δ : P → ℝ} (hδc : Continuous δ)
    (hδ : ∀ p, IsThinScale (X p) (h p) (ν p) (v p) (δ p)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p,
      IsWallSystem (X p) (φ p) (builtWalls (h p) (ν p) (v p) (δ p) η) := by
  have hflow := fun p => (hc.flow p).isFlow
  have hu : IsCutFamily X fun p x => h p x + 2 * δ p * ν p x :=
    ⟨hc.cut_level.add_mul hc.rated_side hflow (continuous_const.mul hδc),
      fun p => (hδ p).cut_double.pos⟩
  have hmin := hu.eventually_roundMin hc.cut_top hflow
  have htop : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q ∈ (univ : Set (P × M)),
      h q.1 q.2 + δ q.1 * ν q.1 q.2 = 0 → 0 ≤ ν q.1 q.2 → η < v q.1 q.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    have hl : Continuous fun z : ℝ × P × M => h z.2.1 z.2.2 + δ z.2.1 * ν z.2.1 z.2.2 :=
      (hc.cut_level.add_mul hc.rated_side hflow hδc).continuous.comp continuous_snd
    rcases eq_or_ne (h q.1 q.2 + δ q.1 * ν q.1 q.2) 0 with h0 | h0
    · rcases le_or_gt 0 (ν q.1 q.2) with hn | hn
      · filter_upwards [(continuous_fst.continuousAt (x := ((0 : ℝ), q))).eventually_lt
          (hc.cut_top.continuous.comp continuous_snd).continuousAt
          ((hδ q.1).top_pos _ h0 hn)] with z hz
        exact fun _ _ => hz
      · filter_upwards [((hc.rated_side.continuous.comp continuous_snd).tendsto
          ((0 : ℝ), q)).eventually (eventually_lt_nhds hn)] with z hz
        exact fun _ hz' => absurd hz' hz.not_ge
    · filter_upwards [(hl.tendsto ((0 : ℝ), q)).eventually (eventually_ne_nhds h0)] with z hz
      exact fun hz' => absurd hz' hz
  filter_upwards [hmin, htop.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with η hη hv (hη0 : 0 < η) p
  have hpos := (hδ p).pos
  refine { hc.flow p with
    cut_left := (hδ p).cut_left
    cut_right := hc.cut_level.isFlowCut p
    cut_top := (hη p).1
    left_neg_iff := fun q i hq => ((hδ p).left_neg_iff q hq.field_eq_zero).trans
      (hc.level_neg_iff p q i hq)
    right_neg_iff := hc.level_neg_iff p
    top_neg_iff := fun q i hq => ((hη p).2 q hq.field_eq_zero).trans ?_
    top_pos_of_neg := fun x hx hb => ?_
    top_neg_of_pos := fun x hx hb => ?_
    top_eq_near := fun x hx hy => ?_
    indep_left_right := fun x hx hy => ?_ }
  · rw [(hδ p).double_neg_iff q hq.field_eq_zero, hc.level_neg_iff p q i hq,
      hc.top_neg_iff p q i hq]
    omega
  · change h p x + δ p * ν p x = 0 at hx
    change h p x < 0 at hb
    have hn : 0 < ν p x := by nlinarith
    have hvx : η < v p x := hv (p, x) trivial hx hn.le
    exact roundMin_pos_left hη0 (by nlinarith) hvx
  · change h p x + δ p * ν p x = 0 at hx
    change 0 < h p x at hb
    exact (roundMin_le_left hη0).trans_lt (by nlinarith)
  · change h p x + δ p * ν p x = 0 at hx
    change h p x = 0 at hy
    have hn : ν p x = 0 := by
      rw [hy, zero_add] at hx
      exact (mul_eq_zero.1 hx).resolve_left hpos.ne'
    have hvx : η < v p x := hv (p, x) trivial (by simp [hy, hn]) hn.ge
    have hev := (((hδ p).cut_double.contMDiff.continuous.sub
      (hc.cut_top.contMDiff p).continuous).tendsto x).eventually
      (eventually_lt_nhds (b := -(η / 16)) (by simp [hy, hn]; linarith))
    filter_upwards [hev] with y hy' (hly : h p y + δ p * ν p y = 0)
    show roundMin η (h p y + 2 * δ p * ν p y) (v p y) = -h p y
    rw [roundMin_eq_left hη0 (by rw [Pi.sub_apply] at hy'; linarith)]
    linarith
  · change h p x + δ p * ν p x = 0 at hx
    change h p x = 0 at hy
    have hn : ν p x = 0 := by
      rw [hy, zero_add] at hx
      exact (mul_eq_zero.1 hx).resolve_left hpos.ne'
    show LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h p y + δ p * ν p y) x,
      differential (𝓡 4) 𝓘(ℝ, ℝ) (h p) x]
    rw [differential_add_const_mul (hc.cut_level.contMDiff p) (hc.rated_side.contMDiff p),
      LinearIndependent.pair_iff]
    intro s t hst
    have := LinearIndependent.pair_iff.1 (hc.indep p x hy hn) (s + t) (s * δ p)
      (by rw [← hst]; module)
    have hs : s = 0 := (mul_eq_zero.1 this.2).resolve_right hpos.ne'
    exact ⟨hs, by simpa [hs] using this.1⟩

end IsCornerFamily

/-- A family of corner data is pulled back along a continuous map of parameters. -/
theorem IsCornerFamily.comap {Q : Type*} [TopologicalSpace Q]
    {X : P → M → EuclideanSpace ℝ (Fin 4)} {φ : P → ℝ → M → M} {h ν v : P → M → ℝ}
    (hc : IsCornerFamily X φ h ν v) {f : Q → P} (hf : Continuous f) :
    IsCornerFamily (X ∘ f) (φ ∘ f) (h ∘ f) (ν ∘ f) (v ∘ f) := by
  have hq : Continuous fun q : Q × M => (f q.1, q.2) :=
    (hf.comp continuous_fst).prodMk continuous_snd
  exact
    { flow := fun q => hc.flow (f q)
      cut_level := ⟨⟨fun q => hc.cut_level.contMDiff (f q), hc.cut_level.continuous.comp hq,
        hc.cut_level.continuous_rate.comp hq⟩, fun q => hc.cut_level.pos (f q)⟩
      rated_side := ⟨fun q => hc.rated_side.contMDiff (f q), hc.rated_side.continuous.comp hq,
        hc.rated_side.continuous_rate.comp hq⟩
      cut_top := ⟨⟨fun q => hc.cut_top.contMDiff (f q), hc.cut_top.continuous.comp hq,
        hc.cut_top.continuous_rate.comp hq⟩, fun q => hc.cut_top.pos (f q)⟩
      level_neg_iff := fun q => hc.level_neg_iff (f q)
      top_neg_iff := fun q => hc.top_neg_iff (f q)
      indep := fun q => hc.indep (f q)
      top_pos := fun q => hc.top_pos (f q) }

/-- An upper cut moved far back along a fixed flow completes levels and sides to corner families, if
the orbits of the levels which end at zeros of index two start in the open sides. -/
theorem exists_isCornerFamily [CompactSpace P] [CompactSpace M] [T2Space M]
    {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} (hflow : IsConvergentFlow X φ)
    {h ν : P → M → ℝ} (hh : IsCutFamily (fun _ => X) h) (hν : IsRatedFamily (fun _ => X) ν)
    (hneg : ∀ p q i, IsLinearZero X q i → (h p q < 0 ↔ i ≤ 1))
    {v : M → ℝ} (hv : IsFlowCut X v) (hvneg : ∀ q i, IsLinearZero X q i → (v q < 0 ↔ i ≤ 2))
    (hindep : ∀ p x, h p x = 0 → ν p x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) (h p) x, differential (𝓡 4) 𝓘(ℝ, ℝ) (ν p) x])
    (hK : ∀ p y q, h p y = 0 → IsLinearZero X q 2 →
      Tendsto (fun t => φ t y) atTop (𝓝 q) → ν p y < 0) :
    ∃ S : ℝ, ∀ s, S ≤ s →
      IsCornerFamily (fun _ => X) (fun _ => φ) h ν fun _ x => v (φ s x) := by
  have hA : IsCompact {q : P × M | h q.1 q.2 = 0 ∧ 0 ≤ ν q.1 q.2} :=
    ((isClosed_eq hh.continuous continuous_const).inter
      (isClosed_le continuous_const hν.continuous)).isCompact
  obtain ⟨S, hS⟩ := hflow.exists_forall_pos hv (hA.image continuous_snd)
    fun y ⟨⟨p, _⟩, ⟨hy, hny⟩, e⟩ b hb htb => by
      subst e
      obtain ⟨i, hi⟩ := hflow.isLinearZero b hb
      have hpos : 0 < h p b := hflow.pos_of_tendsto (hh.isFlowCut p) hy.ge hb htb
      have h2 : i ≠ 2 := fun e => (hK p _ b hy (e ▸ hi) htb).not_ge hny
      refine (hv.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun hlt => ?_
      have h1 := (hvneg b i hi).1 hlt
      exact hpos.not_gt ((hneg p b i hi).2 (by omega))
  refine ⟨S, fun s hs => ⟨fun _ => hflow, hh, hν,
    isCutFamily_const hflow.contMDiff_field (hv.comp_flow hflow.isFlow s),
    hneg, fun _ q i hq => ?_, hindep, fun p x hx hn => hS s hs x ⟨(p, x), ⟨hx, hn⟩, rfl⟩⟩⟩
  rw [hflow.isFlow.eq_self_of_field_eq_zero hflow.contMDiff_field hq.field_eq_zero]
  exact hvneg q i hq

end HandleCalculus.Trisect

end
