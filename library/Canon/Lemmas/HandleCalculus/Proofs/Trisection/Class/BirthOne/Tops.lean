/-
Built pieces seen from a level between the first two walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Built

/-!
# Centred levels

With the level `h - b ν` and the scale `2 b` the first two built walls are `h ± b ν`.  The built
pieces of `⟨h, ν, v⟩` are carried to those of these walls for small `b`.  Conversely a wall system
with these first two walls whose third is at most `h + 3 b ν` where the first is not negative is
carried to built pieces of `⟨h, ν, v⟩` for an upper cut `v`.

## Main results

* `HandleCalculus.Trisect.IsBuilt.eventually_isCarried_centred`: from built pieces.
* `HandleCalculus.Trisect.IsWallSystem.exists_isBuilt_centred`: back to built pieces.
-/

noncomputable section

open Set Filter Canon Bridge.HeegaardStable
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h ν v : M → ℝ}

omit [T2Space M] in
/-- The corners whose levels differ by small multiples of the side form a family. -/
theorem Corner.IsOf.exists_isCornerFamily_shift (hA : (Corner.mk h ν v).IsOf X φ) :
    ∃ r : ℝ, 0 < r ∧ IsCornerFamily (fun _ : Icc (-r) r => X) (fun _ => φ)
      (fun c x => h x + (c : ℝ) * ν x) (fun _ => ν) fun _ => v := by
  have hflow := hA.flow ()
  have hh : IsFlowCut X h := hA.cut_level.isFlowCut ()
  have hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν := hA.rated_side.contMDiff ()
  have hv : Continuous v := (hA.cut_top.contMDiff ()).continuous
  have htop : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set M),
      h x + c * ν x = 0 → 0 ≤ ν x → 0 < v x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hl : Continuous fun z : ℝ × M => h z.2 + z.1 * ν z.2 :=
      (hh.contMDiff.continuous.comp continuous_snd).add
        (continuous_fst.mul (hν.continuous.comp continuous_snd))
    rcases eq_or_ne (h x) 0 with h0 | h0
    · rcases le_or_gt 0 (ν x) with hn | hn
      · filter_upwards [((hv.comp continuous_snd).tendsto ((0 : ℝ), x)).eventually
          (eventually_gt_nhds (hA.top_pos () x h0 hn))] with z hz
        exact fun _ _ => hz
      · filter_upwards [((hν.continuous.comp continuous_snd).tendsto ((0 : ℝ), x)).eventually
          (eventually_lt_nhds hn)] with z hz
        exact fun _ hz' => absurd hz' hz.not_ge
    · filter_upwards [(hl.tendsto ((0 : ℝ), x)).eventually
        (eventually_ne_nhds (by simpa using h0))] with z hz
      exact fun hz' => absurd hz' hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hA.cut_level.eventually_add_mul hA.rated_side fun _ => hflow.isFlow).and htop)
  have hc := fun c : Icc (-(r / 2)) (r / 2) => hball (y := (c : ℝ)) (by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 c.2).trans_lt (half_lt_self hr))
  have hX := hflow.contMDiff_field
  refine ⟨r / 2, half_pos hr,
    { flow := fun _ => hflow
      cut_level := ⟨(isRatedFamily_const hX hh.contMDiff).add_mul (isRatedFamily_const hX hν)
        (fun _ => hflow.isFlow) continuous_subtype_val, fun c => ((hc c).1 ()).1.pos⟩
      rated_side := isRatedFamily_const hX hν
      cut_top := isCutFamily_const hX (hA.cut_top.isFlowCut ())
      level_neg_iff := fun c q i hq =>
        (((hc c).1 ()).2 q hq.field_eq_zero).trans (hA.level_neg_iff () q i hq)
      top_neg_iff := fun _ => hA.top_neg_iff ()
      indep := fun c x hx hn => ?_
      top_pos := fun c x => (hc c).2 x trivial }⟩
  have h0 : h x = 0 := by simpa [hn] using hx
  have hi := LinearIndependent.pair_iff.1 (hA.indep () x h0 hn)
  rw [differential_add_const_mul hh.contMDiff hν, LinearIndependent.pair_iff]
  intro s t hst
  obtain ⟨hs, ht⟩ := hi s (s * (c : ℝ) + t) (by rw [← hst]; module)
  exact ⟨hs, by simpa [hs] using ht⟩

/-- **From built pieces**: for small `b` and smaller radii they are carried to the pieces of the
walls built from the level `h - b ν` at the scale `2 b`, a wall system. -/
theorem IsBuilt.eventually_isCarried_centred {T : Fin 3 → Set M}
    (hT : IsBuilt X φ ⟨h, ν, v⟩ T) (o : Manifold.Orientation (𝓡 4) M) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsWallSystem X φ (builtWalls (fun x => h x - b * ν x) ν v (2 * b) η) ∧
        IsCarried o T (builtWalls (fun x => h x - b * ν x) ν v (2 * b) η).piece := by
  have hA := hT.1
  obtain ⟨r, hr, hfam⟩ := hA.exists_isCornerFamily_shift
  obtain ⟨δ₀, hδ₀, hthin⟩ := hfam.exists_isThinScale
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr (half_pos hδ₀))] with b hb
  obtain ⟨hb0, hb'⟩ := hb
  rw [lt_min_iff] at hb'
  set f : Icc (0 : ℝ) 1 → Icc (-r) r := fun t =>
    ⟨-(t : ℝ) * b, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
  have hev := (hfam.comap (f := f) (by fun_prop)).eventually_isWallSystem
    (δ := fun _ => 2 * b) continuous_const
    fun t => hthin (2 * b) ⟨by linarith, by linarith⟩ (f t)
  obtain ⟨η₀, hη₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη
  have hW : ∀ η' ∈ Ioc 0 η, ∀ t ∈ Icc (0 : ℝ) 1,
      IsWallSystem X φ (builtWalls (fun x => h x + -t * b * ν x) ν v (2 * b) η') :=
    fun η' h' t ht => hsub ⟨h'.1, h'.2.trans hη.2⟩ ⟨t, ht⟩
  have h0 : (fun x => h x + -(0 : ℝ) * b * ν x) = h := funext fun x => by ring
  have h1 : (fun x => h x + -(1 : ℝ) * b * ν x) = fun x => h x - b * ν x :=
    funext fun x => by ring
  have hbuilt : IsBuilt X φ ⟨h, ν, v⟩ (builtWalls h ν v (2 * b) η).piece := by
    refine ⟨hA, 2 * b, η, ⟨hη.1, by linarith, fun δ' h' => ?_, fun η' h' => ?_⟩, rfl⟩
    · simpa using hthin δ' ⟨h'.1, h'.2.trans (by linarith)⟩ ⟨0, by simp [hr.le]⟩
    · have := hW η' h' 0 (by simp)
      rwa [h0] at this
  have hlast := hW η ⟨hη.1, le_rfl⟩ 1 (by simp)
  have hhs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h := hA.cut_level.contMDiff ()
  have hνs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν := hA.rated_side.contMDiff ()
  have hvs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ v := hA.cut_top.contMDiff ()
  have hcar := isCarried_of_family (H := fun t x => h x + -t * b * ν x) (N := fun _ => ν)
    (V := fun _ => v) (d := fun _ => 2 * b) (e := fun _ => η)
    ((hhs.comp contMDiff_snd).add
      (((contDiff_neg.mul contDiff_const).contMDiff.comp contMDiff_fst).mul
        (hνs.comp contMDiff_snd)))
    (hνs.comp contMDiff_snd) (hvs.comp contMDiff_snd) contDiff_const contDiff_const
    (fun _ => hη.1.ne') (hW η ⟨hη.1, le_rfl⟩) o
  rw [h0, h1] at hcar
  rw [h1] at hlast
  exact ⟨hlast, (hT.isCarried_self hbuilt o).trans hcar⟩

omit [T2Space M] in
/-- Near the zero level of a cut the field raises it. -/
theorem eventually_rate_pos_near (hflow : IsConvergentFlow X φ) {u : M → ℝ} (hu : IsFlowCut X u) :
    ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ x, |u x| ≤ 3 * κ →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) u x (X x) := by
  have key : ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set M), |u x| ≤ 3 * κ →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) u x (X x) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    rcases eq_or_ne (u x) 0 with h0 | h0
    · filter_upwards [(((continuous_differential_apply hflow.contMDiff_field hu.contMDiff).comp
        continuous_snd).tendsto ((0 : ℝ), x)).eventually
          (eventually_gt_nhds (hu.pos x h0))] with z hz
      exact fun _ => hz
    · filter_upwards [((continuous_const.mul continuous_fst).continuousAt
        (x := ((0 : ℝ), x))).eventually_lt
        (hu.contMDiff.continuous.comp continuous_snd).abs.continuousAt
        (show 3 * (0 : ℝ) < |u x| by simpa using h0)] with z hz
      exact fun hz' => absurd hz' hz.not_ge
  filter_upwards [key] with κ hκ x using hκ x trivial

omit [CompactSpace M] [T2Space M] in
/-- Adding a constant keeps the rate along a flow. -/
theorem rate_add_const (hφ : IsFlowOf φ X) {u : M → ℝ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (κ : ℝ) (x : M) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => u y + κ) x (X x) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) u x (X x) := by
  have d1 := hφ.hasDerivAt_comp (hu.mdifferentiable (by simp)) x 0
  rw [hφ.map_zero] at d1
  exact hφ.differential_eq_of_hasDerivAt (hu.add contMDiff_const) (d1.add_const κ)

omit [CompactSpace M] [T2Space M] in
/-- The third wall of a wall system may move straight to its rounded minimum with `h + 3 b ν` after
a small raise, if it is at most `h + 3 b ν` where the first wall is not negative. -/
theorem IsWallSystem.isRegular_centred {W : WallTriple M} (hW : IsWallSystem X φ W) {κ η c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hη : 0 < η) (hηκ : η < κ)
    (htop : ∀ x, |W.top x| ≤ 3 * κ → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x (X x))
    (hdbl : ∀ x, |2 * W.left x - W.right x| ≤ 3 * κ →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => 2 * W.left y - W.right y) x (X x))
    (hle : ∀ x, 0 ≤ W.left x → W.top x ≤ 2 * W.left x - W.right x) :
    (WallTriple.mk W.left W.right fun x => (1 - c) * W.top x +
      c * roundMin η (2 * W.left x - W.right x) (W.top x + κ)).IsRegular := by
  have hflow := hW.isFlow
  have hl := hW.cut_left.contMDiff
  have hr := hW.cut_right.contMDiff
  have ht := hW.cut_top.contMDiff
  set d : M → ℝ := fun x => 2 * W.left x - W.right x with hddef
  set R : M → ℝ := fun x => roundMin η (d x) (W.top x + κ) with hRdef
  have hds : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ d := (contMDiff_const.mul hl).sub hr
  have htκ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => W.top x + κ := ht.add contMDiff_const
  have hRs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ R := contMDiff_roundMin hds htκ η
  have hTs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => (1 - c) * W.top x + c * R x :=
    (contMDiff_const.mul ht).add (contMDiff_const.mul hRs)
  obtain ⟨hc0, hc1⟩ := hc
  have hmix : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - c) * a + c * b := fun {a b} ha hb => by
    rcases hc0.eq_or_lt with e | e
    · subst e; simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hc1) ha.le) (mul_pos e hb)
  -- the rates along the field
  have hsum : ∀ x, differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => (1 - c) * W.top y + c * R y) x (X x) =
      (1 - c) * differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x (X x) +
        c * differential (𝓡 4) 𝓘(ℝ, ℝ) R x (X x) := differential_combination hflow ht hRs _ _
  have hlift := rate_add_const hflow ht κ
  have hsurf : ∀ x, W.left x = 0 → W.right x = 0 → R =ᶠ[𝓝 x] d := fun x ha hb => by
    have h0 : W.top x = 0 := by rw [(hW.top_eq_near x ha hb).self_of_nhds ha, hb, neg_zero]
    filter_upwards [((hds.continuous.sub htκ.continuous).tendsto x).eventually
      (eventually_lt_nhds (b := -(η / 16)) (by simp [hddef, ha, hb, h0]; linarith))] with y hy
    exact roundMin_eq_left hη (by rw [Pi.sub_apply] at hy; linarith)
  exact
    { contMDiff_left := hl
      contMDiff_right := hr
      contMDiff_top := hTs
      left_ne_zero := hW.isRegular.left_ne_zero
      right_ne_zero := hW.isRegular.right_ne_zero
      top_ne_zero := fun x (hx : (1 - c) * W.top x + c * R x = 0) ha e => by
        have hlo : W.top x - η / 16 ≤ R x :=
          le_trans (by linarith [le_min (hle x ha) (show W.top x ≤ W.top x + κ by linarith)])
            (min_sub_le_roundMin hη)
        have hhi : R x ≤ W.top x + κ := roundMin_le_right hη
        have t1 : W.top x ≤ η / 16 := by nlinarith
        have t2 : -κ ≤ W.top x := by nlinarith
        have hC := htop x (abs_le.2 ⟨by linarith, by linarith⟩)
        suffices hR : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) R x (X x) by
          have := hmix hC hR
          rw [← hsum, e] at this
          exact lt_irrefl _ this
        rw [differential_roundMin hflow hds htκ hη.ne', hlift]
        obtain ⟨hk0, hk1⟩ := isRamp_ramp.deriv_mem ((d x - (W.top x + κ)) / η)
        rcases hk1.eq_or_lt with e1 | hlt
        · rw [e1]; simpa using hC
        have hw : (d x - (W.top x + κ)) / η < 1 / 16 := lt_of_not_ge fun h16 =>
          hlt.ne (isRamp_ramp.deriv_eq_one_of_eq_self (ramp_eq_self h16))
        rw [div_lt_iff₀ hη] at hw
        have hD := hdbl x (abs_le.2 ⟨by linarith [hle x ha], by linarith [show d x = _ from rfl]⟩)
        exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) hD) (mul_nonneg hk0 hC.le)
      top_pos_of_neg := fun x (ha : W.left x = 0) (hb : W.right x < 0) => by
        have h0 := hW.top_pos_of_neg x ha hb
        exact hmix h0 (roundMin_pos_left hη (show 0 < d x by simp only [d]; linarith)
          (by linarith))
      top_neg_of_pos := fun x (ha : W.left x = 0) (hb : 0 < W.right x) => by
        have h0 := hW.top_neg_of_pos x ha hb
        have hR : R x ≤ d x := roundMin_le_left hη
        show (1 - c) * W.top x + c * R x < 0
        have := hmix (neg_pos.2 h0) (show 0 < -R x by simp only [d] at hR; linarith)
        linarith
      top_eq_near := fun x ha hb => by
        filter_upwards [hW.top_eq_near x ha hb, hsurf x ha hb] with y h1 h2 (hy : W.left y = 0)
        show (1 - c) * W.top y + c * R y = -W.right y
        rw [h1 hy, h2, hddef]
        simp only [hy]
        ring
      top_nonpos := fun x (ha : W.left x ≤ 0) (hb : 0 ≤ W.right x) => by
        have hR : R x ≤ d x := roundMin_le_left hη
        simp only [d] at hR
        show (1 - c) * W.top x + c * R x ≤ 0
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc1) (hW.top_nonpos ha hb))
          (mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith))
      top_pos := fun x (ha : 0 < W.left x) (hb : W.right x ≤ 0) =>
        hmix (hW.top_pos ha hb) (roundMin_pos_left hη (show 0 < d x by simp only [d]; linarith)
          (by linarith [hW.top_pos ha hb]))
      indep_left_right := hW.indep_left_right
      indep_right_top := fun x (ha : W.left x = 0) (hb : W.right x = 0) => by
        set A := differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x
        set B := differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x
        set C := differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x
        have hA : 0 < A (X x) := hW.cut_left.pos x ha
        have hB : 0 < B (X x) := hW.cut_right.pos x hb
        have h0 : W.top x = 0 := by rw [(hW.top_eq_near x ha hb).self_of_nhds ha, hb, neg_zero]
        have hC : 0 < C (X x) := hW.cut_top.pos x h0
        -- the third differential is the negative of the second plus a multiple of the first
        set γ := (C (X x) + B (X x)) / A (X x)
        have hγ : 0 < γ := div_pos (add_pos hC hB) hA
        have hCAB : C = γ • A - B := ContinuousLinearMap.ext fun w => by
          have := differential_add_eq_zero_of_eq_neg hl hr ht (hW.top_eq_near x ha hb) ha hA.ne'
            (v := w - (A w / A (X x)) • X x)
            (by simp only [map_sub, map_smul, smul_eq_mul]; rw [div_mul_cancel₀ _ hA.ne']; ring)
          simp only [map_sub, map_smul, smul_eq_mul] at this
          show C w = γ * A w - B w
          simp only [γ]
          field_simp at this ⊢
          linarith
        have hT : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => (1 - c) * W.top y + c * R y) x =
            (1 - c) • C + c • ((2 : ℝ) • A - B) := by
          have hd : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u → HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ)
              u x (differential (𝓡 4) 𝓘(ℝ, ℝ) u x) :=
            fun hu => ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt
          have hD : differential (𝓡 4) 𝓘(ℝ, ℝ) R x = (2 : ℝ) • A - B := by
            rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) R x = differential (𝓡 4) 𝓘(ℝ, ℝ) d x from
              (hsurf x ha hb).mfderiv_eq]
            exact (((hd hl).const_smul (2 : ℝ)).sub (hd hr)).mfderiv
          rw [← hD]
          exact (((hd ht).const_smul (1 - c)).add ((hd hRs).const_smul c)).mfderiv
        rw [hT, LinearIndependent.pair_iff]
        intro p q hpq
        rw [hCAB] at hpq
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hW.indep_left_right x ha hb)
          (q * ((1 - c) * γ + c * 2)) (p - q) (by rw [← hpq]; module)
        have hpos : 0 < (1 - c) * γ + c * 2 := hmix hγ two_pos
        have hq : q = 0 := (mul_eq_zero.1 h1).resolve_right hpos.ne'
        exact ⟨by linarith, hq⟩ }

/-- **Back to built pieces**: a wall system with the first two walls `h ± b ν` and the third at
most `h + 3 b ν` where the first is not negative is carried to built pieces over `h` and `ν`, if
the functions `h + c b ν`, `c ∈ [-1, 3]`, are cuts with the zeros of `h` below them. -/
theorem IsWallSystem.exists_isBuilt_centred {W : WallTriple M} (hW : IsWallSystem X φ W) {b : ℝ}
    (hb : 0 < b) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h) (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν)
    (hleft : ∀ x, W.left x = h x + b * ν x) (hright : ∀ x, W.right x = h x - b * ν x)
    (hcut : ∀ c ∈ Icc (-1 : ℝ) 3, IsFlowCut X (fun x => h x + c * b * ν x) ∧
      ∀ x, X x = 0 → (h x + c * b * ν x < 0 ↔ h x < 0))
    (hle : ∀ x, 0 ≤ W.left x → W.top x ≤ 2 * W.left x - W.right x)
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ (v : M → ℝ) (T : Fin 3 → Set M), IsBuilt X φ ⟨h, ν, v⟩ T ∧ IsCarried o W.piece T := by
  have hflow := hW.toIsConvergentFlow
  have hX := hflow.contMDiff_field
  have hd3 : IsFlowCut X fun x => 2 * W.left x - W.right x := by
    have e : (fun x => 2 * W.left x - W.right x) = fun x => h x + 3 * b * ν x :=
      funext fun x => by rw [hleft, hright]; ring
    exact e ▸ (hcut 3 (by norm_num)).1
  obtain ⟨κ, ⟨hκt, hκd⟩, hκ0 : 0 < κ⟩ := ((((eventually_rate_pos_near hflow hW.cut_top).and
    (eventually_rate_pos_near hflow hd3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set v : M → ℝ := fun x => W.top x + κ
  have hvs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ v := hW.cut_top.contMDiff.add contMDiff_const
  have hvrate : ∀ x, differential (𝓡 4) 𝓘(ℝ, ℝ) v x (X x) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x (X x) :=
    rate_add_const hflow.isFlow hW.cut_top.contMDiff κ
  have hv : IsFlowCut X v := ⟨hvs, fun x hx => by
    rw [hvrate]
    exact hκt x (abs_le.2 ⟨by simp only [v] at hx; linarith, by simp only [v] at hx; linarith⟩)⟩
  have hvneg : ∀ q i, IsLinearZero X q i → (v q < 0 ↔ i ≤ 2) := fun q i hq => by
    rw [← hW.top_neg_iff q i hq]
    refine ⟨fun h1 => by simp only [v] at h1; linarith, fun h1 => ?_⟩
    by_contra! h2
    have := hκt q (abs_le.2 ⟨by simp only [v] at h2; linarith, by linarith⟩)
    simp [hq.field_eq_zero] at this
  have hneg : ∀ c ∈ Icc (-1 : ℝ) 3, ∀ q i, IsLinearZero X q i →
      (h q + c * b * ν q < 0 ↔ i ≤ 1) := fun c hc q i hq => by
    rw [(hcut c hc).2 q hq.field_eq_zero, ← (hcut 1 (by norm_num)).2 q hq.field_eq_zero,
      ← hW.left_neg_iff q i hq, hleft, one_mul]
  -- off the open side the levels are above the upper cut
  have htop : ∀ c ∈ Icc (-1 : ℝ) 1, ∀ x, h x + c * b * ν x = 0 → 0 ≤ ν x → 0 < v x := by
    intro c hc x hx hn
    suffices h0 : 0 ≤ W.top x by simp only [v]; linarith
    have hbn : 0 ≤ b * ν x := mul_nonneg hb.le hn
    have ha : 0 ≤ W.left x := by rw [hleft]; nlinarith [hc.2]
    have hr : W.right x ≤ 0 := by rw [hright]; nlinarith [hc.1]
    rcases ha.eq_or_lt with ha0 | ha0
    · rcases hr.eq_or_lt with hr0 | hr0
      · rw [(hW.top_eq_near x ha0.symm hr0).self_of_nhds ha0.symm, hr0, neg_zero]
      · exact (hW.top_pos_of_neg x ha0.symm hr0).le
    · exact (hW.top_pos ha0 hr).le
  have hindep : ∀ c : ℝ, ∀ x, h x + c * b * ν x = 0 → ν x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h y + c * b * ν y) x,
        differential (𝓡 4) 𝓘(ℝ, ℝ) ν x] := by
    intro c x hx hn
    have h0 : h x = 0 := by simpa [hn] using hx
    have hi := hW.indep_left_right x (by rw [hleft, h0, hn]; simp) (by rw [hright, h0, hn]; simp)
    rw [show W.left = fun y => h y + b * ν y from funext hleft,
      show W.right = fun y => h y + -b * ν y from funext fun y => by rw [hright]; ring,
      differential_add_const_mul hh hν, differential_add_const_mul hh hν,
      LinearIndependent.pair_iff] at hi
    rw [differential_add_const_mul hh hν, LinearIndependent.pair_iff]
    intro s t hst
    obtain ⟨h1, h2⟩ := hi ((s + (s * (c * b) + t) / b) / 2) ((s - (s * (c * b) + t) / b) / 2)
      (by rw [← hst]; match_scalars <;> field_simp <;> ring)
    have hs : s = 0 := by linarith
    subst hs
    refine ⟨rfl, ?_⟩
    simp at h1
    exact (h1.resolve_right hb.ne')
  -- the path of corners
  set H : ℝ → M → ℝ := fun t x => h x + -t * b * ν x with hHdef
  have hmem : ∀ p : Icc (0 : ℝ) 1, -(p : ℝ) ∈ Icc (-1 : ℝ) 1 := fun p =>
    ⟨by linarith [p.2.2], by linarith [p.2.1]⟩
  have hmem' : ∀ {c : ℝ}, c ∈ Icc (-1 : ℝ) 1 → c ∈ Icc (-1 : ℝ) 3 := fun hc =>
    ⟨hc.1, hc.2.trans (by norm_num)⟩
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => H q.1 q.2 :=
    (hh.comp contMDiff_snd).add
      (((contDiff_neg.mul contDiff_const).contMDiff.comp contMDiff_fst).mul
        (hν.comp contMDiff_snd))
  have hfam : IsCornerFamily (fun _ : Icc (0 : ℝ) 1 => X) (fun _ => φ) (fun p => H p)
      (fun _ => ν) fun _ => v :=
    { flow := fun _ => hflow
      cut_level := ⟨(isRatedFamily_const hX hh).add_mul (isRatedFamily_const hX hν)
        (fun _ => hflow.isFlow) (continuous_subtype_val.neg.mul continuous_const),
        fun p => (hcut _ (hmem' (hmem p))).1.pos⟩
      rated_side := isRatedFamily_const hX hν
      cut_top := isCutFamily_const hX hv
      level_neg_iff := fun p => hneg _ (hmem' (hmem p))
      top_neg_iff := fun _ => hvneg
      indep := fun p => hindep _
      top_pos := fun p => htop _ (hmem p) }
  have e0 : H 0 = h := funext fun x => by simp [hHdef]
  have e1 : H 1 = fun x => h x - b * ν x := funext fun x => by simp [hHdef]; ring
  set A₁ : Corner M := ⟨fun x => h x - b * ν x, ν, v⟩
  have hpath : IsCornerPath X φ ⟨h, ν, v⟩ A₁ :=
    ⟨H, fun _ => ν, fun _ => v, hH, hν.comp contMDiff_snd, hvs.comp contMDiff_snd, hfam,
      by rw [e0], by rw [e1]⟩
  obtain ⟨hA, hA₁⟩ := hpath.isOf
  have hthin : ∀ δ ∈ Ioc 0 (2 * b), IsThinScale X A₁.level A₁.side A₁.upper δ := by
    intro δ hδ
    have hc1 : δ / b - 1 ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> [skip; rw [sub_le_iff_le_add, div_le_iff₀ hb]] <;>
        linarith [hδ.2, div_pos hδ.1 hb]
    have hc2 : 2 * δ / b - 1 ∈ Icc (-1 : ℝ) 3 := by
      constructor <;> [skip; rw [sub_le_iff_le_add, div_le_iff₀ hb]] <;>
        linarith [hδ.2, div_pos (mul_pos two_pos hδ.1) hb]
    have f1 : ∀ x, A₁.level x + δ * A₁.side x = h x + (δ / b - 1) * b * ν x := fun x => by
      simp only [A₁]; field_simp; ring
    have f2 : ∀ x, A₁.level x + 2 * δ * A₁.side x = h x + (2 * δ / b - 1) * b * ν x := fun x => by
      simp only [A₁]; field_simp; ring
    have f0 : ∀ x, X x = 0 → (A₁.level x < 0 ↔ h x < 0) := fun x hx => by
      have := (hcut (-1) (by norm_num)).2 x hx
      simpa [A₁, sub_eq_add_neg] using this
    exact
      { pos := hδ.1
        cut_left := funext f1 ▸ (hcut _ (hmem' hc1)).1
        left_neg_iff := fun x hx => by rw [f1, f0 x hx]; exact (hcut _ (hmem' hc1)).2 x hx
        cut_double := funext f2 ▸ (hcut _ hc2).1
        double_neg_iff := fun x hx => by rw [f2, f0 x hx]; exact (hcut _ hc2).2 x hx
        top_pos := fun x hx => htop _ hc1 x (by rwa [f1] at hx) }
  obtain ⟨η₁, hη₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (IsCornerFamily.eventually_isWallSystem hA₁ (δ := fun _ => 2 * b) continuous_const
      fun _ => hthin _ ⟨by linarith, le_rfl⟩)
  set η := min η₁ (κ / 2)
  have hη : 0 < η := lt_min hη₁ (half_pos hκ0)
  have hbuilt : IsBuilt X φ A₁ (A₁.walls (2 * b) η).piece :=
    ⟨hA₁, 2 * b, η, ⟨hη, by linarith, hthin,
      fun η' h' => hsub ⟨h'.1, h'.2.trans (min_le_left _ _)⟩ ()⟩, rfl⟩
  -- the third wall moves straight to the rounded one
  set τ := Real.smoothTransition
  set R : M → ℝ := fun x => roundMin η (2 * W.left x - W.right x) (W.top x + κ)
  have hRs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ R := contMDiff_roundMin hd3.contMDiff hvs η
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => τ q.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hcar := WallTriple.IsSmoothFamily.isCarried
    (W := fun t => WallTriple.mk W.left W.right fun x => (1 - τ t) * W.top x + τ t * R x)
    ⟨hW.cut_left.contMDiff.comp contMDiff_snd, hW.cut_right.contMDiff.comp contMDiff_snd,
      ((contMDiff_const.sub hτ).mul (hW.cut_top.contMDiff.comp contMDiff_snd)).add
        (hτ.mul (hRs.comp contMDiff_snd))⟩
    (fun t _ => hW.isRegular_centred
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ hη
      ((min_le_right _ _).trans_lt (half_lt_self hκ0)) hκt hκd hle) o
  have heq : A₁.walls (2 * b) η = WallTriple.mk W.left W.right R := by
    simp only [Corner.walls, builtWalls, A₁, R, v]
    congr 1 <;> funext x <;> simp only [hleft, hright] <;> ring_nf
  simp [τ] at hcar
  rw [← heq] at hcar
  obtain ⟨δ₀, hδ₀, hex⟩ := hA.exists_isBuilt
  obtain ⟨η', -, hT⟩ := hex δ₀ ⟨hδ₀, le_rfl⟩
  exact ⟨v, _, hT, hcar.trans (hpath.isCarried hT hbuilt o).symm⟩

end HandleCalculus.Trisect

end
