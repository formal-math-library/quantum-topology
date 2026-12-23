import Canon.Lemmas.HigherFusion.Ribbon.Framings.ParallelTransport
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Segments

/-!
# Families of paths of frames

The frames of the tangent spaces of the strata of a family of manifolds with walls are joined, near
a given frame, by paths that depend continuously on the frame.

## Main results

* `HigherFusion.WalledFamily.IsManifold.exists_homotopy`
-/

open Set Filter Topology
open scoped NNReal Matrix unitInterval
open VectInj.Framed (Inj)

noncomputable section

namespace HigherFusion.WalledFamily

variable {Q : ParameterSpace} {W : WalledFamily Q} {B D : Set Q.Point} {l m : ℕ}

/-- A part of a family that lies inside the walls or off the walls has projections onto the tangent
spaces of its stratum, which extend continuously to the limits of the part. -/
theorem IsManifold.exists_part_projection (hW : W.IsManifold B) (hB : IsClosed B)
    {K : Set (Q.Points W.dim)} (hK : K ⊆ W.wall ∨ K ⊆ W.space \ W.wall) {w₀ : Q.Points W.dim}
    (hw₀ : w₀ ∈ W.space) (hcl : w₀ ∈ closure K) :
    (K ⊆ W.wall → w₀ ∈ W.wall) ∧
    ∃ p : Q.Points W.dim → (Fin W.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ), ContinuousOn p (insert w₀ K) ∧
      (∀ v ∈ W.tangent w₀, p w₀ v = v) ∧
      ∀ w ∈ K, (∀ v, p w v ∈ W.tangent w) ∧ ∀ v ∈ W.tangent w, p w v = v := by
  have hwall (h : K ⊆ W.wall) : w₀ ∈ W.wall := by
    have h1 : K ⊆ Subtype.val '' {w : W.space | w.1 ∈ W.wall} := fun w hw =>
      ⟨⟨w, hW.subset (h hw)⟩, h hw, rfl⟩
    exact (hW.isClosed_wall hB).closure_eq.le
      (closure_subtype.2 (closure_mono h1 hcl) : (⟨w₀, hw₀⟩ : W.space) ∈ _)
  have hm {S : Set (Q.Points W.dim)} {p : Q.Points W.dim → Matrix (Fin W.dim) (Fin W.dim) ℝ}
      (h : ContinuousOn p S) :
      ContinuousOn (fun w => (Matrix.toLin' (p w)).toContinuousLinearMap) S :=
    continuousOn_clm_apply.2 fun v =>
      (Continuous.matrix_mulVec continuous_id continuous_const).comp_continuousOn h
  refine ⟨hwall, ?_⟩
  rcases hK with hK | hK
  · obtain ⟨p, hp, hpT⟩ := hW.walls.exists_projection
    have h0 := hwall hK
    refine ⟨_, (hm hp).mono (insert_subset h0 hK), fun v hv => ?_,
      fun w hw => ⟨fun v => ?_, fun v hv => ?_⟩⟩
    · exact (hpT w₀ h0).2.1 v ((hW.tangent_of_mem h0).le hv)
    · exact (hW.tangent_of_mem (hK hw)).ge ((hpT w (hK hw)).2.2 v)
    · exact (hpT w (hK hw)).2.1 v ((hW.tangent_of_mem (hK hw)).le hv)
  · obtain ⟨p, hp, hpT⟩ := hW.exists_projection
    refine ⟨_, (hm hp).mono (insert_subset hw₀ fun w hw => (hK hw).1), fun v hv => ?_,
      fun w hw => ⟨fun v => ?_, fun v hv => ?_⟩⟩
    · exact (hpT w₀ hw₀).2.1 v (tangentConeAt_mono (fun _ h => h.1) hv)
    · exact (hW.tangent_of_notMem (hK hw).1 (hK hw).2).ge ((hpT w (hK hw).1).2.2 v)
    · exact (hpT w (hK hw).1).2.1 v ((hW.tangent_of_notMem (hK hw).1 (hK hw).2).le hv)

/-- **Families of paths of frames**, over a set `D` of parameters. Let `ξ₀` be the restriction of
the frame `x` along `g`. The points near `x` fall into three parts `K s`, each inside the walls or
off the walls. Every frame `ξ` near `ξ₀` at a point of `K s` is reached by a path `H (ξ, ·)` of
frames that starts at `x`: it runs in `K s`, its restriction along `g` at the time `1` is `ξ`, and
from the time `2` on it rests at the point `w'`, which does not depend on `ξ`. -/
theorem IsManifold.exists_homotopy (hW : W.IsManifold B) (hB : IsClosed B) (x : W.TangentFrame l)
    (g : Inj m l) {ξ₀ : W.TangentFrame m} (hξ₀ : ξ₀.1 = (x.1.1, x.1.2.comp g.1)) (hDB : D ⊆ B)
    (hD : ∀ b ∈ insert x.1.1.2 D, ∀ b' ∈ D, ∀ τ ∈ Ioc (0 : ℝ) 1, Q.between b b' τ ∈ D) :
    ∃ K : SignType → Set (Q.Points W.dim),
      (∀ᶠ w in 𝓝[W.space] x.1.1, w.2 ∈ D → ∃ s, w ∈ K s) ∧
      ∀ s, (K s ⊆ W.wall ∨ K s ⊆ W.space \ W.wall) ∧ (∀ w ∈ K s, w.2 ∈ D) ∧
        (x.1.1 ∈ closure (K s) → (K s ⊆ W.wall → x.1.1 ∈ W.wall) ∧
          ∃ N ∈ 𝓝 ξ₀, ∃ w' ∈ K s,
            ∃ H : {ξ : W.TangentFrame m // ξ = ξ₀ ∨ ξ ∈ N ∧ ξ.1.1 ∈ K s} × ℝ≥0 → W.TangentFrame l,
              Continuous H ∧ ∀ ξ,
                (∃ t₀, ∀ t, (t ≤ t₀ → H (ξ, t) = x) ∧ (t₀ < t → (H (ξ, t)).1.1 ∈ K s)) ∧
                (∀ t, 2 ≤ t → H (ξ, t) = H (ξ, 2)) ∧ (H (ξ, 2)).1.1 = w' ∧
                  ξ.1.1 = ((H (ξ, 1)).1.1, (H (ξ, 1)).1.2.comp g.1)) := by
  obtain ⟨S, K, hS0, hcov, hK⟩ := hW.exists_segment x.2.1 hDB hD
  refine ⟨K, hcov, fun s => ⟨(hK s).1, (hK s).2.1, fun hcl => ?_⟩⟩
  obtain ⟨hwall, p, hp, hp0, hpK⟩ := hW.exists_part_projection hB (hK s).1 x.2.1 hcl
  refine ⟨hwall, ?_⟩
  have hseg := (hK s).2.2
  have hKs : K s ⊆ W.space := fun w hw =>
    (hK s).1.elim (fun h => hW.subset (h hw)) fun h => (h hw).1
  have hpx : (p x.1.1).comp x.1.2 = x.1.2 :=
    ContinuousLinearMap.ext fun v => hp0 _ (x.2.2.2 v)
  -- near `x` the projections are injective on the frames
  obtain ⟨O, hO, U, hU, hOU⟩ : ∃ O ∈ 𝓝 x.1.1, ∃ U ∈ 𝓝 x.1.2, ∀ w ∈ O ∩ K s, ∀ A ∈ U,
      Function.Injective ((p w).comp A) := by
    have h1 : ContinuousWithinAt (fun q : Q.Points W.dim × (EuclideanSpace ℝ (Fin l) →L[ℝ]
        (Fin W.dim → ℝ)) => (p q.1).comp q.2) (insert x.1.1 (K s) ×ˢ univ) x.1 :=
      ((hp _ (mem_insert _ _)).comp continuousWithinAt_fst fun q hq => hq.1).clm_comp
        continuousWithinAt_snd
    have h2 := h1.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds (by
      change Function.Injective ((p x.1.1).comp x.1.2)
      rw [hpx]
      exact x.2.2.1))
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h2
    obtain ⟨O, hO, U, hU, h⟩ := mem_prod_iff.1 h2
    obtain ⟨O', hO', h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hO
    exact ⟨O', hO', U, hU, fun w hw A hA => h (mk_mem_prod (h' ⟨hw.1, .inr hw.2⟩) hA)⟩
  obtain ⟨N₁, hN₁, hc₁, h₁⟩ := hseg O hO
  obtain ⟨N₂, hN₂, hc₂, h₂⟩ := hseg N₁ hN₁
  obtain ⟨w', hw'₂, hw'⟩ := mem_closure_iff_nhds.1 hcl N₂ hN₂
  obtain ⟨ρ, hρ⟩ : ∃ ρ : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin m),
      ρ.comp g.1 = .id ℝ _ := by
    obtain ⟨L, hL⟩ := g.1.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 g.2)
    exact ⟨LinearMap.toContinuousLinearMap L,
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v⟩
  let N : Set (W.TangentFrame m) :=
    {ξ | ξ.1.1 ∈ N₂ ∧ ∀ r ∈ I, x.1.2 + r • (ξ.1.2 - ξ₀.1.2).comp ρ ∈ U}
  have hN : N ∈ 𝓝 ξ₀ := by
    have h1 : Continuous fun ξ : W.TangentFrame m => ξ.1 := continuous_subtype_val
    refine Filter.inter_mem ((continuous_fst.comp h1).continuousAt.preimage_mem_nhds
      (by rwa [Function.comp_apply, hξ₀])) ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
    have h2 : Continuous fun q : W.TangentFrame m × ℝ =>
        x.1.2 + q.2 • (q.1.1.2 - ξ₀.1.2).comp ρ := continuous_const.add (continuous_snd.smul
      (((continuous_snd.comp (h1.comp continuous_fst)).sub continuous_const).clm_comp
        continuous_const))
    exact h2.continuousAt.preimage_mem_nhds (by
      rwa [sub_self, ContinuousLinearMap.zero_comp, smul_zero, add_zero])
  refine ⟨N, hN, w', hw', ?_⟩
  have hin {O' N' : Set (Q.Points W.dim)} (h : ∀ w ∈ insert x.1.1 (N' ∩ K s), ∀ w' ∈ N' ∩ K s,
      S ((w, w'), 0) = w ∧ S ((w, w'), 1) = w' ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, S ((w, w'), τ) ∈ O' ∩ K s) :
      N' ∩ K s ⊆ O' ∩ K s := fun w hw => by
    obtain ⟨-, h1, h2⟩ := h _ (mem_insert _ _) w hw
    exact h1 ▸ h2 1 ⟨one_pos, le_rfl⟩
  have hI (r : ℝ≥0) : ((min r 1 : ℝ≥0) : ℝ) ∈ I := ⟨NNReal.coe_nonneg _, by simp⟩
  have hI' {r : ℝ≥0} (hr : 0 < r) : ((min r 1 : ℝ≥0) : ℝ) ∈ Ioc (0 : ℝ) 1 :=
    ⟨by simpa using hr, (hI r).2⟩
  let Ξ := {ξ : W.TangentFrame m // ξ = ξ₀ ∨ ξ ∈ N ∧ ξ.1.1 ∈ K s}
  let a (z : Ξ × ℝ≥0) : Q.Points W.dim := S ((x.1.1, z.1.1.1.1), (min z.2 1 : ℝ≥0))
  let w (z : Ξ × ℝ≥0) : Q.Points W.dim := S ((a z, w'), (min (z.2 - 1) 1 : ℝ≥0))
  let A (z : Ξ × ℝ≥0) : EuclideanSpace ℝ (Fin l) →L[ℝ] (Fin W.dim → ℝ) :=
    x.1.2 + ((min z.2 1 : ℝ≥0) : ℝ) • (z.1.1.1.2 - ξ₀.1.2).comp ρ
  have hb (ξ : Ξ) : ξ.1.1.1 ∈ insert x.1.1 (N₂ ∩ K s) := ξ.2.elim
    (fun h => .inl ((congrArg (fun ξ => ξ.1.1) h).trans (congrArg Prod.fst hξ₀)))
      fun h => .inr ⟨h.1.1, h.2⟩
  have ha0 {z : Ξ × ℝ≥0} (h : z.1.1 = ξ₀ ∨ z.2 = 0) : a z = x.1.1 ∧ A z = x.1.2 := by
    have h1 : z.1.1.1.1 = x.1.1 ∨ z.1.1.1.1 ∈ N₂ ∩ K s := hb z.1
    have h2 : z.1.1.1.2 - ξ₀.1.2 = 0 ∨ z.2 = 0 := h.imp_left fun h => by rw [h, sub_self]
    constructor
    · change S ((_, _), ((min z.2 1 : ℝ≥0) : ℝ)) = _
      rcases h1 with h1 | h1
      · rw [h1, hS0]
      · rcases h with h | h
        · rw [h, hξ₀, hS0]
        · rw [h, min_eq_left zero_le_one]
          exact (h₂ _ (mem_insert _ _) _ h1).1
    · change x.1.2 + ((min z.2 1 : ℝ≥0) : ℝ) • (z.1.1.1.2 - ξ₀.1.2).comp ρ = _
      rcases h2 with h2 | h2 <;> simp [h2]
  have ha1 {z : Ξ × ℝ≥0} (h : ¬(z.1.1 = ξ₀ ∨ z.2 = 0)) : a z ∈ N₁ ∩ K s :=
    (h₂ _ (mem_insert _ _) _ ⟨(z.1.2.resolve_left (h ∘ .inl)).1.1,
      (z.1.2.resolve_left (h ∘ .inl)).2⟩).2.2 _ (hI' (pos_iff_ne_zero.2 (h ∘ .inr)))
  have ha (z : Ξ × ℝ≥0) : a z ∈ insert x.1.1 (N₁ ∩ K s) :=
    (em (z.1.1 = ξ₀ ∨ z.2 = 0)).imp (fun h => (ha0 h).1) ha1
  have hw₁ := hin h₂ ⟨hw'₂, hw'⟩
  have hw0 {z : Ξ × ℝ≥0} (hz : z.2 ≤ 1) : w z = a z := by
    change S ((_, _), ((min (z.2 - 1) 1 : ℝ≥0) : ℝ)) = _
    rw [tsub_eq_zero_of_le hz, min_eq_left zero_le_one]
    exact (h₁ _ (ha z) _ hw₁).1
  have hw1 {z : Ξ × ℝ≥0} (hz : 1 < z.2) : w z ∈ O ∩ K s :=
    (h₁ _ (ha z) _ hw₁).2.2 _ (hI' (tsub_pos_of_lt hz))
  have hcase (ξ : Ξ) : ∃ t₀, ∀ t, (t ≤ t₀ → w (ξ, t) = x.1.1 ∧ A (ξ, t) = x.1.2) ∧
      (t₀ < t → w (ξ, t) ∈ O ∩ K s) := by
    by_cases h : ξ.1 = ξ₀
    · exact ⟨1, fun t => ⟨fun ht => ⟨(hw0 ht).trans (ha0 (.inl h)).1, (ha0 (.inl h)).2⟩,
        hw1 (z := (ξ, t))⟩⟩
    · refine ⟨0, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
      · have h0 := ha0 (z := (ξ, t)) (.inr (nonpos_iff_eq_zero.1 ht))
        exact ⟨(hw0 (ht.trans zero_le_one)).trans h0.1, h0.2⟩
      · rcases le_or_gt t 1 with h1 | h1
        · rw [hw0 h1]
          exact hin h₁ (ha1 (not_or.2 ⟨h, ht.ne'⟩))
        · exact hw1 h1
  have hA (z : Ξ × ℝ≥0) : A z ∈ U := by
    by_cases h : z.1.1 = ξ₀
    · rw [(ha0 (.inl h)).2]
      exact mem_of_mem_nhds hU
    · exact (z.1.2.resolve_left h).1.2 _ (hI _)
  let F (z : Ξ × ℝ≥0) : EuclideanSpace ℝ (Fin l) →L[ℝ] (Fin W.dim → ℝ) := (p (w z)).comp (A z)
  have hF (z : Ξ × ℝ≥0) :
      w z ∈ W.space ∧ Function.Injective (F z) ∧ ∀ v, F z v ∈ W.tangent (w z) := by
    obtain ⟨t₀, h⟩ := hcase z.1
    rcases le_or_gt z.2 t₀ with h1 | h1
    · obtain ⟨h2, h3⟩ : w z = x.1.1 ∧ A z = x.1.2 := (h z.2).1 h1
      have h4 : F z = x.1.2 := by
        change (p (w z)).comp (A z) = _
        rw [h2, h3, hpx]
      rw [h4, h2]
      exact x.2
    · have h2 : w z ∈ O ∩ K s := (h z.2).2 h1
      exact ⟨hKs h2.2, hOU _ h2 _ (hA z), fun v => (hpK _ h2.2).1 _⟩
  have hmin : Continuous fun z : Ξ × ℝ≥0 => ((min z.2 1 : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp (continuous_snd.min continuous_const)
  have hξ : Continuous fun z : Ξ × ℝ≥0 => z.1.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hac : Continuous a := hc₂.comp_continuous
    ((continuous_const.prodMk (continuous_fst.comp hξ)).prodMk hmin)
      fun z => ⟨⟨mem_insert _ _, hb z.1⟩, hI _⟩
  have hwc : Continuous w := hc₁.comp_continuous ((hac.prodMk continuous_const).prodMk
    (NNReal.continuous_coe.comp ((continuous_snd.sub continuous_const).min continuous_const)))
      fun z => ⟨⟨ha z, .inr hw₁⟩, hI _⟩
  have hAc : Continuous A := continuous_const.add (hmin.smul
    (((continuous_snd.comp hξ).sub continuous_const).clm_comp continuous_const))
  have hwK (z : Ξ × ℝ≥0) : w z ∈ insert x.1.1 (K s) := by
    obtain ⟨t₀, h⟩ := hcase z.1
    exact (le_or_gt z.2 t₀).imp (fun h1 => ((h z.2).1 h1).1) fun h1 => ((h z.2).2 h1).2
  have hFc : Continuous F := (hp.comp_continuous hwc hwK).clm_comp hAc
  have hw2 {z : Ξ × ℝ≥0} (hz : 2 ≤ z.2) : w z = w' := by
    change S ((_, _), ((min (z.2 - 1) 1 : ℝ≥0) : ℝ)) = _
    rw [min_eq_right (le_tsub_of_add_le_right (one_add_one_eq_two.trans_le hz))]
    exact (h₁ _ (ha z) _ hw₁).2.1
  refine ⟨fun z => ⟨(w z, F z), hF z⟩, (hwc.prodMk hFc).subtype_mk _,
    fun ξ => ⟨?_, fun t ht => ?_, hw2 le_rfl, ?_⟩⟩
  · obtain ⟨t₀, h⟩ := hcase ξ
    refine ⟨t₀, fun t => ⟨fun ht => Subtype.ext (Prod.ext ((h t).1 ht).1 ?_),
      fun ht => ((h t).2 ht).2⟩⟩
    change (p (w (ξ, t))).comp (A (ξ, t)) = _
    rw [((h t).1 ht).1, ((h t).1 ht).2, hpx]
  · refine Subtype.ext (Prod.ext ((hw2 ht).trans (hw2 le_rfl).symm) ?_)
    change (p (w (ξ, t))).comp (x.1.2 + ((min t 1 : ℝ≥0) : ℝ) • _) =
      (p (w (ξ, 2))).comp (x.1.2 + ((min 2 1 : ℝ≥0) : ℝ) • _)
    rw [hw2 ht, hw2 (z := (ξ, 2)) le_rfl, min_eq_right (one_le_two.trans ht),
      min_eq_right one_le_two]
  · have h1 : w (ξ, 1) = ξ.1.1.1 := by
      refine (hw0 le_rfl).trans ?_
      change S ((_, _), ((min 1 1 : ℝ≥0) : ℝ)) = _
      rw [min_self]
      rcases hb ξ with h | h
      · rw [h, hS0]
      · exact (h₂ _ (mem_insert _ _) _ h).2.1
    have h2 (v : EuclideanSpace ℝ (Fin m)) : p ξ.1.1.1 (ξ.1.1.2 v) = ξ.1.1.2 v := by
      have h3 := ξ.1.2.2.2 v
      rcases hb ξ with h | h
      · rw [h] at h3 ⊢
        exact hp0 _ h3
      · exact (hpK _ h.2).2 _ h3
    refine Prod.ext h1.symm (ContinuousLinearMap.ext fun v => ?_)
    change _ = p (w (ξ, 1)) (x.1.2 (g.1 v) + ((min 1 1 : ℝ≥0) : ℝ) • (ξ.1.1.2 - ξ₀.1.2) (ρ (g.1 v)))
    have h3 : ρ (g.1 v) = v := congrArg (· v) hρ
    have h4 : ξ₀.1.2 v = x.1.2 (g.1 v) := congrArg (fun q => q.2 v) hξ₀
    rw [h1, h3, min_self, NNReal.coe_one, one_smul, ← h4, sub_apply,
      add_sub_cancel, h2]

end HigherFusion.WalledFamily
