import Canon.Lemmas.Analysis.CubeExtension
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Vectors

/-!
# Smooth functions on manifolds with walls extend

A function on a family of manifolds with walls over a face of the cube that is smooth on this part
of the family extends near every point to a smooth function on an open set.

## Main results

* `HigherFusion.FramedFamily.isSmoothOn`
* `HigherFusion.FramedFamily.isSmoothOn_face`: link maps.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube continuous_toVec ofVec_toVec)

/-- Near each of its points the set of heights of a standard manifold with a wall is a compact
interval. -/
theorem exists_Icc_wallModels {m : Set ℝ × Set ℝ} (hm : m ∈ wallModels) {h : ℝ} (hh : h ∈ m.1) :
    ∃ a b, a ≤ b ∧ Icc a b ⊆ m.1 ∧ ∀ᶠ y in 𝓝 h, y ∈ m.1 → y ∈ Icc a b := by
  have hu : ∀ᶠ y in 𝓝 h, y ∈ Icc (h - 1) (h + 1) := Icc_mem_nhds (sub_one_lt h) (lt_add_one h)
  have h1 : h - 1 ≤ h + 1 := by linarith
  simp only [wallModels, mem_insert_iff, mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact ⟨h - 1, h + 1, h1, subset_univ _, hu.mono fun y hy _ => hy⟩
  · exact ⟨h - 1, h + 1, h1, subset_univ _, hu.mono fun y hy _ => hy⟩
  · exact ⟨0, h + 1, add_nonneg hh zero_le_one, fun y hy => hy.1, hu.mono fun y hy h => ⟨h, hy.2⟩⟩
  · exact ⟨h - 1, 0, (sub_one_lt h).le.trans hh, fun y hy => hy.2, hu.mono fun y hy h => ⟨hy.1, h⟩⟩
  · exact ⟨0, 0, le_rfl, (Icc_self 0).le, .of_forall fun y hy => (Icc_self (0 : ℝ)).ge hy⟩

namespace FramedFamily

variable {P : ParameterSpace} [FiniteDimensional ℝ P.Vec] {j : ℕ}
  {W : FramedFamily (P.prod (cube j))}

/-- **Smooth functions on manifolds with walls extend.**  The function is given over a part `C` of
the cube to which there is a smooth retraction `r`. -/
theorem isSmoothOn (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt (overCube P j) w m φ κ)
    {C : Set (P.prod (cube j)).Point} (hC : C ⊆ overCube P j)
    {r : (P.prod (cube j)).Point → (P.prod (cube j)).Point} (hr : ParameterSpace.IsSmooth r)
    (hrC : MapsTo r (overCube P j) C) (hr' : ∀ b ∈ C, r b = b)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : (P.prod (cube j)).Points W.dim → F}
    (hf : ContDiffOn ℝ ∞ (fun v => f ((P.prod (cube j)).ofVec v))
      ((P.prod (cube j)).ofVec ⁻¹' {w ∈ W.space | w.2 ∈ C})) :
    (P.prod (cube j)).IsSmoothOn f {w ∈ W.space | w.2 ∈ C} := by
  rintro w ⟨hw, hwC⟩
  obtain ⟨m, φ, κ, h⟩ := hW w hw
  obtain ⟨-, hm, hκ⟩ := (h.mem_space.self_of_nhds).1 hw
  obtain ⟨a, b, hab, h1, h2⟩ := exists_Icc_wallModels h.mem_wallModels hm
  -- the points in terms of the chart, with all heights and all points of the cube in a cube
  let y : ((Fin 3 → ℝ) × P.Vec) × (Option (Fin j) → ℝ) → Fin 3 → ℝ := fun z =>
    Function.update z.1.1 2 (a + (b - a) * z.2 none)
  let q : ((Fin 3 → ℝ) × P.Vec) × (Option (Fin j) → ℝ) → (P.prod (cube j)).Point := fun z =>
    r ((P.prod (cube j)).retract (z.1.2, fun k => z.2 (some k)))
  let Θ : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec →
      ((Fin 3 → ℝ) × P.Vec) × (Option (Fin j) → ℝ) := fun v =>
    ((φ v, v.2.1), fun i => i.elim ((φ v 2 - a) / (b - a)) v.2.2)
  have hy : ContDiff ℝ ∞ y := by
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = 2
    · subst hi
      simp only [y, Function.update_self]
      fun_prop
    · simp only [y, Function.update_of_ne hi]
      fun_prop
  have hq : ContDiff ℝ ∞ fun z => (P.prod (cube j)).vec (q z) := by
    have h3 : ContDiff ℝ ∞ fun z : ((Fin 3 → ℝ) × P.Vec) × (Option (Fin j) → ℝ) =>
        ((z.1.2, fun k => z.2 (some k)) : P.Vec × (Fin j → ℝ)) := by fun_prop
    exact ContDiff.comp (g := fun v => (P.prod (cube j)).vec (r ((P.prod (cube j)).retract v)))
      hr h3
  have hΘ : ∀ x : (P.prod (cube j)).Points W.dim, φ ((P.prod (cube j)).toVec x) 2 ∈ Icc a b →
      x.2 ∈ C → y (Θ ((P.prod (cube j)).toVec x)) = φ ((P.prod (cube j)).toVec x) ∧
        q (Θ ((P.prod (cube j)).toVec x)) = x.2 := fun x hx hxC => by
    refine ⟨Function.update_eq_self_iff.2 ?_, ?_⟩
    · change a + (b - a) * ((φ ((P.prod (cube j)).toVec x) 2 - a) / (b - a)) = _
      rw [mul_div_cancel_of_imp' fun h0 => ?_, add_sub_cancel]
      linarith [hx.1, hx.2]
    · exact (congrArg r ((P.prod (cube j)).retract_vec x.2)).trans (hr' _ hxC)
  have h3 := hΘ w (h2.self_of_nhds hm) hwC
  -- the function in these terms extends
  let Z : ((Fin 3 → ℝ) × P.Vec) × (Option (Fin j) → ℝ) → (P.prod (cube j)).Points W.dim := fun z =>
    (κ (y z, (P.prod (cube j)).vec (q z)), q z)
  set z₀ := Θ ((P.prod (cube j)).toVec w) with hz₀
  have hZ₀ : Z z₀ = w := by
    simp only [Z, h3.1, h3.2]
    exact Prod.ext hκ rfl
  have h4 : Tendsto (fun z => (y z, (P.prod (cube j)).vec (q z))) (𝓝 z₀)
      (𝓝 (φ ((P.prod (cube j)).toVec w), (P.prod (cube j)).vec w.2)) := by
    have h5 := (hy.continuous.prodMk hq.continuous).tendsto z₀
    rwa [h3.1, h3.2] at h5
  have h5 : Tendsto Z (𝓝 z₀) (𝓝 w) := by
    have hqc : Continuous q := hr.continuous.comp ((P.prod (cube j)).continuous_retract.comp'
      (by fun_prop : Continuous fun z : ((Fin 3 → ℝ) × P.Vec) × (Option (Fin j) → ℝ) =>
        ((z.1.2, fun k => z.2 (some k)) : P.Vec × (Fin j → ℝ))))
    have h6 := (h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto.comp h4).prodMk_nhds
      (hqc.tendsto z₀)
    rwa [hκ, h3.2] at h6
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1
    ((h4.eventually h.contDiffAt_symm).and ((h4.eventually h.left_inv).and
      (h5.eventually h.mem_space)))
  have h6 : ContDiffOn ℝ ∞ (fun z => f (Z z)) (O ∩ {z | ∀ i, z.2 i ∈ Icc 0 1}) := by
    have h7 : ContDiffOn ℝ ∞ (fun z => (P.prod (cube j)).toVec (Z z))
        (O ∩ {z | ∀ i, z.2 i ∈ Icc 0 1}) := fun z hz =>
      ((((hO z hz.1).1.comp z (hy.contDiffAt.prodMk hq.contDiffAt)).prodMk
        hq.contDiffAt).contDiffWithinAt)
    refine (hf.comp h7 fun z hz => ?_).congr fun z hz => (congrArg f (ofVec_toVec _ _)).symm
    obtain ⟨-, h8, h9⟩ := hO z hz.1
    have h10 : q z ∈ C := hrC fun k => hz.2 (some k)
    have h11 : φ ((P.prod (cube j)).toVec (Z z)) = y z := h8
    refine mem_preimage.2 ((ofVec_toVec _ _).symm ▸ ⟨h9.2 ⟨hC h10, h1 ?_, ?_⟩, h10⟩)
    · have h12 := hz.2 none
      rw [h11]
      simp only [y, Function.update_self]
      constructor <;> nlinarith [h12.1, h12.2]
    · rw [h11]
  obtain ⟨g, hg, hgf⟩ := Checks.exists_contDiff_extension_cube hOo h6 hzO
  have h7 : ∀ᶠ v in 𝓝 ((P.prod (cube j)).toVec w), ContDiffAt ℝ ∞ Θ v := by
    filter_upwards [h.contDiffAt] with v hv
    refine (hv.prodMk (by fun_prop)).prodMk (contDiffAt_pi.2 fun i => ?_)
    cases i with
    | none => exact (((contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffAt.comp v hv).sub
        contDiffAt_const).div_const _
    | some k => exact ((contDiff_apply ℝ ℝ k).comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  refine ⟨fun v => g (Θ v), h7.mono fun v hv => hg.contDiffAt.comp v hv, ?_⟩
  have h8 : Tendsto (fun x : (P.prod (cube j)).Points W.dim => φ ((P.prod (cube j)).toVec x) 2)
      (𝓝 w) (𝓝 (φ ((P.prod (cube j)).toVec w) 2)) :=
    ((continuous_apply 2).tendsto _).comp
      (h.contDiffAt.self_of_nhds.continuousAt.tendsto.comp (continuous_toVec.tendsto w))
  filter_upwards [nhdsWithin_le_nhds h.mem_space, nhdsWithin_le_nhds
    ((h7.self_of_nhds.continuousAt.tendsto.comp (continuous_toVec.tendsto w)).eventually hgf),
      nhdsWithin_le_nhds (h8.eventually h2), self_mem_nhdsWithin] with x h9 h10 h11 ⟨hx, hxC⟩
  obtain ⟨h12, h13, h14⟩ := h9.1 hx
  have h15 := h11 h13
  have h16 := hΘ x h15 hxC
  refine ((h10 fun i => ?_).trans (congrArg f ?_)).symm
  · cases i with
    | none => exact ⟨div_nonneg (sub_nonneg.2 h15.1) (sub_nonneg.2 hab),
        div_le_one_of_le₀ (sub_le_sub_right h15.2 a) (sub_nonneg.2 hab)⟩
    | some k => exact h12 k
  · simp only [Z, Function.comp_apply, h16.1, h16.2]
    exact Prod.ext h14 rfl

/-- Link maps extend to smooth maps. -/
theorem isSmoothOn_face (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt (overCube P j) w m φ κ) {i : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : (P.prod (cube j)).Points W.dim → F}
    (hf : ContDiffOn ℝ ∞ (fun v => f ((P.prod (cube j)).ofVec v))
      ((P.prod (cube j)).ofVec ⁻¹' {w ∈ W.space | w.2 ∈ {b | b.2 ∈ Region.face i j}})) :
    (P.prod (cube j)).IsSmoothOn f {w ∈ W.space | w.2 ∈ {b | b.2 ∈ Region.face i j}} := by
  refine isSmoothOn hW (C := {b | b.2 ∈ Region.face i j})
    (r := fun b => (b.1, fun l => if (l : ℕ) = i then 0 else b.2 l))
    (fun b hb => hb.1) ?_ (fun b hb => ⟨fun l => ?_, fun h => if_pos rfl⟩) (fun b hb => ?_) hf
  · refine (P.contDiff_vec_retract.comp contDiff_fst).prodMk (contDiff_pi.2 fun l => ?_)
    change ContDiff ℝ ∞ fun v : P.Vec × (Fin j → ℝ) => if (l : ℕ) = i then 0 else v.2 l
    split_ifs <;> fun_prop
  · dsimp only
    split_ifs
    exacts [⟨le_rfl, zero_le_one⟩, hb l]
  · refine Prod.ext rfl (funext fun l => ?_)
    dsimp only
    split_ifs with h
    · subst h
      exact (hb.2 l.2).symm
    · rfl

end FramedFamily

end HigherFusion

end
