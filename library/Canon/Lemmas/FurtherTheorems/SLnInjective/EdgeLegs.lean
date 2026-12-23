/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Retime
import Canon.Lemmas.Skein.SLnCut.Tangle

/-!
# Edges of a web that are given framed curves near some ends

The edges of a web are run through at other times and get other framings with the same oriented
framed points, so that near some of the ends on the walls they are given framed curves.

## Main results

* `FurtherTheorems.SLnInjective.isWebParam_reframe`: edges run through at other times, with other
  framings.
* `FurtherTheorems.SLnInjective.exists_eq_legs`: edges that are given framed curves near some ends.
-/

open Set Filter Skein Skein.WallTangle
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- An increasing change of the times `[0, 1]` which is given for depths up to `1 / 4`. -/
theorem exists_retime_of_depth {ρ : Bool → ℝ → ℝ} {T : ℝ} (hT : 1 < T)
    (hρ : ∀ b, ContDiffOn ℝ ∞ (ρ b) (Icc 0 T))
    (hd : ∀ b, ∀ u ∈ Icc 0 T, 0 < derivWithin (ρ b) (Icc 0 T) u)
    (h1 : ρ false T + ρ true T < 1) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin g (Icc 0 1) t) ∧
      ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, depth b t ≤ 1 / 4 → g t = depth b (ρ b (4 * depth b t)) := by
  have key : ∀ (b : Bool) (A B p q lo hi : ℝ), 0 < B * q → lo < hi →
      MapsTo (fun t => p + q * t) (Icc lo hi) (Icc 0 T) →
      ContDiffOn ℝ ∞ (fun t => A + B * ρ b (p + q * t)) (Icc lo hi) ∧
        ∀ t ∈ Icc lo hi, 0 < derivWithin (fun t => A + B * ρ b (p + q * t)) (Icc lo hi) t := by
    intro b A B p q lo hi hBq hlo hm
    refine ⟨contDiffOn_const.add (contDiffOn_const.mul ((hρ b).comp (by fun_prop) hm)),
      fun t ht => ?_⟩
    have h2 : HasDerivWithinAt (fun t => p + q * t) q (Icc lo hi) t := by
      simpa using (((hasDerivAt_id t).const_mul q).const_add p).hasDerivWithinAt
    have h3 := ((hρ b).differentiableOn (by simp) _ (hm ht)).hasDerivWithinAt.comp t h2 hm
    have h4 := ((h3.const_mul B).const_add A).derivWithin (uniqueDiffOn_Icc hlo t ht)
    have h5 := mul_pos hBq (hd b _ (hm ht))
    refine lt_of_lt_of_eq ?_ h4.symm
    linarith
  obtain ⟨h2, h3⟩ := key false 0 1 0 4 0 (T / 4) (by norm_num) (by linarith)
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨h4, h5⟩ := key true 1 (-1) 4 (-4) (1 - T / 4) 1 (by norm_num) (by linarith)
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hle : ∀ b, ρ b 1 < ρ b T := fun b =>
    strictMonoOn_of_retime (hρ b) (hd b) ⟨zero_le_one, hT.le⟩ ⟨zero_le_one.trans hT.le, le_rfl⟩ hT
  obtain ⟨g, hg0, hg1, hgs, hgd⟩ := exists_retime_of_lt (a := 1 / 4) (b := 3 / 4) (by norm_num)
    (by linarith) (by norm_num) (by linarith) (by norm_num) h2 h4 h3 h5
    (by norm_num; linarith [hle false, hle true])
  refine ⟨g, hgs, hgd, ?_⟩
  rintro (_ | _) t ht htd
  · rw [hg0 ⟨ht.1, htd⟩]
    simp [depth]
  · have htd' : 1 - t ≤ 1 / 4 := htd
    rw [hg1 ⟨by linarith, ht.2⟩]
    simp only [depth, cond_true]
    ring_nf

/-- A continuous function on `[0, 1]` which is given for depths up to `1 / 4`. -/
theorem exists_continuousOn_of_depth {f : Bool → ℝ → ℝ} (hf : ∀ b, ContinuousOn (f b) (Icc 0 1)) :
    ∃ B : ℝ → ℝ, ContinuousOn B (Icc 0 1) ∧
      (∀ b, ∀ t ∈ Icc (0 : ℝ) 1, depth b t ≤ 1 / 4 → B t = f b (4 * depth b t)) ∧
      ((∀ b, ∀ u ∈ Icc (0 : ℝ) 1, 0 < f b u) → ∀ t ∈ Icc (0 : ℝ) 1, 0 < B t) := by
  set s : ℝ → ℝ := fun t => max 0 (min 1 (3 / 2 - 2 * t)) with hs
  have hs0 : ∀ t, 0 ≤ s t := fun t => le_max_left _ _
  have hs1 : ∀ t, s t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hm : ∀ b, MapsTo (fun t => min (4 * depth b t) 1) (Icc 0 1) (Icc 0 1) := by
    rintro (_ | _) t ht
    · exact ⟨le_min (by simp [depth, ht.1]) zero_le_one, min_le_right _ _⟩
    · exact ⟨le_min (by simp [depth, ht.2]) zero_le_one, min_le_right _ _⟩
  have hc : ∀ b, ContinuousOn (fun t => f b (min (4 * depth b t) 1)) (Icc 0 1) := fun b =>
    (hf b).comp (by cases b <;> dsimp only [depth, cond] <;> fun_prop) (hm b)
  refine ⟨fun t => s t * f false (min (4 * depth false t) 1) +
    (1 - s t) * f true (min (4 * depth true t) 1), ?_, ?_, fun h t ht => ?_⟩
  · have hsc : Continuous s := by fun_prop
    exact (hsc.continuousOn.mul (hc false)).add
      ((continuous_const.sub hsc).continuousOn.mul (hc true))
  · rintro (_ | _) t ht htd
    · have htd' : t ≤ 1 / 4 := htd
      have h1 : s t = 1 := by
        rw [hs]
        exact (congrArg (max 0) (min_eq_left (by linarith))).trans (max_eq_right zero_le_one)
      simp only [h1, sub_self, zero_mul, add_zero, one_mul]
      rw [min_eq_left (show 4 * depth false t ≤ 1 by linarith)]
    · have htd' : 1 - t ≤ 1 / 4 := htd
      have h1 : s t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp only [h1, sub_zero, zero_mul, zero_add, one_mul]
      rw [min_eq_left (show 4 * depth true t ≤ 1 by linarith)]
  · have h0 := h false _ (hm false ht)
    have h1 := h true _ (hm true ht)
    rcases (hs0 t).eq_or_lt with h2 | h2
    · simpa [← h2] using h1
    · exact add_pos_of_pos_of_nonneg (mul_pos h2 h0) (mul_nonneg (sub_nonneg.2 (hs1 t)) h1.le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n m nC nE : ℕ} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **Edges run through at other times, with other framings**, form a web with the circles if the
framings have the same oriented framed points, are positive multiples of the old ones at the ends
and are the old ones at the vertices. -/
theorem isWebParam_reframe (h : IsWebParam n c e) {g w μ : Fin nE → ℝ → ℝ}
    (hg : ∀ j, ContDiffOn ℝ ∞ (g j) (Icc 0 1))
    (hpos : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (g j) (Icc 0 1) t)
    (hend : ∀ x : Fin nE × Bool, g x.1 (endTime x.2) = endTime x.2)
    (hw : ∀ j, ContinuousOn (w j) (Icc 0 1)) (hw0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < w j t)
    (hμ : ∀ j, ContinuousOn (μ j) (Icc 0 1))
    (hμ0 : ∀ x : Fin nE × Bool, μ x.1 (endTime x.2) = 0)
    (hw1 : ∀ x : Fin nE × Bool, (endFrame e x).proj.1 ∈ I.interior S → w x.1 (endTime x.2) = 1) :
    IsWebParam n c fun j => Skein.reframe (fun t => e j (g j t)) (w j) (μ j) := by
  set e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
    fun j => Skein.reframe (fun t => e j (g j t)) (w j) (μ j)
  obtain ⟨hc, he, hcc, hce, hee, hfr, hht, hvx⟩ := h
  have h0 : ∀ j, g j 0 = 0 := fun j => hend (j, false)
  have h1 : ∀ j, g j 1 = 1 := fun j => hend (j, true)
  have hmono := fun j => strictMonoOn_of_retime (hg j) (hpos j)
  have hmaps : ∀ j, MapsTo (g j) (Icc 0 1) (Icc 0 1) := fun j t ht =>
    image_Icc_of_retime (hg j).continuousOn (hmono j) (h0 j) (h1 j) ▸ mem_image_of_mem _ ht
  have hmaps' : ∀ j, MapsTo (g j) (Ioo 0 1) (Ioo 0 1) := fun j t ht =>
    image_Ioo_of_retime (hg j).continuousOn (hmono j) (h0 j) (h1 j) ▸ mem_image_of_mem _ ht
  have hproj : ∀ x, (endFrame e' x).proj = (endFrame e x).proj := fun x =>
    congrArg (fun t => (e x.1 t).proj) (hend x)
  have htime : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, g j t = 0 ∨ g j t = 1 → t = 0 ∨ t = 1 := by
    rintro j t ht (h2 | h2)
    · exact .inl ((hmono j).injOn ht (by simp) (h2.trans (h0 j).symm))
    · exact .inr ((hmono j).injOn ht (by simp) (h2.trans (h1 j).symm))
  have hvel : ∀ x, ∃ a : ℝ, 0 < a ∧
      @Eq (E × ℝ) (endVelocity e' x) (a • (show E × ℝ from endVelocity e x)) := fun x =>
    ⟨_, hpos x.1 _ (endTime_mem_Icc x.2), (curveVelocity_reframe (endTime_mem_Icc x.2)).trans
      ((curveVelocity_retime (he x.1).1 (hg x.1) (hmaps x.1) (endTime_mem_Icc x.2)).trans
        (congrArg (fun t => derivWithin (g x.1) (Icc 0 1) (endTime x.2) •
          (show E × ℝ from curveVelocity (e x.1) (Icc 0 1) t)) (hend x)))⟩
  have hframe : ∀ x, @Eq (E × ℝ) (endFraming e' x)
      (w x.1 (endTime x.2) • (show E × ℝ from endFraming e x)) := fun x => by
    show w x.1 (endTime x.2) • ((show E × ℝ from (e x.1 (g x.1 (endTime x.2))).2) +
      μ x.1 (endTime x.2) • (show E × ℝ from
        curveVelocity (fun t => e x.1 (g x.1 t)) (Icc 0 1) (endTime x.2))) = _
    rw [hμ0 x, zero_smul, add_zero]
    exact congrArg (fun t => w x.1 (endTime x.2) • (show E × ℝ from (e x.1 t).2)) (hend x)
  have hkeep : ∀ x, (endFrame e x).proj.1 ∈ I.interior S → endFrame e' x = endFrame e x :=
    fun x hx => tangentBundle_ext (hproj x) ((hframe x).trans (by rw [hw1 x hx, one_smul]; rfl))
  refine ⟨hc, fun j => ⟨(isFramedCurve_retime (he j).1 (hg j) (hpos j) (hmaps j)).reframe (hw j)
    (hw0 j) (hμ j), fun t ht => (he j).2 _ (hmaps' j ht)⟩, hcc,
    fun i j t t' ht' => hce i j t _ (hmaps j ht'), fun j j' t ht t' ht' heq => ?_, fun x hx => ?_,
    fun x y hx hy hcomp hh => ?_, fun x hx => ?_⟩
  · rcases hee j j' _ (hmaps j ht) _ (hmaps j' ht') heq with ⟨rfl, h2⟩ | ⟨h2, h3, h4⟩
    · exact .inl ⟨rfl, (hmono j).injOn ht ht' h2⟩
    · exact .inr ⟨htime j t ht h2, htime j' t' ht' h3, h4⟩
  · rw [hproj] at hx
    obtain ⟨r, hr, hr'⟩ := hfr x hx
    refine ⟨w x.1 (endTime x.2) * r, mul_pos (hw0 _ _ (endTime_mem_Icc x.2)) hr, ?_⟩
    rw [hframe x, hr']
    exact Prod.ext (smul_zero _) rfl
  · rw [hproj] at hx hy hcomp hh
    rw [hproj] at hcomp hh
    exact hht x y hx hy hcomp hh
  · rw [hproj] at hx
    obtain ⟨hn, hv⟩ := hvx x hx
    refine ⟨by simpa only [hproj] using hn, fun y hy => ?_⟩
    rw [hproj, hproj] at hy
    obtain ⟨h2, h3, h4⟩ := hv y hy
    refine ⟨h2, (hkeep y (hy ▸ hx)).trans (h3.trans (hkeep x hx).symm),
      h4.imp_right fun h5 a r ha h6 => ?_⟩
    obtain ⟨a₁, ha₁, h7⟩ := hvel x
    obtain ⟨a₂, ha₂, h8⟩ := hvel y
    refine h5 (a₂⁻¹ * (a * a₁)) (a₂⁻¹ * r) (by positivity) ?_
    rw [h7, h8, hframe, hw1 x hx, one_smul] at h6
    rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← h6, inv_smul_smul₀ ha₂.ne']

/-- The edges of a web can be run through so that near every end they follow the old edge at a given
speed, with a given framing that has the same oriented framed points. -/
theorem exists_eq_ends (h : IsWebParam n c e) {ρ β γ : Fin nE × Bool → ℝ → ℝ} {T : ℝ} (hT : 1 < T)
    (hρ : ∀ x, ContDiffOn ℝ ∞ (ρ x) (Icc 0 T))
    (hd : ∀ x, ∀ u ∈ Icc 0 T, 0 < derivWithin (ρ x) (Icc 0 T) u) (h0 : ∀ x, ρ x 0 = 0)
    (h1 : ∀ j, ρ (j, false) T + ρ (j, true) T < 1)
    (hβ : ∀ x, ContinuousOn (β x) (Icc 0 1)) (hβ0 : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, 0 < β x u)
    (hβ1 : ∀ x, (endFrame e x).proj.1 ∈ I.interior S → β x 0 = 1)
    (hγ : ∀ x, ContinuousOn (γ x) (Icc 0 1)) (hγ0 : ∀ x, γ x 0 = 0) :
    ∃ e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsWebParam n c e' ∧
      webFrames c e' = webFrames c e ∧ (∀ x, (endFrame e' x).proj = (endFrame e x).proj) ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, depth x.2 t ≤ 1 / 4 →
        (e' x.1 t).proj = (e x.1 (depth x.2 (ρ x (4 * depth x.2 t)))).proj ∧
        @Eq (E × ℝ) (e' x.1 t).2 (β x (4 * depth x.2 t) •
          (show E × ℝ from (e x.1 (depth x.2 (ρ x (4 * depth x.2 t)))).2) +
            γ x (4 * depth x.2 t) • (show E × ℝ from
              curveVelocity (e x.1) (Icc 0 1) (depth x.2 (ρ x (4 * depth x.2 t))))) := by
  choose g hg hpos hgd using fun j => exists_retime_of_depth (ρ := fun b => ρ (j, b)) hT
    (fun b => hρ _) (fun b => hd _) (h1 j)
  choose w hw hwd hw0 using fun j => exists_continuousOn_of_depth (f := fun b => β (j, b))
    fun b => hβ _
  choose l hl hld _ using fun j => exists_continuousOn_of_depth (f := fun b => γ (j, b))
    fun b => hγ _
  have hdep : ∀ b, depth b (endTime b) = 0 := by rintro (_ | _) <;> simp [depth, endTime]
  have hdep' : ∀ b, depth b 0 = endTime b := by rintro (_ | _) <;> simp [depth, endTime]
  have hend : ∀ x : Fin nE × Bool, g x.1 (endTime x.2) = endTime x.2 := fun x => by
    rw [hgd x.1 x.2 _ (endTime_mem_Icc _) (by rw [hdep]; norm_num), hdep, mul_zero, h0, hdep']
  have hw0' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < w j t := fun j => hw0 j fun b => hβ0 _
  have hgc : ∀ j, ContinuousOn (derivWithin (g j) (Icc 0 1)) (Icc 0 1) := fun j =>
    (hg j).continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by simp)
  have hmono := fun j => strictMonoOn_of_retime (hg j) (hpos j)
  have him := fun j => image_Icc_of_retime (hg j).continuousOn (hmono j) (hend (j, false))
    (hend (j, true))
  have hmaps : ∀ j, MapsTo (g j) (Icc 0 1) (Icc 0 1) := fun j t ht =>
    him j ▸ mem_image_of_mem _ ht
  refine ⟨fun j => Skein.reframe (fun t => e j (g j t)) (w j)
    fun t => l j t / (w j t * derivWithin (g j) (Icc 0 1) t), isWebParam_reframe h hg hpos hend hw
      hw0' (fun j => (hl j).div ((hw j).mul (hgc j)) fun t ht =>
        (mul_pos (hw0' j t ht) (hpos j t ht)).ne') (fun x => ?_) fun x hx => ?_, ?_, fun x => ?_,
    fun x t ht htd => ⟨?_, ?_⟩⟩
  · rw [hld x.1 x.2 _ (endTime_mem_Icc _) (by rw [hdep]; norm_num), hdep, mul_zero, hγ0, zero_div]
  · rw [hwd x.1 x.2 _ (endTime_mem_Icc _) (by rw [hdep]; norm_num), hdep, mul_zero]
    exact hβ1 x hx
  · refine (webFrames_reframe hw0').trans ?_
    rw [webFrames, webFrames]
    exact congrArg _ (iUnion_congr fun j =>
      framedPoints_retime (h.2.1 j).1 (hg j) (hpos j) (him j))
  · exact congrArg (fun t => (e x.1 t).proj) (hend x)
  · exact congrArg (fun t => (e x.1 t).proj) (hgd x.1 x.2 t ht htd)
  · have key : ∀ (w l d : ℝ) (f v v' : E × ℝ), 0 < w → 0 < d → v' = d • v →
        w • (f + (l / (w * d)) • v') = w • f + l • v := by
      rintro w l d f v _ hw hd rfl
      rw [smul_add, smul_smul, smul_smul]
      congr 2
      field_simp
    refine (key _ _ _ _ _ _ (hw0' x.1 t ht) (hpos x.1 t ht)
      (curveVelocity_retime (h.2.1 x.1).1 (hg x.1) (hmaps x.1) ht)).trans ?_
    rw [hwd x.1 x.2 t ht htd, hld x.1 x.2 t ht htd]
    exact congrArg (fun t' => β x (4 * depth x.2 t) • (show E × ℝ from (e x.1 t').2) +
      γ x (4 * depth x.2 t) • (show E × ℝ from curveVelocity (e x.1) (Icc 0 1) t'))
      (hgd x.1 x.2 t ht htd)

/-- **Edges that are given framed curves near some ends.**  Near some ends on the walls, given
framed curves run through the edges of a web, from the end on, with the same oriented framed points
and without a multiple of the velocity at the end; then the edges can be chosen to be these curves
there. -/
theorem exists_eq_legs (h : IsWebParam n c e) {loc : Fin m → Fin nE × Bool}
    (hloc : Function.Injective loc) (hb : ∀ i, (endFrame e (loc i)).proj.1 ∈ I.boundary S)
    {F : Fin m → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {ρ β γ : Fin m → ℝ → ℝ} {T : ℝ}
    (hT : 1 < T) (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (Icc 0 T))
    (hd : ∀ i, ∀ u ∈ Icc 0 T, 0 < derivWithin (ρ i) (Icc 0 T) u) (h0 : ∀ i, ρ i 0 = 0)
    (h1 : ∀ i, ρ i T < 1)
    (h2 : ∀ i i', i ≠ i' → (loc i).1 = (loc i').1 → ρ i T + ρ i' T < 1)
    (hβ : ∀ i, ContinuousOn (β i) (Icc 0 T)) (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 T))
    (hF : ∀ i, ∀ u ∈ Icc 0 T, 0 < β i u ∧
      (F i u).proj = (e (loc i).1 (depth (loc i).2 (ρ i u))).proj ∧
      @Eq (E × ℝ) (F i u).2 (β i u • (show E × ℝ from (e (loc i).1 (depth (loc i).2 (ρ i u))).2) +
        γ i u • (show E × ℝ from
          curveVelocity (e (loc i).1) (Icc 0 1) (depth (loc i).2 (ρ i u)))))
    (hγ0 : ∀ i, γ i 0 = 0) :
    ∃ e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsWebParam n c e' ∧
      webFrames c e' = webFrames c e ∧ (∀ x, (endFrame e' x).proj = (endFrame e x).proj) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, depth (loc i).2 t ≤ 1 / 4 →
        e' (loc i).1 t = F i (4 * depth (loc i).2 t) := by
  have hT0 : 0 < T := one_pos.trans hT
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 T := Icc_subset_Icc_right hT.le
  obtain ⟨r, hr, hr'⟩ := Pi.exists_forall_pos_add_lt h1
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * T + δ * T < 1 ∧ ∀ i, ρ i T + δ * T < 1 := by
    have h3 : min r (1 / 3) / T * T = min r (1 / 3) := div_mul_cancel₀ _ hT0.ne'
    refine ⟨min r (1 / 3) / T, by positivity, ?_, fun i => ?_⟩ <;> rw [h3]
    · linarith [min_le_right r (1 / 3)]
    · linarith [min_le_left r (1 / 3), hr' i]
  set D : Fin nE × Bool → (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
    Function.extend loc (fun i => (ρ i, β i, γ i)) fun _ => (fun u => δ * u, 1, 0)
  have hDi : ∀ i, D (loc i) = (ρ i, β i, γ i) := fun i => hloc.extend_apply _ _ i
  have hall : ∀ P : Fin nE × Bool → (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) → Prop,
      (∀ i, P (loc i) (ρ i, β i, γ i)) → (∀ x, P x (fun u => δ * u, 1, 0)) → ∀ x, P x (D x) := by
    intro P hP hP' x
    by_cases hx : ∃ i, loc i = x
    · obtain ⟨i, rfl⟩ := hx
      exact hDi i ▸ hP i
    · exact (show D x = _ from Function.extend_apply' _ _ _ hx).symm ▸ hP' x
  obtain ⟨e', he', hfr, hpr, hnear⟩ := exists_eq_ends h (ρ := fun x => (D x).1)
    (β := fun x => (D x).2.1) (γ := fun x => (D x).2.2) hT
    (hall (fun _ p => ContDiffOn ℝ ∞ p.1 (Icc 0 T)) hρ fun _ => by fun_prop)
    (hall (fun _ p => ∀ u ∈ Icc 0 T, 0 < derivWithin p.1 (Icc 0 T) u) hd fun _ u hu => by
      have h3 : HasDerivWithinAt (fun u => δ * u) δ (Icc 0 T) u := by
        simpa using ((hasDerivAt_id u).const_mul δ).hasDerivWithinAt
      exact hδ.trans_eq (h3.derivWithin (uniqueDiffOn_Icc hT0 u hu)).symm)
    (hall (fun _ p => p.1 0 = 0) h0 fun _ => mul_zero δ)
    (fun j => hall (fun x p => ∀ x', x ≠ x' → x.1 = x'.1 → p.1 T + (D x').1 T < 1)
      (fun i => hall (fun x' p => loc i ≠ x' → (loc i).1 = x'.1 → ρ i T + p.1 T < 1)
        (fun i' hne => h2 i i' fun h => hne (congrArg loc h)) fun _ _ _ => hδ2 i)
      (fun _ x' _ _ => hall (fun _ p => δ * T + p.1 T < 1)
        (fun i => (add_comm _ _).trans_lt (hδ2 i)) (fun _ => hδ1) x')
      (j, false) (j, true) (by simp) rfl)
    (hall (fun _ p => ContinuousOn p.2.1 (Icc 0 1)) (fun i => (hβ i).mono hsub)
      fun _ => continuousOn_const)
    (hall (fun _ p => ∀ u ∈ Icc (0 : ℝ) 1, 0 < p.2.1 u) (fun i u hu => (hF i u (hsub hu)).1)
      fun _ _ _ => one_pos)
    (hall (fun x p => (endFrame e x).proj.1 ∈ I.interior S → p.2.1 0 = 1)
      (fun i hi => (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hi (hb i)).elim)
      fun _ _ => rfl)
    (hall (fun _ p => ContinuousOn p.2.2 (Icc 0 1)) (fun i => (hγ i).mono hsub)
      fun _ => continuousOn_const)
    (hall (fun _ p => p.2.2 0 = 0) hγ0 fun _ => rfl)
  refine ⟨e', he', hfr, hpr, fun i t ht htd => ?_⟩
  have h3 := hnear (loc i) t ht htd
  beta_reduce at h3
  rw [hDi i] at h3
  have hdt : 0 ≤ depth (loc i).2 t := by
    cases (loc i).2
    exacts [ht.1, sub_nonneg.2 ht.2]
  obtain ⟨-, h5, h6⟩ := hF i (4 * depth (loc i).2 t) ⟨by linarith, by linarith⟩
  exact tangentBundle_ext (h3.1.trans h5.symm) (h3.2.trans h6.symm)

end FurtherTheorems.SLnInjective
