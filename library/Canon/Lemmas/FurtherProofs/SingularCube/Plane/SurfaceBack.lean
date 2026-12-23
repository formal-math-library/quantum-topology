/-
Surfaces between links backwards, and saddles with the way back.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleGrowth

/-!
# Surfaces there and back

A surface between two links leads backwards from the second link to the first one.  A saddle in a
chart of a 3-manifold and the way back are a surface, and its map is a composite of the maps of
growing regions.

## Main results

* `FurtherProofs.SingularCube.IsSurface.reverse`: **surfaces backwards**.
* `FurtherProofs.SingularCube.IsSurface.join_of_isPreconnected`: one surface after another is a
  surface if the link in the middle is joined with points which stand still.
* `FurtherProofs.SingularCube.LinkGroups.exists_isMap_back`: **a saddle and the way back**.
-/

open Set Filter Function
open scoped ContDiff Manifold Topology
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ L L' : Set Y} {D : Set (ℝ × Y)} {a b : ℝ}

/-- The line backwards. -/
private def timeReflection (c : ℝ) : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toFun t := c - t
  invFun t := c - t
  left_inv t := sub_sub_cancel c t
  right_inv t := sub_sub_cancel c t
  contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff

/-- **Surfaces backwards.** -/
theorem IsSurface.reverse (h : IsSurface U L₀ D a b L L') (c : ℝ) :
    IsSurface U L₀ {p | (c - p.1, p.2) ∈ D} (c - b) (c - a) L' L := by
  set j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y) :=
    (timeReflection c).prodCongr (.refl (𝓡 3) Y ∞)
  have hI {t : ℝ} : c - t ∈ Icc a b ↔ t ∈ Icc (c - b) (c - a) := by
    rw [mem_Icc, mem_Icc, le_sub_comm, sub_le_comm, and_comm]
  have hI' {t : ℝ} : c - t ∈ Ioo a b ↔ t ∈ Ioo (c - b) (c - a) := by
    rw [mem_Ioo, mem_Ioo, lt_sub_comm, sub_lt_comm, and_comm]
  have hc (t : ℝ) : Tendsto (fun s => c - s) (𝓝 (c - t)) (𝓝 t) :=
    ((continuous_const.sub continuous_id).tendsto (c - t)).mono_right (by simp)
  exact
  { lt := sub_lt_sub_left h.lt c
    isSubmanifoldAt := fun {p} hp =>
      (h.isSubmanifoldAt (p := j p) (hI.2 hp)).preimage j.contMDiff
        (surjective_mfderiv_diffeomorph j p)
    mem_iff := fun {p} hp hU => h.mem_iff (p := j p) (hI.2 hp) hU
    eventually_left := (hc b).eventually h.eventually_right
    eventually_right := (hc a).eventually h.eventually_left
    eq_empty := fun {A} hA hA' hAD => by
      refine (image_eq_empty (f := j)).1 (h.eq_empty (j.toHomeomorph.isClosedMap A hA) ?_ ?_)
      · have hinj : Injective j := j.injective
        convert j.toHomeomorph.isClosedMap _ hA' using 1
        ext q
        obtain ⟨p, rfl⟩ := j.surjective q
        exact (and_congr (and_congr_right fun _ => and_congr_left fun _ => hI)
          (not_congr hinj.mem_set_image)).trans (hinj.mem_set_image (a := p)
            (s := ({p | (c - p.1, p.2) ∈ D} ∩ Icc (c - b) (c - a) ×ˢ univ) \ A)).symm
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨(hAD hp).1, hI'.2 (hAD hp).2.1, mem_univ _⟩ }

/-- **One surface after the other** is a surface, if each point of the link in the middle is joined
in it with a point which stands still before. -/
theorem IsSurface.join_of_isPreconnected {L'' : Set Y} {D' : Set (ℝ × Y)} {a' b' s : ℝ}
    (h : IsSurface U L₀ D a b L L') (h' : IsSurface U L₀ D' a' b' L' L'') (hs : b + s = a')
    (hL' : ∀ y ∈ L', ∃ C ⊆ L', IsPreconnected C ∧ y ∈ C ∧ ∃ z ∈ C, ∀ t ∈ Icc a b, (t, z) ∈ D) :
    IsSurface U L₀ (joinSurface D D' b s) a (b' - s) L L'' := by
  have h₁ := h.join_left h' hs
  have h₂ := h.join_right h' hs
  refine h.join h' hs fun A hA hA' hAD => ?_
  have key {S : Set (ℝ × Y)} (hS : IsPreconnected S)
      (hSD : S ⊆ joinSurface D D' b s ∩ Icc a (b' - s) ×ˢ univ) (h0 : (S ∩ A).Nonempty) : S ⊆ A :=
    subset_of_isPreconnected hS hSD hA hA' h0
  -- the middle time
  have hb {p} (hp : p ∈ A) : p.1 ≠ b := by
    rintro rfl
    obtain ⟨C, hCL, hC, hpC, z, hzC, hz⟩ :=
      hL' p.2 ((h₁.eventually_right.self_of_nhds p.2).1 (hAD hp).1)
    have h3 := key (hC.image (fun y => (p.1, y)) (by fun_prop)) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(h₁.eventually_right.self_of_nhds x).2 (hCL hx), ⟨h₁.lt.le, h₂.lt.le⟩, trivial⟩)
      ⟨_, ⟨p.2, hpC, rfl⟩, hp⟩
    have h4 := key ((isPreconnected_Icc (a := a)).image (fun t => (t, z)) (by fun_prop)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(mem_joinSurface_of_le ht.2).2 (hz t ht), ⟨ht.1, ht.2.trans h₂.lt.le⟩, trivial⟩)
      ⟨_, ⟨p.1, right_mem_Icc.2 h₁.lt.le, rfl⟩, h3 ⟨z, hzC, rfl⟩⟩
    exact (hAD (h4 ⟨a, left_mem_Icc.2 h₁.lt.le, rfl⟩)).2.1.1.false
  -- the two halves
  have h3 {c d : ℝ} {M M' : Set Y} (hcd : IsSurface U L₀ (joinSurface D D' b s) c d M M')
      (hI : Icc c d ⊆ Icc a (b' - s)) (hA₀ : ∀ p ∈ A, p.1 ∈ Icc c d → p.1 ∈ Ioo c d) {p}
      (hp : p ∈ A) : p.1 ∉ Icc c d := fun hpI => by
    have hcl : IsClosed (Icc c d ×ˢ univ : Set (ℝ × Y)) := isClosed_Icc.prod isClosed_univ
    refine (hcd.eq_empty (hA.inter hcl) ?_ fun q hq =>
      ⟨(hAD hq.1).1, hA₀ q hq.1 hq.2.1, trivial⟩).le ⟨hp, hpI, trivial⟩
    convert hA'.inter hcl using 1
    ext q
    exact ⟨fun hq => ⟨⟨⟨hq.1.1, hI hq.1.2.1, trivial⟩, fun h => hq.2 ⟨h, hq.1.2⟩⟩, hq.1.2⟩,
      fun hq => ⟨⟨hq.1.1.1, hq.2⟩, fun h => hq.1.2 h.1⟩⟩
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have hpI := (hAD hp).2.1
  rcases le_total p.1 b with h4 | h4
  · exact h3 h₁ (Icc_subset_Icc_right h₂.lt.le)
      (fun q hq hqI => ⟨(hAD hq).2.1.1, hqI.2.lt_of_ne (hb hq)⟩) hp ⟨hpI.1.le, h4⟩
  · exact h3 h₂ (Icc_subset_Icc_left h₁.lt.le)
      (fun q hq hqI => ⟨hqI.1.lt_of_ne' (hb hq), (hAD hq).2.1.2⟩) hp ⟨h4, hpI.2.le⟩

variable [T2Space Y] {T : LinkGroups U L₀} {κ : ℂ × ℝ → Y} {f f' : ℂ → ℝ} {s : ℝ}

/-- The map of a saddle is that of a growing region, up to sign. -/
private theorem exists_isGrowth_of_saddleTime (hκ : IsChartOff U κ) (h : IsChange κ f f' L L')
    (hff' : f ≤ f' ∨ f' ≤ f) (has : a < s) (hsb : s + 1 < b) (hD : ∀ t ∈ Icc a b, ∀ q,
      (t, κ q) ∈ D ↔ f q.1 + (saddleTime (t - s) + 1) / 2 * (f' q.1 - f q.1) = 0 ∧ q.2 = 0)
    (hDL : ∀ t ∈ Icc a b, ∀ y ∉ range κ, (t, y) ∈ D ↔ y ∈ L) {m : T.Group L →+ T.Group L'}
    (hm : T.IsMap D a b L L' m) : ∃ n, T.IsGrowth κ L L' n ∧ ∃ s : ℤˣ, ∀ x, m x = s • n x := by
  have hc := contDiff_saddleTime
  refine hm.exists_isGrowth hκ h hff' (c := fun t => (saddleTime (t - s) + 1) / 2) (by fun_prop)
    (fun r t hrt => ?_) (fun t ht => ?_) has hsb (fun t ht => ?_) (fun t ht => ?_) hD hDL
  · have h1 := monotone_saddleTime (sub_le_sub_right hrt s)
    linarith
  · have h1 : deriv saddleTime (t - s) / 2 = 0 := by simpa [deriv_comp_sub_const] using ht
    rcases saddleTime_eq_neg_one_or_one ((div_eq_zero_iff.1 h1).resolve_right two_ne_zero)
      with h2 | h2
    · exact .inl (by norm_num [h2])
    · exact .inr (by norm_num [h2])
  · simp [saddleTime_of_le (show t - s ≤ 1 / 8 by linarith)]
  · simp [saddleTime_of_ge (show 7 / 8 ≤ t - s by linarith)]

/-- **A saddle and the way back** have the composite of the maps of two growing regions.  The saddle
takes place from the time `s` to the time `s + 1`, and the way back from `s'` to `s' + 1`. -/
theorem LinkGroups.exists_isMap_back (hκ : IsChartOff U κ) (h : IsChange κ f f' L L')
    (hff' : f ≤ f' ∨ f' ≤ f)
    (hD : ∀ t q, (t, κ q) ∈ D ↔ f q.1 + (saddleTime t + 1) / 2 * (f' q.1 - f q.1) = 0 ∧ q.2 = 0)
    (hDL : ∀ t, ∀ y ∉ range κ, (t, y) ∈ D ↔ y ∈ L)
    (hS : ∀ a b, a < 0 → 1 < b → IsSurface U L₀ D a b L L') (hf' : IsPreconnected (f' ⁻¹' {0}))
    {z : ℂ} (hz : f z = 0) (hz' : f' z = 0) {s' : ℝ} (has : a < s) (hss' : s + 1 < s')
    (hsb : s' + 1 < b) :
    ∃ m n n', T.IsMap {p | (min (p.1 - s) (s' + 1 - p.1), p.2) ∈ D} a b L L m ∧
      T.IsGrowth κ L L' n ∧ T.IsGrowth κ L' L n' ∧ ∃ s : ℤˣ, ∀ x, n' (n x) = s • m x := by
  set c := (s + s' + 1) / 2 with hc
  have h₁ : IsSurface U L₀ {p | (1 * p.1 + -s, p.2) ∈ D} a c L L' :=
    IsSurface.comp_time one_pos (hS _ _ (by linarith) (by linarith))
  have h₂ := (hS (s' + 1 - b) (s' + 1 - c) (by linarith) (by linarith)).reverse (s' + 1)
  rw [sub_sub_cancel, sub_sub_cancel] at h₂
  have hj : joinSurface {p | (1 * p.1 + -s, p.2) ∈ D} {p | (s' + 1 - p.1, p.2) ∈ D} c 0 =
      {p | (min (p.1 - s) (s' + 1 - p.1), p.2) ∈ D} := by
    ext p
    rcases le_or_gt p.1 c with hp | hp
    · rw [mem_joinSurface_of_le hp, mem_ofPred, mem_ofPred, one_mul, ← sub_eq_add_neg,
        min_eq_left (by linarith)]
    · rw [mem_joinSurface_of_lt hp, mem_ofPred, mem_ofPred, add_zero, min_eq_right (by linarith)]
  have h₃ := h₁.join_of_isPreconnected h₂ (add_zero c) fun y hy => by
    by_cases hyκ : y ∈ range κ
    · obtain ⟨q, rfl⟩ := hyκ
      obtain ⟨hq, hq'⟩ := (h.mem_iff' q).1 hy
      refine ⟨(fun z => κ (z, 0)) '' (f' ⁻¹' {0}), ?_, hf'.image _
        (hκ.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)).continuousOn,
        ⟨q.1, hq, congrArg κ (Prod.ext rfl hq'.symm)⟩, _, ⟨z, hz', rfl⟩, fun t _ => ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact (h.mem_iff' _).2 ⟨hw, rfl⟩
      · exact (hD _ _).2 ⟨by simp [hz, hz'], rfl⟩
    · exact ⟨{y}, singleton_subset_iff.2 hy, isPreconnected_singleton, rfl, y, rfl,
        fun t _ => (hDL _ _ hyκ).2 ((h.mem_iff_mem hyκ).2 hy)⟩
  obtain ⟨m₁, hm₁⟩ := T.exists_isMap h₁
  obtain ⟨m₂, hm₂⟩ := T.exists_isMap h₂
  obtain ⟨m, hm, u, hu⟩ := T.exists_isMap_join hm₁ hm₂ (add_zero c) h₃
  rw [hj, sub_zero] at hm
  obtain ⟨n, hn, v, hv⟩ := exists_isGrowth_of_saddleTime hκ h hff' has (by linarith)
    (D := {p | (1 * p.1 + -s, p.2) ∈ D})
    (fun t _ q => by rw [mem_ofPred, hD, one_mul, ← sub_eq_add_neg])
    (fun t _ y hy => hDL _ y hy) hm₁
  obtain ⟨n', hn', v', hv'⟩ := exists_isGrowth_of_saddleTime hκ h.symm hff'.symm (s := s')
    (D := {p | (s' + 1 - p.1, p.2) ∈ D}) (by linarith) hsb
    (fun t _ q => by
      rw [mem_ofPred, hD, show s' + 1 - t = 1 - (t - s') by ring, saddleTime_one_sub]
      refine and_congr_left fun _ => ?_
      ring_nf)
    (fun t _ y hy => (hDL _ y hy).trans (h.mem_iff_mem hy)) hm₂
  refine ⟨m, n, n', hm, hn, hn', v' * v * u, fun x => ?_⟩
  have h4 := hu x
  rw [hv, Units.smul_def v, map_zsmul, hv', ← Units.smul_def, smul_smul] at h4
  rw [mul_smul, ← h4, smul_smul, mul_comm v' v, Int.units_mul_self, one_smul]

end FurtherProofs.SingularCube
