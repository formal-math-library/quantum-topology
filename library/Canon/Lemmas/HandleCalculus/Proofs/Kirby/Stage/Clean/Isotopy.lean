/-
Isotopies of tubes on the left of the column level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Regions
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.IsotopicTubes

/-!
# Isotopies on the left

Tubes are isotopic on the left when a family of tubes in the part left of the line at `-1/32`
joins them.  Small shrinkings of the ends of a family with embedded cores there are so isotopic.

## Main definitions

* `HandleCalculus.Calculus.IsLeftIsotopic`.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.exists_leftFamily`,
  `HandleCalculus.Calculus.IsColumnLevel.eventually_isLeftIsotopic`.
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k n d : ℕ} {c : Fin n → ℂ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4}
  {A : E4 ≃ₗᵢ[ℝ] E4} {ψ : SphereThree → Y.carrier} {σ : Fin n → ℝ × ℂ → Y.carrier}
  {α β m : ℝ → ℝ} {T T' T'' : Fin d → ℝ × ℂ → Y.carrier}

/-- The left part of the level in space. -/
def leftPart (k : ℕ) (c : Fin n → ℂ) : Set E4 :=
  (columnNode k c).level ∩ {p | (secondCoord p).re < -(1 / 32)}

/-- The tubes are isotopic by tubes in the left region. -/
def IsLeftIsotopic (k : ℕ) (c : Fin n → ℂ) (j : Y.carrier → E4)
    (T T' : Fin d → ℝ × ℂ → Y.carrier) : Prop :=
  Cerf.AreIsotopicTubes (leftPart k c) (fun i p => j (T i p)) fun i p => j (T' i p)

/-- Left isotopies follow one another. -/
theorem IsLeftIsotopic.trans (h : IsLeftIsotopic k c j T T') (h' : IsLeftIsotopic k c j T' T'') :
    IsLeftIsotopic k c j T T'' :=
  Cerf.AreIsotopicTubes.trans h h'

namespace IsColumnLevel

variable (h : IsColumnLevel k c Y j A ψ σ α β m)

include h

/-- Tubes on the left are tubes in the left part. -/
theorem isTubeSystem_leftPart (hT : Cerf.IsTubes T)
    (hleft : ∀ i p, T i p ∈ leftRegion j (1 / 32)) :
    Cerf.IsTubeSystem (leftPart k c) fun i p => j (T i p) :=
  { h.isLevelCopy.isTubeSystem hT with
    mem := fun i p => ⟨(h.isLevelCopy.isTubeSystem hT).mem i p, hleft i p⟩ }

/-- A family of tubes on the left is an isotopy. -/
theorem isLeftIsotopic_of_family {H : ℝ → Fin d → ℝ × ℂ → Y.carrier}
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (ht : ∀ u, Cerf.IsTubes (H u)) (hleft : ∀ u i p, H u i p ∈ leftRegion j (1 / 32)) :
    IsLeftIsotopic k c j (H 0) (H 1) :=
  ⟨fun u i p => j (H u i p), fun i => h.isLevelCopy.1.comp (hs i),
    fun u => h.isTubeSystem_leftPart (ht u) (hleft u), rfl, rfl⟩

/-- The left isotopies are families of tubes. -/
theorem exists_leftFamily (hT : IsLeftIsotopic k c j T T') :
    ∃ H : ℝ → Fin d → ℝ × ℂ → Y.carrier,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
      (∀ u, Cerf.IsTubes (H u)) ∧ (∀ u i p, H u i p ∈ leftRegion j (1 / 32)) ∧
      H 0 = T ∧ H 1 = T' := by
  have hN : (columnNode k c).IsRegular := isRegular_cut h.cutData
  obtain ⟨G, hs, hG, h0, h1⟩ := hT
  choose g hg hjg using fun i =>
    h.isLevelCopy.exists_lift hN (hs i) fun q => ((hG q.1).mem i q.2).1
  have e : ∀ u, (fun i p => j (g i (u, p))) = G u := fun u =>
    funext fun i => funext fun p => hjg i (u, p)
  refine ⟨fun u i p => g i (u, p), fun i => hg i, fun u => h.isLevelCopy.isTubes hN ?_,
    fun u i p => ?_, funext fun i => funext fun p => h.isLevelCopy.2.1.injective ?_,
    funext fun i => funext fun p => h.isLevelCopy.2.1.injective ?_⟩
  · rw [e u]
    exact (hG u).mono inter_subset_left
  · show (secondCoord (j (g i (u, p)))).re < -(1 / 32)
    rw [hjg]
    exact ((hG u).mem i p).2
  · rw [hjg]
    exact congrFun (congrFun h0 i) p
  · rw [hjg]
    exact congrFun (congrFun h1 i) p

/-- Tubes on the left are isotopic there to their shrinkings. -/
theorem isLeftIsotopic_shrink (hT : Cerf.IsTubes T)
    (hleft : ∀ i p, T i p ∈ leftRegion j (1 / 32)) {r : ℝ} (hr : 0 < r) :
    IsLeftIsotopic k c j T (Cerf.shrink r T) := by
  set C : ℝ → ℝ := fun u => 1 - smoothTransition u
  set D : ℝ → ℝ := fun u => smoothTransition u * r
  have hC : ∀ u, 0 ≤ C u := fun u => sub_nonneg.2 (smoothTransition.le_one u)
  have hD : ∀ u, 0 ≤ D u := fun u => mul_nonneg (smoothTransition.nonneg u) hr.le
  have hCD : ∀ u, 0 < C u + D u := fun u => by
    rcases eq_or_lt_of_le (hC u) with h' | h'
    · rw [← h']
      have e : smoothTransition u = 1 := by simp only [C] at h'; linarith
      simp [D, e, hr]
    · linarith [hD u]
  set H : ℝ → Fin d → ℝ × ℂ → Y.carrier := fun u i p => T i (p.1, Cerf.squeezeMix (C u) (D u) p.2)
  have e0 : H 0 = T := by
    funext i p
    simp [H, C, D, Cerf.squeezeMix, smoothTransition.zero]
  have e1 : H 1 = Cerf.shrink r T := by
    funext i p
    simp [H, C, D, Cerf.shrink, smoothTransition.one]
  rw [← e1]
  nth_rewrite 1 [← e0]
  exact h.isLeftIsotopic_of_family
    (Cerf.contMDiff_mix (K := fun _ => T) (fun i => (hT.contMDiff i).comp contMDiff_snd)
      contDiff_id (contDiff_const.sub smoothTransition.contDiff)
      (smoothTransition.contDiff.mul contDiff_const))
    (fun u => Cerf.isTubes_squeezeMix hT.contMDiff hT.periodic (S := univ)
      (fun i s w _ => hT.mfderiv_bijective i (s, w))
      (fun i l s t w _ w' _ => hT.injective i l s t w w') (hC u) (hD u) (hCD u)
      fun _ => mem_univ _) fun u i p => hleft i _

omit h in
/-- Near the cores of a compact family of maps with the cores on the left, all is on the left. -/
theorem exists_radius_left (hj : Continuous j) {K : ℝ → Fin d → ℝ × ℂ → Y.carrier}
    (hs : ∀ i, Continuous fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w))
    (hleft : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, K u i (s, 0) ∈ leftRegion j (1 / 32)) :
    ∃ r > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ∀ w ∈ ball (0 : ℂ) r,
      K u i (s, w) ∈ leftRegion j (1 / 32) := by
  have hop : IsOpen (leftRegion j (1 / 32)) :=
    isOpen_lt (Complex.continuous_re.comp
      (Kirby.Straightening.contDiff_secondCoord.continuous.comp hj)) continuous_const
  have h1 : ∀ i, ∀ᶠ w in 𝓝 (0 : ℂ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π),
      K y.1 i (y.2, w) ∈ leftRegion j (1 / 32) := fun i =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y hy =>
      ((hs i).comp (by fun_prop : Continuous fun z : ℂ × ℝ × ℝ => (z.2.1, z.2.2, z.1)))
        |>.continuousAt.eventually_mem (hop.mem_nhds (hleft y.1 hy.1 i y.2))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 h1)
  refine ⟨r, hr, fun u hu i s w hw => ?_⟩
  have hp : Periodic (fun t => K u i (t, w)) (2 * π) := fun t => hper u i t w
  obtain ⟨t, ht, e⟩ := hp.exists_mem_Ico₀ two_pi_pos s
  rw [e]
  exact hball (by simpa using hw) i (u, t) ⟨hu, ht.1, ht.2.le⟩

/-- Small shrinkings of the ends of a family with embedded cores on the left are isotopic. -/
theorem eventually_isLeftIsotopic {K : ℝ → Fin d → ℝ × ℂ → Y.carrier}
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w))
    (hcores : ∀ u ∈ Icc (0 : ℝ) 1, Cerf.IsCores (K u))
    (hleft : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, K u i (s, 0) ∈ leftRegion j (1 / 32)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IsLeftIsotopic k c j (Cerf.shrink r (K 0)) (Cerf.shrink r (K 1)) := by
  obtain ⟨U, -, hIU, r, hr, hU⟩ := Cerf.exists_radius hs hper isCompact_Icc hcores
  obtain ⟨r', hr', hL⟩ := exists_radius_left h.isLevelCopy.1.continuous
    (fun i => (hs i).continuous) hper hleft
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min r r' / 2 by positivity)] with ρ hρ
  have hρr : 2 * ρ < r := by linarith [hρ.2, min_le_left r r']
  have hρr' : 2 * ρ < r' := by linarith [hρ.2, min_le_right r r']
  have hσ : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hfam : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => Cerf.shrink ρ (K (smoothTransition q.1)) i q.2 := fun i => by
    simpa [Cerf.shrink] using Cerf.contMDiff_mix hs smoothTransition.contDiff
      (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := ρ)) i
  have := h.isLeftIsotopic_of_family (H := fun u => Cerf.shrink ρ (K (smoothTransition u))) hfam
    (fun u => Cerf.isTubes_squeezeMix (fun i => (hcores _ (hσ u)).contMDiff i)
      (fun i t w => hper _ i t w) (hU _ (hIU (hσ u))).1 (hU _ (hIU (hσ u))).2 le_rfl hρ.1.le
      (by linarith [hρ.1])
      fun w => mem_ball_zero_iff.2 ((Cerf.norm_squeezeMix_zero_lt hρ.1 w).trans hρr))
    fun u i p => hL _ (hσ u) i p.1 _
      (mem_ball_zero_iff.2 ((Cerf.norm_squeezeMix_zero_lt hρ.1 _).trans hρr'))
  simpa [smoothTransition.zero, smoothTransition.one] using this

end IsColumnLevel

end HandleCalculus.Calculus

end
