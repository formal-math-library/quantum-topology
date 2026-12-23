/-
A change of coordinates is shrunk into a small set at the outer sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.BallAutomorphism
import Canon.Lemmas.FloerLinks.Ball.CoordChange.BallFamily

/-!
# Shrinking the support of a map of the shell

A map of the shell that is the identity near the inner sphere and near a point `z` of the outer
one extends by the identity to the ball.  Conjugated by automorphisms of the ball whose poles run
from the centre towards `z`, it moves in the end only points of a given neighbourhood of `-z`.

## Main results

* `FloerLinks.Ball.exists_shellJoined_supported`.
-/

open Set Function Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- A map of the shell that fixes a neighbourhood of the inner ball is a diffeomorphism of the
ball. -/
theorem exists_extension_of_fixed {E : E₄ → E₄} (hE : IsShellMap E)
    {δ : ℝ} (hδ : 0 < δ) (hin : ∀ x, ‖x‖ < 1 / 2 + δ → E x = x) :
    ∃ (V : Set E₄) (E' : E₄ → E₄), IsOpen V ∧ closedBall 0 1 ⊆ V ∧ ContDiffOn ℝ ∞ E V ∧
      ContDiffOn ℝ ∞ E' V ∧ MapsTo E (closedBall 0 1) (closedBall 0 1) ∧
      MapsTo E' (closedBall 0 1) (closedBall 0 1) ∧
      InvOn E' E (closedBall 0 1) (closedBall 0 1) ∧
      (∀ x ∈ closedBall (0 : E₄) 1, ‖E x‖ = 1 ↔ ‖x‖ = 1) ∧
      ∀ x ∈ closedBall (0 : E₄) 1, 0 < (fderiv ℝ E x).det := by
  obtain ⟨W, hW, hsW, hEW⟩ := hE.exists_contDiffOn
  set B : Set E₄ := {x | ‖x‖ < 1 / 2 + δ}
  have hB : IsOpen B := isOpen_lt continuous_norm continuous_const
  have hsub : closedBall (0 : E₄) 1 ⊆ W ∪ B := fun x hx => by
    rcases lt_or_ge ‖x‖ (1 / 2 + δ) with h | h
    · exact Or.inr h
    · exact Or.inl (hsW ⟨by linarith, mem_closedBall_zero_iff.1 hx⟩)
  have hsm : ContDiffOn ℝ ∞ E (W ∪ B) := by
    rintro x (hx | hx)
    · exact (hEW.contDiffAt (hW.mem_nhds hx)).contDiffWithinAt
    · exact (contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hB.mem_nhds hx) fun y hy => hin y hy)).contDiffWithinAt
  have hcase : ∀ x ∈ closedBall (0 : E₄) 1, x ∈ B ∧ E x = x ∨ x ∈ roundShell := fun x hx => by
    rcases lt_or_ge ‖x‖ (1 / 2 + δ) with h | h
    · exact Or.inl ⟨h, hin x h⟩
    · exact Or.inr ⟨by linarith, mem_closedBall_zero_iff.1 hx⟩
  have hmaps : MapsTo E (closedBall 0 1) (closedBall 0 1) := fun x hx => by
    rcases hcase x hx with ⟨-, h⟩ | h
    · rwa [h]
    · exact mem_closedBall_zero_iff.2 (hE.bijOn.mapsTo h).2
  have hsurj : SurjOn E (closedBall 0 1) (closedBall 0 1) := fun y hy => by
    rcases hcase y hy with ⟨-, h⟩ | h
    · exact ⟨y, hy, h⟩
    · obtain ⟨x, hx, hxy⟩ := hE.bijOn.surjOn h
      exact ⟨x, mem_closedBall_zero_iff.2 hx.2, hxy⟩
  have hinj : InjOn E (closedBall 0 1) := fun x hx y hy hxy => by
    rcases lt_or_ge ‖x‖ (1 / 2) with hx1 | hx1 <;> rcases lt_or_ge ‖y‖ (1 / 2) with hy1 | hy1
    · rwa [hin x (by linarith), hin y (by linarith)] at hxy
    · rw [hin x (by linarith)] at hxy
      exact absurd (hxy ▸ (hE.bijOn.mapsTo ⟨hy1, mem_closedBall_zero_iff.1 hy⟩).1) (not_le.2 hx1)
    · rw [hin y (by linarith)] at hxy
      exact absurd (hxy.symm ▸ (hE.bijOn.mapsTo ⟨hx1, mem_closedBall_zero_iff.1 hx⟩).1)
        (not_le.2 hy1)
    · exact hE.bijOn.injOn ⟨hx1, mem_closedBall_zero_iff.1 hx⟩
        ⟨hy1, mem_closedBall_zero_iff.1 hy⟩ hxy
  have hdet : ∀ x ∈ closedBall (0 : E₄) 1, 0 < (fderiv ℝ E x).det := fun x hx => by
    rcases hcase x hx with ⟨h, -⟩ | h
    · rw [Filter.EventuallyEq.fderiv_eq (f₁ := E) (f := id)
        (Filter.eventually_of_mem (hB.mem_nhds h) fun y hy => hin y hy), fderiv_id]
      simp [ContinuousLinearMap.det]
    · exact hE.det_pos x h
  obtain ⟨e, hK, heW, he, -, hes, -⟩ := LinkedBall.exists_openPartialHomeomorph_of_compact
    (isCompact_closedBall (0 : E₄) 1) (hW.union hB) hsub hsm hinj fun x hx =>
      (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ (hdet x hx).ne').bijective
  have hinv : ∀ x ∈ closedBall (0 : E₄) 1, e.symm (E x) = x := fun x hx => by
    rw [← he]
    exact e.left_inv (hK hx)
  refine ⟨(W ∪ B) ∩ e.target, e.symm, (hW.union hB).inter e.open_target, fun y hy => ⟨hsub hy, ?_⟩,
    hsm.mono inter_subset_left, hes.mono inter_subset_right, hmaps, fun y hy => ?_,
    ⟨hinv, fun y hy => ?_⟩, fun x hx => ?_, hdet⟩
  · obtain ⟨x, hx, rfl⟩ := hsurj hy
    rw [← he]
    exact e.map_source (hK hx)
  · obtain ⟨x, hx, rfl⟩ := hsurj hy
    rwa [hinv x hx]
  · obtain ⟨x, hx, rfl⟩ := hsurj hy
    rw [hinv x hx]
  · rcases hcase x hx with ⟨-, h⟩ | h
    · rw [h]
    · exact hE.norm_eq_one_iff x h

/-- An automorphism with a moving pole, after a map, is smooth jointly. -/
theorem contDiffOn_ballShift_comp {a : ℝ × E₄ → E₄} {g : ℝ × E₄ → E₄} {W : Set (ℝ × E₄)}
    (ha : ContDiffOn ℝ ∞ a W) (hg : ContDiffOn ℝ ∞ g W) (hW : IsOpen W) :
    IsOpen (W ∩ (fun p => (a p, g p)) ⁻¹' {q : E₄ × E₄ | ballShiftDen q.1 q.2 ≠ 0}) ∧
      ContDiffOn ℝ ∞ (fun p => ballShift (a p) (g p))
        (W ∩ (fun p => (a p, g p)) ⁻¹' {q : E₄ × E₄ | ballShiftDen q.1 q.2 ≠ 0}) :=
  have h : ContDiffOn ℝ ∞ (fun p => (a p, g p)) W := ha.prodMk hg
  ⟨h.continuousOn.isOpen_inter_preimage hW isOpen_setOf_ballShiftDen_ne_zero,
    ContDiffOn.comp (g := fun q : E₄ × E₄ => ballShift q.1 q.2) (f := fun p => (a p, g p))
      contDiffOn_ballShift (h.mono inter_subset_left) fun _ hp => hp.2⟩

/-- An automorphism, a map and a second automorphism, with moving poles, are smooth jointly. -/
theorem exists_contDiffOn_conjugate {f : E₄ → E₄} {V : Set E₄} (hV : IsOpen V)
    (hBV : closedBall 0 1 ⊆ V) (hf : ContDiffOn ℝ ∞ f V)
    (hfB : MapsTo f (closedBall 0 1) (closedBall 0 1)) {a b : ℝ → E₄} {A : Set ℝ} (hA : IsOpen A)
    (hI : Icc 0 1 ⊆ A) (ha : ContDiffOn ℝ ∞ a A) (hb : ContDiffOn ℝ ∞ b A)
    (ha1 : ∀ u ∈ Icc (0 : ℝ) 1, ‖a u‖ < 1) (hb1 : ∀ u ∈ Icc (0 : ℝ) 1, ‖b u‖ < 1) :
    ∃ W : Set (ℝ × E₄), IsOpen W ∧ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E₄) 1 ⊆ W ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E₄ => ballShift (b p.1) (f (ballShift (a p.1) p.2))) W := by
  have hA' : IsOpen (Prod.fst ⁻¹' A : Set (ℝ × E₄)) := hA.preimage continuous_fst
  obtain ⟨hW₁, h1⟩ := contDiffOn_ballShift_comp (a := fun p : ℝ × E₄ => a p.1) (g := Prod.snd)
    (ha.comp contDiffOn_fst fun p hp => hp) contDiffOn_snd hA'
  have hW₂ := h1.continuousOn.isOpen_inter_preimage hW₁ hV
  obtain ⟨hW₃, h3⟩ := contDiffOn_ballShift_comp (a := fun p : ℝ × E₄ => b p.1)
    (g := fun p : ℝ × E₄ => f (ballShift (a p.1) p.2))
    (hb.comp contDiffOn_fst fun p hp => hp.1.1)
    (hf.comp (h1.mono inter_subset_left) fun p hp => hp.2) hW₂
  refine ⟨_, hW₃, fun p hp => ?_, h3⟩
  have hx := mem_closedBall_zero_iff.1 hp.2
  have hy : ballShift (a p.1) p.2 ∈ closedBall (0 : E₄) 1 :=
    mem_closedBall_zero_iff.2 (norm_ballShift_le_one (ha1 _ hp.1) hx)
  exact ⟨⟨⟨hI hp.1, (ballShiftDen_pos (ha1 _ hp.1) hx).ne'⟩, hBV hy⟩,
    (ballShiftDen_pos (hb1 _ hp.1) (mem_closedBall_zero_iff.1 (hfB hy))).ne'⟩

/-- **Shrinking.**  A map of the shell that is the identity near the inner sphere and near a point
of the outer sphere is joined to one supported in any open set around the opposite point. -/
theorem exists_shellJoined_supported {E : E₄ → E₄} (hE : IsShellMap E)
    (hin : ∃ δ > 0, ∀ x, ‖x‖ < 1 / 2 + δ → E x = x) {z : E₄} (hz : ‖z‖ = 1)
    (hfix : ∀ᶠ x in 𝓝 z, E x = x) {U : Set E₄} (hU : IsOpen U) (hzU : -z ∈ U) :
    ∃ E', IsShellMap E' ∧ ShellJoined E E' ∧ ∀ x ∈ roundShell \ U, E' x = x := by
  obtain ⟨δ, hδ, hin⟩ := hin
  obtain ⟨V, Ei, hV, hBV, hEs, hEis, hEm, hEim, hinv, hEone, hEdet⟩ :=
    exists_extension_of_fixed hE hδ hin
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 hfix
  set K : Set E₄ := closedBall 0 1 \ N
  set U' : Set E₄ := U ∩ {x | 3 / 4 < ‖x‖}
  have hev := eventually_forall_ballShift_mem hz ((isCompact_closedBall 0 1).diff hNo)
    (fun h : z ∈ K => h.2 hzN) (hU.inter (isOpen_lt continuous_const continuous_norm))
    (show -z ∈ U' from ⟨hzU, by show (3 / 4 : ℝ) < ‖-z‖; rw [norm_neg, hz]; norm_num⟩)
  have hevN : ∀ᶠ t : ℝ in 𝓝 1, t • z ∈ N :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (hNo.mem_nhds (show (1 : ℝ) • z ∈ N by rwa [one_smul]))
  obtain ⟨t, ⟨ht, htN⟩, ht0, ht1⟩ := (((hev.and hevN).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos)).exists
  set c : ℝ → E₄ := fun u => u • t • z
  have hcs : ContDiff ℝ ∞ c := contDiff_id.smul contDiff_const
  have hc1 : ∀ u ∈ Icc (0 : ℝ) 1, ‖c u‖ < 1 := fun u hu => by
    rw [norm_smul, norm_smul, hz, mul_one, Real.norm_of_nonneg hu.1, Real.norm_of_nonneg ht0.le]
    nlinarith [hu.2]
  have hcn : ∀ u ∈ Icc (0 : ℝ) 1, ‖-c u‖ < 1 := fun u hu => by rw [norm_neg]; exact hc1 u hu
  set b : ℝ → E₄ := fun u => E (c u)
  set A : Set ℝ := c ⁻¹' V
  have hA : IsOpen A := hV.preimage hcs.continuous
  have hIA : Icc (0 : ℝ) 1 ⊆ A := fun u hu => hBV (mem_closedBall_zero_iff.2 (hc1 u hu).le)
  have hbs : ContDiffOn ℝ ∞ b A := hEs.comp hcs.contDiffOn fun u hu => hu
  have hb1 : ∀ u ∈ Icc (0 : ℝ) 1, ‖b u‖ < 1 := fun u hu => by
    have hm : c u ∈ closedBall (0 : E₄) 1 := mem_closedBall_zero_iff.2 (hc1 u hu).le
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hEm hm)) fun h =>
      (hc1 u hu).ne ((hEone _ hm).1 h)
  have hbn : ∀ u ∈ Icc (0 : ℝ) 1, ‖-b u‖ < 1 := fun u hu => by rw [norm_neg]; exact hb1 u hu
  set G : ℝ → E₄ → E₄ := fun u x => ballShift (b u) (E (ballShift (-c u) x))
  set H : ℝ → E₄ → E₄ := fun u y => ballShift (c u) (Ei (ballShift (-b u) y))
  obtain ⟨W₁, hW₁, hs₁, hG⟩ :=
    exists_contDiffOn_conjugate hV hBV hEs hEm hA hIA hcs.neg.contDiffOn hbs hcn hb1
  obtain ⟨W₂, hW₂, hs₂, hH⟩ :=
    exists_contDiffOn_conjugate hV hBV hEis hEim hA hIA hbs.neg hcs.contDiffOn hbn hc1
  have hball : IsBallFamily G H := by
    refine ⟨⟨W₁ ∩ W₂, hW₁.inter hW₂, subset_inter hs₁ hs₂, hG.mono inter_subset_left,
      hH.mono inter_subset_right⟩, fun u hu => ⟨?_, ?_⟩, fun u hu => ⟨?_, ?_⟩, fun u hu x hx => ?_,
      fun u hu => ?_, fun u hu x hx => ?_⟩
    · exact (bijOn_ballShift (hb1 u hu)).mapsTo.comp (hEm.comp (bijOn_ballShift (hcn u hu)).mapsTo)
    · exact (bijOn_ballShift (hc1 u hu)).mapsTo.comp (hEim.comp (bijOn_ballShift (hbn u hu)).mapsTo)
    · intro x hx
      have h1 := (bijOn_ballShift (hcn u hu)).mapsTo hx
      show ballShift (c u) (Ei (ballShift (-b u) (ballShift (b u) (E (ballShift (-c u) x))))) = x
      rw [ballShift_neg_self (hb1 u hu) (mem_closedBall_zero_iff.1 (hEm h1)), hinv.1 h1,
        ballShift_self_neg (hc1 u hu) (mem_closedBall_zero_iff.1 hx)]
    · intro y hy
      have h1 := (bijOn_ballShift (hbn u hu)).mapsTo hy
      show ballShift (b u) (E (ballShift (-c u) (ballShift (c u) (Ei (ballShift (-b u) y))))) = y
      rw [ballShift_neg_self (hc1 u hu) (mem_closedBall_zero_iff.1 (hEim h1)), hinv.2 h1,
        ballShift_self_neg (hb1 u hu) (mem_closedBall_zero_iff.1 hy)]
    · have h1 := (bijOn_ballShift (hcn u hu)).mapsTo hx
      exact ((norm_ballShift_eq_one_iff (hb1 u hu) (mem_closedBall_zero_iff.1 (hEm h1))).trans
        (hEone _ h1)).trans (norm_ballShift_eq_one_iff (hcn u hu) (mem_closedBall_zero_iff.1 hx))
    · show ballShift (b u) (E (ballShift (-c u) 0)) = 0
      rw [ballShift_neg_zero]
      exact ballShift_self _
    · have hx1 := mem_closedBall_zero_iff.1 hx
      have h1 := (bijOn_ballShift (hcn u hu)).mapsTo hx
      have h2 := mem_closedBall_zero_iff.1 (hEm h1)
      have d1 := (contDiffAt_ballShift (ballShiftDen_pos (hcn u hu) hx1).ne').differentiableAt
        (n := ∞) (by simp)
      have d2 := (hEs.contDiffAt (hV.mem_nhds (hBV h1))).differentiableAt (by simp)
      have d3 := (contDiffAt_ballShift (ballShiftDen_pos (hb1 u hu) h2).ne').differentiableAt
        (n := ∞) (by simp)
      have hd := fderiv_comp x d3 (d2.comp x d1)
      rw [fderiv_comp x d2 d1] at hd
      refine (congrArg ContinuousLinearMap.det hd).symm ▸ ?_
      show 0 < LinearMap.det (((fderiv ℝ _ _ : E₄ →L[ℝ] E₄) : E₄ →ₗ[ℝ] E₄) ∘ₗ
        (((fderiv ℝ _ _ : E₄ →L[ℝ] E₄) : E₄ →ₗ[ℝ] E₄) ∘ₗ
          ((fderiv ℝ _ _ : E₄ →L[ℝ] E₄) : E₄ →ₗ[ℝ] E₄)))
      rw [LinearMap.det_comp, LinearMap.det_comp]
      exact mul_pos (det_fderiv_ballShift_pos (hb1 u hu) h2)
        (mul_pos (hEdet _ h1) (det_fderiv_ballShift_pos (hcn u hu) hx1))
  have hE0 : G 0 = E := funext fun x => by
    have hb0 : b 0 = 0 := by
      show E ((0 : ℝ) • t • z) = 0
      rw [zero_smul]
      exact hin 0 (by rw [norm_zero]; linarith)
    show ballShift (b 0) (E (ballShift (-c 0) x)) = E x
    rw [hb0, show c 0 = 0 from zero_smul ℝ _, neg_zero, ballShift_zero, ballShift_zero]
  -- outside the small set the last stage is the identity
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hout : ∀ x ∈ closedBall (0 : E₄) 1, x ∉ U' → G 1 x = x := fun x hx hxU => by
    have hc : c 1 = t • z := one_smul ℝ _
    have hb : b 1 = t • z := by
      show E (c 1) = t • z
      rw [hc]
      exact hN _ htN
    have hy := (bijOn_ballShift (hcn 1 hone)).mapsTo hx
    have hx' := ballShift_self_neg (hc1 1 hone) (mem_closedBall_zero_iff.1 hx)
    have hyN : ballShift (-c 1) x ∈ N := by
      by_contra h
      have h2 := ht (ballShift (-c 1) x) ⟨hy, h⟩
      rw [← hc, hx'] at h2
      exact hxU h2
    show ballShift (b 1) (E (ballShift (-c 1) x)) = x
    rw [hN _ hyN, hb, ← hc, hx']
  have h0 : ∀ x : E₄, ‖x‖ ≤ 1 / 2 → G 0 x = x := fun x hx => by
    rw [hE0]
    exact hin x (by linarith)
  have h1 : ∀ x : E₄, ‖x‖ ≤ 1 / 2 → G 1 x = x := fun x hx =>
    hout x (mem_closedBall_zero_iff.2 (hx.trans (by norm_num))) fun h => by
      have h2 : (3 / 4 : ℝ) < ‖x‖ := h.2
      linarith
  obtain ⟨hmap, hjoin⟩ := shellJoined_of_isBallFamily hball h0 h1
  exact ⟨G 1, hmap, hE0 ▸ hjoin, fun x hx =>
    hout x (mem_closedBall_zero_iff.2 hx.1.2) fun h => hx.2 h.1⟩

end FloerLinks.Ball

end
