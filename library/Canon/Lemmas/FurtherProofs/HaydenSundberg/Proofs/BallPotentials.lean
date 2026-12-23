/-
The complements of the two band discs have infinite cyclic fundamental groups.
-/
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.SlabNorm
import Canon.Lemmas.FurtherProofs.HaydenSundberg.SliceDiscGroup
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.BandSurface
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.CappingPotentials
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.SaddlePotentials
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.TopManifold.SmoothLink

/-!
# The groups of the two discs

The complement in the ball of the surface of a cobordism to the empty link is the complement of the
cobordism, but for the points from which one moves freely to the centre.  So its group is cyclic
when that of the cobordism is, which holds for the discs described by the two bands.

## Main results

* `FurtherProofs.HaydenSundberg.nonempty_fundamentalGroup_mulEquiv_int_of_isBandDisc`.
-/

open Set Metric Topology Function VanKampen Knot Knot.HaydenSundberg FarFloer.HaydenSundberg
open scoped Manifold

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space of the ball. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The point of space and the time of a point of the shell. -/
private def ballToSlab (y : E4) : E3 × ℝ := (stereoProj (‖y‖⁻¹ • y), 2 * (1 - ‖y‖))

/-- A point of the shell off the ray through the pole is that of a point of space and a time. -/
theorem slabToBall_ballToSlab {y : E4} (hy : y 3 ≠ ‖y‖) : slabToBall (ballToSlab y) = y := by
  have h0 : ‖y‖ ≠ 0 := fun h => hy (by rw [h, norm_eq_zero.1 h]; rfl)
  have h1 : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have h2 : (‖y‖⁻¹ • y) 3 ≠ 1 := fun h => hy (by
    rw [PiLp.smul_apply, smul_eq_mul] at h
    field_simp at h
    exact h)
  rw [slabToBall, ballToSlab]
  dsimp only
  rw [stereoInv_stereoProj h1 h2, smul_smul]
  convert one_smul ℝ y
  field_simp
  ring

/-- The ray through the pole is not reached from space. -/
theorem slabToBall_apply_ne {p : E3 × ℝ} (hp : p.2 < 2) : slabToBall p 3 ≠ ‖slabToBall p‖ := by
  rw [norm_slabToBall_eq hp, slabToBall, PiLp.smul_apply, smul_eq_mul]
  exact fun h => stereoInv_apply_three_ne_one p.1
    (mul_left_cancel₀ (by linarith : (1 : ℝ) - p.2 / 2 ≠ 0) (h.trans (mul_one _).symm))

/-- A point of space and a time are those of their point of the shell. -/
private theorem ballToSlab_slabToBall {p : E3 × ℝ} (hp : p.2 < 2) :
    ballToSlab (slabToBall p) = p := by
  have h := norm_slabToBall_eq hp
  have h2 : (ballToSlab (slabToBall p)).2 < 2 := by
    show 2 * (1 - ‖slabToBall p‖) < 2
    linarith
  exact injOn_slabToBall h2 hp (slabToBall_ballToSlab (slabToBall_apply_ne hp))

/-- The point of space and the time are continuous off the ray through the pole. -/
private theorem continuousAt_ballToSlab {y : E4} (hy : y 3 ≠ ‖y‖) : ContinuousAt ballToSlab y := by
  have h0 : ‖y‖ ≠ 0 := fun h => hy (by rw [h, norm_eq_zero.1 h]; rfl)
  have h1 : ContinuousAt (fun z : E4 => ‖z‖⁻¹ • z) y :=
    (continuous_norm.continuousAt.inv₀ h0).smul continuousAt_id
  have h2 : (‖y‖⁻¹ • y) 3 ≠ 1 := fun h => hy (by
    rw [PiLp.smul_apply, smul_eq_mul] at h
    field_simp at h
    exact h)
  have h3 : ∀ v : E4, v 3 ≠ 1 → ContinuousAt stereoProj v := fun v hv => by
    have h : 1 - v 3 ≠ 0 := sub_ne_zero.2 hv.symm
    first
      | exact (contDiffAt_stereoProj hv).continuousAt
      | exact continuousAt_stereoProj hv
      | (unfold stereoProj
         fun_prop (disch := assumption))
      | (refine ContinuousAt.comp (g := WithLp.toLp 2) (f := fun (z : E4) (i : Fin 3) =>
           stereoProj z i) (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt
           (continuousAt_pi.2 fun i => ?_)
         fin_cases i <;> simp [stereoProj] <;> fun_prop (disch := assumption))
  show ContinuousAt (fun z : E4 => (stereoProj (‖z‖⁻¹ • z), 2 * (1 - ‖z‖))) y
  refine ContinuousAt.prodMk ?_ ?_
  · exact ContinuousAt.comp (f := fun z : E4 => ‖z‖⁻¹ • z) (x := y) (h3 _ h2) h1
  · fun_prop

/-- Multiples of a point of the shell lie over the same point of space. -/
theorem smul_slabToBall {x : E3} {s t : ℝ} (ht : t < 2) :
    ((1 - s / 2) / (1 - t / 2)) • slabToBall (x, t) = slabToBall (x, s) := by
  rw [slabToBall, slabToBall, smul_smul, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - t / 2 ≠ 0)]

variable {n : ℕ} {L : Link 𝓘(ℝ, E3) E3 n} {E : Link 𝓘(ℝ, E3) E3 0} {C : LinkCobordism L E}

/-- The points of a cobordism in the ball. -/
theorem slabToBall_mem_ballSurface_iff {p : E3 × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    slabToBall p ∈ C.ballSurface ↔ p ∈ C.carrier := by
  refine ⟨?_, fun h => ⟨p, ⟨h, hp⟩, rfl⟩⟩
  rintro ⟨q, ⟨hq, hq'⟩, he⟩
  rwa [← injOn_slabToBall (show q.2 < 2 by linarith [hq'.2]) (show p.2 < 2 by linarith [hp.2]) he]

/-- At the time one a cobordism to the empty link is over. -/
theorem notMem_carrier_of_one_le {x : E3} {t : ℝ} (ht : 1 ≤ t) : (x, t) ∉ C.carrier := fun h => by
  simpa [Link.carrier] using (mem_carrier_iff_of_one_le C ht).1 h

/-- The points of the ball from which one moves to the centre without meeting the surface. -/
def freeRays (C : LinkCobordism L E) : Set E4 :=
  closedBall 0 1 ∩ keptIn (fun y u => (1 - u) • y) C.ballSurfaceᶜ

/-- The free rays off the pole come from the vertical lines that are free from a time on. -/
theorem slabToBall_mem_freeRays_iff {p : E3 × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) :
    slabToBall p ∈ freeRays C ↔ ∀ t ∈ Icc p.2 1, (p.1, t) ∉ C.carrier := by
  have hp2 : p.2 < 2 := by linarith [hp.2]
  have hpos : 0 < 1 - p.2 / 2 := by linarith
  refine ⟨fun h t ht hm => ?_, fun h => ⟨?_, fun u hu hm => ?_⟩⟩
  · refine h.2 (1 - (1 - t / 2) / (1 - p.2 / 2)) ⟨?_, ?_⟩ ?_
    · rw [sub_nonneg, div_le_one hpos]
      linarith [ht.1]
    · rw [sub_le_self_iff]
      exact div_nonneg (by linarith [ht.2]) hpos.le
    · dsimp only
      rw [sub_sub_cancel, smul_slabToBall hp2]
      exact (slabToBall_mem_ballSurface_iff ⟨hp.1.trans ht.1, ht.2⟩).2 hm
  · rw [mem_closedBall_zero_iff, norm_slabToBall_eq hp2]
    linarith [hp.1]
  · obtain ⟨q, ⟨hq, hq'⟩, he⟩ := hm
    have hq2 : q.2 < 2 := by linarith [hq'.2]
    have hn := congrArg norm he
    rw [norm_slabToBall_eq hq2, norm_smul, norm_slabToBall_eq hp2, Real.norm_of_nonneg
      (by linarith [hu.2])] at hn
    have h1 : slabToBall q = slabToBall (p.1, q.2) := by
      rw [← smul_slabToBall (x := p.1) hp2, he, hn, mul_div_cancel_right₀ _ hpos.ne']
    have h2 : q = (p.1, q.2) := injOn_slabToBall hq2 hq2 h1
    refine h q.2 ⟨?_, hq'.2⟩ (h2 ▸ hq)
    nlinarith [hu.1]

/-- Two free rays off the pole can be moved to one another. -/
theorem joinedIn_freeRays {p : E3 × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1) (h : slabToBall p ∈ freeRays C) :
    JoinedIn (freeRays C ∩ slabToBall '' {q | q.2 ∈ Icc (0 : ℝ) 1}) (slabToBall p)
      (slabToBall (0, 1)) := by
  have h1 := (slabToBall_mem_freeRays_iff hp).1 h
  have key : ∀ q : ℝ → E3 × ℝ, Continuous q → (∀ u ∈ Icc (0 : ℝ) 1, (q u).2 ∈ Icc (0 : ℝ) 1 ∧
      ∀ t ∈ Icc (q u).2 1, ((q u).1, t) ∉ C.carrier) →
      JoinedIn (freeRays C ∩ slabToBall '' {q | q.2 ∈ Icc (0 : ℝ) 1}) (slabToBall (q 0))
        (slabToBall (q 1)) := fun q hq hqu => by
    refine JoinedIn.ofLine (f := fun u => slabToBall (q u))
      (contDiff_slabToBall.continuous.comp hq).continuousOn rfl rfl ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(slabToBall_mem_freeRays_iff (hqu u hu).1).2 (hqu u hu).2, _, (hqu u hu).1, rfl⟩
  have h2 := key (fun u => (p.1, p.2 + u * (1 - p.2))) (by fun_prop) fun u hu => by
    have h3 : p.2 ≤ p.2 + u * (1 - p.2) := by nlinarith [hu.1, hp.2]
    have h4 : p.2 + u * (1 - p.2) ≤ 1 := by nlinarith [hu.2, hp.2]
    exact ⟨⟨hp.1.trans h3, h4⟩, fun t ht => h1 t ⟨h3.trans ht.1, ht.2⟩⟩
  have h3 := key (fun u => ((1 - u) • p.1, 1)) (by fun_prop) fun u _ =>
    ⟨⟨zero_le_one, le_rfl⟩, fun t ht => notMem_carrier_of_one_le ht.1⟩
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, one_smul, sub_self,
    zero_smul] at h2 h3
  exact h2.trans h3

/-- **Cyclic groups pass to the ball.** -/
theorem HasCyclicPotentials.exists_isPotentialMod (hC : HasCyclicPotentials C) {H : Type} [Group H]
    (Φ : ∀ a b : E4, Path a b → H) (hΦ : IsCocycleOn (closedBall 0 1 \ C.ballSurface) Φ) :
    ∃ m φ, IsPotentialMod Φ (Subgroup.zpowers m) (closedBall 0 1 \ C.ballSurface) φ := by
  have hnorm : ∀ p : E3 × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → ‖slabToBall p‖ = 1 - p.2 / 2 := fun p hp =>
    norm_slabToBall_eq (by linarith [hp.2])
  -- the potential in the shell
  let f : E3 × ℝ → E4 := fun p => slabToBall (p.1, max 0 (min p.2 1))
  have hf : Continuous f := contDiff_slabToBall.continuous.comp (by fun_prop)
  have hclamp : ∀ t : ℝ, max 0 (min t 1) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hfU : ∀ p ∉ C.carrier, f p ∈ closedBall (0 : E4) 1 \ C.ballSurface := fun p hp => by
    refine ⟨?_, fun h => hp ?_⟩
    · rw [mem_closedBall_zero_iff, hnorm _ (hclamp p.2)]
      linarith [(hclamp p.2).1]
    · have h1 := (slabToBall_mem_ballSurface_iff (hclamp p.2)).1 h
      rcases le_total p.2 0 with h0 | h0
      · rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0,
          mem_carrier_iff_of_le_zero C le_rfl] at h1
        exact (mem_carrier_iff_of_le_zero C h0).2 h1
      rcases le_total p.2 1 with h2 | h2
      · rwa [min_eq_left h2, max_eq_right h0] at h1
      · rw [min_eq_right h2, max_eq_right zero_le_one] at h1
        exact absurd h1 (notMem_carrier_of_one_le le_rfl)
  obtain ⟨m, φ, hφ⟩ := hC ((hΦ.comap hf).mono hfU)
  have hshell : IsPotentialMod Φ (Subgroup.zpowers m)
      ((closedBall 0 1 \ C.ballSurface) ∩ slabToBall '' {q | q.2 ∈ Icc (0 : ℝ) 1})
      fun y => φ (ballToSlab y) := by
    refine hφ.of_section hf ?_ ?_ ?_
    · rintro _ ⟨-, p, hp, rfl⟩
      exact (continuousAt_ballToSlab
        (slabToBall_apply_ne (show p.2 < 2 by linarith [hp.2]))).continuousWithinAt
    · rintro _ ⟨hy, p, hp, rfl⟩
      rw [ballToSlab_slabToBall (by linarith [hp.2])]
      exact fun hm => hy.2 ((slabToBall_mem_ballSurface_iff hp).2 hm)
    · rintro _ ⟨-, p, hp, rfl⟩
      rw [ballToSlab_slabToBall (by linarith [hp.2])]
      show slabToBall (p.1, max 0 (min p.2 1)) = _
      rw [min_eq_left hp.2, max_eq_right hp.1]
  -- the potential on the free rays
  have h0 : (0 : E4) ∈ closedBall (0 : E4) 1 \ C.ballSurface := by
    refine ⟨mem_closedBall_self zero_le_one, fun ⟨p, hp, he⟩ => ?_⟩
    have h1 := hnorm p hp.2
    rw [he, norm_zero] at h1
    linarith [hp.2.2]
  have hstar : ∀ y ∈ freeRays C, ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • y ∈ closedBall (0 : E4) 1 \ C.ballSurface := fun y hy u hu => by
    refine ⟨?_, hy.2 u hu⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hu.2])]
    exact mul_le_one₀ (by linarith [hu.1]) (norm_nonneg y) (mem_closedBall_zero_iff.1 hy.1)
  obtain ⟨ψ, hψ⟩ := hΦ.exists_isPotentialMod_convex (convex_singleton 0) (singleton_subset_iff.2 h0)
  obtain ⟨χ, hχ, -⟩ := hψ.exists_push hΦ (W := freeRays C) (G := fun y u => (1 - u) • y)
    (by fun_prop) hstar (fun y _ => by simp) fun y _ => by simp
  refine ⟨m, hshell.exists_union hχ hΦ (fun y hy => ?_) (b := slabToBall (0, 1)) ?_⟩
  · by_cases hyf : y ∈ freeRays C
    · have hclosed : IsClosed C.ballSurface :=
        (C.isCompact'.image contDiff_slabToBall.continuous).isClosed
      exact .inl (mem_nhdsWithin.2 ⟨_, isOpen_keptIn (G := fun (y : E4) u => (1 - u) • y)
        (by fun_prop) hclosed.isOpen_compl, hyf.2, fun z hz => ⟨hz.2.1, hz.1⟩⟩)
    · have hO : IsOpen {z : E4 | 1 / 2 < ‖z‖ ∧ z 3 ≠ ‖z‖} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_ne_fun (by fun_prop) continuous_norm)
      refine .inr (mem_nhdsWithin.2 ⟨_, hO, ?_, fun z hz => ⟨hz.2, ballToSlab z, ⟨?_, ?_⟩,
        slabToBall_ballToSlab hz.1.2⟩⟩)
      · obtain ⟨u, hu, hm⟩ : ∃ u ∈ Icc (0 : ℝ) 1, (1 - u) • y ∈ C.ballSurface := by
          by_contra! h
          exact hyf ⟨hy.1, h⟩
        obtain ⟨q, hq, he⟩ := hm
        have hq1 : q.2 < 1 := not_le.1 fun h => notMem_carrier_of_one_le h hq.1
        have h1 := hnorm q hq.2
        have h2 := slabToBall_apply_ne (show q.2 < 2 by linarith)
        rw [he, norm_smul, Real.norm_of_nonneg (by linarith [hu.2])] at h1 h2
        refine ⟨?_, fun h3 => h2 ?_⟩
        · nlinarith [hu.1, norm_nonneg y]
        · rw [PiLp.smul_apply, smul_eq_mul, h3]
      · show 0 ≤ 2 * (1 - ‖z‖)
        linarith [mem_closedBall_zero_iff.1 hz.2.1]
      · show 2 * (1 - ‖z‖) ≤ 1
        linarith [hz.1.1]
  · rintro _ ⟨hy, -, p, hp, rfl⟩
    refine (joinedIn_freeRays hp hy).mono fun z hz => ⟨hz.1, ?_, hz.2⟩
    simpa using hstar z hz.1 0 (left_mem_Icc.2 zero_le_one)

/-- **The group of a disc in the ball is infinite cyclic** when that of its cobordism is cyclic. -/
theorem HasCyclicPotentials.nonempty_mulEquiv_int (hC : HasCyclicPotentials C)
    {K : Link (𝓡 3) (sphere (0 : E4) 1) 1} (hK : IsProperBallSurface K C.ballSurface 0) :
    ∃ x : ↥(closedBall (0 : E4) 1 \ C.ballSurface),
      Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := hK.2.2.nonempty_homeomorph_closedBall
  have hD := IsSliceSurface.isSliceDisc (K := K) (S := C.ballSurface) (g := 0) hK e.symm
  have hp := pathConnectedSpace_compl_of_isSliceDisc hD
  let h : ↥({p : closedBall (0 : E4) 1 | (p : E4) ∈ C.ballSurface}ᶜ) ≃ₜ
      ↥(closedBall (0 : E4) 1 \ C.ballSurface) :=
    { toFun := fun x => ⟨x.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨x₀⟩ := hp.nonempty
  obtain ⟨m, hm⟩ := exists_forall_mem_zpowers (isPathConnected_iff_pathConnectedSpace.2
    (h.surjective.pathConnectedSpace h.continuous)) hC.exists_isPotentialMod (h x₀)
  let ε : FundamentalGroup _ x₀ ≃* FundamentalGroup _ (h x₀) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv h.toHomotopyEquiv x₀
  have hcyc : IsCyclic (FundamentalGroup _ (h x₀)) := ⟨m, hm⟩
  obtain ⟨i⟩ := nonempty_mulEquiv_int_of_isCyclic hD x₀
    (isCyclic_of_surjective ε.symm ε.symm.surjective)
  exact ⟨h x₀, ⟨ε.symm.trans i⟩⟩

/-- **The complements of the two band discs** have infinite cyclic fundamental groups. -/
theorem nonempty_fundamentalGroup_mulEquiv_int_of_isBandDisc {i : Fin 2}
    {K : Link (𝓡 3) (sphere (0 : E4) 1) 1} {F : Frame knotCode}
    (hK : K.carrier = stereoInv '' F.link.carrier) {D : Set E4} (h : IsBandDisc i F D) :
    ∃ x : ↥(closedBall (0 : E4) 1 \ D), Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ) := by
  have hp := isProperBallSurface_of_isBandDisc hK h
  obtain ⟨Z, J, m, S, E, C, hm, hS, hC, rfl⟩ := h
  have hc : HasCyclicPotentials S :=
    hasCyclicPotentials_of_bandMovie hasCyclicPotentials_of_isSaddleStep hm hS
  refine HasCyclicPotentials.nonempty_mulEquiv_int ?_ hp
  unfold HasCyclicPotentials
  rwa [hC]

end FurtherProofs.HaydenSundberg

end
