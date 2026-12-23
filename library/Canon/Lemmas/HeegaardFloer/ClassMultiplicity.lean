/-
The multiplicity of a class of Whitney disks at a point off the curves does not depend on the
representative, on any surface.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.DivisorLift
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation

/-!
# The multiplicity of a class of disks is well defined

Let `S` be a Hausdorff surface with charts in `ℂ`, let `q : S^d → X` be a quotient map whose
fibres are the orbits of the permutations of the entries, and let `w` be a point of `S` off two
families of curves.  The intersection number of a Whitney disk with the divisor of `w`, where it
is transverse, is the number of turns along the boundary of a function that cuts out the divisor
along the disk; along a homotopy of Whitney disks there is such a function for all stages at
once, and its number of turns does not change.

## Main results

* `HeegaardFloer.ClassMultiplicity.hasWinding_of_hasMultiplicity`: the multiplicity of a disk
  is the winding of the first coordinate of a section of the lines of the divisor.
* `HeegaardFloer.ClassMultiplicity.exists_section_hasWinding`: the section along a homotopic disk.
* `HeegaardFloer.ClassMultiplicity.hasMultiplicity_eq_of_homotopicWith`: homotopic Whitney disks
  have the same multiplicity at a point off the curves.
* `HeegaardFloer.ClassMultiplicity.hasClassMultiplicity_unique`: a class has at most one
  multiplicity at a point off the curves.
-/

noncomputable section

namespace HeegaardFloer

namespace ClassMultiplicity

open Complex Metric ModelDisk Set Filter DivisorLift
open scoped Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] {q : (Fin d → S) → X} {w : S}

open Classical in
/-- At a transverse crossing of the divisor of `w`, the first coordinate of a section of the
lines along the disk is differentiable, with a derivative of the sign of the crossing. -/
theorem exists_hasFDerivAt_section (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {u : C(closedBall (0 : ℂ) 1, X)} {G : ℂ → Fin (d + 1) → ℂ}
    (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, q p = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) {ε : ℤ} (h : IsTransverseCrossing q w u z₀ ε) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => G z 0) L z₀ ∧
      (ε = 1 ∨ ε = -1) ∧ 0 < ε * L.det := by
  obtain ⟨huniq, r, L, hr0, hrc, hev, hL, hε, hdet⟩ := h
  have hL' : HasFDerivAt (fun z => chartAt ℂ w (r z) - chartAt ℂ w w) L z₀ := hL.sub_const _
  obtain ⟨p₀, hp₀⟩ := hq.surjective (diskExtension u z₀)
  obtain ⟨k₀, hk₀, hk₀u⟩ := huniq p₀ hp₀
  obtain ⟨N, Lv, hN, hp₀N, hLw, hLc, hLp⟩ := exists_coordVec_local w p₀
  have hLk : Lv k₀ = pointPair w := hLw k₀ hk₀
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)
  -- the other coordinates and the scalar of the section over the local vector
  set tv : (Fin d → S) → Fin (d + 1) → ℂ := fun p => tupleVec fun k => Lv k (p k) with htv
  set Φ : (Fin d → S) × ℂ → ℂ := fun a =>
    pairing (tv a.1) (G a.2) / pairing (tv a.1) (tv a.1) *
      ∏ k ∈ Finset.univ.erase k₀, (Lv k (a.1 k)).1 with hΦ
  have hsect : ∀ p ∈ N, ∀ z ∈ closedBall (0 : ℂ) 1, q p = diskExtension u z →
      G z 0 = (Lv k₀ (p k₀)).1 * Φ (p, z) ∧ pairing (tv p) (G z) ≠ 0 := by
    intro p hp z hz hpz
    obtain ⟨a, ha, hGa⟩ := hGl z hz p hpz
    obtain ⟨hne, c, hc, hcp⟩ := hLp p hp
    have htp : tv p ≠ 0 := tupleVec_ne_zero fun k => (hne k).1
    have hpg : pairing (tv p) (G z) = a * c * pairing (tv p) (tv p) := by
      rw [hGa, hcp]
      simp only [pairing, htv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨?_, ?_⟩
    · have h1 : pairing (tv p) (G z) / pairing (tv p) (tv p) = a * c := by
        rw [hpg, mul_div_assoc, div_self (pairing_self_ne_zero htp), mul_one]
      simp only [hΦ]
      rw [h1, hGa, hcp, Pi.smul_apply, Pi.smul_apply, tupleVec_zero,
        ← Finset.mul_prod_erase Finset.univ (fun k => (Lv k (p k)).1) (Finset.mem_univ k₀)]
      simp only [smul_eq_mul]
      ring
    · rw [hpg]
      exact mul_ne_zero (mul_ne_zero ha hc) (pairing_self_ne_zero htp)
  have hΦc : ContinuousAt Φ (p₀, z₀) := by
    have hmem : N ×ˢ ball (0 : ℂ) 1 ∈ 𝓝 (p₀, z₀) :=
      (hN.prod isOpen_ball).mem_nhds ⟨hp₀N, mem_ball_zero_iff.2 hz₀⟩
    refine ContinuousOn.continuousAt ?_ hmem
    have hG' : ContinuousOn (fun a : (Fin d → S) × ℂ => G a.2) (N ×ˢ ball (0 : ℂ) 1) :=
      hG.comp continuous_snd.continuousOn fun a ha => ball_subset_closedBall ha.2
    have hk : ∀ k, ContinuousOn (fun a : (Fin d → S) × ℂ => Lv k (a.1 k))
        (N ×ˢ ball (0 : ℂ) 1) := fun k =>
      (hLc k).comp continuous_fst.continuousOn fun a ha => ha.1
    have htvc : ∀ i, ContinuousOn (fun a : (Fin d → S) × ℂ => tv a.1 i)
        (N ×ˢ ball (0 : ℂ) 1) := fun i =>
      ((continuous_apply i).comp continuous_tupleVec).comp_continuousOn (continuousOn_pi.2 hk)
    refine ((ContinuousOn.div ?_ ?_ fun a ha =>
      pairing_self_ne_zero (tupleVec_ne_zero fun k => ((hLp a.1 ha.1).1 k).1))).mul ?_
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (htvc i)).mul
          ((continuous_apply i).comp_continuousOn hG')
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (htvc i)).mul (htvc i)
    · exact continuousOn_finsetProd _ fun k _ => continuous_fst.comp_continuousOn (hk k)
  set c := Φ (p₀, z₀) with hcdef
  have hc : c ≠ 0 := by
    refine mul_ne_zero (div_ne_zero ?_ (pairing_self_ne_zero (tupleVec_ne_zero fun k =>
      ((hLp p₀ hp₀N).1 k).1))) (Finset.prod_ne_zero_iff.2 fun k hk h => ?_)
    · exact (hsect p₀ hp₀N z₀ (mem_closedBall_zero_iff.2 hz₀.le) hp₀).2
    · exact (Finset.ne_of_mem_erase hk) (hk₀u k (((hLp p₀ hp₀N).1 k).2 h))
  -- neighbourhoods that separate `w` from the other points of `p₀`
  have hsep : ∃ (W : Set S) (N₀ : Set (Fin d → S)), W ∈ 𝓝 w ∧ N₀ ∈ 𝓝 p₀ ∧
      ∀ p ∈ N₀, ∀ k, k ≠ k₀ → p k ∉ W := by
    have h : ∀ k, ∃ (A B : Set S), IsOpen A ∧ IsOpen B ∧ w ∈ A ∧
        (k ≠ k₀ → p₀ k ∈ B ∧ Disjoint A B) := fun k => by
      by_cases hk : k = k₀
      · exact ⟨univ, univ, isOpen_univ, isOpen_univ, trivial, fun h => absurd hk h⟩
      · obtain ⟨A, B, hA, hB, hwA, hpB, hAB⟩ :=
          t2_separation fun e : w = p₀ k => hk (hk₀u k e.symm)
        exact ⟨A, B, hA, hB, hwA, fun _ => ⟨hpB, hAB⟩⟩
    choose A B hA hB hwA hpB using h
    refine ⟨⋂ k, A k, ⋂ k, {p | k ≠ k₀ → p k ∈ B k}, Filter.iInter_mem.2 fun k =>
      (hA k).mem_nhds (hwA k), Filter.iInter_mem.2 fun k => ?_, fun p hp k hk hW => ?_⟩
    · by_cases hk : k = k₀
      · simp [hk]
      · exact mem_of_superset
          (((hB k).preimage (continuous_apply k)).mem_nhds (hpB k hk).1) fun p hp _ => hp
    · exact Set.disjoint_left.1 (hpB k hk).2 (mem_iInter.1 hW k) (mem_iInter.1 hp k hk)
  obtain ⟨W, N₀, hW, hN₀, hWN⟩ := hsep
  have hcu : ContinuousAt (diskExtension u) z₀ :=
    (MultiplicityUnique.continuousOn_diskExtension u).continuousAt
      (mem_of_superset hball ball_subset_closedBall)
  have hopen := MultiplicityUnique.isOpenMap_of_fibres hq hfib
  have hnear : ∀ e > 0, ∀ᶠ z in 𝓝 z₀, ∃ p' ∈ N, z ∈ closedBall (0 : ℂ) 1 ∧
      q p' = diskExtension u z ∧ r z = p' k₀ ∧ ‖Φ (p', z) - c‖ < e := by
    intro e he
    have hΦe : {a | ‖Φ a - c‖ < e} ∈ 𝓝 (p₀, z₀) := by
      have := Metric.continuousAt_iff'.1 hΦc e he
      simp only [dist_eq_norm] at this
      exact this
    rw [nhds_prod_eq, mem_prod_iff] at hΦe
    obtain ⟨N₁, hN₁, Z₁, hZ₁, hsub⟩ := hΦe
    have hmem : q '' (N ∩ N₀ ∩ N₁) ∈ 𝓝 (diskExtension u z₀) := by
      rw [← hp₀]
      exact hopen.image_mem_nhds (inter_mem (inter_mem (hN.mem_nhds hp₀N) hN₀) hN₁)
    have hrW : ∀ᶠ z in 𝓝 z₀, r z ∈ W := hrc (by rwa [hr0])
    filter_upwards [hcu hmem, hev, hrW, hZ₁, hball] with z hz1 hz2 hrz hz3 hzb
    obtain ⟨p', ⟨⟨hp'N, hp'0⟩, hp'1⟩, hqp'⟩ := hz1
    obtain ⟨p'', hqp'', k, hk⟩ := hz2
    refine ⟨p', hp'N, ball_subset_closedBall hzb, hqp', ?_, hsub (mk_mem_prod hp'1 hz3)⟩
    obtain ⟨σ, rfl⟩ := (hfib p' p'').1 (hqp'.trans hqp''.symm)
    by_contra hne
    have hσk : σ k ≠ k₀ := fun h => hne (by rw [← hk, Function.comp_apply, h])
    exact hWN p' hp'0 (σ k) hσk (by rwa [show p' (σ k) = r z from hk])
  set g : ℂ → ℂ := fun z => G z 0 with hgdef
  set v : ℂ → ℂ := fun z => (pointPair w (r z)).1 with hvdef
  set hfun : ℂ → ℂ := fun z => if r z = w then c else g z / v z with hhdef
  have hh0 : hfun z₀ = c := by simp [hhdef, hr0]
  have hgeq : ∀ᶠ z in 𝓝 z₀, g z = v z * hfun z := by
    filter_upwards [hnear 1 one_pos] with z hz
    obtain ⟨p', hp', hzb, hqp', hrz, -⟩ := hz
    by_cases hw : r z = w
    · simp only [hgdef, hvdef, (hsect p' hp' z hzb hqp').1, hLk, ← hrz, hw, pointPair_self,
        zero_mul]
    · have : v z ≠ 0 := fun h => hw ((pointPair_fst_eq_zero_iff w).1 h)
      simp only [hhdef, if_neg hw]
      field_simp
  have hhc : ContinuousAt hfun z₀ := by
    rw [Metric.continuousAt_iff]
    intro e he
    rw [← Metric.eventually_nhds_iff]
    filter_upwards [hnear e he] with z hz
    obtain ⟨p', hp', hzb, hqp', hrz, hlt⟩ := hz
    rw [hh0, dist_eq_norm]
    by_cases hw : r z = w
    · simpa [hhdef, hw] using he
    · have hne : (pointPair w (p' k₀)).1 ≠ 0 := by
        rw [← hrz]
        exact fun h => hw ((pointPair_fst_eq_zero_iff w).1 h)
      have : hfun z = Φ (p', z) := by
        simp only [hhdef, if_neg hw, hgdef, hvdef, (hsect p' hp' z hzb hqp').1, hLk, hrz]
        field_simp
      rw [this]
      exact hlt
  have hveq : v =ᶠ[𝓝 z₀] fun z => chartAt ℂ w (r z) - chartAt ℂ w w := by
    have hsrc : ∀ᶠ z in 𝓝 z₀, r z ∈ (chartAt ℂ w).source := hrc
      (by rw [hr0]; exact (chartAt ℂ w).open_source.mem_nhds (mem_chart_source ℂ w))
    filter_upwards [hsrc] with z hz
    simp [hvdef, pointPair, hz]
  have hder : HasFDerivAt g (c • L) z₀ := by
    have := MultiplicityUnique.hasFDerivAt_mul_of_eq_zero (hL'.congr_of_eventuallyEq hveq)
      (show v z₀ = 0 by rw [hvdef]; exact (pointPair_fst_eq_zero_iff w).2 hr0) hhc
    rw [hh0] at this
    exact this.congr_of_eventuallyEq hgeq
  refine ⟨c • L, hder, hε, ?_⟩
  rw [clm_det_smul]
  have : (ε : ℝ) * (normSq c * L.det) = normSq c * (ε * L.det) := by ring
  rw [this]
  exact mul_pos (normSq_pos.2 hc) hdet

/-- The multiplicity of a disk at `w` is the winding of the first coordinate of a section of
the lines along the disk. -/
theorem hasWinding_of_hasMultiplicity (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {u : C(closedBall (0 : ℂ) 1, X)} {n : ℤ} (h : HasMultiplicity q w u n)
    {G : ℂ → Fin (d + 1) → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, q p = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p) :
    HasWinding (fun z => G z 0) n := by
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  refine hasWinding_sum_of_transverse ((continuous_apply 0).comp_continuousOn hG)
    (fun z hz => ?_) fun z₀ hz₀ => ?_
  · change G z 0 = 0 ↔ z ∈ Z
    rw [apply_zero_eq_zero_iff w hq.surjective (hGl z hz)]
    exact hZ z hz
  · obtain ⟨h1, hcross⟩ := hcr z₀ hz₀
    exact ⟨h1, exists_hasFDerivAt_section hq hfib hG hGl h1 hcross⟩

/-- Along a disk homotopic to a disk of multiplicity `n` at a point off the curves there is a
section of the lines whose first coordinate winds `n` times. -/
theorem exists_section_hasWinding (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Set S} (hwa : ∀ k, w ∉ a k) (hwb : ∀ k, w ∉ b k) {x y : X}
    {u v : C(closedBall (0 : ℂ) 1, X)}
    (huv : ContinuousMap.HomotopicWith u v
      (IsWhitneyDisk (torus.model q a) (torus.model q b) x y))
    {n : ℤ} (hn : HasMultiplicity q w u n) :
    ∃ G : ℂ → Fin (d + 1) → ℂ, ContinuousOn G (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, q p = diskExtension v z →
        ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p) ∧
      HasWinding (fun z => G z 0) n := by
  obtain ⟨H⟩ := huv
  set K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 with hK
  set f : ℝ × ℂ → X := fun a => diskExtension (H.toHomotopy.curry (projIcc 0 1 zero_le_one a.1)) a.2
    with hf
  have hfeq : ∀ a ∈ K, ∀ h : a.2 ∈ closedBall (0 : ℂ) 1,
      f a = H (projIcc 0 1 zero_le_one a.1, ⟨a.2, h⟩) := fun a _ h => by
    simp only [hf, diskExtension, dif_pos h]
    rfl
  have hfc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict f = fun a => H (projIcc 0 1 zero_le_one a.1.1, ⟨a.1.2, a.2.2⟩) :=
      funext fun a => hfeq a.1 a.2 a.2.2
    rw [this]
    exact H.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  have hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩ t ⟨ht0, ht1⟩
    refine ⟨⟨mul_nonneg ht0 hs.1, ?_⟩, ?_⟩
    · exact mul_le_one₀ ht1 hs.1 hs.2
    · rw [mem_closedBall_zero_iff] at hz ⊢
      rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact mul_le_one₀ ht1 (norm_nonneg z) hz
  obtain ⟨G, hGc, hGl⟩ := exists_lift w hq hfib
    (isCompact_Icc.prod (isCompact_closedBall 0 1)) hray hfc
  have hGs : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun z => G (s, z)) (closedBall 0 1) :=
    fun s hs => hGc.comp (by fun_prop) fun z hz => ⟨hs, hz⟩
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, f (0, z) = diskExtension u z := fun z hz => by
    rw [hfeq (0, z) ⟨left_mem_Icc.2 zero_le_one, hz⟩ hz, projIcc_left, diskExtension, dif_pos hz]
    exact H.apply_zero _
  have hv : ∀ z ∈ closedBall (0 : ℂ) 1, f (1, z) = diskExtension v z := fun z hz => by
    rw [hfeq (1, z) ⟨right_mem_Icc.2 zero_le_one, hz⟩ hz, projIcc_right, diskExtension, dif_pos hz]
    exact H.apply_one _
  have h0 := hasWinding_of_hasMultiplicity hq hfib hn (hGs 0 (left_mem_Icc.2 zero_le_one))
    fun z hz p hp => hGl (0, z) ⟨left_mem_Icc.2 zero_le_one, hz⟩ p (hp.trans (hu z hz).symm)
  refine ⟨fun z => G (1, z), hGs 1 (right_mem_Icc.2 zero_le_one),
    fun z hz p hp => hGl (1, z) ⟨right_mem_Icc.2 zero_le_one, hz⟩ p (hp.trans (hv z hz).symm),
    MultiplicityUnique.hasWinding_of_homotopy (F := fun s z => G (s, z) 0) ?_ ?_ h0⟩
  · exact (continuous_apply 0).comp_continuousOn
      (hGc.mono (prod_mono_right sphere_subset_closedBall))
  · intro s hs z hz h
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [apply_zero_eq_zero_iff w hq.surjective (hGl (s, z) ⟨hs, hzb⟩)] at h
    obtain ⟨p, hp, k, hk⟩ := h
    have hW := H.prop (projIcc 0 1 zero_le_one s)
    rw [hfeq (s, z) ⟨hs, hzb⟩ hzb] at hp
    have hoff : ∀ {c : Fin d → Set S}, (∀ k, w ∉ c k) →
        H (projIcc 0 1 zero_le_one s, ⟨z, hzb⟩) ∈ torus.model q c → False := by
      rintro c hc ⟨p', hp', hq'⟩
      obtain ⟨σ, rfl⟩ := (hfib p' p).1 (hq'.trans hp.symm)
      exact hc (σ k) (hk ▸ hp' (σ k))
    rcases le_total 0 z.re with hre | hre
    · exact hoff hwa (hW.2.2.1 ⟨z, hzb⟩ hz hre)
    · exact hoff hwb (hW.2.2.2 ⟨z, hzb⟩ hz hre)

/-- Two Whitney disks that are homotopic through Whitney disks have the same multiplicity at a
point off the curves. -/
theorem hasMultiplicity_eq_of_homotopicWith (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Set S} (hwa : ∀ k, w ∉ a k) (hwb : ∀ k, w ∉ b k) {x y : X}
    {u v : C(closedBall (0 : ℂ) 1, X)}
    (huv : ContinuousMap.HomotopicWith u v
      (IsWhitneyDisk (torus.model q a) (torus.model q b) x y))
    {n n' : ℤ} (hn : HasMultiplicity q w u n) (hn' : HasMultiplicity q w v n') : n = n' := by
  obtain ⟨G, hG, hGl, hwind⟩ := exists_section_hasWinding hq hfib hwa hwb huv hn
  exact hwind.unique (hasWinding_of_hasMultiplicity hq hfib hn' hG hGl)

/-- A class of Whitney disks has at most one multiplicity at a point off the curves. -/
theorem hasClassMultiplicity_unique (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {a b : Fin d → Set S} (hwa : ∀ k, w ∉ a k) (hwb : ∀ k, w ∉ b k) {x y : X}
    {φ : WhitneyClass (torus.model q a) (torus.model q b) x y} {n n' : ℤ}
    (hn : HasClassMultiplicity q a b w φ n) (hn' : HasClassMultiplicity q a b w φ n') :
    n = n' := by
  obtain ⟨u, hu, rfl, hun⟩ := hn
  obtain ⟨v, hv, he, hvn⟩ := hn'
  exact hasMultiplicity_eq_of_homotopicWith hq hfib hwa hwb
    ((WhitneyClass.mk_eq_mk_iff ⟨u, hu⟩ ⟨v, hv⟩).1 he.symm) hun hvn

end ClassMultiplicity

end HeegaardFloer
