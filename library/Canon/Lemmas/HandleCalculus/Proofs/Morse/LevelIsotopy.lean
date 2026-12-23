/-
Isotopies of tubes in a level are induced by ambient isotopies keeping the cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Level
import Canon.Lemmas.Manifold.RegularLevelTube.Tube

/-!
# Isotopies in a level

An isotopy of a regular level extends to one of the whole manifold which keeps the function, by
means of a tube of the level in whose coordinates the function is the height.  So isotopic systems
of tubes in the level of a cut are carried into one another, as far as their closed tubes, by a
flow map which keeps the cut.

## Main results

* `HandleCalculus.Cerf.exists_isFlowMap_of_level`: an isotopy of the level extended;
* `HandleCalculus.Cerf.exists_isotopy_tubes_within`, `exists_isotopy_tubes`: tubes in a
  three-manifold followed by an isotopy, supported where they move;
* `HandleCalculus.Cerf.Node.IsTubeIsotopy.exists_isFlowMap`: tube isotopies are ambient.
-/

noncomputable section

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ}

/-- An isotopy of a regular zero level extends to an isotopy of the manifold which keeps the
function. -/
theorem exists_isFlowMap_of_level (hZ : IsRegularZeroSet (𝓡 4) 3 (fun _ : Fin 1 => h))
    (Φ : letI := hZ.chartedSpace;
      ℝ → zeroSet (fun _ : Fin 1 => h) ≃ₘ⟮𝓡 3, 𝓡 3⟯ zeroSet (fun _ : Fin 1 => h))
    (hΦ : letI := hZ.chartedSpace;
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × zeroSet (fun _ : Fin 1 => h) => Φ q.1 q.2)
    (hΦ' : letI := hZ.chartedSpace;
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun q : ℝ × zeroSet (fun _ : Fin 1 => h) => (Φ q.1).symm q.2)
    (hΦ0 : ∀ z, Φ 0 z = z) :
    ∃ ψ : M → M, IsFlowMap ψ ∧ (∀ x, h (ψ x) = h x) ∧
      ∀ z : zeroSet (fun _ : Fin 1 => h), ψ z = Φ 1 z := by
  classical
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  rcases isEmpty_or_nonempty (zeroSet fun _ : Fin 1 => h) with he | he
  · exact ⟨id, Canon.IsIsotopicToIdIn.id, fun _ => rfl, fun z => (IsEmpty.false z).elim⟩
  have hcpt : IsCompact {x : M | ∀ l : Fin 1, |h x| ≤ 1} := by
    refine IsClosed.isCompact ?_
    rw [show {x : M | ∀ l : Fin 1, |h x| ≤ 1} = {x | |h x| ≤ 1} by ext; simp]
    exact isClosed_le (hZ.contMDiff 0).continuous.abs continuous_const
  obtain ⟨δ, T, hδ, -, hT, hT0, hTd, hTi, hTimg, hTh⟩ := hZ.exists_tube one_pos hcpt
    fun x _ => BoundarylessManifold.isInteriorPoint
  set D : Set ((Fin 1 → ℝ) × zeroSet (fun _ : Fin 1 => h)) := {q | ∀ l, |q.1 l| < δ}
  set U : Set M := {x | |h x| < δ}
  have hU : IsOpen U := isOpen_lt (hZ.contMDiff 0).continuous.abs continuous_const
  have hD : IsOpen D := by
    simp only [D, ofPred_forall]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt ((continuous_apply l).comp continuous_fst).abs continuous_const
  have himg : T '' D = U := hTimg.trans (by ext; simp [U])
  -- the coordinates of the tube
  have hinv : ∀ x ∈ U, ∃ q ∈ D, T q = x := fun x hx => himg.ge hx
  choose! R hRD hRT using hinv
  have hR : ∀ q ∈ D, R (T q) = q := fun q hq =>
    hTi (hRD _ (himg.le ⟨q, hq, rfl⟩)) hq (hRT _ (himg.le ⟨q, hq, rfl⟩))
  have hRs : ∀ x ∈ U, ContMDiffAt (𝓡 4) (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) ∞ R x := fun x hx => by
    obtain ⟨Θ, hΘ, hΘe⟩ := hTd (R x) (hRD x hx)
    have hxt : x ∈ Θ.target := by
      rw [← hRT x hx, hΘe hΘ]
      exact Θ.map_source hΘ
    refine ((Θ.contMDiffOn_invFun x hxt).contMDiffAt
      (Θ.open_target.mem_nhds hxt)).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝 x, Θ.invFun y ∈ D := by
      refine ((Θ.contMDiffOn_invFun.continuousOn x hxt).continuousAt
        (Θ.open_target.mem_nhds hxt)).eventually (hD.mem_nhds ?_)
      have : Θ.invFun x = R x := by
        conv_lhs => rw [← hRT x hx, hΘe hΘ]
        exact Θ.left_inv hΘ
      rw [this]
      exact hRD x hx
    filter_upwards [Θ.open_target.mem_nhds hxt, h1] with y hy hyD
    have e : T (Θ.invFun y) = y := (hΘe (Θ.map_target hy)).trans (Θ.right_inv hy)
    conv_lhs => rw [← e]
    exact hR _ hyD
  -- the cut-off in the height
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (1 - 4 * t ^ 2 / δ ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const _))
  have hχ0 : χ 0 = 1 := by simp [χ]
  have hχout : ∀ t, δ / 2 ≤ |t| → χ t = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
    rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs t]
    nlinarith [abs_nonneg t]
  -- one map for each isotopy of the level starting at the identity
  let mk (G : ℝ → zeroSet (fun _ : Fin 1 => h) → zeroSet (fun _ : Fin 1 => h)) (u : ℝ) (x : M) :
      M := if x ∈ U then T ((R x).1, G (u * χ (h x)) (R x).2) else x
  have hh : ∀ G u x, h (mk G u x) = h x := fun G u x => by
    by_cases hx : x ∈ U
    · simp only [mk, if_pos hx]
      refine (hTh ((R x).1, G (u * χ (h x)) (R x).2) (fun l => hRD x hx l) 0).trans ?_
      exact (hTh (R x) (hRD x hx) 0).symm.trans (congrArg h (hRT x hx))
    · simp only [mk, if_neg hx]
  have hmkout : ∀ G, (∀ z, G 0 z = z) → ∀ u x, δ / 2 ≤ |h x| → mk G u x = x :=
    fun G hG u x hx => by
      by_cases hxU : x ∈ U
      · simp only [mk, if_pos hxU, hχout _ hx, mul_zero, hG]
        exact hRT x hxU
      · simp only [mk, if_neg hxU]
  have hsmooth : ∀ G : ℝ → zeroSet (fun _ : Fin 1 => h) → zeroSet (fun _ : Fin 1 => h),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × zeroSet _ => G q.1 q.2) →
      (∀ z, G 0 z = z) →
      ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun q : ℝ × M => mk G q.1 q.2 := by
    intro G hG hG0 q
    by_cases hq : q.2 ∈ U
    · have hR' : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) ∞
          (fun p : ℝ × M => R p.2) q := (hRs q.2 hq).comp q contMDiffAt_snd
      have hs : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞
          (fun p : ℝ × M => p.1 * χ (h p.2)) q :=
        contMDiffAt_fst.mul ((hχ.contMDiff.comp (hZ.contMDiff 0)).contMDiffAt.comp q
          contMDiffAt_snd)
      refine ((hT _).comp q (hR'.fst.prodMk
        ((hG _).comp q (hs.prodMk hR'.snd)))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hU.mem_nhds hq)] with p hp
      simp only [mk, if_pos (show p.2 ∈ U from hp), Function.comp_apply]
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      have hgt : δ / 2 < |h q.2| := by
        have : δ ≤ |h q.2| := not_lt.1 hq
        linarith
      filter_upwards [((hZ.contMDiff 0).continuous.abs.comp continuous_snd).continuousAt.eventually
        (eventually_gt_nhds hgt)] with p hp
      exact hmkout G hG0 _ _ hp.le
  have hleft : ∀ G G' : ℝ → zeroSet (fun _ : Fin 1 => h) → zeroSet (fun _ : Fin 1 => h),
      (∀ s z, G' s (G s z) = z) → ∀ u x, mk G' u (mk G u x) = x := fun G G' hGG u x => by
    by_cases hx : x ∈ U
    · have hmem : mk G u x ∈ U := by
        show |h (mk G u x)| < δ
        rw [hh]
        exact hx
      have hhx := hh G u x
      simp only [mk, if_pos hx] at hmem hhx ⊢
      rw [if_pos hmem]
      have hRR := hR ((R x).1, G (u * χ (h x)) (R x).2) fun l => hRD x hx l
      simp only [hRR, hhx, hGG]
      exact hRT x hx
    · simp only [mk, if_neg hx]
  have hΦ0' : ∀ z, (Φ 0).symm z = z := fun z => by
    conv_lhs => rw [← hΦ0 z]
    exact (Φ 0).symm_apply_apply z
  set A := fun s => ⇑(Φ s)
  set B := fun s => ⇑(Φ s).symm
  let Ψ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M := fun u =>
    { toFun := mk A u
      invFun := mk B u
      left_inv := hleft A B (fun s z => (Φ s).symm_apply_apply z) u
      right_inv := hleft B A (fun s z => (Φ s).apply_symm_apply z) u
      contMDiff_toFun :=
        (hsmooth A hΦ hΦ0).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun :=
        (hsmooth B hΦ' hΦ0').comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨Ψ 1, ⟨Ψ, hsmooth A hΦ hΦ0, hsmooth B hΦ' hΦ0', fun x => ?_, rfl, univ, isCompact_univ,
    subset_univ _, fun _ x hx => absurd (mem_univ x) hx⟩, fun x => hh A 1 x, fun z => ?_⟩
  · show mk A 0 x = x
    by_cases hx : x ∈ U
    · simp only [mk, if_pos hx, zero_mul, A, hΦ0]
      exact hRT x hx
    · simp only [mk, if_neg hx]
  · have hz : h z = 0 := z.2 0
    have hzU : (z : M) ∈ U := by
      show |h z| < δ
      rw [hz, abs_zero]; exact hδ
    have hRz : R z = (0, z) := by
      conv_lhs => rw [← hT0 z]
      exact hR _ fun l => by simpa using hδ
    show mk A 1 z = _
    simp only [mk, if_pos hzU, hz, hχ0, mul_one, hRz]
    exact hT0 _

section Tubes

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {m : ℕ}

/-- A family of tubes in a three-manifold whose closed tubes stay in an open set is followed on
them, in a reparametrised time, by an isotopy which is the identity outside that set. -/
theorem exists_isotopy_tubes_within {H : ℝ → Fin m → ℝ × ℂ → N}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubes (H u)) {W : Set N} (hW : IsOpen W)
    (hHW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s w, ‖w‖ ≤ 1 → H u i (s, w) ∈ W) :
    ∃ Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × N => Φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × N => (Φ q.1).symm q.2) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ u, ∀ z ∉ W, Φ u z = z) ∧
      ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
        (∀ u, σ u ∈ Icc (0 : ℝ) 1) ∧
        ∀ u i s w, ‖w‖ ≤ 1 → Φ u (H 0 i (s, w)) = H (σ u) i (s, w) := by
  classical
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, contMDiff_snd, fun z => rfl,
      fun _ _ _ => rfl, Real.smoothTransition, Real.smoothTransition.contDiff, Real.smoothTransition.zero,
      Real.smoothTransition.one, fun u =>
        ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
      fun _ i s w _ => (IsEmpty.false (H 0 i (s, w))).elim⟩
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, contMDiff_snd, fun z => rfl,
      fun _ _ _ => rfl, Real.smoothTransition, Real.smoothTransition.contDiff, Real.smoothTransition.zero,
      Real.smoothTransition.one, fun u =>
        ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
      fun _ i => isEmptyElim i⟩
  have hdiff : ∀ i p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (H 0 i) p :=
    fun i p => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun q => (hHt 0).contMDiff i q) ((hHt 0).mfderiv_bijective i p)
  set V : Set N := ⋃ i, range (H 0 i)
  have hchoose : ∀ y ∈ V, ∃ q : Fin m × ℝ × ℂ, H 0 q.1 q.2 = y := fun y hy => by
    obtain ⟨i, p, hp⟩ := mem_iUnion.1 hy
    exact ⟨(i, p), hp⟩
  choose! R hR using hchoose
  set F : ℝ × N → N := fun q => H q.1 (R q.2).1 (R q.2).2
  have hF : ∀ u i s w, F (u, H 0 i (s, w)) = H u i (s, w) := fun u i s w => by
    have h := hR _ (mem_iUnion.2 ⟨i, (s, w), rfl⟩ : H 0 i (s, w) ∈ V)
    obtain ⟨h1, h2, n, hn⟩ := (hHt 0).injective _ _ _ _ _ _ h
    simp only [F]
    rw [← Prod.mk.eta (p := (R (H 0 i (s, w))).2), h2,
      show (R (H 0 i (s, w))).2.1 = s + n * (2 * Real.pi) by linarith,
      apply_add_int ((hHt u).periodic _), h1]
  have hV : IsOpen V := isOpen_iUnion fun i => isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨Θ, hp, hΘ⟩ := hdiff i p
    refine mem_of_superset (Θ.open_target.mem_nhds (hΘ hp ▸ Θ.map_source hp)) fun y hy => ?_
    exact ⟨Θ.symm y, (hΘ (Θ.map_target hy)).trans (Θ.right_inv hy)⟩
  have hFs : ∀ u, ∀ y ∈ V, ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ F (u, y) := fun u y hy => by
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨Θ, hp, hΘ⟩ := hdiff i p
    have hyt : H 0 i p ∈ Θ.target := hΘ hp ▸ Θ.map_source hp
    have hinv : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
        (fun q : ℝ × N => Θ.symm q.2) (u, H 0 i p) :=
      ((Θ.contMDiffOn_invFun _ hyt).contMDiffAt (Θ.open_target.mem_nhds hyt)).comp
        (f := Prod.snd) (u, H 0 i p) contMDiffAt_snd
    refine (((hH i) _).comp (u, H 0 i p) (contMDiffAt_fst.prodMk hinv)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (Θ.open_target.mem_nhds hyt)] with q hq
    have e : H 0 i (Θ.symm q.2) = q.2 := (hΘ (Θ.map_target hq)).trans (Θ.right_inv hq)
    show F (q.1, q.2) = _
    conv_lhs => rw [← e, ← Prod.mk.eta (p := Θ.symm q.2), hF]
    rfl
  -- the closed tubes
  set K : Set N := ⋃ i, tubeSet (H 0) i
  have hK : IsCompact K := isCompact_iUnion fun i => by
    have he : tubeSet (H 0) i =
        H 0 i '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) 1) := by
      refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
      rintro _ ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(toIcoMod Real.two_pi_pos 0 s, w), ⟨⟨(toIcoMod_mem_Ico' Real.two_pi_pos s).1,
        (toIcoMod_mem_Ico' Real.two_pi_pos s).2.le⟩, hw⟩, ?_⟩
      rw [show toIcoMod Real.two_pi_pos 0 s =
        s + (-(toIcoDiv Real.two_pi_pos 0 s) : ℤ) * (2 * Real.pi) by
          rw [← self_sub_toIcoDiv_zsmul]; push_cast; simp only [zsmul_eq_mul]; ring,
        apply_add_int ((hHt 0).periodic i)]
    rw [he]
    exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image ((hHt 0).contMDiff i).continuous
  have hKV : K ⊆ V := iUnion_mono fun i => image_subset_range _ _
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun y => F (u, y)) K := fun u _ y hy y' hy' e => by
    obtain ⟨i, ⟨s, w⟩, -, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨j, ⟨s', w'⟩, -, rfl⟩ := mem_iUnion.1 hy'
    simp only [hF] at e ⊢
    obtain ⟨rfl, rfl, n, hn⟩ := (hHt u).injective _ _ _ _ _ _ e
    rw [show s = s' + n * (2 * Real.pi) by linarith, apply_add_int ((hHt 0).periodic i)]
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      Injective (mfderiv (𝓡 3) (𝓡 3) (fun z => F (u, z)) y) := fun u _ y hy => by
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hy
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (fun z => F (u, z)) (H 0 i p) :=
      ((hFs u _ (mem_iUnion.2 ⟨i, p, rfl⟩)).comp _
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hc : (fun z => F (u, z)) ∘ H 0 i = H u i := funext fun q => by
      rw [← Prod.mk.eta (p := q)]
      exact hF u i _ _
    have h := (hHt u).mfderiv_bijective i p
    rw [← hc, mfderiv_comp p hd (((hHt 0).contMDiff i).mdifferentiable (by simp) p)] at h
    intro a b hab
    obtain ⟨a', rfl⟩ := ((hHt 0).mfderiv_bijective i p).2 a
    obtain ⟨b', rfl⟩ := ((hHt 0).mfderiv_bijective i p).2 b
    exact congrArg _ (h.1 hab)
  obtain ⟨Φ, σ, h1, h2, h3, ⟨C, -, hCW, hC⟩, hσ, hσ0, hσ1, hσI, hΦ⟩ :=
    Isotopy.exists_isotopy_of_family
      (F := F) hV (fun q hq => (hFs q.1 q.2 hq.2).contMDiffWithinAt) hK hKV hinj himm hW
      fun u hu y hy => by
        obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
        rw [hF]
        exact hHW u hu i s w (mem_closedBall_zero_iff.1 hw)
  refine ⟨Φ, h1, h2, h3, fun u z hz => hC u z fun h => hz (hCW h), σ, hσ, hσ0, hσ1, hσI,
    fun u i s w hw => ?_⟩
  have h := hΦ u _ (mem_iUnion.2 ⟨i, (s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩)
  rwa [hF, hF] at h

/-- A family of tubes in a three-manifold is followed on the closed tubes, in a reparametrised
time, by an isotopy. -/
theorem exists_isotopy_tubes_track {H : ℝ → Fin m → ℝ × ℂ → N}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubes (H u)) :
    ∃ Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × N => Φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × N => (Φ q.1).symm q.2) ∧
      (∀ z, Φ 0 z = z) ∧ ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
        (∀ u, σ u ∈ Icc (0 : ℝ) 1) ∧
        ∀ u i s w, ‖w‖ ≤ 1 → Φ u (H 0 i (s, w)) = H (σ u) i (s, w) := by
  obtain ⟨Φ, h1, h2, h3, -, h⟩ :=
    exists_isotopy_tubes_within hH hHt (W := univ) isOpen_univ fun _ _ _ _ _ _ => mem_univ _
  exact ⟨Φ, h1, h2, h3, h⟩

/-- A family of tubes in a three-manifold is followed on the closed tubes by an isotopy. -/
theorem exists_isotopy_tubes {H : ℝ → Fin m → ℝ × ℂ → N}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubes (H u)) :
    ∃ Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × N => Φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × N => (Φ q.1).symm q.2) ∧
      (∀ z, Φ 0 z = z) ∧ ∀ i s w, ‖w‖ ≤ 1 → Φ 1 (H 0 i (s, w)) = H 1 i (s, w) := by
  obtain ⟨Φ, h1, h2, h3, σ, -, -, hσ1, -, hΦ⟩ := exists_isotopy_tubes_track hH hHt
  exact ⟨Φ, h1, h2, h3, fun i s w hw => (hΦ 1 i s w hw).trans (by rw [hσ1])⟩

end Tubes

/-- Isotopic systems of tubes in the level are carried into one another, as far as the closed
tubes, by a flow map which keeps the cut. -/
theorem Node.IsTubeIsotopy.exists_isFlowMap {N N' : Node M} (hN : N.IsRegular)
    (h : N.IsTubeIsotopy N') :
    ∃ (ψ : M → M) (e : Fin N.count ≃ Fin N'.count), IsFlowMap ψ ∧
      (∀ x, N.cut (ψ x) = N.cut x) ∧
      ∀ i s w, ‖w‖ ≤ 1 → ψ (N.tube i (s, w)) = N'.tube (e i) (s, w) := by
  obtain ⟨-, -, e, H, hH, hHt, h0, h1⟩ := h
  have hlev : N.level = N.cut ⁻¹' {0} := by ext; simp [Node.level]
  have hl : levelFun N.cut 0 = fun _ : Fin 1 => N.cut := by funext i x; simp [levelFun]
  have hZ : IsRegularZeroSet (𝓡 4) 3 (fun _ : Fin 1 => N.cut) :=
    hl ▸ isRegularZeroSet_levelFun (c := 0) hN.contMDiff_cut hN.mfderiv_ne_zero
  let _ := hZ.chartedSpace
  have := hZ.isManifold
  have : CompactSpace (zeroSet fun _ : Fin 1 => N.cut) :=
    isCompact_iff_compactSpace.1 hZ.isClosed.isCompact
  set G : ℝ → Fin N.count → ℝ × ℂ → zeroSet (fun _ : Fin 1 => N.cut) := fun u i p =>
    ⟨H u i p, fun _ => (hHt u).mem i p⟩
  have hG : ∀ u, IsTubes (G u) := fun u => by
    have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (G u i) := fun i =>
      contMDiffOn_univ.1 (hZ.contMDiffOn_of_comp_val ((hHt u).contMDiff i).contMDiffOn)
    refine ⟨hs, fun i t w => Subtype.ext ((hHt u).periodic i t w), fun i p => ?_,
      fun i j s t w w' e => (hHt u).injective i j s t w w' (congrArg Subtype.val e)⟩
    have hinj := (hHt u).mfderiv_injective i p
    rw [show H u i = Subtype.val ∘ G u i from rfl, mfderiv_comp p
      ((hZ.contMDiff_val _).mdifferentiableAt (by simp)) ((hs i).mdifferentiable (by simp) p)]
      at hinj
    let L : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G u i) p).toLinearMap
    have h : Injective L := fun a b e =>
      hinj (congrArg (fun v => mfderiv (𝓡 3) (𝓡 4) Subtype.val (G u i p) v) e)
    exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 h⟩
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦt⟩ := exists_isotopy_tubes (H := G)
    (fun i => contMDiffOn_univ.1 (hZ.contMDiffOn_of_comp_val (hH i).contMDiffOn)) hG
  obtain ⟨ψ, hψ, hψh, hψz⟩ := exists_isFlowMap_of_level hZ Φ hΦ hΦ' hΦ0
  refine ⟨ψ, e, hψ, hψh, fun i s w hw => ?_⟩
  have := hψz (G 0 i (s, w))
  rw [hΦt i s w hw] at this
  change ψ (H 0 i (s, w)) = H 1 i (s, w) at this
  rwa [h0, h1] at this

end HandleCalculus.Cerf

end
