/-
The faces of a wall system over a good side of the tubes of boxes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Surgery
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Belt
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Sides
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.LevelSlice

/-!
# The last face

The level of the third wall is the level of the second one after surgery on the circles which end at
the zeros of index two, with the belt tubes of their boxes for the new cores.  So if the side of the
wall system is a good side of the tubes of these boxes, the part above the first wall in the level
of the third is a splitting set, and the three faces are handlebodies of one genus.

## Main results

* `HandleCalculus.Trisect.contMDiffAt_levelPoint`: the crossing read in a three-manifold mapped
  onto the level.
* `HandleCalculus.Trisect.IsWallSystem.exists_upper_splitting`: the good side of the belt tubes in
  the level of the third wall.
* `HandleCalculus.Trisect.IsWallSystem.exists_faces_of_isGoodSide`: the three faces.
-/

noncomputable section

open Set Filter Function Real Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {b : M → ℝ}

section Level

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [Nonempty N] {κ : N → M}

/-- The crossing of a cut, read in a three-manifold mapped onto its level, is smooth where the
cut is crossed, and gives back the points of the three-manifold. -/
theorem contMDiffAt_levelPoint (hφ : IsFlowOf φ X) (hb : IsFlowCut X b)
    (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ) (hinj : Injective κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) (hlev : range κ = {x | b x = 0}) :
    (∀ q, invFun κ (crossPoint φ b (κ q)) = q) ∧
      ∀ x ∈ IsFlowCut.crossed φ b,
        κ (invFun κ (crossPoint φ b x)) = crossPoint φ b x ∧
        ContMDiffAt (𝓡 4) (𝓡 3) ∞ (fun y => invFun κ (crossPoint φ b y)) x := by
  have hz : ∀ q, b (κ q) = 0 := fun q => (hlev.subset (mem_range_self q) :)
  refine ⟨fun q => ?_, fun x hx => ?_⟩
  · rw [(crossPoint_eq_of_flow_eq hb hφ (hφ.map_zero _) (hz q)).2, leftInverse_invFun hinj]
  obtain ⟨q, hq⟩ := hlev.symm.subset (apply_crossPoint hx : b (crossPoint φ b x) = 0)
  have e : κ (invFun κ (crossPoint φ b x)) = crossPoint φ b x := invFun_eq ⟨q, hq⟩
  refine ⟨e, ?_⟩
  set τ := IsFlowCut.crossTime φ b x
  set C : ℝ × N → M := fun p => φ p.1 (κ p.2) with hC
  have hCs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ C :=
    hφ.contMDiff.comp (contMDiff_fst.prodMk (hκ.comp contMDiff_snd))
  have hCx : C (τ, q) = x := by
    show φ τ (κ q) = x
    rw [hq, crossPoint, hφ.apply_neg]
  have hdif : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) C (τ, q) :=
    hCs.mdifferentiableAt (by simp)
  set K := differential (𝓡 3) (𝓡 4) κ q
  set D := differential (𝓡 4) (𝓡 4) (φ τ) (κ q)
  have hd : ∀ (s : ℝ) (w : EuclideanSpace ℝ (Fin 3)),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) C (τ, q) (s, w) = D (s • X (κ q) + K w) := by
    intro s w
    refine (mfderiv_prod_eq_add_apply hdif).trans (Eq.trans ?_ (map_add D _ _).symm)
    rw [map_smul D]
    refine congrArg₂ (· + ·) ?_ ?_
    · show mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun t => φ t (κ q)) τ s = _
      rw [(hφ.isIntegralCurve (κ q) τ).mfderiv]
      exact congrArg (fun v => s • v) (hφ.differential_time_field τ (κ q)).symm
    · show mfderiv (𝓡 3) (𝓡 4) (φ τ ∘ κ) q w = _
      rw [mfderiv_comp q ((hφ.contMDiff_time τ).mdifferentiableAt (by simp))
        (hκ.mdifferentiableAt (by simp))]
      rfl
  let L : ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) C (τ, q)).toLinearMap
  have hL : Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨s, w⟩ hsw
    have h0 : D (s • X (κ q) + K w) = 0 := (hd s w).symm.trans hsw
    have h1 : s • X (κ q) + K w = 0 :=
      (bijective_differential (hφ.isLocalDiffeomorph_time τ (κ q)) (by simp)).1
        (h0.trans (map_zero D).symm)
    have hbK : differential (𝓡 4) 𝓘(ℝ, ℝ) b (κ q) (K w) = 0 := by
      have h2 := mfderiv_comp q ((hb.contMDiff (κ q)).mdifferentiableAt (by simp))
        ((hκ q).mdifferentiableAt (by simp))
      rw [show b ∘ κ = fun _ => (0 : ℝ) from funext hz, mfderiv_const] at h2
      exact DFunLike.congr_fun h2.symm w
    have hs : s = 0 := by
      have h2 := congrArg (differential (𝓡 4) 𝓘(ℝ, ℝ) b (κ q)) h1
      rw [map_add, map_smul, map_zero, hbK, add_zero, smul_eq_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_right (hb.pos _ (hz q)).ne'
    subst hs
    rw [zero_smul, zero_add] at h1
    exact Prod.ext rfl (himm q (h1.trans (map_zero K).symm))
  have hbij : Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) C (τ, q)) :=
    ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
      (by simp [Module.finrank_prod])).1 hL⟩
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := (∞ : ℕ∞ω)) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall hCs) hbij
  obtain ⟨Θ, hΘq, hΘ⟩ := hloc
  have hx' : Θ (τ, q) = x := (hΘ hΘq).symm.trans hCx
  have hxt : x ∈ Θ.target := hx' ▸ Θ.map_source hΘq
  have hs : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (fun y => (Θ.symm y).2) x :=
    contMDiffAt_snd.comp x
      (Θ.contMDiffOn_invFun.contMDiffAt (Θ.open_target.mem_nhds hxt))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [Θ.open_target.mem_nhds hxt] with y hy
  have h1 : φ (Θ.symm y).1 (κ (Θ.symm y).2) = y := (hΘ (Θ.map_target hy)).trans (Θ.right_inv hy)
  show invFun κ (crossPoint φ b y) = (Θ.symm y).2
  rw [← h1, crossPoint_flow hb hφ ⟨0, by rw [hφ.map_zero]; exact hz _⟩,
    (crossPoint_eq_of_flow_eq hb hφ (hφ.map_zero _) (hz _)).2, leftInverse_invFun hinj]
  rw [h1]

end Level

variable [T2Space M] [CompactSpace M] {W : WallTriple M} {N : ClosedOrientedManifold 3}
  [ConnectedSpace N.carrier] {κ : N.carrier → M} {m : ℕ} {T : Fin m → ℝ × ℂ → N.carrier}
  {c : Fin m → ℂ × ℂ → M}

omit [T2Space M] [CompactSpace M] [ConnectedSpace N.carrier] in
/-- A wall system with boxes at the zeros of index two whose sides are the orbits of tubes in
the level of the second wall has crossed boxes for the last two walls. -/
theorem IsWallSystem.hasCrossedBoxes (h : IsWallSystem X φ W) (hinj : Injective κ)
    (hlev : range κ = {x | W.right x = 0}) (hT : IsTubes T)
    (hc : ∀ i, IsFlowBox φ (c i)) (hcen : ∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p)
    (hside : ∀ i s w, ∃ t, φ t (c i (boxSide (s, w))) = κ (T i (s, w))) :
    HasCrossedBoxes X φ W.right W.top c := by
  have hz : ∀ q, W.right (κ q) = 0 := fun q => (hlev.subset (mem_range_self q) :)
  have par : ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ∃ p, boxSide p = q := fun q h1 h2 => by
    refine ⟨(Complex.arg q.1, unsquash q.2), Prod.ext ?_ (squash_unsquash h2)⟩
    show (Circle.exp (Complex.arg q.1) : ℂ) = q.1
    have := Complex.norm_mul_exp_arg_mul_I q.1
    rw [h1, Complex.ofReal_one, one_mul] at this
    rw [Circle.coe_exp, this]
  have honce : ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
      ∀ t, φ t (c i q) = c j q' → i = j ∧ q = q' := by
    intro i j q q' h1 h2 h1' h2' t e
    obtain ⟨⟨s, w⟩, rfl⟩ := par q h1 h2
    obtain ⟨⟨s', w'⟩, rfl⟩ := par q' h1' h2'
    obtain ⟨u, hu⟩ := hside i s w
    obtain ⟨u', hu'⟩ := hside j s' w'
    have h0 : φ (u' + t + -u) (κ (T i (s, w))) = κ (T j (s', w')) := by
      rw [h.isFlow.map_add, ← hu, h.isFlow.neg_apply, h.isFlow.map_add, e, hu']
    have ht : u' + t + -u = 0 := h.cut_right.eq_of_zero h.isFlow (x := κ (T i (s, w)))
      (by rw [h0]; exact hz _) (by rw [h.isFlow.map_zero]; exact hz _)
    rw [ht, h.isFlow.map_zero] at h0
    obtain ⟨rfl, rfl, k, hk⟩ := hT.injective _ _ _ _ _ _ (hinj h0)
    refine ⟨rfl, Prod.ext ?_ rfl⟩
    show (Circle.exp s : ℂ) = Circle.exp s'
    rw [(Circle.exp_eq_exp.2 ⟨k, by linarith⟩ : Circle.exp s = Circle.exp s')]
  exact
    { h.toIsConvergentFlow with
      cut_low := h.cut_right
      cut_high := h.cut_top
      low_neg_iff := h.right_neg_iff
      high_neg_iff := h.top_neg_iff
      isFlowBox := hc
      zero_iff := hcen
      crossed := fun i q h1 h2 => by
        obtain ⟨⟨s, w⟩, rfl⟩ := par q h1 h2
        obtain ⟨t, ht⟩ := hside i s w
        exact ⟨t, by rw [ht]; exact hz _⟩
      once := honce }

omit [T2Space M] [CompactSpace M] in
/-- An orbit crossing the levels of both of the last two walls is above the first on the latter
exactly when it is below it on the former. -/
theorem IsWallSystem.left_pos_iff (h : IsWallSystem X φ W) {x z : M} {t : ℝ}
    (hx : W.top x = 0) (hz : W.right z = 0) (ht : φ t z = x) :
    0 < W.left x ↔ W.left z < 0 := by
  refine ⟨fun hp => ?_, fun hn => ?_⟩
  · have hb : 0 < W.right x := not_le.1 fun hle => (h.top_pos hp hle).ne' hx
    have ht0 : 0 < t := by
      by_contra! hle
      rcases hle.eq_or_lt with e | e
      · rw [← ht, e, h.isFlow.map_zero, hz] at hb
        exact lt_irrefl _ hb
      · have := h.cut_right.pos_of_lt h.isFlow (x := z) (s := t) (t := 0)
          (by rw [ht]; exact hb.le) e
        rw [h.isFlow.map_zero, hz] at this
        exact lt_irrefl _ this
    by_contra! hge
    have hcz : 0 ≤ W.top z := by
      rcases hge.eq_or_lt with e | e
      · exact ((h.isRegular.top_eq_zero_iff e.symm).2 hz).ge
      · exact (h.top_pos e hz.le).le
    exact (h.cut_top.pos_of_lt h.isFlow (x := z) (s := 0) (by rw [h.isFlow.map_zero]; exact hcz)
      (t := t) ht0).ne' (by rw [ht, hx])
  · have hcz : W.top z < 0 := by
      refine (h.top_nonpos hn.le hz.ge).lt_of_ne fun e => ?_
      have hcont : Continuous fun s => W.left (φ s z) := h.cut_left.contMDiff.continuous.comp
        (h.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
      obtain ⟨s, hs, hs0⟩ := (((hcont.tendsto 0).eventually (eventually_lt_nhds (b := 0) (by
        rwa [h.isFlow.map_zero]))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact (h.cut_top.pos_of_lt h.isFlow (s := 0) (by rw [h.isFlow.map_zero, e])
        (show (0 : ℝ) < s from hs0)).not_ge (h.top_nonpos hs.le (h.cut_right.pos_of_lt h.isFlow
          (s := 0) (by rw [h.isFlow.map_zero, hz]) (show (0 : ℝ) < s from hs0)).le)
    have ht0 : 0 < t := by
      by_contra! hle
      rcases hle.eq_or_lt with e | e
      · rw [← ht, e, h.isFlow.map_zero] at hx
        exact hcz.ne hx
      · have := h.cut_top.pos_of_lt h.isFlow (x := z) (s := t) (t := 0) (by rw [ht, hx]) e
        rw [h.isFlow.map_zero] at this
        exact this.not_gt hcz
    have hb : 0 < W.right x := ht ▸ h.cut_right.pos_of_lt h.isFlow (s := 0)
      (by rw [h.isFlow.map_zero, hz]) ht0
    by_contra! hle
    rcases hle.eq_or_lt with e | e
    · exact (h.top_neg_of_pos x e hb).ne hx
    have hcont : Continuous fun s => W.left (φ s x) := h.cut_left.contMDiff.continuous.comp
      (h.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨s, hs, hs0⟩ := (((hcont.tendsto 0).eventually (eventually_lt_nhds (b := 0) (by
      rwa [h.isFlow.map_zero]))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact (h.cut_top.pos_of_lt h.isFlow (s := 0) (by rw [h.isFlow.map_zero, hx])
      (show (0 : ℝ) < s from hs0)).not_ge (h.top_nonpos hs.le (h.cut_right.pos_of_lt h.isFlow
        (s := 0) (by rw [h.isFlow.map_zero]; exact hb.le) (show (0 : ℝ) < s from hs0)).le)

/-- If the side is a good side of the tubes, the level of the third wall is a connected closed
three-manifold and the part above the first wall in it is a good side of the belt tubes. -/
theorem IsWallSystem.exists_upper_splitting (h : IsWallSystem X φ W)
    (o : ManifoldOrientation (𝓡 4) M) (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ) (hinj : Injective κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) (hlev : range κ = {x | W.right x = 0})
    (hT : IsTubes T) (hc : ∀ i, IsFlowBox φ (c i))
    (hcen : ∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p)
    (hside : ∀ i s w, ∃ t, φ t (c i (boxSide (s, w))) = κ (T i (s, w)))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) {g : N.carrier → ℝ} (hg : IsTubeFun T ρ g)
    (hU : IsGoodSide g (tubeDomain T ρ) {q | W.left (κ q) < 0}) :
    ∃ (N' : ClosedOrientedManifold 3) (κ' : N'.carrier → M) (T' : Fin m → ℝ × ℂ → N'.carrier)
      (g' : N'.carrier → ℝ),
      ConnectedSpace N'.carrier ∧ ContMDiff (𝓡 3) (𝓡 4) ∞ κ' ∧ Injective κ' ∧
      (∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ' q)) ∧ range κ' = {x | W.top x = 0} ∧
      IsTubes T' ∧ (∀ i p, κ' (T' i p) = beltTube φ W.top (c i) p) ∧
      IsTubeFun T' ρ g' ∧ IsGoodSide g' (tubeDomain T' ρ) {q | 0 < W.left (κ' q)} := by
  have hB := h.hasCrossedBoxes hinj hlev hT hc hcen hside
  have hz : ∀ q, W.right (κ q) = 0 := fun q => (hlev.subset (mem_range_self q) :)
  obtain ⟨N', κ', hsl, hemb, hlev'⟩ := exists_isFlowSlice_level o h.cut_top.contMDiff 0
    h.cut_top.pos
  have hκ' := hsl.contMDiff
  have himm' : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ' q) := fun q u v huv => by
    refine sub_eq_zero.1 (hsl.eq_zero_of_differential_eq (y := q) (w := u - v) (r := 0) ?_)
    exact ((differential (𝓡 3) (𝓡 4) κ' q).map_sub u v).trans
      ((sub_eq_zero.2 huv).trans (zero_smul ℝ _).symm)
  replace hlev' : range κ' = {x | W.top x = 0} := hlev'.trans (by ext; simp)
  have hz' : ∀ q, W.top (κ' q) = 0 := fun q => (hlev'.subset (mem_range_self q) :)
  obtain ⟨hfix, hret⟩ := contMDiffAt_levelPoint h.isFlow h.cut_right hκ hinj himm hlev
  have hbelt := hB.isTubeSystem_beltTube
  have hmem : ∀ i p, ∃ q, κ' q = beltTube φ W.top (c i) p := fun i p =>
    hlev'.symm.subset (hbelt.mem i p)
  choose T' hT'e using hmem
  have hT' : IsTubes T' := by
    have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T' i) := fun i p => by
      have : Nonempty N'.carrier := ⟨T' i p⟩
      obtain ⟨hfix', hret'⟩ := contMDiffAt_levelPoint h.isFlow h.cut_top hκ' hemb.injective
        himm' hlev'
      have e : T' i = fun p => invFun κ' (crossPoint φ W.top (beltTube φ W.top (c i) p)) :=
        funext fun p => by rw [← hT'e]; exact (hfix' _).symm
      rw [e]
      exact (hret' _ ⟨0, by rw [h.isFlow.map_zero]; exact hbelt.mem i p⟩).2.comp p
        (hbelt.contMDiff i p)
    refine ⟨hs, fun i t w => hemb.injective ?_, fun i p => ?_,
      fun i j s t w w' e => hbelt.injective i j s t w w' (by rw [← hT'e, ← hT'e, e])⟩
    · rw [hT'e, hT'e]; exact hbelt.periodic i t w
    · have hinjd := hbelt.mfderiv_injective i p
      rw [show beltTube φ W.top (c i) = κ' ∘ T' i from funext fun p => (hT'e i p).symm,
        mfderiv_comp p (hκ'.mdifferentiableAt (by simp)) ((hs i).mdifferentiableAt (by simp))]
        at hinjd
      let L : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T' i) p).toLinearMap
      have hi : Injective L := Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 4) κ' (T' i p)) hinjd
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
        (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hi⟩
  set Ψ : N'.carrier → N.carrier := fun y => invFun κ (crossPoint φ W.right (κ' y))
  set C' := tubeDomain T' 0
  have hmemC : ∀ y, y ∈ C' ↔ ∃ i s, T' i (s, 0) = y := fun y => by
    simp [C', tubeDomain]
  -- the new cores are the orbits out of the zeros of index two
  have hcoreC : ∀ y ∈ C', ∃ i, Tendsto (fun t => φ t (κ' y)) atBot (𝓝 (c i 0)) := fun y hy => by
    obtain ⟨i, s, rfl⟩ := (hmemC y).1 hy
    obtain ⟨u, hu⟩ := hB.exists_flow_belt i (s, 0)
    rw [hT'e]
    refine ⟨i, ?_⟩
    have h1 := (box_tendsto_center (isFlowBox_beltBox (hc i)) (x := (Circle.exp s : ℂ))
      (by simp)).comp tendsto_neg_atBot_atTop
    simp only [comp_def, neg_neg, beltBox, boxSide, squash_zero, Prod.fst_zero,
      Prod.snd_zero, Prod.mk_zero_zero] at h1 hu
    refine ((h1.comp (tendsto_atBot_add_const_right atBot (-u) tendsto_id))).congr fun t => ?_
    simp only [comp_apply, id, h.isFlow.map_add]
    rw [← hu, h.isFlow.neg_apply]
  have hcross : ∀ y, y ∉ C' → κ' y ∈ IsFlowCut.crossed φ W.right := fun y hy => by
    obtain ⟨a, ha, hal⟩ := h.exists_tendsto_atBot (κ' y)
    obtain ⟨p, hp, hpl⟩ := h.exists_tendsto_atTop (κ' y)
    obtain ⟨hat, hpt⟩ := (h.cut_top.mem_crossed_iff h.isFlow ha hp hal hpl).1
      ⟨0, by rw [h.isFlow.map_zero]; exact hz' y⟩
    obtain ⟨j, hj⟩ := h.isLinearZero a ha
    obtain ⟨k, hk⟩ := h.isLinearZero p hp
    refine (h.cut_right.mem_crossed_iff h.isFlow ha hp hal hpl).2 ⟨?_, ?_⟩
    · rcases ((h.top_neg_iff a j hj).1 hat).lt_or_eq with hlt | rfl
      · exact (h.right_neg_iff a j hj).2 (by omega)
      exfalso
      obtain ⟨i, rfl⟩ := (hcen a).1 hj
      have hne : κ' y ≠ beltBox (c i) 0 := fun e =>
        h.cut_top.ne_zero_of_field_eq_zero ha ((congrArg W.top e).symm.trans (hz' y))
      have hrev : Tendsto (fun t => φ (-t) (κ' y)) atTop (𝓝 (beltBox (c i) 0)) :=
        hal.comp tendsto_neg_atTop_atBot
      obtain ⟨t, u, hu, htu⟩ := exists_flow_core h.contMDiff_field.neg_section h.isFlow.reverse
        (isFlowBox_beltBox (hc i)) (neg_eq_zero.2 ha) hne hrev
      obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (Circle.exp θ : ℂ) = u := by
        refine ⟨Complex.arg u, ?_⟩
        have := Complex.norm_mul_exp_arg_mul_I u
        rw [hu, Complex.ofReal_one, one_mul] at this
        rw [Circle.coe_exp, this]
      obtain ⟨v, hv⟩ := hB.exists_flow_belt i (θ, 0)
      rw [← hT'e, boxSide, squash_zero, hθ, ← htu] at hv
      have h0 : φ (v + t) (κ' (T' i (θ, 0))) = κ' y := by
        rw [add_comm, h.isFlow.map_add, hv]
        exact h.isFlow.apply_neg _ _
      have hvt : v + t = 0 := h.cut_top.eq_of_zero h.isFlow (x := κ' (T' i (θ, 0)))
        (by rw [h0]; exact hz' y) (by rw [h.isFlow.map_zero]; exact hz' _)
      rw [hvt, h.isFlow.map_zero] at h0
      exact hy ((hmemC y).2 ⟨i, θ, hemb.injective h0⟩)
    · refine (h.cut_right.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left fun hneg => ?_
      exact hpt.not_gt ((h.top_neg_iff p k hk).2 (((h.right_neg_iff p k hk).1 hneg).trans
        one_le_two))
  have horb : ∀ y, y ∉ C' → ∃ t, φ t (κ (Ψ y)) = κ' y := fun y hy =>
    ⟨_, by rw [(hret _ (hcross y hy)).1]; exact h.isFlow.apply_neg _ _⟩
  have hoffT : ∀ y, y ∉ C' → Ψ y ∉ tubeDomain T 0 := fun y hy hΨy => by
    obtain ⟨i, s, e⟩ : ∃ i s, T i (s, 0) = Ψ y := by
      simpa [tubeDomain] using hΨy
    obtain ⟨t, ht⟩ := horb y hy
    obtain ⟨u, hu⟩ := hside i s 0
    rw [e, boxSide, squash_zero] at hu
    obtain ⟨p, hp, hpl⟩ := h.exists_tendsto_atTop (κ' y)
    obtain ⟨a, ha, hal⟩ := h.exists_tendsto_atBot (κ' y)
    have hpt := ((h.cut_top.mem_crossed_iff h.isFlow ha hp hal hpl).1
      ⟨0, by rw [h.isFlow.map_zero]; exact hz' y⟩).2
    have hlim : Tendsto (fun r => φ r (κ' y)) atTop (𝓝 (c i 0)) := by
      refine ((box_tendsto_center (hc i) (x := (Circle.exp s : ℂ)) (by simp)).comp
        (tendsto_atTop_add_const_right atTop (t + u) tendsto_id)).congr fun r => ?_
      simp only [comp_apply, id]
      rw [h.isFlow.map_add, h.isFlow.map_add, hu, ht]
    exact hpt.not_gt (tendsto_nhds_unique hlim hpl ▸
      (h.top_neg_iff _ 2 (hB.center i).1).2 le_rfl)
  have hCc : IsClosed C' := isClosed_iUnion_of_finite fun l =>
    (isCompact_tube_image (hT'.contMDiff l).continuous (hT'.periodic l) 0).isClosed
  have hΨinj : InjOn Ψ C'ᶜ := fun y hy y' hy' e => hemb.injective <| by
    obtain ⟨t, ht⟩ := horb y hy
    obtain ⟨t', ht'⟩ := horb y' hy'
    rw [← e] at ht'
    have : t = t' := h.cut_top.eq_of_zero h.isFlow (x := κ (Ψ y)) (by rw [ht]; exact hz' y)
      (by rw [ht']; exact hz' y')
    rw [← ht, ← ht', this]
  have hΨs : ∀ y, y ∉ C' → ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ψ y := fun y hy =>
    (hret _ (hcross y hy)).2.comp y (hκ' y)
  have hΨd : ∀ y, y ∉ C' → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y := fun y hy => by
    have : Nonempty N'.carrier := ⟨y⟩
    obtain ⟨hfix', hret'⟩ := contMDiffAt_levelPoint h.isFlow h.cut_top hκ' hemb.injective
      himm' hlev'
    set Φ : N.carrier → N'.carrier := fun q => invFun κ' (crossPoint φ W.top (κ q))
    have hev : ∀ z, z ∉ C' → κ (Ψ z) ∈ IsFlowCut.crossed φ W.top ∧ Φ (Ψ z) = z := fun z hzC => by
      obtain ⟨t, ht⟩ := horb z hzC
      obtain ⟨h1, h2⟩ := crossPoint_eq_of_flow_eq h.cut_top h.isFlow ht (hz' z)
      exact ⟨h1, by simp only [Φ, h2]; exact leftInverse_invFun hemb.injective z⟩
    have hΦs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ (Ψ y) :=
      (hret' _ (hev y hy).1).2.comp (Ψ y) (hκ _)
    have hid : Φ ∘ Ψ =ᶠ[𝓝 y] id :=
      (hCc.isOpen_compl.mem_nhds hy) |> Eventually.mono <| fun z hzC => (hev z hzC).2
    have hcomp := (mfderiv_comp y (hΦs.mdifferentiableAt (by simp))
      ((hΨs y hy).mdifferentiableAt (by simp))).symm.trans (hid.mfderiv_eq.trans mfderiv_id)
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓡 3) (𝓡 3) Ψ y).toLinearMap
    have hi : Injective L := fun u v e => by
      have := congrArg (mfderiv (𝓡 3) (𝓡 3) Φ (Ψ y)) e
      exact (DFunLike.congr_fun hcomp u).symm.trans (this.trans (DFunLike.congr_fun hcomp v))
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := (∞ : ℕ∞ω)) (by simp)
      BoundarylessManifold.isInteriorPoint
      ((hCc.isOpen_compl.mem_nhds hy) |> Eventually.mono <| fun z hzC => hΨs z hzC)
      ⟨hi, (LinearMap.injective_iff_surjective (f := L)).1 hi⟩
  have hcompat : ∀ l (s t r : ℝ), 0 < r →
      Ψ (T' l (t, r • (Circle.exp s : ℂ))) = T l (s, r • (Circle.exp t : ℂ)) := by
    intro l s t r hr
    obtain ⟨u, hu⟩ := hB.exists_flow_beltTube l s t hr
    obtain ⟨u', hu'⟩ := hside l s (r • (Circle.exp t : ℂ))
    show invFun κ (crossPoint φ W.right (κ' _)) = _
    rw [hT'e, (crossPoint_eq_of_flow_eq h.cut_right h.isFlow (t := u' + u)
      (by rw [h.isFlow.map_add, hu, hu']) (hz _)).2, leftInverse_invFun hinj]
  obtain ⟨g', hg', hgood⟩ := hU.exists_surgery hT' (fun y hy => ⟨hΨd y hy, hoffT y hy⟩) hΨinj
    hcompat hρ hg
  have hset : {y | y ∈ C' ∨ Ψ y ∈ {q | W.left (κ q) < 0}} = {y | 0 < W.left (κ' y)} := by
    ext y
    by_cases hy : y ∈ C'
    · refine iff_of_true (.inl hy) ?_
      show 0 < W.left (κ' y)
      obtain ⟨i, hi⟩ := hcoreC y hy
      have hpos : 0 < W.left (c i 0) :=
        (h.cut_left.ne_zero_of_field_eq_zero (hB.center i).1.field_eq_zero).lt_or_gt.resolve_left
          fun hlt => absurd ((h.left_neg_iff _ 2 (hB.center i).1).1 hlt) (by norm_num)
      obtain ⟨s, hs, hs0⟩ := ((((h.cut_left.contMDiff.continuous.tendsto _).comp hi).eventually
        (eventually_gt_nhds hpos)).and (eventually_lt_atBot 0)).exists
      have := h.cut_left.pos_of_lt h.isFlow hs.le hs0
      rwa [h.isFlow.map_zero] at this
    · obtain ⟨t, ht⟩ := horb y hy
      simp only [mem_ofPred_eq, hy, false_or]
      exact (h.left_pos_iff (hz' y) (hz _) ht).symm
  refine ⟨N', κ', T', g', ?_, hκ', hemb.injective, himm', hlev', hT', hT'e, hg', hset ▸ hgood⟩
  -- the level is connected, since removing circles and inserting others keeps it so
  obtain ⟨q₀⟩ := (inferInstance : Nonempty N.carrier)
  -- every point is an old core or comes from the new level
  have hsurj : ∀ q, (∃ i s, T i (s, 0) = q) ∨ ∃ y, y ∉ C' ∧ Ψ y = q := fun q => by
    by_cases hq : ∃ i s, T i (s, 0) = q
    · exact .inl hq
    push Not at hq
    obtain ⟨a, ha, hal⟩ := h.exists_tendsto_atBot (κ q)
    obtain ⟨p, hp, hpl⟩ := h.exists_tendsto_atTop (κ q)
    obtain ⟨har, hpr⟩ := (h.cut_right.mem_crossed_iff h.isFlow ha hp hal hpl).1
      ⟨0, by rw [h.isFlow.map_zero]; exact hz q⟩
    obtain ⟨j, hj⟩ := h.isLinearZero a ha
    obtain ⟨k, hk⟩ := h.isLinearZero p hp
    have hx : κ q ∈ IsFlowCut.crossed φ W.top := by
      refine (h.cut_top.mem_crossed_iff h.isFlow ha hp hal hpl).2
        ⟨(h.top_neg_iff a j hj).2 (((h.right_neg_iff a j hj).1 har).trans one_le_two), ?_⟩
      refine (h.cut_top.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left fun hneg => ?_
      rcases ((h.top_neg_iff p k hk).1 hneg).lt_or_eq with hlt | rfl
      · exact hpr.not_gt ((h.right_neg_iff p k hk).2 (by omega))
      obtain ⟨i, rfl⟩ := (hcen p).1 hk
      obtain ⟨t, u, hu, htu⟩ := exists_flow_core h.contMDiff_field h.isFlow (hc i) hp
        (fun e => h.cut_right.ne_zero_of_field_eq_zero hp (e ▸ hz q)) hpl
      obtain ⟨r, hr⟩ := hside i (Complex.arg u) 0
      have hu' : (Circle.exp (Complex.arg u) : ℂ) = u := by
        have := Complex.norm_mul_exp_arg_mul_I u
        rw [hu, Complex.ofReal_one, one_mul] at this
        rw [Circle.coe_exp, this]
      rw [boxSide, squash_zero, hu', ← htu, ← h.isFlow.map_add] at hr
      have h0 : r + t = 0 := h.cut_right.eq_of_zero h.isFlow (x := κ q)
        (by rw [hr]; exact hz _) (by rw [h.isFlow.map_zero]; exact hz _)
      rw [h0, h.isFlow.map_zero] at hr
      exact hq i _ (hinj hr).symm
    obtain ⟨y, hy⟩ := hlev'.symm.subset (apply_crossPoint hx : W.top (crossPoint φ W.top (κ q)) = 0)
    refine .inr ⟨y, fun hyC => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hcoreC y hyC
      refine hB.notMem_crossed hi ?_
      rw [hy, crossPoint]
      exact (h.cut_right.crossTime_flow h.isFlow
        ⟨0, by rw [h.isFlow.map_zero]; exact hz q⟩ _).1
    · show invFun κ (crossPoint φ W.right (κ' y)) = q
      rw [(crossPoint_eq_of_flow_eq h.cut_right h.isFlow
        (t := IsFlowCut.crossTime φ W.top (κ q))
        (by rw [hy, crossPoint]; exact h.isFlow.apply_neg _ _) (hz q)).2,
        leftInverse_invFun hinj]
  have hconst : ∀ V : Set N'.carrier, IsClopen V → ∀ i p, T' i p ∈ V ↔ T' i (0, 0) ∈ V := by
    intro V hV i p
    have := (isPreconnected_univ (α := ℝ × ℂ)).subset_isClopen
      (hV.preimage (hT'.contMDiff i).continuous)
    by_cases hne : ∃ p, T' i p ∈ V
    · obtain ⟨p₁, hp₁⟩ := hne
      have hall := this ⟨p₁, trivial, hp₁⟩
      exact iff_of_true (hall (mem_univ p)) (hall (mem_univ _))
    · push Not at hne
      exact iff_of_false (hne _) (hne _)
  have hcl : ∀ V : Set N'.carrier, IsClopen V →
      ∃ A : Set N.carrier, IsClopen A ∧ (∀ y, y ∉ C' → (Ψ y ∈ A ↔ y ∈ V)) ∧
        ∀ i s, T i (s, 0) ∈ A ↔ T' i (0, 0) ∈ V := by
    intro V hV
    set A : Set N.carrier := {q | (∃ y, y ∉ C' ∧ y ∈ V ∧ Ψ y = q) ∨
      ∃ i s, T i (s, 0) = q ∧ T' i (0, 0) ∈ V}
    have hA1 : ∀ y, y ∉ C' → (Ψ y ∈ A ↔ y ∈ V) := fun y hy => by
      refine ⟨?_, fun hv => .inl ⟨y, hy, hv, rfl⟩⟩
      rintro (⟨y', hy', hv, e⟩ | ⟨i, s, e, -⟩)
      · rwa [← hΨinj hy' hy e]
      · exact absurd (show Ψ y ∈ tubeDomain T 0 by simp [tubeDomain, ← e]) (hoffT y hy)
    have hA2 : ∀ i s, T i (s, 0) ∈ A ↔ T' i (0, 0) ∈ V := fun i s => by
      refine ⟨?_, fun hv => .inr ⟨i, s, rfl, hv⟩⟩
      rintro (⟨y, hy, -, e⟩ | ⟨j, t, e, hv⟩)
      · exact absurd (show Ψ y ∈ tubeDomain T 0 by simp [tubeDomain, e]) (hoffT y hy)
      · rwa [(hT.injective _ _ _ _ _ _ e).1] at hv
    refine ⟨A, ?_, hA1, hA2⟩
    -- the set is open, and so is its complement, the same set for the complement of `V`
    have hopen : ∀ (V' : Set N'.carrier) (A' : Set N.carrier), IsOpen V' →
        (∀ i p, T' i p ∈ V' ↔ T' i (0, 0) ∈ V') → (∀ y, y ∉ C' → (Ψ y ∈ A' ↔ y ∈ V')) →
        (∀ i s, T i (s, 0) ∈ A' ↔ T' i (0, 0) ∈ V') → IsOpen A' := by
      intro V' A' hV' hc' h1 h2
      refine isOpen_iff_mem_nhds.2 fun q hq => ?_
      rcases hsurj q with ⟨i, s, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [← map_nhds_tube hT i (s, 0), mem_map]
        refine Filter.univ_mem' fun p => ?_
        obtain ⟨s', w⟩ := p
        show T i (s', w) ∈ A'
        rcases eq_or_ne w 0 with rfl | hw
        · exact (h2 i s').2 ((h2 i s).1 hq)
        obtain ⟨a, r, hr, -, rfl⟩ := exists_eq_smul_circleExp hw
        rw [← hcompat i s' a r hr, h1 _ fun hC => ?_]
        · exact (hc' i _).2 ((h2 i s).1 hq)
        · obtain ⟨j, s'', e⟩ := (hmemC _).1 hC
          exact smul_ne_zero hr.ne' (Circle.coe_ne_zero _) (hT'.injective _ _ _ _ _ _ e).2.1.symm
      · obtain ⟨Θ, hΘy, hΘ⟩ := hΨd y hy
        have hmap : map Ψ (𝓝 y) = 𝓝 (Ψ y) := by
          rw [map_congr (hΘ.eventuallyEq_of_mem (Θ.open_source.mem_nhds hΘy)), hΘ hΘy]
          exact Θ.toOpenPartialHomeomorph.map_nhds_eq hΘy
        rw [← hmap, mem_map]
        filter_upwards [hCc.isOpen_compl.mem_nhds hy, hV'.mem_nhds ((h1 y hy).1 hq)] with z hz1 hz2
        exact (h1 z hz1).2 hz2
    refine ⟨⟨hopen Vᶜ Aᶜ hV.compl.isOpen (fun i p => not_congr (hconst V hV i p))
      (fun y hy => not_congr (hA1 y hy)) fun i s => not_congr (hA2 i s)⟩,
      hopen V A hV.isOpen (hconst V hV) hA1 hA2⟩
  have hNne : Nonempty N'.carrier := by
    rcases hsurj q₀ with ⟨i, s, -⟩ | ⟨y, -⟩
    exacts [⟨T' i (s, 0)⟩, ⟨y⟩]
  refine @ConnectedSpace.mk _ _ (preconnectedSpace_iff_clopen.2 fun V hV => ?_) hNne
  obtain ⟨A, hA, hA1, hA2⟩ := hcl V hV
  -- a point is in `V` exactly when a point of the old level is in `A`
  have key : ∀ y, ∃ q, q ∈ A ↔ y ∈ V := fun y => by
    by_cases hy : y ∈ C'
    · obtain ⟨i, s, rfl⟩ := (hmemC y).1 hy
      exact ⟨T i (s, 0), (hA2 i s).trans (hconst V hV i (s, 0)).symm⟩
    · exact ⟨Ψ y, hA1 y hy⟩
  rcases isClopen_iff.1 hA with rfl | rfl
  · exact .inl (eq_empty_of_forall_notMem fun y hv => (key y).choose_spec.2 hv)
  · exact .inr (eq_univ_of_forall fun y => (key y).choose_spec.1 trivial)

/-- **The faces over a good side of tubes**: if the side of a wall system is a good side of the
tubes in which the sides of boxes at the zeros of index two cross the level of the second wall,
the three faces are handlebodies of one genus bounded by the surface. -/
theorem IsWallSystem.exists_faces_of_isGoodSide (h : IsWallSystem X φ W)
    (o : ManifoldOrientation (𝓡 4) M) (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ) (hinj : Injective κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) (hlev : range κ = {x | W.right x = 0})
    (hT : IsTubes T) (hc : ∀ i, IsFlowBox φ (c i))
    (hcen : ∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p)
    (hside : ∀ i s w, ∃ t, φ t (c i (boxSide (s, w))) = κ (T i (s, w)))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) {g : N.carrier → ℝ} (hg : IsTubeFun T ρ g)
    (hU : IsGoodSide g (tubeDomain T ρ) {q | W.left (κ q) < 0}) :
    ∃ g', ∀ k : Fin 3, ∃ (e : EuclideanSpace ℝ (Fin 3) → M)
      (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U ∧ Manifold3.smoothHandlebody g' ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 4) ∞ e U ∧
        (∀ x ∈ Manifold3.smoothHandlebody g', Injective (mfderiv (𝓡 3) (𝓡 4) e x)) ∧
        InjOn e (Manifold3.smoothHandlebody g') ∧
        e '' Manifold3.smoothHandlebody g' = W.piece (k + 2) ∩ W.piece k ∧
        e '' frontier (Manifold3.smoothHandlebody g') = W.surface := by
  obtain ⟨N', κ', -, -, hconn, hκ', hinj', himm', hlev', -, -, -, f', hf', -, hs', -⟩ :=
    h.exists_upper_splitting o hκ hinj himm hlev hT hc hcen hside hρ hg hU
  obtain ⟨f, hf, -, hs, -⟩ := hU
  exact h.exists_faces hκ hinj himm hlev hf hs hκ' hinj' himm' hlev' hf' hs'

end HandleCalculus.Trisect

end
