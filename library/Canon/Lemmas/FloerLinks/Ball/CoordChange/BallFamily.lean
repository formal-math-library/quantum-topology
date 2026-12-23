/-
Families of diffeomorphisms of the ball that fix the centre, made families of maps of the shell.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellStretch

/-!
# From families of the ball to families of the shell

A smooth family of diffeomorphisms of the closed ball that keep the sphere and fix the centre is
brought, by a change of radius in the target, to carry one small round sphere to a round sphere,
and so gives a family of maps of the round shell.  A stage that is the identity on the ball of
radius one half is joined by such maps to itself.

## Main definitions and results

* `FloerLinks.Ball.IsBallFamily`: the families.
* `FloerLinks.Ball.shellJoined_of_isBallFamily`: the two ends are joined.
-/

open Set Function Metric Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The maps `G u`, `0 ≤ u ≤ 1`, are diffeomorphisms of the closed ball with inverses `H u` that
keep the orientation and fix the centre, smooth jointly near the times and points concerned. -/
structure IsBallFamily (G H : ℝ → E₄ → E₄) : Prop where
  /-- Both are smooth jointly. -/
  exists_contDiffOn : ∃ W, IsOpen W ∧ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E₄) 1 ⊆ W ∧
    ContDiffOn ℝ ∞ (uncurry G) W ∧ ContDiffOn ℝ ∞ (uncurry H) W
  /-- The ball goes to the ball. -/
  mapsTo : ∀ u ∈ Icc (0 : ℝ) 1, MapsTo (G u) (closedBall 0 1) (closedBall 0 1) ∧
    MapsTo (H u) (closedBall 0 1) (closedBall 0 1)
  /-- They are inverse to each other. -/
  invOn : ∀ u ∈ Icc (0 : ℝ) 1, InvOn (H u) (G u) (closedBall 0 1) (closedBall 0 1)
  /-- The sphere, and it alone, goes to the sphere. -/
  norm_eq_one_iff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E₄) 1, ‖G u x‖ = 1 ↔ ‖x‖ = 1
  /-- The centre stays. -/
  map_zero : ∀ u ∈ Icc (0 : ℝ) 1, G u 0 = 0
  /-- The orientation stays. -/
  det_pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E₄) 1, 0 < (fderiv ℝ (G u) x).det

/-- A stage of a family smooth jointly is differentiable. -/
theorem differentiableAt_stage {F : ℝ → E₄ → E₄} {W : Set (ℝ × E₄)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ∞ (uncurry F) W) {u : ℝ} {x : E₄} (hp : (u, x) ∈ W) :
    DifferentiableAt ℝ (F u) x := by
  have h : ContDiffAt ℝ ∞ (uncurry F) (u, x) := hF.contDiffAt (hW.mem_nhds hp)
  have h2 : ContDiffAt ℝ ∞ (fun z : E₄ => ((u, z) : ℝ × E₄)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (h.comp x (g := uncurry F) (f := fun z : E₄ => ((u, z) : ℝ × E₄)) h2).differentiableAt
    (by simp)

namespace IsBallFamily

variable {G H : ℝ → E₄ → E₄}

theorem inv_zero (h : IsBallFamily G H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : H u 0 = 0 := by
  have := (h.invOn u hu).1 (mem_closedBall_self zero_le_one)
  rwa [h.map_zero u hu] at this

/-- The inverses have invertible differentials at the centre. -/
theorem injective_fderiv_inv (h : IsBallFamily G H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Injective (fderiv ℝ (H u) 0) := by
  obtain ⟨W, hW, hsW, hG, hH⟩ := h.exists_contDiffOn
  have h0 : ((u, 0) : ℝ × E₄) ∈ W := hsW ⟨hu, mem_closedBall_self zero_le_one⟩
  have hd : ∀ F : ℝ → E₄ → E₄, ContDiffOn ℝ ∞ (uncurry F) W → DifferentiableAt ℝ (F u) 0 :=
    fun F hF => differentiableAt_stage hW hF h0
  have he : G u ∘ H u =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds (0 : E₄) one_pos] with y hy
    exact (h.invOn u hu).2 hy
  have hc := (fderiv_comp (0 : E₄) (by rw [h.inv_zero hu]; exact hd G hG) (hd H hH)).symm.trans
    he.fderiv_eq
  intro v w hvw
  have hv := DFunLike.congr_fun hc v
  have hw := DFunLike.congr_fun hc w
  simp only [fderiv_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [← hv, ← hw, hvw]

/-- A stage at every time is a family. -/
theorem const (h : IsBallFamily G H) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) :
    IsBallFamily (fun _ => G u₀) fun _ => H u₀ := by
  obtain ⟨W, hW, hsW, hG, hH⟩ := h.exists_contDiffOn
  have hc : ContDiff ℝ ∞ fun p : ℝ × E₄ => (u₀, p.2) := contDiff_const.prodMk contDiff_snd
  exact ⟨⟨(fun p : ℝ × E₄ => (u₀, p.2)) ⁻¹' W, hW.preimage hc.continuous,
      fun p hp => hsW ⟨hu₀, hp.2⟩, hG.comp hc.contDiffOn fun p hp => hp,
      hH.comp hc.contDiffOn fun p hp => hp⟩,
    fun _ _ => h.mapsTo u₀ hu₀, fun _ _ => h.invOn u₀ hu₀, fun _ _ => h.norm_eq_one_iff u₀ hu₀,
    fun _ _ => h.map_zero u₀ hu₀, fun _ _ => h.det_pos u₀ hu₀⟩

/-- The punctured ball goes onto itself. -/
theorem bijOn_punctured (h : IsBallFamily G H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    BijOn (G u) (closedBall 0 1 \ {0}) (closedBall 0 1 \ {0}) :=
  InvOn.bijOn (f' := H u)
    ⟨fun _ hx => (h.invOn u hu).1 hx.1, fun _ hx => (h.invOn u hu).2 hx.1⟩
    (fun x hx => ⟨(h.mapsTo u hu).1 hx.1, fun h0 => hx.2 <| by
      rw [mem_singleton_iff] at h0 ⊢
      rw [← (h.invOn u hu).1 hx.1, h0, h.inv_zero hu]⟩)
    fun x hx => ⟨(h.mapsTo u hu).2 hx.1, fun h0 => hx.2 <| by
      rw [mem_singleton_iff] at h0 ⊢
      rw [← (h.invOn u hu).2 hx.1, h0, h.map_zero u hu]⟩

/-- The inverse is not zero off the centre. -/
theorem inv_ne_zero (h : IsBallFamily G H) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {y : E₄}
    (hy : y ∈ closedBall (0 : E₄) 1 \ {0}) : H u y ≠ 0 := fun h0 => hy.2 <| by
  rw [mem_singleton_iff, ← (h.invOn u hu).2 hy.1, h0, h.map_zero u hu]

end IsBallFamily

/-- The radius `ε` and the bound `C` are small and large enough for the family. -/
structure IsNormalData (H : ℝ → E₄ → E₄) (r C ε : ℝ) : Prop where
  r_pos : 0 < r
  r_le : r ≤ 1 / 2
  C_ge : 1 ≤ C
  eps_pos : 0 < ε
  eps_lt : ε < 1 / 2
  small : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : E₄, x ≠ 0 → ‖x‖ ≤ r →
    ‖H s x‖ ≤ C * ‖x‖ ∧ 0 < ⟪H s x, fderiv ℝ (H s) x x⟫
  far : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : E₄, r / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → ε < ‖H s x‖

theorem IsBallFamily.exists_isNormalData {G H : ℝ → E₄ → E₄} (h : IsBallFamily G H) :
    ∃ r C ε, IsNormalData H r C ε := by
  obtain ⟨W, hW, hsW, -, hH⟩ := h.exists_contDiffOn
  obtain ⟨r₀, hr₀, C, hC, hsmall⟩ :=
    exists_normalRadius hW hsW hH (fun s hs => h.inv_zero hs) fun s hs => h.injective_fderiv_inv hs
  set r := min r₀ (1 / 2)
  have hr : 0 < r := lt_min hr₀.1 (by norm_num)
  set K : Set (ℝ × E₄) := Icc 0 1 ×ˢ {x | r / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hK : IsCompact K := by
    refine isCompact_Icc.prod ((isCompact_closedBall (0 : E₄) 1).of_isClosed_subset ?_
      fun x hx => mem_closedBall_zero_iff.2 hx.2)
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hne : K.Nonempty := ⟨(0, EuclideanSpace.single 0 1), ⟨le_rfl, zero_le_one⟩, by
    simp only [PiLp.norm_single, norm_one, mem_ofPred_eq, le_refl, and_true]
    linarith [min_le_right r₀ (1 / 2)]⟩
  have hpos : ∀ p ∈ K, 0 < ‖H p.1 p.2‖ := fun p hp => norm_pos_iff.2 <| h.inv_ne_zero hp.1
    ⟨mem_closedBall_zero_iff.2 hp.2.2, norm_pos_iff.1 (lt_of_lt_of_le (half_pos hr) hp.2.1)⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne
    ((hH.continuousOn.mono fun p hp => hsW ⟨hp.1, mem_closedBall_zero_iff.2 hp.2.2⟩).norm)
  refine ⟨r, C, min (‖H p₀.1 p₀.2‖ / 2) (1 / 4), hr, min_le_right _ _, hC,
    lt_min (half_pos (hpos _ hp₀)) (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun s hs x hx hxr => hsmall s hs x hx (hxr.trans (min_le_left _ _)), fun s hs x hx hx1 => ?_⟩
  exact ((min_le_left _ _).trans_lt (half_lt_self (hpos _ hp₀))).trans_le
    (isMinOn_iff.1 hmin ((s, x) : ℝ × E₄) (mk_mem_prod hs ⟨hx, hx1⟩))

/-- The family of the shell made by normalisation. -/
def normalised (G H : ℝ → E₄ → E₄) (k : ℝ → ℝ) (r ε : ℝ) (u : ℝ) : E₄ → E₄ :=
  affineStretch (k u * ε) (1 / 2) ∘
    (fun x => normalFactor (H u) (k u) r (G u x) • G u x) ∘ affineStretch (1 / 2) ε

/-- The factor of a stage. -/
theorem normalFactor_stage {G H : ℝ → E₄ → E₄} (h : IsBallFamily G H) {r C ε : ℝ}
    (hd : IsNormalData H r C ε) {u k : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hk : 0 < k)
    (hks : ∀ x : E₄, x ≠ 0 → ‖x‖ ≤ r → k * ‖H u x‖ ≤ ‖x‖) {y : E₄}
    (hy : y ∈ closedBall (0 : E₄) 1 \ {0}) :
    DifferentiableAt ℝ (normalFactor (H u) k r) y ∧ 0 < normalFactor (H u) k r y ∧
      normalFactor (H u) k r y ≤ 1 ∧
      0 < normalFactor (H u) k r y + fderiv ℝ (normalFactor (H u) k r) y y := by
  obtain ⟨W, hW, hsW, -, hH⟩ := h.exists_contDiffOn
  exact normalFactor_spec hk hd.r_pos hy.2
    (differentiableAt_stage hW hH (hsW ⟨hu, hy.1⟩))
    (h.inv_ne_zero hu hy) fun hyr => ⟨hks y hy.2 hyr, (hd.small u hu y hy.2 hyr).2⟩

/-- The change of radius of a stage. -/
theorem bijOn_normalFactor_stage {G H : ℝ → E₄ → E₄} (h : IsBallFamily G H) {r C ε : ℝ}
    (hd : IsNormalData H r C ε) {u k : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hk : 0 < k)
    (hks : ∀ x : E₄, x ≠ 0 → ‖x‖ ≤ r → k * ‖H u x‖ ≤ ‖x‖) :
    BijOn (fun y => normalFactor (H u) k r y • y) (closedBall 0 1 \ {0}) (closedBall 0 1 \ {0}) ∧
      ∀ y ∈ closedBall (0 : E₄) 1 \ {0}, ‖normalFactor (H u) k r y • y‖ = 1 ↔ ‖y‖ = 1 := by
  refine bijOn_smul_punctured (fun y hy => (normalFactor_stage h hd hu hk hks hy).1)
    (fun y hy => (normalFactor_stage h hd hu hk hks hy).2.2.2)
    (fun y hy => ⟨(normalFactor_stage h hd hu hk hks hy).2.1,
      (normalFactor_stage h hd hu hk hks hy).2.2.1⟩) fun y hy => ?_
  simp [normalFactor, radialCut_of_le hd.r_pos (hy.symm ▸ hd.r_le.trans (by norm_num) : r ≤ ‖y‖)]

/-- The small spheres of the inverse go to round spheres. -/
theorem norm_normalFactor_stage {G H : ℝ → E₄ → E₄} (h : IsBallFamily G H) {r C ε : ℝ}
    (hd : IsNormalData H r C ε) {u k : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hk : 0 < k)
    (hks : ∀ x : E₄, x ≠ 0 → ‖x‖ ≤ r → k * ‖H u x‖ ≤ ‖x‖) {y : E₄}
    (hy : y ∈ closedBall (0 : E₄) 1 \ {0}) :
    (k * ε ≤ ‖normalFactor (H u) k r y • y‖ ↔ ε ≤ ‖H u y‖) ∧
      (‖normalFactor (H u) k r y • y‖ = k * ε ↔ ‖H u y‖ = ε) := by
  have hspec := fun z (hz : z ∈ closedBall (0 : E₄) 1 \ {0}) => normalFactor_stage h hd hu hk hks hz
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy.2
  have hval : ∀ z : E₄, z ≠ 0 → ‖z‖ ≤ r / 2 →
      ‖normalFactor (H u) (k) r z • z‖ = k * ‖H u z‖ := fun z hz hzr => by
    rw [norm_smul, normalFactor, radialCut_of_le_half hd.r_pos hzr, sub_zero, one_mul, add_zero,
      Real.norm_of_nonneg (by positivity), mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  rcases le_or_gt ‖y‖ (r / 2) with hle | hgt
  · rw [hval y hy.2 hle]
    exact ⟨mul_le_mul_iff_right₀ hk, mul_right_inj' hk.ne'⟩
  · have hy1 := mem_closedBall_zero_iff.1 hy.1
    have hfar := hd.far u hu y hgt.le hy1
    have hz : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm hy.2
    set v := ‖y‖⁻¹ • y
    have hr2 : r / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hd.r_pos, by linarith [hd.r_le]⟩
    have hnv : ‖(r / 2) • v‖ = r / 2 := by
      rw [norm_smul, hz, mul_one, Real.norm_of_nonneg hr2.1.le]
    have hmono := strictMonoOn_radius (fun z hz => (hspec z hz).1)
      (fun z hz => (hspec z hz).2.2.2) hz hr2 ⟨hn, hy1⟩ hgt
    have hlow : k * ε < r / 2 * normalFactor (H u) (k) r ((r / 2) • v) := by
      have h1 := hval ((r / 2) • v) (norm_pos_iff.1 (by rw [hnv]; exact hr2.1)) hnv.le
      rw [norm_smul, hnv, Real.norm_of_nonneg (hspec _ ⟨mem_closedBall_zero_iff.2
        (by rw [hnv]; exact hr2.2), norm_pos_iff.1 (by rw [hnv]; exact hr2.1)⟩).2.1.le] at h1
      rw [mul_comm (r / 2), h1]
      exact mul_lt_mul_of_pos_left (hd.far u hu _ hnv.ge (hnv.trans_le hr2.2)) hk
    have hbig : k * ε < ‖normalFactor (H u) (k) r y • y‖ := by
      refine (hlow.trans hmono).trans_le (le_of_eq ?_)
      show ‖y‖ * normalFactor (H u) (k) r (‖y‖ • ‖y‖⁻¹ • y) = _
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul, norm_smul,
        Real.norm_of_nonneg (hspec y hy).2.1.le, mul_comm]
    exact ⟨iff_of_true hbig.le hfar.le, iff_of_false hbig.ne' hfar.ne'⟩

/-- The normalised stages are smooth jointly. -/
theorem exists_contDiffOn_normalFactor {G H : ℝ → E₄ → E₄} (h : IsBallFamily G H) {r : ℝ}
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    ∃ V : Set (ℝ × E₄), IsOpen V ∧ Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : E₄) 1 \ {0}) ⊆ V ∧
      ContDiffOn ℝ ∞ (uncurry fun u x => normalFactor (H u) (k u) r (G u x) • G u x) V := by
  obtain ⟨W, hW, hsW, hG, hH⟩ := h.exists_contDiffOn
  set T : ℝ × E₄ → ℝ × E₄ := fun p => (p.1, G p.1 p.2)
  have hT : ContDiffOn ℝ ∞ T W := contDiff_fst.contDiffOn.prodMk hG
  set O : Set (ℝ × E₄) := W ∩ uncurry H ⁻¹' {0}ᶜ ∩ {p | p.2 ≠ 0}
  have hO : IsOpen O := (hH.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton).inter
    (isOpen_ne.preimage continuous_snd)
  set V : Set (ℝ × E₄) := W ∩ T ⁻¹' O
  have hV : IsOpen V := hT.continuousOn.isOpen_inter_preimage hW hO
  refine ⟨V, hV, fun p hp => ?_, fun p hp => ?_⟩
  · have hy := (h.bijOn_punctured hp.1).mapsTo hp.2
    exact ⟨hsW ⟨hp.1, hp.2.1⟩, ⟨hsW ⟨hp.1, hy.1⟩, h.inv_ne_zero hp.1 hy⟩, hy.2⟩
  have h1 := hT.contDiffAt (hW.mem_nhds hp.1)
  have h2 := (contDiffAt_normalFactor (H := H) (k := k) (r := r) (hH.contDiffAt
    (hW.mem_nhds hp.2.1.1)) hk.contDiffAt hp.2.2 hp.2.1.2).comp p h1
  exact (h2.smul (hG.contDiffAt (hW.mem_nhds hp.1))).contDiffWithinAt

/-- **The normalised family.** -/
theorem isShellFamily_normalised {G H : ℝ → E₄ → E₄} (h : IsBallFamily G H) {r C ε : ℝ}
    (hd : IsNormalData H r C ε) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < k u ∧ k u ≤ 1)
    (hks : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : E₄, x ≠ 0 → ‖x‖ ≤ r → k u * ‖H u x‖ ≤ ‖x‖) :
    IsShellFamily (normalised G H k r ε) := by
  obtain ⟨V, hV, hsV, hΓ⟩ := exists_contDiffOn_normalFactor h (r := r) hk
  have hεI : ε ∈ Ioo (0 : ℝ) 1 := ⟨hd.eps_pos, hd.eps_lt.trans (by norm_num)⟩
  have hkI : ∀ u ∈ Icc (0 : ℝ) 1, k u * ε ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨mul_pos (hk0 u hu).1 hd.eps_pos,
      (mul_le_of_le_one_left hd.eps_pos.le (hk0 u hu).2).trans_lt hεI.2⟩
  have hp : ∀ {a : ℝ}, 0 < a → thickShell a ⊆ closedBall (0 : E₄) 1 \ {0} := fun ha x hx =>
    ⟨mem_closedBall_zero_iff.2 hx.2, ne_zero_of_mem_thickShell ha hx⟩
  have hspec := fun u hu y (hy : y ∈ closedBall (0 : E₄) 1 \ {0}) =>
    normalFactor_stage h hd hu (hk0 u hu).1 (hks u hu) hy
  have hR := fun u hu => bijOn_normalFactor_stage h hd hu (hk0 u hu).1 (hks u hu)
  have hlevel := fun u hu y (hy : y ∈ closedBall (0 : E₄) 1 \ {0}) =>
    norm_normalFactor_stage h hd hu (hk0 u hu).1 (hks u hu) hy
  refine isShellFamily_affineConj (Γ := fun u x => normalFactor (H u) (k u) r (G u x) • G u x)
    contDiff_const (hk.mul contDiff_const) (fun _ _ => hεI) hkI hV (fun u hu x hx => ?_) hΓ
    (fun u hu => ?_) (fun u hu x hx => ?_) (fun u hu x hx => ?_) fun u hu x hx => ?_
  · exact hsV ⟨hu, hp hd.eps_pos hx⟩
  · refine ⟨fun x hx => ?_, ?_, fun q hq => ?_⟩
    · have hx' := hp hd.eps_pos hx
      have hy := (h.bijOn_punctured hu).mapsTo hx'
      exact ⟨(hlevel u hu _ hy).1.2 (by rw [(h.invOn u hu).1 hx'.1]; exact hx.1),
        mem_closedBall_zero_iff.1 ((hR u hu).1.mapsTo hy).1⟩
    · exact ((hR u hu).1.comp (h.bijOn_punctured hu)).injOn.mono (hp hd.eps_pos)
    · obtain ⟨x, hx, hxq⟩ :=
        ((hR u hu).1.comp (h.bijOn_punctured hu)).surjOn (hp (hkI u hu).1 hq)
      have hy := (h.bijOn_punctured hu).mapsTo hx
      refine ⟨x, ⟨?_, mem_closedBall_zero_iff.1 hx.1⟩, hxq⟩
      have hq1 : k u * ε ≤ ‖normalFactor (H u) (k u) r (G u x) • G u x‖ := by
        simp only [comp_apply] at hxq
        rw [hxq]
        exact hq.1
      have := (hlevel u hu _ hy).1.1 hq1
      rwa [(h.invOn u hu).1 hx.1] at this
  · have hx' := hp hd.eps_pos hx
    exact ((hR u hu).2 _ ((h.bijOn_punctured hu).mapsTo hx')).trans (h.norm_eq_one_iff u hu x hx'.1)
  · have hx' := hp hd.eps_pos hx
    have := (hlevel u hu _ ((h.bijOn_punctured hu).mapsTo hx')).2
    rwa [(h.invOn u hu).1 hx'.1] at this
  · have hx' := hp hd.eps_pos hx
    have hy := (h.bijOn_punctured hu).mapsTo hx'
    obtain ⟨hd1, hd2, -, hd4⟩ := hspec u hu _ hy
    obtain ⟨W, hW, hsW, hG, -⟩ := h.exists_contDiffOn
    have dG : DifferentiableAt ℝ (G u) x := differentiableAt_stage hW hG (hsW ⟨hu, hx'.1⟩)
    have dR : DifferentiableAt ℝ (fun y => normalFactor (H u) (k u) r y • y) (G u x) :=
      hd1.smul differentiableAt_id
    have hc := congrArg ContinuousLinearMap.det (fderiv_comp x dR dG)
    refine hc.symm ▸ ?_
    show 0 < LinearMap.det (((fderiv ℝ _ _ : E₄ →L[ℝ] E₄) : E₄ →ₗ[ℝ] E₄) ∘ₗ
      ((fderiv ℝ _ _ : E₄ →L[ℝ] E₄) : E₄ →ₗ[ℝ] E₄))
    rw [LinearMap.det_comp]
    exact mul_pos (det_fderiv_smul_pos hd1 hd2 hd4) (h.det_pos u hu x hx'.1)

/-- A map of the ball that fixes the inner ball is a map of the shell, and joined both ways to its
normalised form. -/
theorem shellJoined_normalised_of_fixed {G H : ℝ → E₄ → E₄} (h : IsBallFamily G H) {r C ε : ℝ}
    (hd : IsNormalData H r C ε) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hfix : ∀ x : E₄, ‖x‖ ≤ 1 / 2 → G u₀ x = x) :
    IsShellMap (G u₀) ∧ ShellJoined (G u₀) (normalised G H (fun _ => 1 / C) r ε u₀) ∧
      ShellJoined (normalised G H (fun _ => 1 / C) r ε u₀) (G u₀) := by
  have hHfix : ∀ x : E₄, ‖x‖ ≤ 1 / 2 → H u₀ x = x := fun x hx => by
    have := (h.invOn u₀ hu₀).1 (mem_closedBall_zero_iff.2 (hx.trans (by norm_num)))
    rwa [hfix x hx] at this
  have hd' : IsNormalData (fun _ => H u₀) r C ε :=
    ⟨hd.r_pos, hd.r_le, hd.C_ge, hd.eps_pos, hd.eps_lt, fun _ _ => hd.small u₀ hu₀,
      fun _ _ => hd.far u₀ hu₀⟩
  have hC : 0 < 1 / C := by have := hd.C_ge; positivity
  have hC1 : 1 / C ≤ 1 := by rw [div_le_one (by linarith [hd.C_ge])]; exact hd.C_ge
  set k : ℝ → ℝ := fun u => 1 / C + (1 - 1 / C) * u with hkdef
  have hk0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < k u ∧ k u ≤ 1 := fun u hu =>
    ⟨add_pos_of_pos_of_nonneg hC (mul_nonneg (sub_nonneg.2 hC1) hu.1),
      by nlinarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hC1)]⟩
  have hF₁ := isShellFamily_normalised (h.const hu₀) hd' (k := k)
    (contDiff_const.add (contDiff_const.mul contDiff_id)) hk0 fun u hu x _ hxr => by
      rw [hHfix x (hxr.trans hd.r_le)]
      exact mul_le_of_le_one_left (norm_nonneg x) (hk0 u hu).2
  -- the moving inner radius
  set e : ℝ → ℝ := fun u => ε + (1 / 2 - ε) * u with hedef
  have heI : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Ioo (0 : ℝ) 1 ∧ e u ≤ 1 / 2 := fun u hu => by
    have h1 := mul_nonneg (sub_nonneg.2 hd.eps_lt.le) hu.1
    have h2 := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hd.eps_lt.le)
    have h3 := hd.eps_pos
    simp only [e, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  have he : ContDiff ℝ ∞ e := contDiff_const.add (contDiff_const.mul contDiff_id)
  obtain ⟨W, hW, hsW, hG, -⟩ := (h.const hu₀).exists_contDiffOn
  have hkey : ∀ a : ℝ, a ≤ 1 / 2 → ∀ x ∈ closedBall (0 : E₄) 1, ‖G u₀ x‖ ≤ a → G u₀ x = x :=
    fun a ha x hx hxa => by
      have h1 := hHfix (G u₀ x) (hxa.trans ha)
      rw [(h.invOn u₀ hu₀).1 hx] at h1
      exact h1.symm
  have hF₂ : IsShellFamily fun u =>
      affineStretch (e u) (1 / 2) ∘ G u₀ ∘ affineStretch (1 / 2) (e u) := by
    refine isShellFamily_affineConj (Γ := fun _ => G u₀) he he (fun u hu => (heI u hu).1)
      (fun u hu => (heI u hu).1) hW (fun u hu x hx => hsW ⟨hu, mem_closedBall_zero_iff.2 hx.2⟩) hG
      (fun u hu => ?_) (fun u _ x hx => h.norm_eq_one_iff u₀ hu₀ x (mem_closedBall_zero_iff.2 hx.2))
      (fun u hu x hx => ?_) fun u _ x hx => h.det_pos u₀ hu₀ x (mem_closedBall_zero_iff.2 hx.2)
    · refine InvOn.bijOn (f' := H u₀)
        ⟨fun x hx => (h.invOn u₀ hu₀).1 (mem_closedBall_zero_iff.2 hx.2),
          fun x hx => (h.invOn u₀ hu₀).2 (mem_closedBall_zero_iff.2 hx.2)⟩ (fun x hx => ?_)
        fun x hx => ?_
      · have hb := mem_closedBall_zero_iff.2 hx.2
        refine ⟨?_, mem_closedBall_zero_iff.1 ((h.mapsTo u₀ hu₀).1 hb)⟩
        by_contra hlt
        exact hlt ((hkey _ (heI u hu).2 x hb (not_le.1 hlt).le).symm ▸ hx.1)
      · have hb := mem_closedBall_zero_iff.2 hx.2
        refine ⟨?_, mem_closedBall_zero_iff.1 ((h.mapsTo u₀ hu₀).2 hb)⟩
        by_contra hlt
        have h1 := hfix _ ((not_le.1 hlt).le.trans (heI u hu).2)
        rw [(h.invOn u₀ hu₀).2 hb] at h1
        exact hlt (h1 ▸ hx.1)
    · refine ⟨fun h1 => ?_, fun h1 => by rw [hfix x (h1 ▸ (heI u hu).2), h1]⟩
      rw [← hkey _ (heI u hu).2 x (mem_closedBall_zero_iff.2 hx.2) h1.le]
      exact h1
  have hend : affineStretch (e 1) (1 / 2) ∘ G u₀ ∘ affineStretch (1 / 2) (e 1) = G u₀ := by
    funext x
    have : e 1 = 1 / 2 := by simp [e]
    simp only [comp_apply, this, affineStretch_self (show (1 / 2 : ℝ) ≠ 1 by norm_num)]
  have hmid : normalised (fun _ => G u₀) (fun _ => H u₀) k r ε 1 =
      affineStretch (e 0) (1 / 2) ∘ G u₀ ∘ affineStretch (1 / 2) (e 0) := by
    have hk1 : k 1 = 1 := by simp [k]
    have hφ : ∀ y : E₄, normalFactor (H u₀) 1 r y • y = y := fun y => by
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      rcases le_or_gt ‖y‖ r with hle | hgt
      · rw [normalFactor, hHfix y (hle.trans hd.r_le), one_mul, div_self (norm_ne_zero_iff.2 hy),
          mul_one, sub_add_cancel, one_smul]
      · rw [normalFactor, radialCut_of_le hd.r_pos hgt.le, sub_self, zero_mul, zero_add, one_smul]
    funext x
    simp only [normalised, comp_apply, hk1, hφ, one_mul, show e 0 = ε by simp [e]]
  have hstart : normalised (fun _ => G u₀) (fun _ => H u₀) k r ε 0 =
      normalised G H (fun _ => 1 / C) r ε u₀ := by
    funext x
    simp only [normalised, show k 0 = 1 / C by simp [k]]
  have hI : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hc : ContDiff ℝ ∞ fun u : ℝ => 1 - u := contDiff_const.sub contDiff_id
  refine ⟨hend ▸ hF₂.isShellMap 1 ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · refine ((hF₂.reparam hc hI).shellJoined (D := G u₀) ?_ fun x _ => ?_).trans
      ((hF₁.reparam hc hI).shellJoined (D := normalised (fun _ => G u₀) (fun _ => H u₀) k r ε 1)
        ?_ fun x _ => ?_)
    · intro x _
      simp only [sub_zero]
      exact congrFun hend x
    · simp only [sub_self]
      exact (congrFun hmid x).symm
    · intro x _
      simp only [sub_zero]
    · simp only [sub_self]
      exact congrFun hstart x
  · refine (hF₁.shellJoined (fun x _ => congrFun hstart x) fun x _ => congrFun hmid x).trans
      (hF₂.shellJoined (fun x _ => rfl) fun x _ => congrFun hend x)

/-- **The ends of a family of the ball that fix the inner ball are joined in the shell.** -/
theorem shellJoined_of_isBallFamily {G H : ℝ → E₄ → E₄} (h : IsBallFamily G H)
    (h0 : ∀ x : E₄, ‖x‖ ≤ 1 / 2 → G 0 x = x) (h1 : ∀ x : E₄, ‖x‖ ≤ 1 / 2 → G 1 x = x) :
    IsShellMap (G 1) ∧ ShellJoined (G 0) (G 1) := by
  obtain ⟨r, C, ε, hd⟩ := h.exists_isNormalData
  obtain ⟨-, hA, -⟩ := shellJoined_normalised_of_fixed h hd ⟨le_rfl, zero_le_one⟩ h0
  obtain ⟨hmap, -, hB⟩ := shellJoined_normalised_of_fixed h hd ⟨zero_le_one, le_rfl⟩ h1
  have hC : 0 < C := lt_of_lt_of_le one_pos hd.C_ge
  have hF := isShellFamily_normalised h hd (k := fun _ => 1 / C) contDiff_const
    (fun _ _ => ⟨by positivity, by rw [div_le_one hC]; exact hd.C_ge⟩) fun u hu x hx hxr => by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC, mul_comm]
      exact (hd.small u hu x hx hxr).1
  exact ⟨hmap, (hA.trans (hF.shellJoined (fun x _ => rfl) fun x _ => rfl)).trans hB⟩

end FloerLinks.Ball

end
