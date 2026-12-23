/-
A sheet is moved off two discs on the edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnedMove

/-!
# Sheets off discs on the edge

Discs on the edge off the sutures are contracted and moved to places that a given sheet misses, with
a given turn at one point of each, and then the sheet map is made constant near them without
changing the sheet.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isSheet_off_discs`
-/

noncomputable section

open Set Filter Function Metric Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {α β : N → ℂ}

/-- A map with values in the circle and with the germs of a sheet map where it is one is a sheet
map. -/
theorem isSheet_of_germ (hβ : P.IsSheet β) (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ α)
    (hn : ∀ x, 0 ≤ P.height x → ‖α x‖ = 1)
    (hg : ∀ x, 0 ≤ P.height x → α x = 1 → α =ᶠ[𝓝 x] β) : P.IsSheet α where
  contMDiff := hα
  norm_eq_one := hn
  regular x hx h := by
    have he := hg x hx h
    have h1 : (fun y => (α y).im) =ᶠ[𝓝 x] fun y => (β y).im := he.mono fun y hy => by simp only [hy]
    rw [h1.mfderiv_eq]
    exact hβ.regular x hx (he.eq_of_nhds ▸ h)
  transverse x hx h := by
    have he := hg x hx.ge h
    have h1 : (fun y => (P.height y, (α y).im)) =ᶠ[𝓝 x] fun y => (P.height y, (β y).im) :=
      he.mono fun y hy => by simp only [hy]
    rw [h1.mfderiv_eq]
    exact hβ.transverse x hx (he.eq_of_nhds ▸ h)
  transverse_sutures x hx hs h := by
    have he := hg x hx.ge h
    have h1 : (fun y => (P.height y, P.sign y, (α y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.sign y, (β y).im) := he.mono fun y hy => by simp only [hy]
    rw [h1.mfderiv_eq]
    exact hβ.transverse_sutures x hx hs (he.eq_of_nhds ▸ h)
  ne_one_of_filled x hx h := hβ.ne_one_of_filled x hx <| by
    rw [← (hg x (P.filled_subset hx).1.ge h).eq_of_nhds, h]

/-- A sheet is carried to a sheet by a diffeomorphism which keeps the height and moves only points
of a compact set off the sutures. -/
theorem isSheet_comp_diffeomorph [T2Space N] (hα : P.IsSheet α) (T : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hTh : ∀ x, P.height (T x) = P.height x) {L : Set N} (hL : IsCompact L)
    (hLs : ∀ x ∈ L, P.sign x ≠ 0) (hTL : ∀ x ∉ L, T x = x) : P.IsSheet (α ∘ T) := by
  have h := hα.comap T
  have hh : (P.comap T).height = P.height := funext hTh
  refine ⟨h.contMDiff, fun x hx => h.norm_eq_one x (hh ▸ hx), fun x hx => h.regular x (hh ▸ hx),
    fun x hx h1 => ?_, fun x hx hs h1 => ?_, fun x hx => ?_⟩
  · have h2 := h.transverse x (hh ▸ hx) h1
    rwa [hh] at h2
  · have hx' : x ∉ L := fun hxL => hLs x hxL hs
    have hev : ∀ᶠ y in 𝓝 x, T y = y :=
      eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hx') hTL
    have h2 := h.transverse_sutures x (hh ▸ hx) (show P.sign (T x) = 0 by rwa [hTL x hx']) h1
    have h3 : (fun y => ((P.comap T).height y, (P.comap T).sign y, ((α ∘ T) y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.sign y, ((α ∘ T) y).im) := hev.mono fun y hy => by
      simp only [hh, show (P.comap T).sign y = P.sign (T y) from rfl, hy]
    rwa [h3.mfderiv_eq] at h2
  · have hx' : x ∉ L := fun hxL => hLs x hxL (P.filled_subset hx).2
    show α (T x) ≠ 1
    rw [hTL x hx']
    exact hα.ne_one_of_filled x hx

/-- A map which on a compact set has no values in `[0, ∞)` is made constant near it, without
changing the level one, by turning its values. -/
theorem exists_eq_neg_one [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ β) {D U : Set N} (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hne : ∀ x ∈ D, -β x ∈ Complex.slitPlane) :
    ∃ (α : N → ℂ) (w : N → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ α ∧ Continuous w ∧
      (∀ x ∉ U, α x = β x) ∧ (∀ᶠ x in 𝓝ˢ D, α x = -1) ∧
      (∀ x, ‖β x‖ = 1 → α x = β x * Circle.exp (w x)) ∧
      (∀ x, ‖β x‖ = 1 → α x = 1 ∨ β x = 1 → α =ᶠ[𝓝 x] β) ∧ ∀ x, β x = -1 → w x = 0 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set V : Set N := {x | -β x ∈ Complex.slitPlane} ∩ U
  have hV : IsOpen V := (Complex.isOpen_slitPlane.preimage hβ.continuous.neg).inter hU
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hV.isClosed_compl hD.isClosed (disjoint_compl_left_iff_subset.2 fun x hx => ⟨hne x hx, hDU hx⟩)
  have hout : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, μ y = 0 := fun x hx =>
    hμ0.filter_mono (nhds_le_nhdsSet hx)
  let α : N → ℂ := fun x => β x * Complex.exp (-(μ x * Complex.log (-β x)))
  let w : N → ℝ := fun x => -(μ x * Complex.arg (-β x))
  have hαβ : ∀ x ∉ V, α =ᶠ[𝓝 x] β := fun x hx => (hout x hx).mono fun y hy => by
    simp [α, hy]
  have hα1 : ∀ x, ‖β x‖ = 1 → α x = β x * Circle.exp (w x) := fun x hx => by
    have h1 : Complex.log (-β x) = Complex.arg (-β x) * Complex.I := by
      rw [Complex.log, norm_neg, hx, Real.log_one, Complex.ofReal_zero, zero_add]
    simp only [α, w, h1, Circle.coe_exp]
    push_cast
    ring_nf
  refine ⟨α, w, fun x => ?_, continuous_iff_continuousAt.2 fun x => ?_, fun x hx =>
    (hαβ x fun h => hx h.2).eq_of_nhds, ?_, hα1, fun x hx h => hαβ x fun hxV => ?_,
    fun x hx => by simp only [w, hx, neg_neg, Complex.arg_one, mul_zero, neg_zero]⟩
  · by_cases hx : x ∈ V
    · have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => Complex.log (-p.2)) (μ x, β x) :=
        ((Complex.contDiffAt_log (n := ∞) hx.1).restrict_scalars ℝ).comp (μ x, β x)
          contDiffAt_snd.neg
      have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => p.2 * Complex.exp (-(p.1 * Complex.log (-p.2))))
          (μ x, β x) := contDiffAt_snd.mul ((((Complex.ofRealCLM.contDiff.contDiffAt.comp _
            contDiffAt_fst).mul h1).neg).cexp)
      exact h2.contMDiffAt.comp x ((μ.contMDiff x).prodMk_space (hβ x))
    · exact (hβ x).congr_of_eventuallyEq (hαβ x hx)
  · by_cases hx : x ∈ V
    · exact (μ.contMDiff.continuous.continuousAt.mul
        ((Complex.continuousAt_arg hx.1).comp (f := fun y => -β y)
          hβ.continuous.neg.continuousAt)).neg
    · exact (continuousAt_const (y := (0 : ℝ))).congr ((hout x hx).mono fun y hy => by simp [w, hy])
  · filter_upwards [hμ1, hV.mem_nhdsSet.2 fun x hx => ⟨hne x hx, hDU hx⟩] with x hx hxV
    have h0 : β x ≠ 0 := fun h => Complex.slitPlane_ne_zero hxV.1 (by rw [h, neg_zero])
    simp only [α, hx, Complex.ofReal_one, one_mul, Complex.exp_neg,
      Complex.exp_log (neg_ne_zero.2 h0)]
    field_simp
  · rcases h with h | h
    · obtain ⟨ha, -⟩ := Complex.mem_slitPlane_iff_arg.1 hxV.1
      set a := Complex.arg (-β x)
      have ha' : |a| < Real.pi := abs_lt.2 ⟨Complex.neg_pi_lt_arg _,
        lt_of_le_of_ne (Complex.arg_le_pi _) ha⟩
      have h1 : |a + w x| < Real.pi := by
        refine lt_of_le_of_lt ?_ ha'
        rw [show a + w x = (1 - μ x) * a by simp only [w]; ring, abs_mul,
          abs_of_nonneg (sub_nonneg.2 (hμ x).2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hμ x).1])
      have h2 : (Circle.exp (a + w x) : ℂ) = -1 := by
        have h3 : -β x = Circle.exp a := by
          have h4 := Complex.norm_mul_exp_arg_mul_I (-β x)
          rw [norm_neg, hx, Complex.ofReal_one, one_mul] at h4
          rw [Circle.coe_exp, h4]
        rw [Circle.exp_add, Circle.coe_mul, ← h3, neg_mul, ← hα1 x hx, h]
      have h3 := Circle.arg_exp (abs_lt.1 h1).1 (abs_lt.1 h1).2.le
      rw [h2, Complex.arg_neg_one] at h3
      exact absurd (abs_lt.1 h1).2 (not_lt.2 h3.le)
    · have h1 : (-1 : ℂ) ∈ Complex.slitPlane := h ▸ hxV.1
      rw [Complex.mem_slitPlane_iff] at h1
      norm_num at h1

/-- A map is straight if it agrees near the sutures with one that is. -/
theorem exists_isStraight_of_eq {δ s : ℝ} (h : P.IsStraight β δ) (hs : 0 < s)
    (he : ∀ x ∈ P.edge, |P.sign x| < s → α x = β x) : ∃ δ', P.IsStraight α δ' := by
  obtain ⟨hδ, hδ1, U, e, hU, hsU, heU, hb, h⟩ := h
  have hsub : Icc (-min δ (s / 2)) (min δ (s / 2)) ⊆ Icc (-δ) δ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hm : ∀ x ∈ P.sutures, ∀ t ∈ Icc (-min δ (s / 2)) (min δ (s / 2)),
      e (x, t) ∈ P.edge ∧ |P.sign (e (x, t))| ≤ min δ (s / 2) := fun x hx t ht =>
    ⟨(hb.mapsTo ⟨hx, hsub ht⟩).1, by rw [(h x hx t (hsub ht)).1]; exact abs_le.2 ht⟩
  have hlt : min δ (s / 2) < s := (min_le_right _ _).trans_lt (half_lt_self hs)
  refine ⟨min δ (s / 2), lt_min hδ (half_pos hs), (min_le_left _ _).trans hδ1, U, e, hU, hsU, heU,
    ⟨fun p hp => hm p.1 hp.1 p.2 hp.2, hb.injOn.mono (prod_mono_right hsub), fun x hx => ?_⟩,
    fun x hx t ht => ⟨(h x hx t (hsub ht)).1, ?_⟩⟩
  · obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hb.surjOn ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
    refine ⟨(y, t), ⟨hy, ?_⟩, rfl⟩
    have h1 := hx.2
    rw [(h y hy t ht).1] at h1
    exact abs_le.1 h1
  · rw [he _ (hm x hx t ht).1 ((hm x hx t ht).2.trans_lt hlt), (h x hx t (hsub ht)).2,
      he x hx.1 (by rw [hx.2, abs_zero]; exact hs)]

/-- A disc on the edge is moved off the level one of a map to the circle, with a given turn at one
of its points. -/
theorem exists_isTurnedMove_disc [IsManifold (𝓡 3) ∞ N] [T2Space N] {G : Set N} (hα : Continuous α)
    (hα1 : ∀ x ∈ P.side, ‖α x‖ = 1) (hG : IsOpen G) (hc : IsPreconnected (P.edge ∩ G))
    (hn : ¬ ∃ θ : N → ℝ, ContinuousOn θ (P.edge ∩ G) ∧
      ∀ x ∈ P.edge ∩ G, (Circle.exp (θ x) : ℂ) = α x) {f : ℂ → N}
    (hfc : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (hf : MapsTo f (closedBall 0 1) (P.edge ∩ G)) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) {r : ℝ}
    (hr : α (f u) * Circle.exp r = -1) :
    ∃ T w, IsTurnedMove P α G T w ∧ w (f u) = r ∧ ∀ z ∈ closedBall (0 : ℂ) 1, α (T (f z)) ≠ 1 := by
  obtain ⟨T, w, hT, hw⟩ := exists_isTurnedMove_apply_eq hα hα1 hG hc hn (hf hu) r
  obtain ⟨S, L, hL, hLG, hSh, hSL, hSu, hS⟩ := exists_linkMotion_edgeDisc (P := P)
    (O := {x | α (T x) ≠ 1}) hfc hfi (fun z hz => (hf hz).1) hG (fun z hz => (hf hz).2)
    (isOpen_ne_fun (hα.comp T.continuous) continuous_const) hu (by
      rw [mem_ofPred_eq, hT.turn _ (hf hu).1.ge, hw, hr]
      norm_num)
  obtain ⟨T', w', hT', hTS, hw'⟩ := exists_isTurnedMove_linkMotion hα hα1 S hSh hL hLG hSL
  refine ⟨_, _, hT'.trans hT, ?_, fun z hz => ?_⟩
  · rw [hw' _ hSu, hTS, hSu, hw, zero_add]
  · show α (T (T' (f z))) ≠ 1
    rw [hTS]
    exact hS z hz

/-- A moved sheet map is made constant near a compact part of the edge which is off the sutures and
off the moved sheet. -/
theorem exists_isSheet_of_isTurnedMove [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (hα : P.IsSheet α) {δ : ℝ} (hδ : P.IsStraight α δ) {T : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {w : N → ℝ}
    (hT : IsTurnedMove P α {x | P.sign x ≠ 0} T w) {D : Set N} (hD : IsCompact D)
    (hDα : ∀ x ∈ D, P.height x = 0 ∧ P.sign x ≠ 0 ∧ α (T x) ≠ 1) :
    ∃ (β : N → ℂ) (w' : N → ℝ), P.IsSheet β ∧ (∃ δ', P.IsStraight β δ') ∧ EqOn β α P.sutures ∧
      (∀ᶠ x in 𝓝ˢ D, β x = -1) ∧ (∀ x ∈ P.side, β x = 1 ↔ α (T x) = 1) ∧ ContinuousOn w' P.side ∧
      (∀ x ∈ P.side, β x = α x * Circle.exp (w' x)) ∧ ∀ x, α (T x) = -1 → w' x = w x := by
  have hcs := P.contMDiff_sign.continuous
  obtain ⟨L, hL, hLs, hTL⟩ := hT.exists_isCompact
  have hαT := isSheet_comp_diffeomorph hα T hT.height hL hLs fun x hx => (hTL x hx).1
  obtain ⟨s, hs, hsL⟩ := (hL.union hD).exists_forall_le' (f := fun x => |P.sign x|) (a := 0)
    hcs.abs.continuousOn fun x hx => abs_pos.2 (hx.elim (fun h => hLs h) fun h => (hDα x h).2.1)
  obtain ⟨β, v, hβ, hv, hβU, hβD, hβv, hβ1, hv0⟩ := exists_eq_neg_one hαT.contMDiff hD
    (U := {x | s / 2 < |P.sign x|}) (isOpen_lt continuous_const hcs.abs)
    (fun x hx => (half_lt_self hs).trans_le (hsL x (.inr hx))) fun x hx => by
      have h1 := hαT.norm_eq_one x (hDα x hx).1.ge
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => (hDα x hx).2.2 ?_, fun h => ?_⟩
      · have h4 := Complex.norm_mul_exp_arg_mul_I (-(α ∘ T) x)
        rw [norm_neg, h1, h, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I] at h4
        exact (neg_inj.1 h4).symm
      · rw [neg_eq_zero.1 h, norm_zero] at h1
        exact zero_ne_one h1
  have hnear : ∀ x, |P.sign x| < s / 2 → β x = α x := fun x hx => by
    rw [hβU x hx.not_gt, comp_apply,
      (hTL x fun h => (hx.trans (half_lt_self hs)).not_ge (hsL x (.inl h))).1]
  refine ⟨β, fun x => w x + v x, isSheet_of_germ hαT hβ (fun x hx => by
      rw [hβv x (hαT.norm_eq_one x hx), norm_mul, hαT.norm_eq_one x hx, Circle.norm_coe, one_mul])
      fun x hx h => hβ1 x (hαT.norm_eq_one x hx) (.inl h),
    exists_isStraight_of_eq hδ (half_pos hs) fun x _ => hnear x,
    fun x hx => hnear x (by rw [hx.2, abs_zero]; exact half_pos hs), hβD,
    fun x hx => ⟨fun h => (hβ1 x (hαT.norm_eq_one x hx) (.inl h)).eq_of_nhds.symm.trans h,
      fun h => (hβ1 x (hαT.norm_eq_one x hx) (.inr h)).eq_of_nhds.trans h⟩,
    hT.continuousOn.add hv.continuousOn, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hβv x (hαT.norm_eq_one x hx), comp_apply, hT.turn x hx, Circle.exp_add, Circle.coe_mul,
      mul_assoc]
  · show w x + v x = w x
    rw [hv0 x hx, add_zero]

/-- **A sheet off two discs.**  Two discs are given on the edge, on either side of the sutures, and
a straight sheet map without lift on the connected parts of the edge there.  It is moved by a
diffeomorphism which keeps the height and the signs, and turned by a function with given values at
one point of each disc, so that it becomes constant near the discs; it is not changed on the
sutures. -/
theorem exists_isSheet_off_discs [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (hα : P.IsSheet α) {δ : ℝ} (hδ : P.IsStraight α δ)
    (hpc : IsPreconnected (P.edge ∩ {x | 0 < P.sign x}))
    (hpn : ¬ ∃ θ : N → ℝ, ContinuousOn θ (P.edge ∩ {x | 0 < P.sign x}) ∧
      ∀ x ∈ P.edge ∩ {x | 0 < P.sign x}, (Circle.exp (θ x) : ℂ) = α x)
    (hmc : IsPreconnected (P.edge ∩ {x | P.sign x < 0}))
    (hmn : ¬ ∃ θ : N → ℝ, ContinuousOn θ (P.edge ∩ {x | P.sign x < 0}) ∧
      ∀ x ∈ P.edge ∩ {x | P.sign x < 0}, (Circle.exp (θ x) : ℂ) = α x) {f g : ℂ → N}
    (hfc : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (hf : MapsTo f (closedBall 0 1) (P.edge ∩ {x | 0 < P.sign x}))
    (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hg : MapsTo g (closedBall 0 1) (P.edge ∩ {x | P.sign x < 0})) {u v : ℂ}
    (hu : u ∈ closedBall (0 : ℂ) 1) (hv : v ∈ closedBall (0 : ℂ) 1) {r s : ℝ}
    (hr : α (f u) * Circle.exp r = -1) (hs : α (g v) * Circle.exp s = -1) :
    ∃ (β : N → ℂ) (T : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (w : N → ℝ), P.IsSheet β ∧ (∃ δ', P.IsStraight β δ') ∧
      EqOn β α P.sutures ∧
      (∀ᶠ x in 𝓝ˢ (f '' closedBall 0 1 ∪ g '' closedBall 0 1), β x = -1) ∧
      (∀ x, P.height (T x) = P.height x) ∧
      (∀ x, SignType.sign (P.sign (T x)) = SignType.sign (P.sign x)) ∧
      (∀ x ∈ P.sutures, T x = x) ∧ (∀ x ∈ P.side, β x = 1 ↔ α (T x) = 1) ∧
      ContinuousOn w P.side ∧ (∀ x ∈ P.side, β x = α x * Circle.exp (w x)) ∧
      w (f u) = r ∧ w (g v) = s := by
  have hcs := P.contMDiff_sign.continuous
  obtain ⟨T₁, w₁, hT₁, hw₁, hne₁⟩ := exists_isTurnedMove_disc hα.contMDiff.continuous
    hα.norm_eq_one (isOpen_lt continuous_const hcs) hpc hpn hfc hfi hf hu hr
  obtain ⟨T₂, w₂, hT₂, hw₂, hne₂⟩ := exists_isTurnedMove_disc hα.contMDiff.continuous
    hα.norm_eq_one (isOpen_lt hcs continuous_const) hmc hmn hgc hgi hg hv hs
  have h1 : ∀ x, 0 < P.sign x → 0 < P.sign (T₁ x) ∧ T₂ (T₁ x) = T₁ x ∧ w₂ (T₁ x) = 0 :=
    fun x hx => ⟨hT₁.mem_of_mem hx, hT₂.eq_of_notMem (show 0 < P.sign (T₁ x) from
      hT₁.mem_of_mem hx).not_gt⟩
  have h2 : ∀ x, P.sign x ≤ 0 → T₁ x = x ∧ w₁ x = 0 := fun x hx => hT₁.eq_of_notMem hx.not_gt
  have hT := (hT₁.mono (G' := {x | P.sign x ≠ 0}) fun x hx => ne_of_gt hx).trans
    (hT₂.mono fun x hx => ne_of_lt hx)
  have hwf : w₁ (f u) + w₂ (T₁ (f u)) = r := by rw [hw₁, (h1 _ (hf hu).2).2.2, add_zero]
  have hwg : w₁ (g v) + w₂ (T₁ (g v)) = s := by
    rw [(h2 _ (hg hv).2.le).1, (h2 _ (hg hv).2.le).2, hw₂, zero_add]
  obtain ⟨β, w, hβ, hδ', hβs, hβD, hβ1, hw, hβw, hw0⟩ := exists_isSheet_of_isTurnedMove hα hδ hT
    (((isCompact_closedBall 0 1).image_of_continuousOn hfc).union
      ((isCompact_closedBall 0 1).image_of_continuousOn hgc)) (by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨(hf hz).1, ne_of_gt (hf hz).2, ?_⟩
      show α (T₂ (T₁ (f z))) ≠ 1
      rw [(h1 _ (hf hz).2).2.1]
      exact hne₁ z hz
    · refine ⟨(hg hz).1, ne_of_lt (hg hz).2, ?_⟩
      show α (T₂ (T₁ (g z))) ≠ 1
      rw [(h2 _ (hg hz).2.le).1]
      exact hne₂ z hz)
  refine ⟨β, T₁.trans T₂, w, hβ, hδ', hβs, hβD, hT.height, fun x => ?_,
    fun x hx => (hT.eq_of_notMem (not_not.2 hx.2)).1, hβ1, hw, hβw,
    (hw0 _ ((hT.turn _ (hf hu).1.ge).trans (by rw [hwf, hr]))).trans hwf,
    (hw0 _ ((hT.turn _ (hg hv).1.ge).trans (by rw [hwg, hs]))).trans hwg⟩
  show SignType.sign (P.sign (T₂ (T₁ x))) = _
  rcases lt_or_ge 0 (P.sign x) with hx | hx
  · rw [(h1 x hx).2.1, sign_pos hx, sign_pos (h1 x hx).1]
  · rw [(h2 x hx).1]
    rcases hx.lt_or_eq with hx | hx
    · rw [sign_neg hx, sign_neg (hT₂.mem_of_mem hx)]
    · rw [(hT₂.eq_of_notMem hx.not_lt).1]

end FurtherTheorems.ZeroSurgery
