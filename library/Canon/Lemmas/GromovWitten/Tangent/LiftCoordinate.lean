/-
Coordinates at a mark from the lifts of stable curves to a chart.
-/
import Canon.Lemmas.GromovWitten.Tangent.ChartLift

/-!
# Coordinates at a mark from a chart

A lift of a stable curve to a chart of curves gives a coordinate at a mark, with values in the
tangent line and the identity as derivative.  The sum over all lifts is respected by isomorphisms of
curves.  It is continuous for converging curves with a converging point near the mark, and when the
points tend to the mark its ratio to one coordinate tends to the number of the lifts.

## Main definitions

* `GromovWitten.liftCoordinate`: the sum of the coordinates.

## Main results

* `GromovWitten.markDeriv_liftCoordinate`: isomorphisms respect it.
* `GromovWitten.TendsToLift.tendsto_liftCoordinate`: it is continuous.
* `GromovWitten.TendsToLift.tendsto_liftCoordinate_div`: the ratio.
* `GromovWitten.hasDerivAt_liftCoordinate`: the derivative at the mark.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- A sequence converges when each of its subsequences has a converging subsequence. -/
theorem tendsto_of_strictMono {α : Type*} {x : ℕ → α} {l : Filter α}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k => x (φ (ψ k))) atTop l) : Tendsto x atTop l :=
  tendsto_of_subseq_tendsto fun ns hns => by
    obtain ⟨φ, hφ, hnφ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨ψ, -, hψ'⟩ := h _ hnφ
    exact ⟨fun k => φ (ψ k), hψ'⟩

/-- Converging holomorphic functions with a zero at the origin have converging quotients. -/
theorem tendsto_div_of_tendstoUniformlyOn {f : ℕ → ℂ → ℂ} {f₀ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : TendstoUniformlyOn f f₀ atTop (closedBall 0 r))
    (hd : ∀ᶠ k in atTop, DifferentiableOn ℂ (f k) (ball 0 r)) (h0 : ∀ᶠ k in atTop, f k 0 = 0)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 0)) (hz0 : ∀ᶠ k in atTop, z k ≠ 0) :
    Tendsto (fun k => f k (z k) / z k) atTop (𝓝 (deriv f₀ 0)) := by
  have hl := (hu.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hd₀ : DifferentiableOn ℂ f₀ (ball 0 r) := hl.differentiableOn hd isOpen_ball
  have hc : ContinuousAt (deriv f₀) 0 := ((hd₀.deriv isOpen_ball).continuousOn.continuousAt
    (ball_mem_nhds _ hr))
  have hl' := hl.deriv hd isOpen_ball
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨t, ht, hev⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hl' (ε / 4) (by positivity) 0
    (mem_ball_self hr)
  rw [isOpen_ball.nhdsWithin_eq (mem_ball_self hr)] at ht
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem ht (ball_mem_nhds _ hr))
    (hc.preimage_mem_nhds (ball_mem_nhds _ (show 0 < ε / 4 by positivity))))
  filter_upwards [hev, hd, h0, hz.eventually (ball_mem_nhds _ hδ), hz0] with k h₁ h₂ h₃ h₄ h₅
  have hdiff : ∀ w ∈ ball (0 : ℂ) δ, DifferentiableAt ℂ (f k) w := fun w hw =>
    (h₂ w (hδt hw).1.2).differentiableAt (isOpen_ball.mem_nhds (hδt hw).1.2)
  have key := (convex_ball (0 : ℂ) δ).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun w => f k w - deriv f₀ 0 * w) (C := ε / 2) (x := 0) (y := z k)
    (fun w hw => (hdiff w hw).sub (by fun_prop)) (fun w hw => ?_) (mem_ball_self hδ) h₄
  · rw [h₃, mul_zero, sub_zero, sub_zero, sub_zero] at key
    have hzk := norm_pos_iff.2 h₅
    rw [dist_eq_norm, ← mul_div_cancel_right₀ (deriv f₀ 0) h₅, ← sub_div, norm_div,
      div_lt_iff₀ hzk]
    exact key.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hzk)
  · rw [deriv_fun_sub (hdiff w hw) (by fun_prop), deriv_const_mul _ differentiableAt_id,
      deriv_id'', mul_one, ← dist_eq_norm]
    have h6 := h₁ w (hδt hw).1.1
    have h7 := (hδt hw).2
    rw [mem_preimage, mem_ball] at h7
    rw [dist_comm, comp_apply] at h6
    linarith [dist_triangle (deriv (f k) w) (deriv f₀ w) (deriv f₀ 0)]

variable {g n d d' : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {K : CurveChart c}
  {c' : OrbifoldChart d' (StableNodalCurve.Moduli g n)} {X : CurveChart c'}
  {C C' : StableNodalCurve g n} {i : Fin n}

namespace ChartLift

/-- The frame of the tangent line at the mark `i` given by a lift. -/
def frame (i : Fin n) (p : ChartLift K C) : ℂ ≃ₗ[ℂ] ℂ :=
  markDeriv i p.iso ≪≫ₗ markFrame K.discs K.normalises i (K.param p.point)

/-- The coordinate at the mark `i` given by a lift. -/
def coord (i : Fin n) (p : ChartLift K C) (y : C.carrier) : ℂ :=
  familyCoord K.discs K.normalises i (K.param p.point) (p.iso.toEquiv y)

/-- The change of frames is the derivative of the change of coordinates. -/
theorem frame_symm_frame (p : ChartLift K C) (r : ChartLift X C) (v : ℂ) :
    r.frame i ((p.frame i).symm v) = deriv (familyMap i (K.param p.point) (X.param r.point)
      (biholTrans (biholSymm p.iso) r.iso).toEquiv) 0 * v := by
  rw [← markFrame_markDeriv i (p.isNodalIso.symm.trans r.isNodalIso)]
  refine congrArg (markFrame _ _ _ _) ?_
  have h1 := (tangentBundle i).map_trans _ _ p.isNodalIso.symm r.isNodalIso
    ((markFrame K.discs K.normalises i (K.param p.point)).symm v)
  refine Eq.trans ?_ h1.symm
  refine congrArg (markDeriv i r.iso) ?_
  have h2 := (tangentBundle i).map_symm_map p.isNodalIso ((p.frame i).symm v)
  refine h2.symm.trans (congrArg (markDeriv i (biholSymm p.iso)) ?_)
  exact (markDeriv i p.iso).apply_symm_apply _

/-- Lifts to one point with the same map are equal. -/
theorem eq_mk (p : ChartLift K C) {e : Biholomorph C.carrier (K.curve p.point).carrier}
    (he : IsNodalIso C (K.curve p.point) e) (h : e.toEquiv = p.iso.toEquiv) :
    ⟨p.point, p.mem_source, e, he⟩ = p := by
  obtain rfl := biholomorph_toEquiv_injective h
  rfl

/-- Lifts of isomorphic curves. -/
def congr {e : Biholomorph C.carrier C'.carrier} (he : IsNodalIso C C' e) :
    ChartLift K C ≃ ChartLift K C' where
  toFun p := ⟨p.point, p.mem_source, biholTrans (biholSymm e) p.iso, he.symm.trans p.isNodalIso⟩
  invFun p := ⟨p.point, p.mem_source, biholTrans e p.iso, he.trans p.isNodalIso⟩
  left_inv p := p.eq_mk _ (Equiv.ext fun x => by simp [biholTrans, biholSymm])
  right_inv p := p.eq_mk _ (Equiv.ext fun x => by simp [biholTrans, biholSymm])

end ChartLift

/-- The sum over the lifts to a chart of their coordinates at the mark `i`, as tangent vectors. -/
def liftCoordinate (K : CurveChart c) (i : Fin n) (C : StableNodalCurve g n) (y : C.carrier) : ℂ :=
  ∑ᶠ p : ChartLift K C, (p.frame i).symm (p.coord i y)

/-- **Isomorphisms respect the sum of the coordinates.** -/
theorem markDeriv_liftCoordinate {e : Biholomorph C.carrier C'.carrier} (he : IsNodalIso C C' e)
    (y : C.carrier) :
    markDeriv i e (liftCoordinate K i C y) = liftCoordinate K i C' (e.toEquiv y) := by
  have := Fintype.ofFinite (ChartLift K C)
  have := Fintype.ofFinite (ChartLift K C')
  rw [liftCoordinate, liftCoordinate, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Fintype.sum_equiv (ChartLift.congr he) _ _ fun p => ?_
  have h1 : (ChartLift.congr he p).coord i (e.toEquiv y) = p.coord i y :=
    congrArg (fun x => familyCoord K.discs K.normalises i (K.param p.point) (p.iso.toEquiv x))
      (e.toEquiv.symm_apply_apply y)
  rw [h1, LinearEquiv.eq_symm_apply]
  have h2 := (tangentBundle i).map_trans _ _ he (he.symm.trans p.isNodalIso)
    ((p.frame i).symm (p.coord i y))
  refine (congrArg (markFrame K.discs K.normalises i (K.param p.point)) h2.symm).trans ?_
  have h3 : biholTrans e (biholTrans (biholSymm e) p.iso) = p.iso :=
    biholomorph_toEquiv_injective (Equiv.ext fun x => by simp [biholTrans, biholSymm])
  refine Eq.trans ?_ ((p.frame i).apply_symm_apply (p.coord i y))
  change markFrame K.discs K.normalises i _ (markDeriv i (biholTrans e _) _) = _
  rw [h3]
  rfl

/-! ### Convergence -/

variable {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
  {y : ∀ k, (D k).carrier} {x : C.carrier} {p : ∀ k, ChartLift K (D k)} {q : ChartLift K C}
  {H : ∀ k, (K.curve q.point).carrier → (K.curve (p k).point).carrier}
  {r : ∀ k, ChartLift X (D k)} {s : ChartLift X C}
  {H' : ∀ k, (X.curve s.point).carrier → (X.curve (r k).point).carrier}

/-- The point `x` of the curve is in the disc round the mark `i` of a lift. -/
def ChartLift.InDisc (i : Fin n) (q : ChartLift K C) (x : C.carrier) : Prop :=
  q.iso.toEquiv x ∈ familyPatch K.discs K.normalises i (K.param q.point) '' ball 0 (1 / 8)

/-- The point of the disc with the coordinate of `x` is `x`. -/
theorem ChartLift.InDisc.familyPatch_coord (hx : q.InDisc i x) : ‖q.coord i x‖ < 1 / 8 ∧
    familyPatch K.discs K.normalises i (K.param q.point) (q.coord i x) = q.iso.toEquiv x := by
  obtain ⟨z, hz, hzx⟩ := hx
  rw [mem_ball_zero_iff] at hz
  rw [coord, ← hzx, familyCoord_familyPatch (hz.trans (by norm_num))]
  exact ⟨hz, rfl⟩

/-- The mark is in its disc. -/
theorem ChartLift.inDisc_mark (q : ChartLift K C) : q.InDisc i (C.mark i) :=
  ⟨0, mem_ball_self (by norm_num), by rw [familyPatch_zero, q.isNodalIso.2]⟩

/-- The coordinate of the mark is zero. -/
theorem ChartLift.coord_mark (q : ChartLift K C) : q.coord i (C.mark i) = 0 := by
  rw [coord, ← q.isNodalIso.2, ← familyPatch_zero, familyCoord_familyPatch (by simp)]

/-- Converging lifts compose to converging isomorphisms. -/
theorem TendsToLift.trans (hp : TendsToLift h p q H) (hr : TendsToLift h r s H') :
    TendsToIsoBy H H' (fun k => ⇑(biholTrans (biholSymm (p k).iso) (r k).iso).toEquiv)
      ⇑(biholTrans (biholSymm q.iso) s.iso).toEquiv :=
  hp.symm.trans q.isNodalIso.symm hr.tendsToIsoBy

/-- Changes of frames converge. -/
theorem TendsToLift.tendsto_deriv (hp : TendsToLift h p q H) (hr : TendsToLift h r s H') :
    Tendsto (fun k => deriv (familyMap i (K.param (p k).point) (X.param (r k).point)
      (biholTrans (biholSymm (p k).iso) (r k).iso).toEquiv) 0) atTop
      (𝓝 (deriv (familyMap i (K.param q.point) (X.param s.point)
        (biholTrans (biholSymm q.iso) s.iso).toEquiv) 0)) :=
  (hp.trans hr).tendsto_deriv_familyMap hp.isModelLimit hr.isModelLimit
    (fun k => (p k).isNodalIso.symm.trans (r k).isNodalIso) (q.isNodalIso.symm.trans s.isNodalIso) i

/-- **Coordinates of converging points converge.** -/
theorem TendsToLift.tendsto_coord (hp : TendsToLift h p q H) (hD : IsNearLimit C D h)
    (hy : TendsToPoint i h y x) (hx : q.InDisc i x) :
    (∀ᶠ k in atTop, (p k).InDisc i (y k)) ∧
      Tendsto (fun k => (p k).coord i (y k)) atTop (𝓝 (q.coord i x)) := by
  have key : ∀ V ∈ 𝓝 (q.coord i x), ∀ᶠ k in atTop, (p k).iso.toEquiv (y k) ∈
      familyPatch K.discs K.normalises i (K.param (p k).point) '' V := fun V hV =>
    hy.eventually_mem hD hp.isModelLimit (fun k => (p k).isNodalIso) q.isNodalIso hp.tendsToIsoBy
      hx.familyPatch_coord.1 hx.familyPatch_coord.2 hV
  have hb := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx.familyPatch_coord.1)
  refine ⟨key _ hb, fun V hV => (key _ (inter_mem hV hb)).mono fun k hk => ?_⟩
  obtain ⟨z, hz, hzy⟩ := hk
  have := familyCoord_familyPatch (F := K.discs) (hN := K.normalises) (i := i)
    (a := K.param (p k).point) ((mem_ball_zero_iff.1 hz.2).trans (by norm_num))
  rw [hzy] at this
  rw [show (fun k => (p k).coord i (y k)) k = z from this]
  exact hz.1

/-- The coordinates at a mark given by two lifts. -/
theorem ChartLift.familyMap_coord (hx : q.InDisc i x) (s : ChartLift X C) :
    familyMap i (K.param q.point) (X.param s.point) (biholTrans (biholSymm q.iso) s.iso).toEquiv
      (q.coord i x) = s.coord i x := by
  rw [familyMap, hx.familyPatch_coord.2]
  exact congrArg (fun x => familyCoord X.discs X.normalises i (X.param s.point) (s.iso.toEquiv x))
    (q.iso.toEquiv.symm_apply_apply x)

/-- **Coordinates at a mark agree to first order**, also for converging curves. -/
theorem TendsToLift.tendsto_div (hp : TendsToLift h p q H) (hr : TendsToLift h r s H')
    (hD : IsNearLimit C D h) (hy : TendsToMark i h y) (hne : ∀ k, y k ≠ (D k).mark i) :
    Tendsto (fun k => (r k).frame i (((p k).frame i).symm ((p k).coord i (y k))) /
      (r k).coord i (y k)) atTop (𝓝 1) := by
  obtain ⟨hdisc, hz⟩ := hp.tendsto_coord hD (.inr ⟨rfl, hy⟩) q.inDisc_mark
  rw [q.coord_mark] at hz
  have hz0 : ∀ᶠ k in atTop, (p k).coord i (y k) ≠ 0 := hdisc.mono fun k hk h0 => hne k <|
    (p k).iso.toEquiv.injective <| by
      rw [← hk.familyPatch_coord.2, h0, familyPatch_zero, (p k).isNodalIso.2]
  obtain ⟨ρ, hρ, hρ1, hev, -, hu⟩ := (hp.trans hr).exists_tendstoUniformlyOn_familyMap
    hp.isModelLimit hr.isModelLimit (fun k => (p k).isNodalIso.symm.trans (r k).isNodalIso)
    (q.isNodalIso.symm.trans s.isNodalIso) (i := i)
  have hdiv := tendsto_div_of_tendstoUniformlyOn hρ hu (hev.mono fun k hk z hz => by
    obtain ⟨v, hv, hvz⟩ := hk z (mem_ball_zero_iff.1 hz).le
    exact (differentiableAt_familyMap ((mem_ball_zero_iff.1 hz).trans hρ1)
      ((biholTrans (biholSymm (p k).iso) (r k).iso).mdifferentiable_toFun _)
      (mem_ball_zero_iff.1 hv) hvz.symm).differentiableWithinAt)
    (.of_forall fun k => familyMap_eq (by simp) (by
      rw [familyPatch_zero, familyPatch_zero, ((p k).isNodalIso.symm.trans (r k).isNodalIso).2]))
    hz hz0
  have hd0 : deriv (familyMap i (K.param q.point) (X.param s.point)
      (biholTrans (biholSymm q.iso) s.iso).toEquiv) 0 ≠ 0 := fun h0 => by
    have := ChartLift.frame_symm_frame (i := i) q s 1
    rw [h0, zero_mul, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at this
    exact one_ne_zero this
  have := (hp.tendsto_deriv hr (i := i)).div hdiv hd0
  rw [div_self hd0] at this
  refine this.congr' ((hdisc.and hz0).mono fun k hk => ?_)
  rw [Pi.div_apply, ChartLift.familyMap_coord hk.1, div_div_eq_mul_div]
  exact congrArg (· / _) (ChartLift.frame_symm_frame _ _ _).symm

/-- A property that converging lifts of converging curves have holds in the end for all lifts. -/
theorem eventually_forall_chartLift (hD : IsNearLimit C D h) (hK : Nonempty (ChartLift K C))
    {P : ∀ k, ChartLift K (D k) → Prop} (hP : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ (p : ∀ k, ChartLift K (D (φ k))) (q : ChartLift K C) (H : _),
        TendsToLift (fun k => h (φ k)) p q H → ∃ k, P (φ k) (p k)) :
    ∀ᶠ k in atTop, ∀ p, P k p := by
  by_contra hn
  obtain ⟨φ, hφ, hφn⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  obtain ⟨ψ, hψ, p, q, H, hp⟩ := exists_tendsToLift (hD.comp hφ) hK.some
  have hev : ∀ γ : c.G, ∀ᶠ k in atTop, P (φ (ψ k)) ((p k).translate γ) := fun γ => by
    by_contra hn'
    obtain ⟨χ, hχ, hχn⟩ := extraction_of_frequently_atTop (not_eventually.1 hn')
    obtain ⟨χ', hχ', H', hp'⟩ := (hp.comp hχ).exists_translate (((hD.comp hφ).comp hψ).comp hχ) γ
    obtain ⟨k, hk⟩ := hP _ (hφ.comp (hψ.comp (hχ.comp hχ'))) _ _ _ hp'
    exact hχn _ hk
  obtain ⟨k, hk⟩ := (eventually_all.2 hev).exists
  exact hφn _ fun p' => by
    obtain ⟨γ, rfl⟩ := (p k).bijective_translate.surjective p'
    exact hk γ

/-- **Sums over the lifts** of converging curves converge when the terms of converging lifts do. -/
theorem tendsto_finsum_chartLift (hD : IsNearLimit C D h) (hK : Nonempty (ChartLift K C))
    {f : ∀ k, ChartLift K (D k) → ℂ} {f₀ : ChartLift K C → ℂ} (hf : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ (p : ∀ k, ChartLift K (D (φ k))) (q : ChartLift K C) (H : _),
        TendsToLift (fun k => h (φ k)) p q H → Tendsto (fun k => f (φ k) (p k)) atTop (𝓝 (f₀ q))) :
    Tendsto (fun k => ∑ᶠ p, f k p) atTop (𝓝 (∑ᶠ p, f₀ p)) := by
  have := Fintype.ofFinite c.G
  refine tendsto_of_strictMono fun φ hφ => ?_
  obtain ⟨ψ, hψ, p, q, H, hp⟩ := exists_tendsToLift (hD.comp hφ) hK.some
  refine ⟨ψ, hψ, ?_⟩
  simp only [← finsum_comp (g := f₀) _ q.bijective_translate,
    fun k => (finsum_comp (g := f (φ (ψ k))) _ (p k).bijective_translate).symm,
    finsum_eq_sum_of_fintype]
  refine tendsto_finsetSum _ fun γ _ => tendsto_of_strictMono fun φ' hφ' => ?_
  obtain ⟨χ, hχ, H'', hp'⟩ := (hp.comp hφ').exists_translate (((hD.comp hφ).comp hψ).comp hφ') γ
  exact ⟨χ, hχ, hf _ (hφ.comp (hψ.comp (hφ'.comp hχ))) _ _ _ hp'⟩

/-- In the end points tending to the mark are in the discs of all lifts. -/
theorem TendsToMark.eventually_inDisc (hy : TendsToMark i h y) (hD : IsNearLimit C D h)
    (hK : Nonempty (ChartLift K C)) : ∀ᶠ k in atTop, ∀ p : ChartLift K (D k), p.InDisc i (y k) :=
  eventually_forall_chartLift hD hK fun _ hφ _ q _ hp =>
    (hp.tendsto_coord (hD.comp hφ) (.inr ⟨rfl, hy.comp hφ⟩) q.inDisc_mark).1.exists

/-- **The sum of the coordinates is continuous** for converging curves with converging points near
the mark. -/
theorem TendsToLift.tendsto_liftCoordinate (hr : TendsToLift h r s H') (hD : IsNearLimit C D h)
    (hK : Nonempty (ChartLift K C)) (hy : TendsToPoint i h y x)
    (hx : ∀ q : ChartLift K C, q.InDisc i x) :
    Tendsto (fun k => (r k).frame i (liftCoordinate K i (D k) (y k))) atTop
      (𝓝 (s.frame i (liftCoordinate K i C x))) := by
  simp only [liftCoordinate, map_finsum _ (toFinite _)]
  refine tendsto_finsum_chartLift hD hK fun φ hφ p q H hp => ?_
  simp only [ChartLift.frame_symm_frame]
  exact (hp.tendsto_deriv (hr.comp hφ)).mul (hp.tendsto_coord (hD.comp hφ) (hy.comp hφ) (hx _)).2

/-- **Near the mark the sum of the coordinates** is the number of the lifts times any of them. -/
theorem TendsToLift.tendsto_liftCoordinate_div (hr : TendsToLift h r s H') (hD : IsNearLimit C D h)
    (hK : Nonempty (ChartLift K C)) (hy : TendsToMark i h y) (hne : ∀ k, y k ≠ (D k).mark i) :
    Tendsto (fun k => (r k).frame i (liftCoordinate K i (D k) (y k)) / (r k).coord i (y k)) atTop
      (𝓝 (Nat.card (ChartLift K C))) := by
  have hc : (Nat.card (ChartLift K C) : ℂ) = ∑ᶠ _ : ChartLift K C, 1 := by
    have := Fintype.ofFinite (ChartLift K C)
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    simp
  simp only [hc, liftCoordinate, map_finsum _ (toFinite _), div_eq_mul_inv, finsum_mul]
  refine tendsto_finsum_chartLift hD hK fun φ hφ p q H hp => ?_
  simp only [← div_eq_mul_inv]
  exact hp.tendsto_div (hr.comp hφ) (hD.comp hφ) (hy.comp hφ) fun k => hne _

/-! ### The derivative at the mark -/

/-- The coordinate of a lift is holomorphic on its disc. -/
theorem ChartLift.mdifferentiableAt_coord (hx : q.InDisc i x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (q.coord i) x := by
  have h := hx.familyPatch_coord
  exact MDifferentiableAt.comp (g := familyCoord K.discs K.normalises i (K.param q.point)) x
    (h.2 ▸ mdifferentiableAt_familyCoord (h.1.trans (by norm_num))) (q.iso.mdifferentiable_toFun x)

/-- The frame of a lift is the derivative of its coordinate at the mark. -/
theorem ChartLift.curveDeriv_coord (q : ChartLift K C) (v : ℂ) :
    curveDeriv (q.coord i) (C.mark i) v = q.frame i v := by
  have h0 : familyPatch K.discs K.normalises i (K.param q.point) 0 = q.iso.toEquiv (C.mark i) := by
    rw [familyPatch_zero, q.isNodalIso.2]
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (familyCoord K.discs K.normalises i (K.param q.point))
      (q.iso.toEquiv (C.mark i)) := h0 ▸ mdifferentiableAt_familyCoord (by simp)
  refine (curveDeriv_comp_at h1 (q.iso.mdifferentiable_toFun _) v).trans ?_
  have h2 := curveDeriv_familyCoord K.normalises i (K.param q.point) (q.frame i v)
  rw [h0] at h2
  refine Eq.trans (congrArg (curveDeriv _ _) ?_) h2
  exact ((markFrame K.discs K.normalises i (K.param q.point)).symm_apply_apply _).symm

/-- Points near the mark are in the disc of a lift. -/
theorem ChartLift.eventually_inDisc (q : ChartLift K C) : ∀ᶠ x in 𝓝 (C.mark i), q.InDisc i x :=
  q.iso.mdifferentiable_toFun.continuous.continuousAt.preimage_mem_nhds <|
    ((disc_spec (isOpenEmbedding_familyPatch le_rfl)).2.2 _ (ball_subset_ball (by norm_num))
      isOpen_ball).mem_nhds q.inDisc_mark

variable {ξ : OpenPartialHomeomorph C.carrier ℂ}

/-- The coordinate of a lift as a function of a coordinate at the mark. -/
theorem ChartLift.hasDerivAt (q : ChartLift K C)
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) (hm : C.mark i ∈ ξ.source)
    (h0 : ξ (C.mark i) = 0) :
    (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (fun z => (q.frame i).symm (q.coord i (ξ.symm z))) z) ∧
      HasDerivAt (fun z => (q.frame i).symm (q.coord i (ξ.symm z))) (curveDeriv ξ.symm 0 1) 0 := by
  have ht : ξ.target ∈ 𝓝 (0 : ℂ) := ξ.open_target.mem_nhds (h0 ▸ ξ.map_source hm)
  have h0' : ξ.symm 0 = C.mark i := h0 ▸ ξ.left_inv hm
  have hs : ∀ z ∈ ξ.target, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ξ.symm z := fun z hz =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hξ).mdifferentiableOn (by simp)).mdifferentiableAt
      (ξ.open_target.mem_nhds hz)
  let A : ℂ ≃L[ℂ] ℂ := (q.frame i).symm.toContinuousLinearEquiv
  have hd : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (fun z => q.coord i (ξ.symm z)) z := by
    have := (hs 0 (mem_of_mem_nhds ht)).continuousAt
    rw [ContinuousAt, h0'] at this
    filter_upwards [ht, this.eventually (q.eventually_inDisc (i := i))] with z hz hq
    exact mdifferentiableAt_iff_differentiableAt.1 ((q.mdifferentiableAt_coord hq).comp z (hs z hz))
  refine ⟨hd.mono fun z hz => A.differentiableAt.comp z hz, ?_⟩
  have h1 : deriv (fun z => q.coord i (ξ.symm z)) 0 = q.frame i (curveDeriv ξ.symm 0 1) := by
    rw [← q.curveDeriv_coord, ← h0']
    refine Eq.trans ?_ (curveDeriv_comp_at (h0'.symm ▸ q.mdifferentiableAt_coord q.inDisc_mark)
      (hs 0 (mem_of_mem_nhds ht)) 1)
    rw [curveDeriv, mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv.symm
  have h2 := A.hasFDerivAt.comp_hasDerivAt 0 hd.self_of_nhds.hasDerivAt
  rw [h1] at h2
  exact (q.frame i).symm_apply_apply (curveDeriv ξ.symm 0 1) ▸ h2

/-- **The derivative at the mark** of the sum of the coordinates. -/
theorem hasDerivAt_liftCoordinate (K : CurveChart c)
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier) (hm : C.mark i ∈ ξ.source)
    (h0 : ξ (C.mark i) = 0) :
    (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (fun z => liftCoordinate K i C (ξ.symm z)) z) ∧
      HasDerivAt (fun z => liftCoordinate K i C (ξ.symm z))
        (Nat.card (ChartLift K C) * curveDeriv ξ.symm 0 1) 0 := by
  have := Fintype.ofFinite (ChartLift K C)
  simp only [liftCoordinate, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  refine ⟨(eventually_all.2 fun q => (q.hasDerivAt hξ hm h0).1).mono fun z hz =>
    DifferentiableAt.fun_sum fun q _ => hz q, ?_⟩
  have := HasDerivAt.fun_sum (u := Finset.univ) fun (q : ChartLift K C) _ =>
    (q.hasDerivAt hξ hm h0).2
  simpa using this

end GromovWitten
