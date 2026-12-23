/-
Critical points of the time on link cobordisms, their second derivatives, and stacks.
-/
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Critical points of the time on link cobordisms

The condition that at every critical point of the time on a link cobordism the second derivative
is positive on some vector passes to stacks, and holds of the tracks of isotopies and of their
reverses, on which the time has no critical point.

## Main definitions and results

* `Knot.LinkCobordism.HasPosHessian`: the condition.
* `Knot.LinkCobordism.HasPosHessian.stack`.
* `Knot.LinkCobordism.hasPosHessian_of_forall_curve`: it holds if through every point runs a
  curve in the surface along which the time is affine of slope one.
* `Knot.LinkCobordism.IsTrackOf.hasPosHessian`,
  `Knot.LinkCobordism.IsTrackOf.hasPosHessian_reverse`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Asymptotics

namespace Knot

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- A parametrization of a piece of a link cobordism over an open set of heights gives one of that
cobordism by the change of height. -/
theorem IsPieceOn.isPositiveChart_comp {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    {I : Set ℝ} {S : LinkCobordism L₀ L₁} {m k : ℝ} (h : IsPieceOn C c I S m k) (hI : IsOpen I)
    (hm : 0 < m) {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : IsPositiveChart C c V φ) (hV : ∀ q ∈ V, (φ q).2 ∈ I) :
    IsPositiveChart S.carrier S.coframe V (timeAffine m k hm.ne' ∘ φ) := by
  have hm0 : m ≠ 0 := hm.ne'
  refine (hφ.comp_homeomorph (timeAffine m k hm0) (contDiff_timeAffine m k hm0)
    (c' := S.coframe) fun q hq => ?_).of_inter_eq
      (hI.preimage (continuous_snd.comp (timeAffine m k hm0).symm.continuous)) ?_
      (fun q hq => ?_) fun _ _ => rfl
  · have hw := hφ.wedge_pos hq
    rw [(h _ (hV q hq) (φ q).1).2 (hφ.mapsTo hq), wedge_rescaleCoframe] at hw
    rw [fderiv_timeAffine]
    exact (pos_iff_pos_of_mul_pos hw).1 (inv_pos.2 hm)
  · ext p
    constructor
    · rintro ⟨⟨p', hp', rfl⟩, hp⟩
      refine ⟨((h _ ?_ p'.1).1).1 hp', hp⟩
      simpa [mul_div_cancel_left₀ _ hm0] using hp
    · rintro ⟨hp', hp⟩
      refine ⟨⟨(timeAffine m k hm0).symm p, ((h _ hp p.1).1).2 ?_,
        (timeAffine m k hm0).apply_symm_apply p⟩, hp⟩
      simpa [affine_cancel_right hm0] using hp'
  · show ((timeAffine m k hm0).symm (timeAffine m k hm0 (φ q))).2 ∈ I
    rw [Homeomorph.symm_apply_apply]
    exact hV q hq

namespace LinkCobordism

/-- At every critical point of the time in a parametrized piece of `S` the second derivative is
positive on some vector. -/
def HasPosHessian (S : LinkCobordism L₀ L₁) : Prop :=
  ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
    fderiv ℝ (fun r => (φ r).2) q = 0 →
      ∃ v, 0 < fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v

/-- Below the height `1 / 2 + δ` a stack is its first cobordism, squeezed. -/
theorem exists_stack_isPieceOn_left (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    ∃ δ > 0, IsPieceOn (S.stack S').carrier (S.stack S').coframe (Iio (1 / 2 + δ)) S 2 0 := by
  obtain ⟨ε, hε, hb⟩ := S'.exists_isCollarOn_bottom
  obtain ⟨ε', hε', ht'⟩ := S.exists_isCollarOn_top
  refine ⟨ε / 2, half_pos hε, fun t ht x => ?_⟩
  rcases le_or_gt t (1 / 2) with h | h
  · exact stack_isPieceOn_left S S' t h x
  have hR : IsCollarOn (S.stack S').carrier (S.stack S').coframe {t} L₁ :=
    ((stack_isPieceOn_right S S').isCollarOn two_ne_zero hb).mono fun s hs => by
      subst hs
      exact ⟨h.le, by show 2 * _ + -1 < ε; linarith [mem_Iio.1 ht]⟩
  have htop : 2 * t + 0 ∈ Ioi (1 - ε') := by
    show 1 - ε' < 2 * t + 0
    linarith
  refine ⟨((hR t rfl).1 x).trans ((ht' _ htop).1 x).symm, fun hC => ?_⟩
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((hR t rfl).1 x).1 hC)
  rw [(hR t rfl).2 i s, (ht' _ htop).2 i s, rescaleCoframe_collarCoframe two_ne_zero]

/-- Above the height `1 / 2 - δ` a stack is its second cobordism, squeezed. -/
theorem exists_stack_isPieceOn_right (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    ∃ δ > 0, IsPieceOn (S.stack S').carrier (S.stack S').coframe (Ioi (1 / 2 - δ)) S' 2 (-1) := by
  obtain ⟨ε, hε, hb⟩ := S'.exists_isCollarOn_bottom
  obtain ⟨ε', hε', ht'⟩ := S.exists_isCollarOn_top
  refine ⟨ε' / 2, half_pos hε', fun t ht x => ?_⟩
  rcases le_or_gt (1 / 2) t with h | h
  · exact stack_isPieceOn_right S S' t h x
  have hR : IsCollarOn (S.stack S').carrier (S.stack S').coframe {t} L₁ :=
    ((stack_isPieceOn_left S S').isCollarOn two_ne_zero ht').mono fun s hs => by
      subst hs
      exact ⟨h.le, by show 1 - ε' < 2 * _ + 0; linarith [mem_Ioi.1 ht]⟩
  have hbot : 2 * t + -1 ∈ Iio ε := by
    show 2 * t + -1 < ε
    linarith
  refine ⟨((hR t rfl).1 x).trans ((hb _ hbot).1 x).symm, fun hC => ?_⟩
  obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((hR t rfl).1 x).1 hC)
  rw [(hR t rfl).2 i s, (hb _ hbot).2 i s, rescaleCoframe_collarCoframe two_ne_zero]

/-- The condition at a point of a piece of a cobordism follows from that of the cobordism. -/
theorem HasPosHessian.exists_of_isPieceOn {S : LinkCobordism L₀ L₁} (hS : S.HasPosHessian)
    {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    {I : Set ℝ} {m k : ℝ} (h : IsPieceOn C c I S m k) (hI : IsOpen I) (hm : 0 < m)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hφ : IsPositiveChart C c V φ)
    {q : ℝ × ℝ} (hq : q ∈ V) (hqI : (φ q).2 ∈ I) (hd : fderiv ℝ (fun r => (φ r).2) q = 0) :
    ∃ v, 0 < fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v := by
  set W := V ∩ (fun r => (φ r).2) ⁻¹' I
  have hWo : IsOpen W :=
    (continuous_snd.comp_continuousOn hφ.contDiffOn.continuousOn).isOpen_inter_preimage
      hφ.isOpen hI
  have hqW : q ∈ W := ⟨hq, hqI⟩
  have hsm : ContDiffAt ℝ ∞ (fun r => (φ r).2) q :=
    (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)).snd
  have hev : fderiv ℝ (fun r => m * (φ r).2 + k) =ᶠ[𝓝 q]
      fun r => m • fderiv ℝ (fun r => (φ r).2) r := by
    filter_upwards [hφ.isOpen.mem_nhds hq] with r hr
    rw [fderiv_add_const, fderiv_const_mul (hφ.differentiableAt hr).snd]
  obtain ⟨v, hv⟩ := hS _ _ (h.isPositiveChart_comp hI hm (hφ.mono inter_subset_left hWo)
    fun r hr => hr.2) q hqW (by
      show fderiv ℝ (fun r => m * (φ r).2 + k) q = 0
      rw [hev.self_of_nhds]; simp only [hd, smul_zero])
  refine ⟨v, ?_⟩
  change 0 < fderiv ℝ (fderiv ℝ fun r => m * (φ r).2 + k) q v v at hv
  rw [hev.fderiv_eq, fderiv_fun_const_smul
    ((hsm.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp))] at hv
  exact (pos_iff_pos_of_mul_pos (show 0 < m * _ from hv)).1 hm

/-- **The condition passes to stacks.** -/
theorem HasPosHessian.stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    (hS : S.HasPosHessian) (hS' : S'.HasPosHessian) : (S.stack S').HasPosHessian := by
  intro V φ hφ q hq hd
  obtain ⟨δ, hδ, hl⟩ := S.exists_stack_isPieceOn_left S'
  obtain ⟨δ', hδ', hr⟩ := S.exists_stack_isPieceOn_right S'
  rcases le_or_gt (φ q).2 (1 / 2) with h | h
  · exact hS.exists_of_isPieceOn hl isOpen_Iio two_pos hφ hq
      (show (φ q).2 < 1 / 2 + δ by linarith) hd
  · exact hS'.exists_of_isPieceOn hr isOpen_Ioi two_pos hφ hq
      (show 1 / 2 - δ' < (φ q).2 by linarith) hd

/-- If through every point of the surface runs a curve in it along which the time is affine of
slope one, the time has no critical point, and the condition holds. -/
theorem hasPosHessian_of_forall_curve {S : LinkCobordism L₀ L₁}
    (h : ∀ p ∈ S.carrier, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ, γ 0 = p ∧
      DifferentiableAt ℝ γ 0 ∧ ∀ s, γ s ∈ S.carrier ∧ (γ s).2 = p.2 + s) :
    S.HasPosHessian := by
  intro V φ hφ q hq hd
  exfalso
  obtain ⟨γ, hγ0, hγ, hγS⟩ := h _ (hφ.mapsTo hq)
  have hne : ∀ W : Set (ℝ × ℝ), W ⊆ V → IsOpen W → q ∈ W → ∀ᶠ s in 𝓝 0, γ s ∈ φ '' W := by
    intro W hW hWo hqW
    obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image hW hWo
    have hpU : γ 0 ∈ U := hγ0 ▸ (hUeq.subset (mem_image_of_mem φ hqW)).2
    filter_upwards [hγ.continuousAt (hU.mem_nhds hpU)] with s hs
    exact hUeq.symm.subset ⟨(hγS s).1, hs⟩
  have hsel : ∀ s, ∃ r, γ s ∈ φ '' V → r ∈ V ∧ φ r = γ s := fun s => by
    by_cases hs : γ s ∈ φ '' V
    · exact hs.imp fun r hr _ => hr
    · exact ⟨q, fun h => absurd h hs⟩
  choose c hc using hsel
  have hcV : ∀ᶠ s in 𝓝 (0 : ℝ), φ (c s) = γ s :=
    (hne V subset_rfl hφ.isOpen hq).mono fun s hs => (hc s hs).2
  have hct : Tendsto c (𝓝 0) (𝓝 q) := by
    intro W hW
    obtain ⟨W', hW', hW'o, hqW'⟩ := mem_nhds_iff.1 (inter_mem hW (hφ.isOpen.mem_nhds hq))
    show ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ W
    filter_upwards [hne W' (hW'.trans inter_subset_right) hW'o hqW',
      hne V subset_rfl hφ.isOpen hq] with s ⟨r, hr, hrs⟩ hsV
    have e : r = c s := hφ.injOn (hW' hr).2 (hc s hsV).1 (hrs.trans (hc s hsV).2.symm)
    exact e ▸ (hW' hr).1
  obtain ⟨K, -, hK⟩ := (fderiv ℝ φ q).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (hφ.injective_fderiv hq))
  have hD := (hφ.differentiableAt hq).hasFDerivAt
  have h1 : (fun s => c s - q) =O[𝓝 0] fun s : ℝ => s - 0 := by
    have hrev : (fun r => r - q) =O[𝓝 q] fun r => fderiv ℝ φ q (r - q) :=
      IsBigO.of_bound K <| .of_forall fun r => by simpa using hK.le_mul_dist (r - q) 0
    have hsub : (fun r => r - q) =O[𝓝 q] fun r => φ r - φ q :=
      hrev.trans ((hD.isLittleO.trans_isBigO hrev).right_isBigO_add.congr_right fun r =>
        sub_add_cancel _ _)
    refine IsBigO.trans (hsub.comp_tendsto hct) ?_
    refine IsBigO.congr' hγ.hasFDerivAt.isBigO_sub ?_ EventuallyEq.rfl
    filter_upwards [hcV] with s hs
    show γ s - γ 0 = φ (c s) - φ q
    rw [hs, hγ0]
  have h2 : (fun s : ℝ => s) =o[𝓝 0] fun s : ℝ => s - 0 := by
    have hh : HasFDerivAt (fun r => (φ r).2) (0 : ℝ × ℝ →L[ℝ] ℝ) q :=
      hd ▸ (hφ.differentiableAt hq).snd.hasFDerivAt
    refine IsLittleO.congr' ((hh.isLittleO.comp_tendsto hct).trans_isBigO h1) ?_ EventuallyEq.rfl
    filter_upwards [hcV] with s hs
    show (φ (c s)).2 - (φ q).2 - (0 : ℝ × ℝ →L[ℝ] ℝ) (c s - q) = s
    rw [hs, (hγS s).2]
    simp
  simp only [sub_zero] at h2
  exact isLittleO_irrefl ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).frequently
    |>.filter_mono nhdsWithin_le_nhds) h2

variable {n : ℕ} {A A' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {f : Link.Isotopy A A'}

/-- The time has no critical point on a track, so the condition holds. -/
theorem IsTrackOf.hasPosHessian {S : LinkCobordism L₀ L₁} (h : S.IsTrackOf f) :
    S.HasPosHessian := by
  refine hasPosHessian_of_forall_curve fun p hp => ?_
  obtain ⟨i, u, hu⟩ := Link.mem_carrier.1 ((h.2 p.2 p.1).1 hp)
  refine ⟨fun s => (f.toFun (p.2 + s) i u, p.2 + s), Prod.ext (by simpa using hu) (add_zero _),
    ((((f.contDiff_apply i).comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)).prodMk
      (contDiff_const.add contDiff_id)).differentiable (by simp) 0),
    fun s => ⟨(h.2 _ _).2 (Link.mem_carrier.2 ⟨i, u, rfl⟩), rfl⟩⟩

/-- The time has no critical point on a track seen backwards, so the condition holds. -/
theorem IsTrackOf.hasPosHessian_reverse {S : LinkCobordism L₀ L₁} (h : S.IsTrackOf f) :
    S.reverse.HasPosHessian := by
  refine hasPosHessian_of_forall_curve fun p hp => ?_
  obtain ⟨i, u, hu⟩ :=
    Link.mem_carrier.1 ((h.2 (1 - p.2) p.1).1 ((mem_reverse_carrier S _ _).1 hp))
  refine ⟨fun s => (f.toFun (1 - (p.2 + s)) i u, p.2 + s),
    Prod.ext (by simpa using hu) (add_zero _),
    ((((f.contDiff_apply i).comp
      ((contDiff_const.sub (contDiff_const.add contDiff_id)).prodMk contDiff_const)).prodMk
      (contDiff_const.add contDiff_id)).differentiable (by simp) 0),
    fun s => ⟨(mem_reverse_carrier S _ _).2 ((h.2 _ _).2 (Link.mem_carrier.2 ⟨i, u, rfl⟩)), rfl⟩⟩

end LinkCobordism

end Knot

end
