/-
Surfaces on which the time is a Morse function without local minima.
-/
import Canon.Knot.BallSurface.Proofs.DiscDeaths
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowBand
import Canon.Lemmas.Knot.Cobordism.HeightHessian
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.Cobordism.TimeCritical

/-!
# Ribbon times

On a surface of `ℝ³ × ℝ` the time is ribbon if in every immersed piece its critical points are
non-degenerate and no minima.  This holds of deaths, of bands in windows and of tracks of
isotopies, and passes to images and to stacks.

## Main definitions

* `FurtherProofs.DiscPair.IsRibbonTime`.

## Main results

* `FurtherProofs.DiscPair.isRibbonTime_stack`, `FurtherProofs.DiscPair.isRibbonTime_track`,
  `FurtherProofs.DiscPair.isRibbonTime_death`, `FurtherProofs.DiscPair.isRibbonTime_window`.
-/

noncomputable section

open Knot FarFloer.HaydenSundberg TopologicalFour.BallSurfaces Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.DiscPair

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {C C' : Set (E3 × ℝ)} {φ : ℝ × ℝ → E3 × ℝ} {q : ℝ × ℝ}

/-- Near `q` the map `φ` parametrises a piece of `C`. -/
structure ParametrisesAt (φ : ℝ × ℝ → E3 × ℝ) (C : Set (E3 × ℝ)) (q : ℝ × ℝ) : Prop where
  /-- The map is smooth. -/
  contDiffAt : ContDiffAt ℝ ∞ φ q
  /-- The map is an immersion. -/
  injective : Injective (fderiv ℝ φ q)
  /-- The map has its values in `C`. -/
  eventually_mem : ∀ᶠ r in 𝓝 q, φ r ∈ C

/-- If the time on `φ` is critical at `q`, then its second derivative is non-degenerate and negative
on some vector. -/
def IsRibbonAt (φ : ℝ × ℝ → E3 × ℝ) (q : ℝ × ℝ) : Prop :=
  fderiv ℝ (fun r => (φ r).2) q = 0 →
    Injective (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q) ∧
      ∃ v, fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v < 0

/-- On the set `C` the time is a Morse function without local minima. -/
def IsRibbonTime (C : Set (E3 × ℝ)) : Prop :=
  ∀ φ q, ParametrisesAt φ C q → IsRibbonAt φ q

/-- The condition passes along maps that change the time by an increasing affine function. -/
theorem IsRibbonTime.isRibbonAt_of_map (h : IsRibbonTime C') {Ψ : E3 × ℝ → E3 × ℝ} {m k : ℝ}
    (hm : 0 < m) (ht : ∀ p, (Ψ p).2 = m * p.2 + k) (hφ : ParametrisesAt φ C q)
    (hΨ : ContDiffAt ℝ ∞ Ψ (φ q)) (hΨi : Injective (fderiv ℝ Ψ (φ q)))
    (hmem : ∀ᶠ r in 𝓝 q, Ψ (φ r) ∈ C') : IsRibbonAt φ q := by
  intro hd
  have hev : fderiv ℝ (fun r => ((Ψ ∘ φ) r).2) = m • fderiv ℝ fun r => (φ r).2 := by
    rw [← fderiv_const_smul_field]
    funext r
    simp only [comp_apply, ht, fderiv_add_const]
    rfl
  have h2 : fderiv ℝ (fderiv ℝ fun r => ((Ψ ∘ φ) r).2) q =
      m • fderiv ℝ (fderiv ℝ fun r => (φ r).2) q := by
    rw [hev]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ fun r => (φ r).2) m) q
  obtain ⟨hi, v, hv⟩ := h (Ψ ∘ φ) q ⟨hΨ.comp q hφ.contDiffAt, by
      rw [fderiv_comp q (hΨ.differentiableAt (by simp)) (hφ.contDiffAt.differentiableAt (by simp))]
      exact hΨi.comp hφ.injective, hmem⟩ (by rw [hev, Pi.smul_apply, hd, smul_zero])
  rw [h2] at hi hv
  refine ⟨fun x y hxy => hi ?_, v, ?_⟩
  · simp only [smul_apply, hxy]
  · exact neg_of_mul_neg_right (show m * _ < 0 from hv) hm.le

variable {n n₀ n₁ n₂ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}
  {L₂ : Link 𝓘(ℝ, E3) E3 n₂}

/-- The time is not critical at a point of a cobordism through which runs a curve of the cobordism
along which the time has derivative one. -/
theorem fderiv_time_ne_zero_of_curve {S : LinkCobordism L₀ L₁} (hφ : ParametrisesAt φ S.carrier q)
    {γ : ℝ → E3 × ℝ} (hγ : DifferentiableAt ℝ γ 0) (hγq : γ 0 = φ q)
    (hγS : ∀ᶠ s in 𝓝 0, γ s ∈ S.carrier) (hγt : HasDerivAt (fun s => (γ s).2) 1 0) :
    fderiv ℝ (fun r => (φ r).2) q ≠ 0 := by
  obtain ⟨V, ξ, hξ, r, hr, hrq⟩ := S.exists_chart' _ hφ.eventually_mem.self_of_nhds
  have hd : DifferentiableAt ℝ φ q := hφ.contDiffAt.differentiableAt (by simp)
  -- the two immersions have one tangent plane
  have hrange : LinearMap.range (fderiv ℝ φ q : ℝ × ℝ →ₗ[ℝ] E3 × ℝ) =
      LinearMap.range (fderiv ℝ ξ r : ℝ × ℝ →ₗ[ℝ] E3 × ℝ) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact hξ.fderiv_mem_range_of_eventually_mem hd hφ.eventually_mem hr hrq.symm v
    · rw [LinearMap.finrank_range_of_inj hφ.injective,
        LinearMap.finrank_range_of_inj (hξ.injective_fderiv hr)]
  have hΓ : HasFDerivAt (fun x : ℝ × ℝ => γ x.1)
      ((fderiv ℝ γ 0).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) :=
    hγ.hasFDerivAt.comp (0, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hΓS : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), γ x.1 ∈ S.carrier :=
    (continuousAt_fst (p := ((0 : ℝ), (0 : ℝ)))).eventually hγS
  have hmem := hξ.fderiv_mem_range_of_eventually_mem hΓ.differentiableAt hΓS hr
    (hγq.trans hrq.symm) (1, 0)
  rw [← hrange, hΓ.fderiv] at hmem
  obtain ⟨v, hv⟩ := hmem
  intro h0
  have h1 : (fderiv ℝ φ q v).2 = 0 := by
    have h := (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt.comp q hd.hasFDerivAt
    exact (DFunLike.congr_fun h.fderiv v).symm.trans (DFunLike.congr_fun h0 v)
  have h2 : (fderiv ℝ γ 0 1).2 = 1 :=
    ((ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt).unique hγt
  have h3 : fderiv ℝ φ q v = fderiv ℝ γ 0 1 := hv
  rw [h3, h2] at h1
  exact one_ne_zero h1

/-- **The time is ribbon on tracks**: it has no critical point. -/
theorem isRibbonTime_track {L L' : Link 𝓘(ℝ, E3) E3 n} {Φ : ℝ → Link 𝓘(ℝ, E3) E3 n}
    (hΦ : IsIsotopyPath L L' Φ) : IsRibbonTime (LinkCobordism.track Φ hΦ).carrier := by
  intro φ q hφ h0
  refine absurd h0 ?_
  obtain ⟨i, u, hu⟩ := Link.mem_carrier.1 (show (φ q).1 ∈ (Φ (φ q).2).carrier from
    hφ.eventually_mem.self_of_nhds)
  have hs : DifferentiableAt ℝ (fun s : ℝ => ((Φ ((φ q).2 + s) i u, (φ q).2 + s) : E3 × ℝ)) 0 :=
    ((((hΦ.1 i).comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)).prodMk
      (contDiff_const.add contDiff_id)).differentiable (by simp) 0)
  exact fderiv_time_ne_zero_of_curve hφ hs (Prod.ext (by simpa using hu) (add_zero _))
    (.of_forall fun s => Link.mem_carrier.2 ⟨i, u, rfl⟩) ((hasDerivAt_id 0).const_add _)

/-- **Stacks**: the time is ribbon on a stack of two such cobordisms. -/
theorem isRibbonTime_stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    (hS : IsRibbonTime S.carrier) (hS' : IsRibbonTime S'.carrier) :
    IsRibbonTime (S.stack S').carrier := by
  have key : ∀ {n m : ℕ} {K : Link 𝓘(ℝ, E3) E3 n} {K' : Link 𝓘(ℝ, E3) E3 m}
      {T : LinkCobordism K K'} {I : Set ℝ} {k : ℝ}, IsRibbonTime T.carrier → IsOpen I →
      IsPieceOn (S.stack S').carrier (S.stack S').coframe I T 2 k →
      ∀ φ q, ParametrisesAt φ (S.stack S').carrier q → (φ q).2 ∈ I → IsRibbonAt φ q := by
    intro n m K K' T I k hT hI hp φ q hφ hq
    refine hT.isRibbonAt_of_map (Ψ := timeAffine 2 k two_ne_zero) two_pos (fun p => rfl) hφ
      (contDiff_timeAffine 2 k two_ne_zero).contDiffAt ?_ ?_
    · rw [fderiv_timeAffine]
      intro v w h
      rw [timeScale_apply, timeScale_apply, Prod.mk.injEq] at h
      exact Prod.ext h.1 (mul_left_cancel₀ two_ne_zero h.2)
    · filter_upwards [hφ.eventually_mem,
        hφ.contDiffAt.continuousAt.snd.preimage_mem_nhds (hI.mem_nhds hq)] with r hr hrI
      exact ((hp _ hrI (φ r).1).1).1 hr
  intro φ q hφ
  obtain ⟨δ, hδ, hl⟩ := S.exists_stack_isPieceOn_left S'
  obtain ⟨δ', hδ', hr⟩ := S.exists_stack_isPieceOn_right S'
  rcases le_or_gt (φ q).2 (1 / 2) with h | h
  · exact key hS isOpen_Iio hl φ q hφ (show (φ q).2 < 1 / 2 + δ by linarith)
  · exact key hS' isOpen_Ioi hr φ q hφ (show 1 / 2 - δ' < (φ q).2 by linarith)

/-- A diffeomorphism of space takes parametrised pieces to parametrised pieces. -/
theorem ParametrisesAt.place (hφ : ParametrisesAt φ C q) (g : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3)
    (hC : ∀ x t, (x, t) ∈ C ↔ (g.symm x, t) ∈ C') :
    ParametrisesAt (fun r => (g.symm (φ r).1, (φ r).2)) C' q := by
  have hd : HasFDerivAt (fun p : E3 × ℝ => (g.symm p.1, p.2))
      (((fderiv ℝ g.symm (φ q).1).comp (ContinuousLinearMap.fst ℝ E3 ℝ)).prod
        (ContinuousLinearMap.snd ℝ E3 ℝ)) (φ q) :=
    (((g.symm.contDiff.differentiable (by simp) (φ q).1).hasFDerivAt).comp (φ q)
      (ContinuousLinearMap.fst ℝ E3 ℝ).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt
  refine ⟨((g.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt.comp q hφ.contDiffAt,
    ?_, hφ.eventually_mem.mono fun r hr => (hC _ _).1 hr⟩
  have h : fderiv ℝ (fun r => (g.symm (φ r).1, (φ r).2)) q = _ :=
    (hd.comp q (hφ.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [h]
  refine fun v w hvw => hφ.injective ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
  have := mfderiv_diffeomorph_injective g.symm (φ q).1
  rw [mfderiv_eq_fderiv] at this
  exact Prod.ext (this h1) h2

/-- **Images**: the condition passes to images under diffeomorphisms of space. -/
theorem IsRibbonTime.place (h : IsRibbonTime C') (g : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3)
    (hC : ∀ x t, (x, t) ∈ C ↔ (g.symm x, t) ∈ C') : IsRibbonTime C :=
  fun _ q hφ => (h _ q (hφ.place g hC) :)

/-- Where a surface is a cylinder over a link the time is not critical. -/
theorem ParametrisesAt.fderiv_time_ne_zero (hφ : ParametrisesAt φ C q) (R : Link 𝓘(ℝ, E3) E3 n)
    (hR : ∀ᶠ r in 𝓝 q, (φ r).1 ∈ R.carrier) : fderiv ℝ (fun r => (φ r).2) q ≠ 0 := by
  have h : ParametrisesAt φ (LinkCobordism.cylinder R).carrier q := ⟨hφ.1, hφ.2, hR⟩
  refine fderiv_time_ne_zero_of_curve h (γ := fun s => ((φ q).1, (φ q).2 + s))
    ((differentiableAt_const _).prodMk (differentiableAt_id.const_add _))
    (Prod.ext rfl (add_zero _)) (.of_forall fun s => ?_) ((hasDerivAt_id 0).const_add _)
  exact hR.self_of_nhds

/-- The coordinates and the time along a piece of a surface are smooth. -/
theorem ParametrisesAt.contDiffAt_coords (hφ : ParametrisesAt φ C q) :
    (∀ i, ContDiffAt ℝ 2 (fun r => (φ r).1 i) q) ∧ ContDiffAt ℝ 2 (fun r => (φ r).2) q := by
  have h : ContDiffAt ℝ 2 φ q := hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  exact ⟨fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q h.fst, h.snd⟩

/-- At a critical point of the time on a surface over the plane `x₂ = 0` the other two coordinates
have independent differentials. -/
theorem ParametrisesAt.bijective_coords (hφ : ParametrisesAt φ C q)
    (h2 : ∀ᶠ r in 𝓝 q, (φ r).1 2 = 0) (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) :
    Bijective fun v => (fderiv ℝ (fun r => (φ r).1 0) q v, fderiv ℝ (fun r => (φ r).1 1) q v) := by
  have hd := (hφ.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hi : ∀ (i : Fin 3) v, fderiv ℝ (fun r => (φ r).1 i) q v = (fderiv ℝ φ q v).1 i :=
    fun i v => DFunLike.congr_fun (((EuclideanSpace.proj i).comp
      (ContinuousLinearMap.fst ℝ E3 ℝ)).hasFDerivAt.comp q hd).fderiv v
  have ht : ∀ v, (fderiv ℝ φ q v).2 = 0 := fun v => (DFunLike.congr_fun
    ((ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt.comp q hd).fderiv v).symm.trans
      (DFunLike.congr_fun hcrit v)
  have h0 : fderiv ℝ (fun r => (φ r).1 2) q = 0 := by
    rw [EventuallyEq.fderiv_eq (show (fun r => (φ r).1 2) =ᶠ[𝓝 q] fun _ => 0 from h2)]
    simp
  have hinj : Injective ((fderiv ℝ (fun r => (φ r).1 0) q).prod (fderiv ℝ (fun r => (φ r).1 1) q) :
      ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine hφ.injective ?_
    rw [map_zero]
    refine Prod.ext ?_ (ht v)
    ext i
    fin_cases i
    · exact (hi 0 v).symm.trans (congrArg Prod.fst hv)
    · exact (hi 1 v).symm.trans (congrArg Prod.snd hv)
    · exact (hi 2 v).symm.trans (DFunLike.congr_fun h0 v)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- Near a critical point of the time at which it is `a + u x₀² + w x₁²` with `u` negative and `w`
not zero, the time is ribbon. -/
theorem ParametrisesAt.isRibbonAt_of_squares (hφ : ParametrisesAt φ C q)
    (h2 : ∀ᶠ r in 𝓝 q, (φ r).1 2 = 0) {a u w : ℝ} (hu : u < 0) (hw : w ≠ 0)
    (h : fderiv ℝ (fun r => (φ r).2) q = 0 → (φ q).1 0 = 0 ∧ (φ q).1 1 = 0 ∧
      (fun r => (φ r).2) =ᶠ[𝓝 q] fun r => a + u * (φ r).1 0 ^ 2 + w * (φ r).1 1 ^ 2) :
    IsRibbonAt φ q := by
  intro hcrit
  obtain ⟨h0, h1, hev⟩ := h hcrit
  obtain ⟨hinj, hsurj⟩ := hφ.bijective_coords h2 hcrit
  obtain ⟨hc, -⟩ := hφ.contDiffAt_coords
  have hH := fderiv_fderiv_of_eventuallyEq_squares (hc 0) (hc 1) contDiffAt_const contDiffAt_const
    h0 h1 _ hev
  obtain ⟨v₀, hv₀⟩ := hsurj (1, 0)
  obtain ⟨v₁, hv₁⟩ := hsurj (0, 1)
  obtain ⟨a0, a1⟩ := Prod.mk.inj hv₀
  obtain ⟨b0, b1⟩ := Prod.mk.inj hv₁
  refine ⟨fun v v' hvv => hinj (Prod.ext ?_ ?_), v₀, ?_⟩
  · have := DFunLike.congr_fun hvv v₀
    rw [hH, hH, a0, a1] at this
    simpa [hu.ne] using this
  · have := DFunLike.congr_fun hvv v₁
    rw [hH, hH, b0, b1] at this
    simpa [hw] using this
  · rw [hH, a0, a1]
    linarith

/-- **Deaths**: the time is ribbon on the cap seen backwards beside a cylinder. -/
theorem isRibbonTime_death {R : Link 𝓘(ℝ, E3) E3 n} (hR : ∀ x ∈ R.carrier, 4 < x 0 ^ 2 + x 1 ^ 2) :
    IsRibbonTime (deathCarrier R) := by
  intro φ q hφ
  obtain ⟨hc, ht⟩ := hφ.contDiffAt_coords
  have hsum : ContinuousAt (fun r => (φ r).1 0 ^ 2 + (φ r).1 1 ^ 2) q :=
    ((hc 0).continuousAt.pow 2).add ((hc 1).continuousAt.pow 2)
  rcases lt_or_ge 2 ((φ q).1 0 ^ 2 + (φ q).1 1 ^ 2) with hlt | hle
  · refine fun h => absurd h (hφ.fderiv_time_ne_zero R ?_)
    filter_upwards [hφ.eventually_mem, hsum.eventually_const_lt hlt] with r hr hr'
    exact hr.resolve_left fun h => by
      linarith [capProfile_le_two_of_all (1 - (φ r).2),
        show (φ r).1 0 ^ 2 + (φ r).1 1 ^ 2 = capProfile (1 - (φ r).2) from h.2]
  have hev : ∀ᶠ r in 𝓝 q, (φ r).1 2 = 0 ∧
      (φ r).1 0 ^ 2 + (φ r).1 1 ^ 2 = capProfile (1 - (φ r).2) := by
    filter_upwards [hφ.eventually_mem,
      hsum.eventually_lt_const (show _ < (4 : ℝ) by linarith)] with r hr hr'
    exact hr.resolve_right fun h => by linarith [hR _ h]
  refine hφ.isRibbonAt_of_squares (hev.mono fun _ h => h.1) (a := 1 / 2) (u := -(1 / 4))
    (w := -(1 / 4)) (by norm_num) (by norm_num) fun hcrit => ?_
  obtain ⟨-, hsurj⟩ := hφ.bijective_coords (hev.mono fun _ h => h.1) hcrit
  have hD : HasFDerivAt (fun r => capProfile (1 - (φ r).2)) (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
    have h := ((contDiff_capProfile.differentiable (by simp)).comp
      (differentiable_id.const_sub 1) _).hasFDerivAt.comp q
        (ht.differentiableAt (by simp)).hasFDerivAt
    rw [hcrit, ContinuousLinearMap.comp_zero] at h
    exact h
  have hS := ((((hc 0).differentiableAt (by simp)).hasFDerivAt.pow 2).add
    (((hc 1).differentiableAt (by simp)).hasFDerivAt.pow 2)).unique
      (hD.congr_of_eventuallyEq (hev.mono fun _ h => h.2))
  have key : ∀ y : ℝ × ℝ, (φ q).1 0 * y.1 + (φ q).1 1 * y.2 = 0 := fun y => by
    obtain ⟨v, rfl⟩ := hsurj y
    have := DFunLike.congr_fun hS v
    simp at this
    linarith
  have h0 : (φ q).1 0 = 0 := by simpa using key (1, 0)
  have h1 : (φ q).1 1 = 0 := by simpa using key (0, 1)
  have hρ : capProfile (1 - (φ q).2) = 0 := by
    rw [← hev.self_of_nhds.2, h0, h1]
    norm_num
  have hlt : 9 / 20 < (φ q).2 := by
    by_contra h
    exact (capProfile_pos (show 1 / 2 < 1 - (φ q).2 by linarith)).ne' hρ
  refine ⟨h0, h1, ?_⟩
  filter_upwards [hev, ht.continuousAt.eventually_const_lt hlt] with r hr hr'
  have := hr.2
  rw [capProfile_of_le (by linarith)] at this
  linarith

/-- Near a critical point of the time the band in a window lies over the plane `x₂ = 0`, and the
time is there `1 / 2 - x₀² / (2 c²) + 2 x₁²`. -/
theorem ParametrisesAt.eventuallyEq_time_window {L : Link 𝓘(ℝ, E3) E3 n} {c : ℝ}
    (hL : IsBandWindow L c) (hφ : ParametrisesAt φ (windowCarrier L c) q)
    (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) :
    (∀ᶠ r in 𝓝 q, (φ r).1 2 = 0) ∧ (φ q).1 0 = 0 ∧ (φ q).1 1 = 0 ∧
      (fun r => (φ r).2) =ᶠ[𝓝 q]
        fun r => 1 / 2 + -(1 / (2 * c ^ 2)) * (φ r).1 0 ^ 2 + 2 * (φ r).1 1 ^ 2 := by
  obtain ⟨hc, ht⟩ := hφ.contDiffAt_coords
  have habs : ∀ i, ContinuousAt (fun r => |(φ r).1 i|) q := fun i => (hc i).continuousAt.abs
  by_cases hout : c < |(φ q).1 0| ∨ 3 / 5 < |(φ q).1 1|
  · refine absurd hcrit (hφ.fderiv_time_ne_zero L ?_)
    have hev : ∀ᶠ r in 𝓝 q, c < |(φ r).1 0| ∨ 3 / 5 < |(φ r).1 1| := by
      rcases hout with h | h
      · exact ((habs 0).eventually_const_lt h).mono fun _ => .inl
      · exact ((habs 1).eventually_const_lt h).mono fun _ => .inr
    filter_upwards [hφ.eventually_mem, hev] with r hr hr'
    exact (hL.mem_windowCarrier_iff_of_outside hr').1 hr
  rw [not_or, not_lt, not_lt] at hout
  have hc0 := hL.c_pos
  have hev : ∀ᶠ r in 𝓝 q, (φ r).1 2 = 0 ∧
      (φ r).1 0 ^ 2 = c ^ 2 * bandShape ((φ r).1 1 ^ 2 + bandShift (φ r).2) := by
    filter_upwards [hφ.eventually_mem, (habs 0).eventually_lt_const (hout.1.trans_lt hL.c_lt),
      (habs 1).eventually_lt_const (show _ < (1 : ℝ) by linarith [hout.2])] with r hr h0 h1
    exact ((hL.mem_windowCarrier_iff_of_inside h0 h1).1 hr).imp_right sub_eq_zero.1
  obtain ⟨-, hsurj⟩ := hφ.bijective_coords (hev.mono fun _ h => h.1) hcrit
  have hb := ((hc 1).differentiableAt (by simp)).hasFDerivAt
  have hu : HasFDerivAt (fun r => (φ r).1 1 ^ 2 + bandShift (φ r).2)
      ((2 * (φ q).1 1) • fderiv ℝ (fun r => (φ r).1 1) q) q := by
    have h := (contDiff_bandShift.differentiable (by simp) _).hasFDerivAt.comp q
      (ht.differentiableAt (by simp)).hasFDerivAt
    rw [hcrit, ContinuousLinearMap.comp_zero] at h
    exact ((hb.pow 2).add h).congr_fderiv (by simp [two_mul, add_smul])
  have hS := (((hc 0).differentiableAt (by simp)).hasFDerivAt.pow 2).unique
    ((((contDiff_bandShape.differentiable (by simp) _).hasFDerivAt.comp q hu).const_mul
      (c ^ 2)).congr_of_eventuallyEq (hev.mono fun _ h => h.2))
  have key : ∀ y : ℝ × ℝ, 2 * (φ q).1 0 * y.1 = c ^ 2 *
      fderiv ℝ bandShape ((φ q).1 1 ^ 2 + bandShift (φ q).2) (2 * (φ q).1 1 * y.2) := fun y => by
    obtain ⟨v, rfl⟩ := hsurj y
    have := DFunLike.congr_fun hS v
    simp [mul_assoc, two_mul, add_smul] at this ⊢
    linarith
  have h0 : (φ q).1 0 = 0 := by simpa using key (1, 0)
  have hz : (φ q).1 1 ^ 2 + bandShift (φ q).2 = 0 := by
    have := hev.self_of_nhds.2
    rw [h0, zero_pow two_ne_zero, zero_eq_mul] at this
    exact bandShape_eq_zero_iff.1 (this.resolve_left (pow_ne_zero 2 hc0.ne'))
  have hshape : ∀ y, fderiv ℝ bandShape 0 y = 4 * y := fun y => by
    have he : bandShape =ᶠ[𝓝 0] fun u => 4 * u := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)] with u hu
      exact bandShape_of_le (le_of_lt hu)
    rw [he.fderiv_eq]
    exact DFunLike.congr_fun ((hasFDerivAt_id (0 : ℝ)).const_mul 4).fderiv y
  have h1 : (φ q).1 1 = 0 := by
    have := key (0, 1)
    rw [hz, hshape] at this
    simpa [hc0.ne'] using this.symm
  have ht0 : (φ q).2 = 1 / 2 := bandShift_eq_zero_iff.1 (by simpa [h1] using hz)
  refine ⟨hev.mono fun _ h => h.1, h0, h1, ?_⟩
  filter_upwards [hev, hu.continuousAt.eventually_lt_const (hz.trans_lt (show (0 : ℝ) < 1 / 8 by
      norm_num)), ht.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
        (show (φ q).2 ∈ Ioo (7 / 16 : ℝ) (9 / 16) by rw [ht0]; constructor <;> norm_num))]
    with r hr hlt hr2
  have := hr.2
  rw [bandShape_of_le hlt.le, bandShift_of_mem hr2.1.le hr2.2.le] at this
  field_simp
  linarith

/-- **Saddles**: the time is ribbon on a band in a window. -/
theorem isRibbonTime_window {L : Link 𝓘(ℝ, E3) E3 n} {c : ℝ} (hL : IsBandWindow L c) :
    IsRibbonTime (windowCarrier L c) := fun φ q hφ hcrit => by
  have hc0 := hL.c_pos
  obtain ⟨h2, h⟩ := hφ.eventuallyEq_time_window hL hcrit
  exact hφ.isRibbonAt_of_squares h2 (by rw [neg_neg_iff_pos]; positivity) two_ne_zero (fun _ => h)
    hcrit

end FurtherProofs.DiscPair

end
