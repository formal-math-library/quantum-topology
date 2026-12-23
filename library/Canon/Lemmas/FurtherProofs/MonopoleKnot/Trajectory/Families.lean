/-
Smooth families of fields are the smooth paths in every order of a scale.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.JetBounds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SmoothFamilyJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.InteriorEstimate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Quotient
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Approximation

/-!
# Smooth families in the orders of a scale

Let the orders of the scale of a solvable operator on the smooth fields of a closed framed
three-manifold be the jet norms.  A path of fields is smooth in time and point together exactly when
it is a smooth path in every order, and then its derivatives agree.

## Main definition

* `FurtherProofs.MonopoleKnot.IsJetScale hT`: the orders are the jet norms.

## Main results

* `FurtherProofs.MonopoleKnot.IsJetScale.hasDerivAt_embed`: the derivative in every order.
* `FurtherProofs.MonopoleKnot.IsJetScale.isSmoothFamily_iff`: smooth families.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module Filter UniformSpace
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- A linear map which is bounded for the values of another one takes the derivatives of paths to
derivatives. -/
theorem hasDerivAt_of_norm_le {S V W : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {L : S →ₗ[ℝ] V} {ι : S →ₗ[ℝ] W}
    {C : ℝ} (hL : ∀ u, ‖L u‖ ≤ C * ‖ι u‖) {p : ℝ → S} {v : S} {t : ℝ}
    (h : HasDerivAt (fun s => ι (p s)) (ι v) t) : HasDerivAt (fun s => L (p s)) (L v) t := by
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  refine (Asymptotics.IsBigO.of_bound C (.of_forall fun s => ?_)).trans_isLittleO h
  rw [← map_smul, ← map_smul, ← map_sub, ← map_sub, ← map_sub, ← map_sub]
  exact hL _

/-- The derivative of a path with a continuous difference quotient. -/
theorem hasDerivAt_of_forall_eq_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f k : ℝ → V} {t : ℝ} (hk : Continuous k) (hf : ∀ s, f (t + s) = f t + s • k s) :
    HasDerivAt f (k 0) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((hk.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hf s, add_sub_cancel_left, inv_smul_smul₀ hs]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {o : Orientation (𝓡 3) Y}
  {e : OrientedFrame o} {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {T : End ℝ (FrameFields e.isFrame P)}

/-- The orders of the scale of `T` are the jet norms. -/
structure IsJetScale (hT : SolvableOperator T) : Prop where
  exists_norm_embed_le (n : ℕ) : ∃ C : ℝ, ∀ u : FrameFields e.isFrame P,
    ‖hT.embed n u‖ ≤ C * jetNorm e.toFun n ⇑u
  exists_jetNorm_le (n : ℕ) : ∃ C : ℝ, ∀ u : FrameFields e.isFrame P,
    jetNorm e.toFun n ⇑u ≤ C * ‖hT.embed n u‖

namespace IsJetScale

variable {hT : SolvableOperator T} (h : IsJetScale hT)
  {p p' : ℝ → FrameFields e.isFrame P}

include h

/-- Smooth families are continuous in every order. -/
theorem continuous_embed (hp : IsSmoothFamily fun t => ⇑(p t)) (n : ℕ) :
    Continuous fun t => hT.embed n (p t) := by
  obtain ⟨C, hC⟩ := h.exists_norm_embed_le n
  obtain ⟨D, hD⟩ := h.exists_jetNorm_le n
  have h0 : jetNorm e.toFun n ⇑(0 : FrameFields e.isFrame P) = 0 :=
    le_antisymm (by simpa using hD 0) (jetNorm_nonneg _ _)
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have h1 : IsSmoothFamily fun t => ⇑(p t - p t₀) :=
    hp.sub ((p t₀).contMDiff.comp contMDiff_snd)
  have h2 := ((continuous_jetNorm e h1 n).const_mul C).tendsto t₀
  rw [sub_self, h0, mul_zero] at h2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => by rw [← map_sub]; exact hC _) h2

variable [FiniteDimensional ℝ P]

/-- **The derivative of a smooth family in every order.** -/
theorem hasDerivAt_embed (hp : IsSmoothFamily fun t => ⇑(p t)) {v : FrameFields e.isFrame P} {t : ℝ}
    (hv : ∀ y, HasDerivAt (fun s => p s y) (v y) t) (n : ℕ) :
    HasDerivAt (fun s => hT.embed n (p s)) (hT.embed n v) t := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ fun z : ℝ × Y => (t + z.1, z.2) :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  obtain ⟨g, hg, hgp⟩ := exists_quotient (hp.comp h1)
  have hgs : ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ fun y => g (s, y) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  set w : ℝ → FrameFields e.isFrame P := fun s => .mk e.isFrame _ (hgs s)
  have hw : Continuous fun s => hT.embed n (w s) := h.continuous_embed hg n
  have hpw : ∀ s, p (t + s) = p t + s • w s := fun s => FrameFields.ext' (funext fun y => by
    simpa [w] using hgp s y)
  have hv' : v = w 0 := FrameFields.ext' (funext fun y => (hv y).unique
    (hasDerivAt_of_forall_eq_add_smul (k := fun s => g (s, y))
      (hg.continuous.comp (Continuous.prodMk_left y)) fun s =>
        congrFun (congrArg DFunLike.coe (hpw s)) y))
  rw [hv']
  exact hasDerivAt_of_forall_eq_add_smul hw fun s => by rw [hpw s, map_add, map_smul]

/-- Smooth families are smooth in every order. -/
theorem contDiff_embed (hp : IsSmoothFamily fun t => ⇑(p t)) (n : ℕ) :
    ContDiff ℝ ∞ fun t => hT.embed n (p t) := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing p with
  | zero => exact contDiff_zero.2 (h.continuous_embed hp n)
  | succ m ih =>
    have hd := contMDiff_timeDeriv hp
    have h1 := fun t => h.hasDerivAt_embed hp (v := .mk e.isFrame _ (contMDiff_slice hd t)) (t := t)
      (fun y => hasDerivAt_timePartial hp t y) n
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (h1 t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (h1 t).deriv]
    exact ih hd

variable [T2Space Y] [ConnectedSpace Y]

/-- The derivatives along a word of the frame are bounded at all points by one order. -/
theorem exists_evaluation (w : List (Fin 3)) : ∃ (n : ℕ) (C : ℝ), ∀ y,
    ∃ L : FrameFields e.isFrame P →ₗ[ℝ] P, (∀ u, L u = w.foldr (frameDeriv e.toFun) ⇑u y) ∧
      ∀ u, ‖L u‖ ≤ C * ‖hT.embed n u‖ := by
  obtain ⟨C, hC, hle⟩ := Cylinder.exists_norm_foldr_le_jetNorm (V := P) e.isFrame
    finrank_euclideanSpace_fin
  obtain ⟨D, hD⟩ := h.exists_jetNorm_le (w.length + 2)
  refine ⟨w.length + 2, C * D, fun y => ⟨
    { toFun := fun u => w.foldr (frameDeriv e.toFun) ⇑u y
      map_add' := fun u v => congrFun
        (PropertyP.foldr_frameDeriv_add e.isFrame w u.contMDiff v.contMDiff) y
      map_smul' := fun c u => congrFun (PropertyP.foldr_frameDeriv_clm_apply e.isFrame w
        (c • ContinuousLinearMap.id ℝ P) u.contMDiff) y }, fun u => rfl, fun u => ?_⟩⟩
  exact (hle w _ u.contMDiff y).trans
    ((mul_le_mul_of_nonneg_left (hD u) hC).trans_eq (mul_assoc _ _ _).symm)

variable (hc : InstantonKnot.HasSmoothCore hT)

include hc

/-- **Smooth families are the paths which are smooth in every order.** -/
theorem isSmoothFamily_iff :
    IsSmoothFamily (fun t => ⇑(p t)) ↔ ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t) := by
  refine ⟨fun hp n => h.contDiff_embed hp n, fun hp => ?_⟩
  -- the derivatives in the time
  let Q := {p : ℝ → FrameFields e.isFrame P // ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)}
  have hd : ∀ p : Q, ∃ q : Q, ∀ n t,
      HasDerivAt (fun s => hT.embed n (p.1 s)) (hT.embed n (q.1 t)) t := fun p => by
    obtain ⟨q, hq⟩ := InstantonKnot.exists_derivative_of_contDiff hc p.2
    refine ⟨⟨q, fun n => ?_⟩, hq⟩
    rw [← funext fun t => (hq n t).deriv]
    exact ((contDiff_infty_iff_deriv.1 (p.2 n)).2)
  choose D hD using hd
  let F : ℕ → Q := fun j => D^[j] ⟨p, hp⟩
  have hF : ∀ j n t,
      HasDerivAt (fun s => hT.embed n ((F j).1 s)) (hT.embed n ((F (j + 1)).1 t)) t :=
    fun j n t => by
      simp only [F, Function.iterate_succ_apply']
      exact hD _ n t
  choose n C L hL hC using h.exists_evaluation
  refine Cylinder.isSmoothFamily_of_jets e (F := fun j t => ⇑((F j).1 t))
    (fun j t => ((F j).1 t).contMDiff) (fun j w => ?_) (fun j w t y => ?_) 0
  · refine continuous_iff_continuousAt.2 fun q => ?_
    have h1 : Tendsto (fun z : ℝ × Y => L w z.2 ((F j).1 z.1 - (F j).1 q.1)) (𝓝 q) (𝓝 0) := by
      refine squeeze_zero_norm (fun z => hC w z.2 _) ?_
      have h2 := ((((F j).2 (n w)).continuous.comp continuous_fst).tendsto q).sub_const
        (hT.embed (n w) ((F j).1 q.1))
      simpa [map_sub] using h2.norm.const_mul (C w)
    have h3 := ((contMDiff_foldr_frameDeriv e.isFrame ((F j).1 q.1).contMDiff w).continuous.comp
      (continuous_snd (X := ℝ))).tendsto q
    refine ((h1.add h3).congr fun z => ?_).trans_eq ?_
    · rw [map_sub, hL, hL, Function.comp_apply, sub_add_cancel]
    · rw [zero_add]
      rfl
  · have h1 := hasDerivAt_of_norm_le (hC w y) (hF j (n w) t)
    simpa only [hL] using h1

end IsJetScale

end FurtherProofs.MonopoleKnot
