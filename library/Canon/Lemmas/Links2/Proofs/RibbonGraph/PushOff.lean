import Canon.Lemmas.Links2.Proofs.RibbonGraph.Placement
import Canon.Published2.SurfacePushOff

/-!
# Push-offs of placed ribbon graphs

In the proofs a ribbon graph is pushed off itself by a deformation of space that starts to its
positive side, `Canon.Skein.RibbonLinking.Placement.IsPushOff`.  The official push-offs
`Published2.IsSurfacePushOff` are those of a surface.  A ribbon graph is the surface that consists
of the squares of its coupons and, for each ribbon, a band around its core in the direction of the
framing.  For this surface the two notions are the same.

## Main results

* `Published2.Links.RibbonGraph.isPushOff_iff`: the comparison.
* `Published2.Links.RibbonGraph.exists_isSurfaceOf`: every placement made of continuously
  differentiable cores and squares and continuous framings has such a surface.
-/

universe u v

open Set Function Filter Asymptotics Topology
open scoped ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (TangleEnd)
open Canon.Skein.RibbonLinking Canon.Skein.RibbonTangle
open _root_.Skein (ofCoords3 ofCoords3_coords3 coords3_ofCoords3 cubeMap)
open Knot (coords3)

/-- **First-order extension.**  A continuously differentiable function on a retract is the
restriction of a function which is differentiable at the points of the retract. -/
theorem exists_eqOn_differentiableAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {P : E → E} (hP : ∀ x, P x ∈ K)
    (hPK : ∀ x ∈ K, P x = x) (hPL : LipschitzWith 1 P) (hK : UniqueDiffOn ℝ K) {f : E → F}
    (hf : ContDiffOn ℝ 1 f K) :
    ∃ g : E → F, EqOn g f K ∧ ∀ x ∈ K, DifferentiableAt ℝ g x := by
  refine ⟨fun x => f (P x) + fderivWithin ℝ f K (P x) (x - P x), fun x hx => by
    simp [hPK x hx], fun x hx => ?_⟩
  have hP0 : Tendsto P (𝓝 x) (𝓝[K] x) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [hPK x hx] using hPL.continuous.tendsto x, Eventually.of_forall hP⟩
  have hO : (fun y => P y - x) =O[𝓝 x] fun y => y - x := .of_bound 1 <| .of_forall fun y => by
    simpa [hPK x hx, dist_eq_norm] using hPL.dist_le_mul y x
  have h1 : (fun y => f (P y) - f x - fderivWithin ℝ f K x (P y - x)) =o[𝓝 x] fun y => y - x :=
    ((hf.differentiableOn one_ne_zero x hx).hasFDerivWithinAt.isLittleO.comp_tendsto
      hP0).trans_isBigO hO
  have h2 : (fun y => (fderivWithin ℝ f K (P y) - fderivWithin ℝ f K x) (y - P y)) =o[𝓝 x]
      fun y => y - x := by
    have hc : Tendsto (fun y => fderivWithin ℝ f K (P y) - fderivWithin ℝ f K x) (𝓝 x) (𝓝 0) := by
      simpa using ((hf.continuousOn_fderivWithin hK le_rfl x hx).tendsto.comp hP0).sub_const
        (fderivWithin ℝ f K x)
    have hd : (fun y => y - P y) =O[𝓝 x] fun y => y - x := by
      simpa using (isBigO_refl (fun y => y - x) (𝓝 x)).sub hO
    have h3 := ((isLittleO_one_iff ℝ).2 hc).norm_left.mul_isBigO hd.norm_norm
    simp only [one_mul] at h3
    exact (IsBigO.of_bound 1 <| .of_forall fun y => by
      simpa using (fderivWithin ℝ f K (P y) - fderivWithin ℝ f K x).le_opNorm (y - P y)
      ).trans_isLittleO (isLittleO_norm_right.1 h3)
  refine HasFDerivAt.differentiableAt (f' := fderivWithin ℝ f K x) (.of_isLittleO ?_)
  refine (h1.add h2).congr_left fun y => ?_
  simp [hPK x hx]
  abel

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T : Tangle κ Coupon}

/-- The maps `F` draw the surface of the placement `Q`: for each ribbon a band around its core, in
the direction of the framing, and for each coupon its square. -/
structure IsSurfaceOf (Q : Placement T)
    (F : T.Strand ⊕ Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The maps of the bands are differentiable at the cores. -/
  differentiableAt_band : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (F (.inl e)) (t, 0)
  /-- The cores of the bands. -/
  core : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ofCoords3 (F (.inl e) (t, 0)) = Q.core e t
  /-- The bands leave their cores in the direction of the framing. -/
  frame : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
    ofCoords3 (fderiv ℝ (F (.inl e)) (t, 0) (0, 1)) = Q.frame e t
  /-- The maps of the squares are differentiable. -/
  differentiableAt_square : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, DifferentiableAt ℝ (F (.inr c)) q
  /-- The squares. -/
  square : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, ofCoords3 (F (.inr c) q) = Q.square c q

/-- A placement made of continuously differentiable cores and squares and continuous framings has a
surface. -/
theorem exists_isSurfaceOf {Q : Placement T} (hcore : ∀ e, ContDiffOn ℝ 1 (Q.core e) (Icc 0 1))
    (hframe : ∀ e, ContinuousOn (Q.frame e) (Icc 0 1))
    (hsquare : ∀ c, ContDiffOn ℝ 1 (Q.square c) (Icc (0 : ℝ × ℝ) 1)) :
    ∃ F, IsSurfaceOf Q F := by
  let I := projIcc (0 : ℝ) 1 zero_le_one
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, (I t : ℝ) = t := fun t ht =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hIL : LipschitzWith 1 fun t => (I t : ℝ) := LipschitzWith.projIcc zero_le_one
  choose g hg hgd using fun e => exists_eqOn_differentiableAt (fun t => (I t).2) hI hIL
    (uniqueDiffOn_Icc zero_lt_one) (hcore e)
  choose σ hσ hσd using fun c => exists_eqOn_differentiableAt (K := Icc (0 : ℝ × ℝ) 1)
    (P := fun q : ℝ × ℝ => ((I q.1 : ℝ), (I q.2 : ℝ)))
    (fun q => ⟨⟨(I q.1).2.1, (I q.2).2.1⟩, (I q.1).2.2, (I q.2).2.2⟩)
    (fun q hq => Prod.ext (hI _ ⟨hq.1.1, hq.2.1⟩) (hI _ ⟨hq.1.2, hq.2.2⟩))
    (by simpa using (hIL.comp LipschitzWith.prod_fst).prodMk (hIL.comp LipschitzWith.prod_snd))
    PlacedFamily.uniqueDiffOn_square (hsquare c)
  have hφ (e : T.Strand) : Continuous fun t => Q.frame e (I t) :=
    (hframe e).comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (I t).2
  have hband (e : T.Strand) (t : ℝ) : HasFDerivAt (fun p : ℝ × ℝ => p.2 • Q.frame e (I p.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Q.frame e (I t))) (t, 0) := by
    have h1 : Tendsto (fun p : ℝ × ℝ => Q.frame e (I p.1) - Q.frame e (I t)) (𝓝 (t, 0)) (𝓝 0) := by
      simpa using (((hφ e).comp continuous_fst).tendsto (t, (0 : ℝ))).sub_const (Q.frame e (I t))
    have h2 := ((isLittleO_one_iff ℝ).2 h1).norm_left.mul_isBigO
      (isBigO_refl (fun p : ℝ × ℝ => ‖p - (t, 0)‖) (𝓝 (t, 0)))
    simp only [one_mul] at h2
    refine .of_isLittleO <| IsBigO.trans_isLittleO (.of_bound 1 <| .of_forall fun p => ?_)
      (isLittleO_norm_right.1 h2)
    have e1 : p.2 • Q.frame e (I p.1) - (0 : ℝ) • Q.frame e (I t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Q.frame e (I t)) (p - (t, 0)) =
          p.2 • (Q.frame e (I p.1) - Q.frame e (I t)) := by simp [smul_sub]
    rw [e1, norm_smul, one_mul, norm_mul, norm_norm, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_snd_le (p - (t, (0 : ℝ)))) (norm_nonneg _)
  refine ⟨Sum.elim (fun e p => coords3 (g e p.1 + p.2 • Q.frame e (I p.1)))
    fun c q => coords3 (σ c q), ?_, ?_, ?_, ?_, ?_⟩
  · intro e t ht
    have h1 := ((hgd e t ht).hasFDerivAt.comp (t, (0 : ℝ)) hasFDerivAt_fst).add (hband e t)
    exact (coords3.hasFDerivAt.comp (t, (0 : ℝ)) h1).differentiableAt
  · intro e t ht
    simp [hg e ht]
  · intro e t ht
    have h1 := ((hgd e t ht).hasFDerivAt.comp (t, (0 : ℝ)) hasFDerivAt_fst).add (hband e t)
    have h2 := congrArg (fun A => ofCoords3 (A (0, 1)))
      (coords3.hasFDerivAt.comp (t, (0 : ℝ)) h1).fderiv
    refine h2.trans ?_
    simp [hI t ht]
  · intro c q hq
    exact coords3.differentiableAt.comp q (hσd c q hq)
  · intro c q hq
    simp [hσ c hq]

/-- The velocity of a core of a placement, in terms of its surface. -/
theorem IsSurfaceOf.coreVelocity_eq {Q : Placement T}
    {F : T.Strand ⊕ Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ × ℝ} (hF : IsSurfaceOf Q F) (e : T.Strand)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Q.coreVelocity e t = ofCoords3 (fderiv ℝ (F (.inl e)) (t, 0) (1, 0)) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  have h2 := ofCoords3.hasFDerivAt.comp_hasDerivAt t
    ((hF.differentiableAt_band e t ht).hasFDerivAt.comp_hasDerivAt t h1)
  exact (derivWithin_congr (fun s hs => (hF.core e s hs).symm) (hF.core e t ht).symm).trans
    (h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht))

/-- The derivative of a square of a placement, in terms of its surface. -/
theorem IsSurfaceOf.squareDeriv_eq {Q : Placement T}
    {F : T.Strand ⊕ Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ × ℝ} (hF : IsSurfaceOf Q F)
    (c : Fin T.numCoupons) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (w : ℝ × ℝ) :
    Q.squareDeriv c q w = ofCoords3 (fderiv ℝ (F (.inr c)) q w) := by
  have h := ofCoords3.hasFDerivAt.comp q (hF.differentiableAt_square c q hq).hasFDerivAt
  exact congrArg (· w) ((fderivWithin_congr (fun p hp => (hF.square c p hp).symm)
    (hF.square c q hq).symm).trans
    (h.hasFDerivWithinAt.fderivWithin (PlacedFamily.uniqueDiffOn_square q hq)))

/-- **Push-offs of ribbon graphs.**  A deformation of space starts to the positive side of a placed
ribbon graph exactly when it is a push-off of the surface made of the squares of the coupons and of
bands around the cores of the ribbons, which are pushed at their cores. -/
theorem isPushOff_iff {Q : Placement T} {F : T.Strand ⊕ Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : IsSurfaceOf Q F) {Ψ : ℝ → Space → Space} :
    Q.IsPushOff Ψ ↔ IsSurfacePushOff F
      (Sum.elim (fun _ => Icc 0 1 ×ˢ {0}) fun _ => Icc (0 : ℝ × ℝ) 1) fun u => cubeMap (Ψ u) := by
  have hcd : ContDiff ℝ 1 (uncurry Ψ) ↔
      ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ × ℝ => cubeMap (Ψ p.1) p.2 := by
    constructor <;> intro h
    · exact coords3.contDiff.comp
        (h.comp (contDiff_fst.prodMk (ofCoords3.contDiff.comp contDiff_snd)))
    · have h' := ofCoords3.contDiff.comp
        (h.comp (contDiff_fst.prodMk (coords3.contDiff.comp contDiff_snd)))
      simpa [cubeMap, comp_def, uncurry_def] using h'
  have h0 : (∀ x, Ψ 0 x = x) ↔ ∀ x, cubeMap (Ψ 0) x = x :=
    ⟨fun h x => by simp [cubeMap, h], fun h x => by
      simpa [cubeMap] using congrArg ofCoords3 (h (coords3 x))⟩
  have hd (hΨ : ContDiff ℝ 1 (uncurry Ψ)) (x : ℝ × ℝ × ℝ) :
      deriv (fun η => Ψ η (ofCoords3 x)) 0 = ofCoords3 (deriv (fun u => cubeMap (Ψ u) x) 0) := by
    have h1 : DifferentiableAt ℝ (fun u => cubeMap (Ψ u) x) 0 :=
      ((hcd.1 hΨ).comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero 0
    have h2 := ofCoords3.hasFDerivAt.comp_hasDerivAt 0 h1.hasDerivAt
    simpa [cubeMap, comp_def] using h2.deriv
  constructor
  · rintro ⟨hΨ, hz, hb, hs⟩
    refine ⟨hcd.1 hΨ, h0.1 hz, ?_⟩
    rintro (e | c) q hq
    · obtain ⟨t, s⟩ := q
      obtain ⟨ht, rfl : s = 0⟩ := hq
      have := hb e t ht
      rwa [hF.coreVelocity_eq e ht, ← hF.frame e t ht, ← hF.core e t ht, hd hΨ,
        triple_ofCoords3] at this
    · have := hs c q hq
      rwa [hF.squareDeriv_eq c hq, hF.squareDeriv_eq c hq, ← hF.square c q hq, hd hΨ,
        triple_ofCoords3] at this
  · rintro ⟨hΨ, hz, hp⟩
    refine ⟨hcd.2 hΨ, h0.2 hz, fun e t ht => ?_, fun c q hq => ?_⟩
    · rw [hF.coreVelocity_eq e ht, ← hF.frame e t ht, ← hF.core e t ht, hd (hcd.2 hΨ),
        triple_ofCoords3]
      exact hp (.inl e) (t, 0) ⟨ht, rfl⟩
    · rw [hF.squareDeriv_eq c hq, hF.squareDeriv_eq c hq, ← hF.square c q hq, hd (hcd.2 hΨ),
        triple_ofCoords3]
      exact hp (.inr c) q hq

end Published2.Links.RibbonGraph
