/-
Orientations of the filled cover and of its end.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.SquareEuclidean
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.CoverEnd
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.CoverMap

/-!
# Orientations of the filled cover

One orientation of the cover of the collar agrees on the handles of all twists with the standard
orientation of pairs, since two twists differ at the pair `(1, 0)` by a map with differential the
identity.  With it the filled cover is oriented, the roots of unity keep the orientation, and the
end is oriented by the orientation of the cover of the exterior, with a sign free of the twist.

## Main results

* `Knot.CassonGordon.Collar.exists_coverOrientation`.
* `Knot.CassonGordon.Collar.exists_filledOrientation`.
* `Knot.CassonGordon.Collar.preserves_coverEnd`.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface
  (pairEquiv cornerRot coordOrientation)
open FurtherProofs.RationalSurgery.Manifold3 (realRot)

/-- **The rotations keep the orientation of pairs.** -/
theorem preserves_cornerRot {p : ℕ} [NeZero p] (b : ZMod p) (g : Multiplicative (ZMod p)) :
    (Orientation.ofModel (𝓡 4) coordOrientation).Preserves
      (Orientation.ofModel (𝓡 4) coordOrientation) (cornerRot p b g) := by
  obtain ⟨a, ha⟩ := exists_pow_eq_circle two_ne_zero (ZMod.toCircle g.toAdd)
  obtain ⟨c, hc⟩ := exists_pow_eq_circle two_ne_zero (ZMod.toCircle (b * g.toAdd))
  have hsq : cornerRot p b g = realRot a c * realRot a c := by
    show realRot (ZMod.toCircle g.toAdd) (ZMod.toCircle (b * g.toAdd)) = _
    rw [← SquareSurface.realRot_mul, ← sq, ← sq, ha, hc]
  let L := (cornerRot p b g).toContinuousLinearEquiv
  have hL : 0 < LinearMap.det L.toLinearEquiv.toLinearMap := by
    have e : L.toLinearEquiv.toLinearMap =
        (realRot a c).toLinearEquiv.toLinearMap * (realRot a c).toLinearEquiv.toLinearMap := by
      refine LinearMap.ext fun v => ?_
      show cornerRot p b g v = realRot a c (realRot a c v)
      rw [hsq]
      rfl
    rw [e, map_mul]
    exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero
  have h := Orientation.preserves_ofModel_continuousLinearEquiv L coordOrientation
  rwa [(_root_.Orientation.map_eq_iff_det_pos coordOrientation L.toLinearEquiv
    (Fintype.card_fin _)).2 hL] at h

/-- The change of twist of the handle coordinates. -/
def twistPair (q : ℤ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  pairEquiv ((pairEquiv.symm x).1,
    (pairEquiv.symm x).2 * ((Complex.circleArg (pairEquiv.symm x).1 ^ q : Circle) : ℂ))

/-- The handle coordinates of a twist are those without twist after the change of twist. -/
theorem handleChart_eq_twistPair (q : ℤ) (x : EuclideanSpace ℝ (Fin 4)) :
    handleChart q x = handleChart 0 (twistPair q x) := by
  show handlePoint q (pairEquiv.symm x) = handlePoint 0 (pairEquiv.symm (twistPair q x))
  rw [twistPair, pairEquiv.symm_apply_apply, handlePoint, handlePoint, zpow_zero, Circle.coe_one,
    mul_one]

/-- The change of twist keeps the pair `(1, 0)`. -/
theorem twistPair_one_zero (q : ℤ) :
    twistPair q (pairEquiv (1, 0)) = pairEquiv (1, 0) := by
  rw [twistPair, pairEquiv.symm_apply_apply, zero_mul]

/-- At the pair `(1, 0)` the change of twist has differential the identity. -/
theorem hasFDerivAt_twistPair (q : ℤ) :
    HasFDerivAt (twistPair q) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))
      (pairEquiv (1, 0)) := by
  have hf : ContDiffAt ℝ 1 (fun w : ℂ => ((Complex.circleArg w ^ q : Circle) : ℂ)) 1 :=
    ((Manifold.contMDiff_circle_coe _).comp (1 : ℂ) ((Torus.contMDiff_circle_zpow q _).comp (1 : ℂ)
      (Complex.contMDiffAt_circleArg (n := ∞) one_ne_zero))).contDiffAt.of_le (by simp)
  obtain ⟨f', hf'⟩ : ∃ f', HasFDerivAt
      (fun w : ℂ => ((Complex.circleArg w ^ q : Circle) : ℂ)) f' (1 : ℂ) :=
    ⟨_, (hf.differentiableAt one_ne_zero).hasFDerivAt⟩
  have h1 : (Complex.circleArg 1 : Circle) = 1 := by simpa using Complex.circleArg_coe 1
  have hg : HasFDerivAt
      (fun z : ℂ × ℂ => (z.1, z.2 * ((Complex.circleArg z.1 ^ q : Circle) : ℂ)))
      (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (1, 0) := by
    have hm := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((1 : ℂ), (0 : ℂ)))).mul
      (hf'.comp ((1 : ℂ), (0 : ℂ)) hasFDerivAt_fst)
    refine (HasFDerivAt.prodMk hasFDerivAt_fst hm).congr_fderiv ?_
    ext v <;> simp [h1]
  have h := pairEquiv.hasFDerivAt.comp (pairEquiv (1, 0))
    (HasFDerivAt.comp (pairEquiv (1, 0)) (by rwa [pairEquiv.symm_apply_apply])
      pairEquiv.symm.hasFDerivAt)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  exact pairEquiv.apply_symm_apply v

/-- A map with differential the identity at a point keeps every constant orientation there. -/
theorem preservesAt_of_hasFDerivAt_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))) {f : E → E} {x : E}
    (h : HasFDerivAt f (ContinuousLinearMap.id ℝ E) x) :
    (Orientation.ofModel 𝓘(ℝ, E) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, E) o) f x := by
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, h.fderiv]
    rfl
  · exact (Orientation.reindex_finCongr_self _ _).trans
      (Manifold.Orientation.map_refl_apply (V := E) _)

/-- At the pair `(1, 0)` the change of twist keeps every constant orientation. -/
theorem preservesAt_twistPair (q : ℤ) (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    (Orientation.ofModel (𝓡 4) o).PreservesAt (Orientation.ofModel (𝓡 4) o) (twistPair q)
      (pairEquiv (1, 0)) :=
  preservesAt_of_hasFDerivAt_id o (hasFDerivAt_twistPair q)

/-- The pairs with non-zero first entry form a connected set. -/
theorem isPreconnected_handleDomain :
    IsPreconnected (handleDomain : Set (EuclideanSpace ℝ (Fin 4))) := by
  have h : IsPreconnected (({0}ᶜ : Set ℂ) ×ˢ (univ : Set ℂ)) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex])
      (0 : ℂ)).isPreconnected.prod isPreconnected_univ
  convert h.image _ pairEquiv.continuous.continuousOn using 1
  ext x
  refine ⟨fun hx => ⟨pairEquiv.symm x, ⟨hx, mem_univ _⟩, pairEquiv.apply_symm_apply x⟩, ?_⟩
  rintro ⟨z, ⟨hz, -⟩, rfl⟩
  show (pairEquiv.symm (pairEquiv z)).1 ≠ 0
  rw [pairEquiv.symm_apply_apply]
  exact hz

namespace Collar

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) 1 N] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [IsManifold (𝓡 4) 1 W]
  (p : ℕ) [NeZero p] {β : Belt N} (col : Collar β W)

omit [T2Space N] [IsManifold (𝓡 3) 1 N] in
/-- **An orientation of the cover agreeing with the pairs on all handles.** -/
theorem exists_coverOrientation (oW : Manifold.Orientation (𝓡 4) W) :
    ∃ oC : Manifold.Orientation (𝓡 4) (RootSpace p col.angle),
      (∀ (q : ℤ), ∀ x ∈ handleDomain,
        (Orientation.ofModel (𝓡 4) coordOrientation).PreservesAt oC (col.handleMap p q) x) ∧
      ∀ g : Multiplicative (ZMod p),
        oC.Preserves oC (g • · : RootSpace p col.angle → RootSpace p col.angle) := by
  set o₀ := RootSpace.orientation (p := p) (f := col.angle) oW
  have hx₀ : pairEquiv ((1 : ℂ), (0 : ℂ)) ∈ handleDomain := by
    show (pairEquiv.symm (pairEquiv ((1 : ℂ), (0 : ℂ)))).1 ≠ 0
    rw [pairEquiv.symm_apply_apply]
    exact one_ne_zero
  have key : ∀ oC : Manifold.Orientation (𝓡 4) (RootSpace p col.angle),
      (Orientation.ofModel (𝓡 4) coordOrientation).PreservesAt oC (col.handleMap p 0)
        (pairEquiv (1, 0)) →
      ∀ (q : ℤ), ∀ x ∈ handleDomain,
        (Orientation.ofModel (𝓡 4) coordOrientation).PreservesAt oC (col.handleMap p q) x := by
    intro oC h q
    have hloc : ∀ x ∈ handleDomain,
        IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (col.handleMap p q) x :=
      fun x hx => col.isLocalDiffeomorphAt_handleMap p q hx
    have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (twistPair q) (pairEquiv (1, 0)) :=
      (hasFDerivAt_twistPair q).differentiableAt.mdifferentiableAt
    have hq : (Orientation.ofModel (𝓡 4) coordOrientation).PreservesAt oC (col.handleMap p q)
        (pairEquiv (1, 0)) := by
      rw [show col.handleMap p q = col.handleMap p 0 ∘ twistPair q from
        funext fun x => congrArg (col.beltLift p) (handleChart_eq_twistPair q x)]
      refine Orientation.PreservesAt.comp ?_ (preservesAt_twistPair q _) ?_ hd <;>
        rw [twistPair_one_zero]
      · exact h
      · exact ((col.isLocalDiffeomorphAt_handleMap p 0 hx₀).contMDiffAt).mdifferentiableAt (by simp)
    rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.ofModel (𝓡 4) coordOrientation)
      oC (show (1 : WithTop ℕ∞) ≤ ∞ by simp) isPreconnected_handleDomain hloc with h' | h'
    · exact h'
    · exact absurd (h' _ hx₀) hq.not_neg
  rcases Orientation.preservesAt_or_neg (Orientation.ofModel (𝓡 4) coordOrientation) o₀
      (((col.isLocalDiffeomorphAt_handleMap p 0 hx₀).mfderivToContinuousLinearEquiv
        (by simp)).bijective) with h | h
  · exact ⟨o₀, key o₀ h, RootSpace.preserves_smul oW⟩
  · exact ⟨-o₀, key (-o₀) h, fun g y => (RootSpace.preserves_smul oW g y).neg⟩

variable (q : ℤ)

/-- The cover of the exterior times the line in the cover of the collar, shifted by the profile:
the end before filling. -/
def shiftedLift (x : ↥(β.coverExterior p) × ℝ) : RootSpace p col.angle :=
  col.lift p (x.1.1, x.2 - logProfile p x.1)

omit [IsManifold (𝓡 3) 1 N] [IsManifold (𝓡 4) 1 W] in
/-- The shifted lift is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shiftedLift :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (col.shiftedLift p) := fun x =>
  IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := col.lift p)
    (IsLocalDiffeomorphAt.comp ((𝓡 3).prod 𝓘(ℝ, ℝ)) _
      (g := Prod.map (Subtype.val : ↥(β.coverExterior p) → _) id)
      ((timeShift (β := β) p).isLocalDiffeomorph x)
      ((Manifold.isLocalDiffeomorph_subtype_val (β.coverExterior p) _).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)))
    (col.isLocalDiffeomorph_lift p _)

omit [IsManifold (𝓡 3) 1 N] [IsManifold (𝓡 4) 1 W] in
/-- The shifted lift keeps or reverses an orientation throughout. -/
theorem preserves_shiftedLift_or_neg [PreconnectedSpace ↥β.exterior]
    (oE : Manifold.Orientation (𝓡 3) ↥(β.coverExterior p))
    (oC : Manifold.Orientation (𝓡 4) (RootSpace p col.angle)) :
    (oE.prod lineOrientation).Preserves oC (col.shiftedLift p) ∨
      (oE.prod lineOrientation).Preserves (-oC) (col.shiftedLift p) := by
  have := β.preconnectedSpace_coverExterior p
  exact (Orientation.forall_preservesAt_or_forall_neg (oE.prod lineOrientation) oC
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp) isPreconnected_univ
      fun x _ => col.isLocalDiffeomorph_shiftedLift p x).imp
    (fun h x => h x (mem_univ x)) (fun h x => h x (mem_univ x))

omit [T2Space N] [IsManifold (𝓡 3) 1 N] [IsManifold (𝓡 4) 1 W] in
/-- **The orientation of the filled cover.** -/
theorem exists_filledOrientation {oC : Manifold.Orientation (𝓡 4) (RootSpace p col.angle)}
    (hC : ∀ x ∈ handleDomain,
      (Orientation.ofModel (𝓡 4) coordOrientation).PreservesAt oC (col.handleMap p q) x)
    (hG : ∀ g : Multiplicative (ZMod p),
      oC.Preserves oC (g • · : RootSpace p col.angle → RootSpace p col.angle)) :
    ∃ o : Manifold.Orientation (𝓡 4) (col.Filled p q),
      (Orientation.ofModel (𝓡 4) coordOrientation).Preserves o (col.handle p q).inl ∧
      oC.Preserves o (col.handle p q).inr ∧
      ∀ g : Multiplicative (ZMod p),
        o.Preserves o (g • · : col.Filled p q → col.Filled p q) := by
  have hD := col.isSmooth_handle p q
  obtain ⟨o, hl, hr⟩ := OpenGluing.exists_orientation (D := col.handle p q)
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun x hx => (hD.2 x hx).of_le (by simp)⟩
    (Orientation.ofModel (𝓡 4) coordOrientation) oC fun x hx => by
      rw [col.handle_U p q] at hx
      rw [col.handle_σ p q]
      exact hC x hx
  refine ⟨o, hl, hr, fun g y => ?_⟩
  have hg := (col.contMDiff_smul_filled p q g).mdifferentiable (by simp)
  obtain ⟨x | x, rfl⟩ := (col.handle p q).surjective_proj y
  · have hi := (OpenGluing.contMDiff_inl hD).mdifferentiable (by simp)
    show o.PreservesAt o _ ((col.handle p q).inl x)
    refine Orientation.PreservesAt.of_comp_right (hl x) ?_ (hg _) (hi x)
    refine Orientation.PreservesAt.comp (g := (col.handle p q).inl)
      (f := cornerRot p ((-q : ℤ) : ZMod p) g) (hl _) (preserves_cornerRot _ g x) (hi _) ?_
    exact (cornerRot p ((-q : ℤ) : ZMod p)
      g).toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
  · have hi := (OpenGluing.contMDiff_inr hD).mdifferentiable (by simp)
    show o.PreservesAt o _ ((col.handle p q).inr x)
    refine Orientation.PreservesAt.of_comp_right (hr x) ?_ (hg _) (hi x)
    refine (Orientation.PreservesAt.comp (g := (col.handle p q).inr)
      (f := fun z : RootSpace p col.angle => g • z) (hr _) (hG g x) (hi _)
      ((RootSpace.contMDiff_smul g).mdifferentiable (by simp) x)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (col.smul_inr p q g z).symm)

omit [IsManifold (𝓡 3) 1 N] [IsManifold (𝓡 4) 1 W] in
/-- **The end keeps the orientations** which the shifted lift keeps. -/
theorem preserves_coverEnd [PreconnectedSpace ↥β.exterior]
    {oE : Manifold.Orientation (𝓡 3) ↥(β.coverExterior p)}
    {oL : Manifold.Orientation (𝓡 3) (β.Surface p q)}
    {oC : Manifold.Orientation (𝓡 4) (RootSpace p col.angle)}
    {oF : Manifold.Orientation (𝓡 4) (col.Filled p q)}
    (hL : oE.Preserves oL (β.turning p q).inr)
    (hF : oC.Preserves oF (col.handle p q).inr)
    (hS : (oE.prod lineOrientation).Preserves oC (col.shiftedLift p)) :
    (oL.prod lineOrientation).Preserves oF (col.coverEnd p q) := by
  have hd := col.isLocalDiffeomorph_coverEnd p q
  have hi := (OpenGluing.contMDiff_inr (β.isSmooth_turning p q)).mdifferentiable (by simp)
  have hj := (OpenGluing.contMDiff_inr (col.isSmooth_handle p q)).mdifferentiable (by simp)
  have hext : ∀ (y : ↥(β.coverExterior p)) (t : ℝ),
      (oL.prod lineOrientation).PreservesAt oF (col.coverEnd p q)
        ((β.turning p q).inr y, t) := by
    intro y t
    refine Orientation.PreservesAt.of_comp_right (o := oE.prod lineOrientation)
      (j := Prod.map (β.turning p q).inr (id : ℝ → ℝ)) (w := (y, t))
      (Orientation.PreservesAt.prodMap (hL y) (Orientation.preservesAt_id _ t) (hi y)
        mdifferentiableAt_id) ?_ ((hd _).contMDiffAt.mdifferentiableAt (by simp))
      ((hi y).prodMap mdifferentiableAt_id)
    exact (Orientation.PreservesAt.comp (g := (col.handle p q).inr) (f := col.shiftedLift p)
      (hF _) (hS (y, t)) (hj _)
      (((col.isLocalDiffeomorph_shiftedLift p) (y, t)).contMDiffAt.mdifferentiableAt
        (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (col.coverEnd_inr p q z.1 z.2).symm)
  have := β.preconnectedSpace_surface p q
  intro x
  rcases Orientation.forall_preservesAt_or_forall_neg (oL.prod lineOrientation) oF
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp) isPreconnected_univ (fun z _ => hd z) with h | h
  · exact h x (mem_univ x)
  · let y : ↥(β.coverExterior p) := ⟨β.lift p (2, 1),
      (β.lift_mem_coverExterior_iff p _).2 (by norm_num)⟩
    exact absurd (h ((β.turning p q).inr y, 0) (mem_univ _)) (hext y 0).not_neg

end Collar

end FurtherProofs.RationalSurgery.Knot.CassonGordon
