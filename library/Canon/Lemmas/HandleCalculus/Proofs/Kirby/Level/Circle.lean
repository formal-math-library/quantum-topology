/-
A dotted circle brought to a parallel in its tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Lift
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# A dotted circle as a parallel

In a diagram read off a system of tubes the dotted circle of a component of the surgery link may
be replaced by a parallel in its tube, turned, reversed and framed by a constant normal direction,
as long as the system keeps off the parallels in between.

## Main definitions

* `HandleCalculus.parallelCurve`, `HandleCalculus.parallelField`: the circles and their fields.

## Main results

* `HandleCalculus.exists_areMoveRelated_parallel`
-/

noncomputable section

open Set Function Real Filter
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree IsFraming
  HasPushOffLinking)
open Canon.SpatialFramedLink (FitsAt replace)

namespace HandleCalculus

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parallel of the tube at the point `w`, turned by `u₀` and run at the speed `e`. -/
def parallelCurve (τ : ℝ × ℂ → E3) (e u₀ : ℝ) (w : ℂ) (t : ℝ) : E3 := τ (u₀ + e * t, w)

/-- The normal direction `z` along a parallel. -/
def parallelField (τ : ℝ × ℂ → E3) (e u₀ : ℝ) (w z : ℂ) (t : ℝ) : E3 :=
  fderiv ℝ τ (u₀ + e * t, w) ((0 : ℝ), z)

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3}

/-- The parallels are regular and embedded, and a normal direction frames them. -/
theorem parallel_spec (h : F.toLink.IsOpenTubeFamily τ) (a : Fin F.numComponents) {e : ℝ}
    (he : e = 1 ∨ e = -1) (u₀ : ℝ) (w : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ContDiff ℝ ∞ (parallelCurve (τ a) e u₀ w) ∧ Periodic (parallelCurve (τ a) e u₀ w) 1 ∧
      (∀ t, deriv (parallelCurve (τ a) e u₀ w) t ≠ 0) ∧
      (∀ s t, parallelCurve (τ a) e u₀ w s = parallelCurve (τ a) e u₀ w t →
        ∃ k : ℤ, t = s + k) ∧
      IsFraming (parallelCurve (τ a) e u₀ w) (parallelField (τ a) e u₀ w z) := by
  have hper : ∀ (n : ℤ) (x : ℝ) (y : ℂ), τ a (x + n, y) = τ a (x, y) := fun n x y => by
    simpa using (show Periodic (fun x => τ a (x, y)) 1 from fun x => h.periodic a x y).int_mul n x
  have hc : ContDiff ℝ ∞ (parallelCurve (τ a) e u₀ w) :=
    (h.smooth a).comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => ((u₀ + e * t, w) : ℝ × ℂ))
  have hd : ∀ t, deriv (parallelCurve (τ a) e u₀ w) t = fderiv ℝ (τ a) (u₀ + e * t, w) (e, 0) :=
    fun t => (((h.smooth a).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((((hasDerivAt_id' t).const_mul e).const_add u₀).prodMk
        (hasDerivAt_const t w))).deriv.trans (by simp)
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨n, hn⟩ : ∃ n : ℤ, e = n := by
    rcases he with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  refine ⟨hc, fun t => ?_, fun t e' => ?_, fun s t e' => ?_, ?_, fun t => ?_, fun t c e' => ?_⟩
  · show τ a (u₀ + e * (t + 1), w) = τ a (u₀ + e * t, w)
    rw [show u₀ + e * (t + 1) = u₀ + e * t + n by rw [← hn]; ring, hper]
  · rw [hd] at e'
    exact he0 (congrArg Prod.fst ((h.deriv_bijective a _).1 (e'.trans (map_zero _).symm)))
  · obtain ⟨-, -, k, hk⟩ := h.eq_imp a a _ _ e'
    rcases he with rfl | rfl
    · exact ⟨k, by simp at hk; linarith⟩
    · refine ⟨-k, ?_⟩
      push_cast
      simp at hk
      linarith
  · exact ((((h.smooth a).fderiv_right (m := ∞) (by simp)).comp
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => ((u₀ + e * t, w) : ℝ × ℂ)))).clm_apply contDiff_const
  · have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := τ a) (x := ((u₀ + e * t, w) : ℝ × ℂ))
      (((n : ℝ), (0 : ℂ)))
    rw [show (fun p : ℝ × ℂ => τ a (p + ((n : ℝ), (0 : ℂ)))) = τ a from funext fun p => by
      show τ a (p.1 + n, p.2 + 0) = _
      rw [add_zero, hper]] at h1
    show fderiv ℝ (τ a) (u₀ + e * (t + 1), w) _ = fderiv ℝ (τ a) (u₀ + e * t, w) _
    rw [h1, Prod.mk_add_mk, add_zero, ← hn]
    ring_nf
  · rw [hd, ← map_smul] at e'
    exact hz (by simpa using congrArg Prod.snd ((h.deriv_bijective a _).1 e'))

/-- The push-offs of a framed component are eventually off it. -/
theorem eventually_areDisjointLoops_transversal {v : ℝ → E3} {b : Fin F.numComponents}
    (hf : IsFraming (F.curve b) v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Canon.AreDisjointLoops (F.curve b) fun t => F.curve b t + ε • v t := by
  classical
  let F' : SpatialFramedLink := ⟨F.toLink, update F.framing b v, fun c => by
    rcases eq_or_ne c b with rfl | hc
    · simpa using hf
    · simpa [hc] using F.isFraming c⟩
  simpa [F'] using F'.eventually_areDisjointLoops_pushOff_framing b

/-- A normal direction along the core, run either way, has the framing number of the tube. -/
theorem hasPushOffLinking_parallel (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (a : Fin F.numComponents) {e : ℝ} (he : e = 1 ∨ e = -1) {z : ℂ} (hz : z ≠ 0) :
    HasPushOffLinking (parallelCurve (τ a) e 0 0) (parallelField (τ a) e 0 0 z)
      (F.framingNumber a) := by
  set y : ℝ → ℂ := fun u => Complex.exp ((u : ℂ) * Complex.log z)
  have hy : ∀ u, y u ≠ 0 := fun u => Complex.exp_ne_zero _
  have hfr : ∀ u, IsFraming (F.curve a) fun t => fderiv ℝ (τ a) (t, 0) ((0 : ℝ), y u) := fun u =>
    hτ.1.isFraming_transversal a (hy u)
  have hW : ContDiff ℝ ∞ (uncurry fun u t => fderiv ℝ (τ a) (t, 0) ((0 : ℝ), y u)) :=
    (((hτ.1.smooth a).fderiv_right (m := ∞) (by simp)).comp
      (contDiff_snd.prodMk contDiff_const)).clm_apply (contDiff_const.prodMk
        (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
          contDiff_const)))
  have h1 : HasPushOffLinking (F.curve a) (fun t => fderiv ℝ (τ a) (t, 0) ((0 : ℝ), z))
      (F.framingNumber a) := by
    have h0 := HasPushOffLinking.of_family (Γ := fun _ => F.curve a)
      (W := fun u t => fderiv ℝ (τ a) (t, 0) ((0 : ℝ), y u)) ((F.smooth a).comp contDiff_snd) hW
      (fun _ => F.periodic a) (fun _ s t e => (F.eq_imp a a s t e).2) (fun _ => F.deriv_ne_zero a)
      hfr (k := F.framingNumber a) (by
        have := hτ.hasPushOffLinking a
        unfold Canon.Link.tubeVector at this
        simpa [y] using this)
    simpa [y, Complex.exp_log hz] using h0
  rcases he with rfl | rfl
  · rw [show parallelCurve (τ a) 1 0 0 = F.curve a from funext fun t => by
      simp [parallelCurve, hτ.1.core],
      show parallelField (τ a) 1 0 0 z = fun t => fderiv ℝ (τ a) (t, 0) ((0 : ℝ), z) from
        funext fun t => by simp [parallelField]]
    exact h1
  · rw [show parallelCurve (τ a) (-1) 0 0 = fun t => F.curve a (-t) from funext fun t => by
      simp [parallelCurve, hτ.1.core],
      show parallelField (τ a) (-1) 0 0 z = fun t => fderiv ℝ (τ a) (-t, 0) ((0 : ℝ), z) from
        funext fun t => by simp [parallelField]]
    have hf : IsFraming (F.curve a) fun t => fderiv ℝ (τ a) (t, 0) ((0 : ℝ), z) :=
      hτ.1.isFraming_transversal a hz
    exact HasPushOffLinking.comp_neg (γ := F.curve a)
      (v := fun t => fderiv ℝ (τ a) (t, 0) ((0 : ℝ), z))
      (eventually_areDisjointLoops_transversal hf) h1

variable {Y : ClosedOrientedManifold 3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier} {m : ℕ} {T : Fin m → ℝ × ℂ → Y.carrier}

/-- **A dotted circle becomes a parallel** when the tubes keep off the parallels up to it. -/
theorem exists_areMoveRelated_parallel (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (h : IsReadable F ψ T)
    (a : Fin F.numComponents) {e : ℝ} (he : e = 1 ∨ e = -1) (u₀ : ℝ) {ρ : ℝ → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ρ 0 = 0) {z : ℂ} (hz : z ≠ 0)
    (hfree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t l x,
      τ a (s * u₀ + e * t, ρ s) ≠ (readLink g h).curve l x) :
    ∃ hfit : FitsAt (readPair g h) (Fin.castAdd m a) (parallelCurve (τ a) e u₀ (ρ 1))
        (parallelField (τ a) e u₀ (ρ 1) z),
      AreMoveRelated (readPair g h) (pairDots (isApart_readLink g h)) (replace hfit)
        (pairDots (isApart_readLink g h)) := by
  set P := readPair g h
  set j : Fin P.numComponents := Fin.castAdd m a
  set S := smoothTransition
  have hS : ∀ u, S u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  set C : ℝ → ℝ → E3 := fun u => parallelCurve (τ a) e (S u * u₀) (ρ (S u))
  set W : ℝ → ℝ → E3 := fun u => parallelField (τ a) e (S u * u₀) (ρ (S u)) z
  have hfit : ∀ u, FitsAt P j (C u) (W u) := fun u => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := parallel_spec g.tubes a he (S u * u₀) (ρ (S u)) hz
    refine ⟨h1, h2, h3, h4, fun k hk s t => ?_, h5⟩
    induction k using Fin.addCases with
    | left b =>
      intro e'
      have e' := e'.trans ((congrFun (SpatialFramedLink.join_curve_left
        (isApart_readLink g h) b) t).trans (g.tubes.core b t).symm)
      exact hk (congrArg (Fin.castAdd m) (g.tubes.eq_imp _ _ _ _ e').1.symm)
    | right l =>
      intro e'
      exact hfree _ (hS u) s l t
        (e'.trans (congrFun (SpatialFramedLink.join_curve_right (isApart_readLink g h) l) t))
  have hinner : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((S p.1 * u₀ + e * p.2, ρ (S p.1)) : ℝ × ℂ) :=
    (((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).add
      (contDiff_const.mul contDiff_snd)).prodMk (hρ.comp (smoothTransition.contDiff.comp contDiff_fst))
  have hC : ContDiff ℝ ∞ (uncurry C) := (g.tubes.smooth a).comp hinner
  have hW : ContDiff ℝ ∞ (uncurry W) :=
    (((g.tubes.smooth a).fderiv_right (m := ∞) (by simp)).comp hinner).clm_apply contDiff_const
  have hS0 : S 0 = 0 := smoothTransition.zero
  have hS1 : S 1 = 1 := smoothTransition.one
  have h1C : C 1 = parallelCurve (τ a) e u₀ (ρ 1) := by simp [C, hS1]
  have h1W : W 1 = parallelField (τ a) e u₀ (ρ 1) z := by simp [W, hS1]
  have hfit₁ : FitsAt P j (parallelCurve (τ a) e u₀ (ρ 1)) (parallelField (τ a) e u₀ (ρ 1) z) :=
    h1C ▸ h1W ▸ hfit 1
  classical
  refine ⟨hfit₁, AreMoveRelated.trans (U' := replace (hfit 0)) (s' := pairDots _) ?_
    (areMoveRelated_of_isIsotopicVia (SpatialFramedLink.isIsotopicVia_replace hC hW hfit (hfit 0)
      hfit₁ rfl rfl h1C h1W) fun _ => Iff.rfl)⟩
  -- the core run either way, framed by the direction
  have h0C : C 0 = parallelCurve (τ a) e 0 0 := by simp [C, hS0, hρ0]
  have h0W : W 0 = parallelField (τ a) e 0 0 z := by simp [W, hS0, hρ0]
  refine areMoveRelated_of_isotopicB (U' := replace (hfit 0)) (Equiv.refl _)
    (update (fun _ => false) j (decide (e = -1))) (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun k t => ?_))
    (fun k => ?_) fun _ => Iff.rfl
  · show Knot.stereoInv (P.curve k ((2 * π)⁻¹ * Knot.Link.flip (update (fun _ => false) j (decide (e = -1)) k) t)) =
      Knot.stereoInv ((replace (hfit 0)).curve k ((2 * π)⁻¹ * t))
    change Fin P.numComponents at k
    by_cases hk : k = j
    · subst hk
      refine congrArg _ ?_
      rw [SpatialFramedLink.replace_curve_self, congrFun h0C, update_self]
      refine (congrFun (SpatialFramedLink.join_curve_left (isApart_readLink g h) a) _).trans ?_
      show F.curve a _ = τ a (0 + e * _, 0)
      rw [g.tubes.core]
      rcases he with rfl | rfl
      · norm_num [Knot.Link.flip]
      · norm_num [Knot.Link.flip]
    · rw [SpatialFramedLink.replace_curve_of_ne _ hk, update_of_ne hk]
      rfl
  · refine (replace (hfit 0)).framingNumber_eq_of_hasPushOffLinking k ?_
    show HasPushOffLinking _ _ (P.framingNumber k)
    change Fin P.numComponents at k
    by_cases hk : k = j
    · subst hk
      rw [SpatialFramedLink.replace_curve_self, SpatialFramedLink.replace_framing_self, h0C, h0W,
        show P.framingNumber j = F.framingNumber a from
          SpatialFramedLink.framingNumber_join_left _ a]
      exact hasPushOffLinking_parallel hτ a he hz
    · rw [SpatialFramedLink.replace_curve_of_ne _ hk, SpatialFramedLink.replace_framing_of_ne _ hk]
      exact P.hasPushOffLinking_framingNumber k

end HandleCalculus

end
