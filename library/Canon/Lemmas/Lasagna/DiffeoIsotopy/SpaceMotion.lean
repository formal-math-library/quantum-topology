/-
Smooth families of injective immersions of space, moving links, and their linearisation.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy

/-!
# Motions of space

A motion over a space of parameters is a smooth family of injective immersions of `ℝ³`.  It
carries a link of space to a family of links.
Shrinking towards the origin joins a motion to the motion of its linear parts, by a motion in one
parameter more.

## Main definitions and results

* `Lasagna.SpaceMotion`, `Lasagna.SpaceMotion.reparam`, `Lasagna.SpaceMotion.comp`;
* `Lasagna.SpaceMotion.linear`: a family of injective linear maps;
* `Lasagna.SpaceMotion.shrink`: `(s, p) ↦ s • f 0 + s⁻¹ • (f (s • ·) - f 0)`, extended to `s = 0`;
* `Lasagna.SpaceMotion.concat`: one motion after another;
* `Lasagna.SpaceMotion.move`, `Lasagna.SpaceMotion.isLinkFamily_move`.
-/

open scoped Manifold ContDiff
open Knot Function

noncomputable section

namespace Lasagna

variable {n : ℕ} {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P']

/-- A smooth family of injective immersions of `ℝ³`. -/
structure SpaceMotion (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The map at a parameter. -/
  toFun : P → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The maps are smooth in the parameter and the point together. -/
  contDiff' : ContDiff ℝ ∞ fun x : P × EuclideanSpace ℝ (Fin 3) => toFun x.1 x.2
  /-- Each map is injective. -/
  injective' : ∀ p, Injective (toFun p)
  /-- Each map is an immersion. -/
  fderiv_injective' : ∀ p x, Injective (fderiv ℝ (toFun p) x)

namespace SpaceMotion

theorem contDiff_apply (G : SpaceMotion P) (p : P) : ContDiff ℝ ∞ (G.toFun p) :=
  G.contDiff'.comp (contDiff_const.prodMk contDiff_id)

/-- A motion with its parameter substituted. -/
def reparam (G : SpaceMotion P) (φ : P' → P) (hφ : ContDiff ℝ ∞ φ) : SpaceMotion P' where
  toFun p := G.toFun (φ p)
  contDiff' := G.contDiff'.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd)
  injective' _ := G.injective' _
  fderiv_injective' _ := G.fderiv_injective' _

/-- Two motions, one after the other. -/
def comp (G' : SpaceMotion P') (G : SpaceMotion P) : SpaceMotion (P' × P) where
  toFun p x := G'.toFun p.1 (G.toFun p.2 x)
  contDiff' := G'.contDiff'.comp (f := fun x : (P' × P) × EuclideanSpace ℝ (Fin 3) =>
      (x.1.1, G.toFun x.1.2 x.2)) ((contDiff_fst.comp contDiff_fst).prodMk
      (G.contDiff'.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
  injective' p := (G'.injective' p.1).comp (G.injective' p.2)
  fderiv_injective' p x := by
    have h := fderiv_comp x ((G'.contDiff_apply p.1).differentiable (by simp) (G.toFun p.2 x))
      ((G.contDiff_apply p.2).differentiable (by simp) x)
    show Injective (fderiv ℝ (G'.toFun p.1 ∘ G.toFun p.2) x)
    rw [h, ContinuousLinearMap.coe_comp]
    exact (G'.fderiv_injective' _ _).comp (G.fderiv_injective' _ _)

/-- The motion by a smooth family of injective linear maps. -/
def linear (D : P → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hD : ContDiff ℝ ∞ D) (hinj : ∀ p, Injective (D p)) : SpaceMotion P where
  toFun p x := D p x
  contDiff' := (hD.comp contDiff_fst).clm_apply contDiff_snd
  injective' := hinj
  fderiv_injective' p x := by
    show Injective (fderiv ℝ (D p) x)
    rw [(D p).fderiv]
    exact hinj p

section Shrink

variable (G : SpaceMotion P)

/-- The mean differential of a map of the motion along the segment from the origin to `w`. -/
def meanDeriv (p : P) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Hadamard.meanFDeriv (G.toFun p) w

theorem contDiff_meanDeriv :
    ContDiff ℝ ∞ fun x : P × EuclideanSpace ℝ (Fin 3) => G.meanDeriv x.1 x.2 := by
  refine contDiff_intervalIntegral_of_contDiff
    (ψ := fun (x : P × EuclideanSpace ℝ (Fin 3)) s => fderiv ℝ (G.toFun x.1) (s • x.2)) ?_
  exact ContDiff.fderiv (f := fun (y : (P × EuclideanSpace ℝ (Fin 3)) × ℝ) => G.toFun y.1.1)
    (g := fun y => y.2 • y.1.2) (n := ∞)
    (G.contDiff'.comp (((contDiff_fst.comp contDiff_fst).comp contDiff_fst).prodMk contDiff_snd))
    (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)) (by simp)

/-- The shrunk maps, written without dividing. -/
def shrinkFun (q : ℝ × P) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  q.1 • G.toFun q.2 0 + G.meanDeriv q.2 (q.1 • u) u

theorem shrinkFun_of_ne_zero {s : ℝ} (hs : s ≠ 0) (p : P) (u : EuclideanSpace ℝ (Fin 3)) :
    G.shrinkFun (s, p) u = s • G.toFun p 0 + s⁻¹ • (G.toFun p (s • u) - G.toFun p 0) := by
  have h := Hadamard.meanFDeriv_apply (G.contDiff_apply p) (s • u)
  rw [map_smul] at h
  simp only [shrinkFun, meanDeriv]
  rw [← h, inv_smul_smul₀ hs]

@[simp] theorem shrinkFun_zero (p : P) (u : EuclideanSpace ℝ (Fin 3)) :
    G.shrinkFun (0, p) u = fderiv ℝ (G.toFun p) 0 u := by
  simp [shrinkFun, meanDeriv, Hadamard.meanFDeriv_zero]

theorem hasFDerivAt_shrinkFun (s : ℝ) (p : P) (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (G.shrinkFun (s, p)) (fderiv ℝ (G.toFun p) (s • u)) u := by
  by_cases hs : s = 0
  · subst hs
    rw [funext (G.shrinkFun_zero p), zero_smul]
    exact (fderiv ℝ (G.toFun p) 0).hasFDerivAt
  · rw [funext (G.shrinkFun_of_ne_zero hs p)]
    have h := ((((G.contDiff_apply p).differentiable (by simp) (s • u)).hasFDerivAt).comp u
      ((hasFDerivAt_id u).const_smul s)).sub_const (G.toFun p 0) |>.const_smul s⁻¹ |>.const_add
      (s • G.toFun p 0)
    refine h.congr_fderiv ?_
    ext v
    simp [smul_smul, inv_mul_cancel₀ hs]

/-- The motion shrunk towards the origin: at `s = 1` it is the motion, at `s = 0` the motion of
the linear parts at the origin. -/
def shrink : SpaceMotion (ℝ × P) where
  toFun := G.shrinkFun
  contDiff' := by
    have h0 : ContDiff ℝ ∞ fun x : (ℝ × P) × EuclideanSpace ℝ (Fin 3) => G.toFun x.1.2 0 :=
      G.contDiff'.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_const)
    have hm : ContDiff ℝ ∞ fun x : (ℝ × P) × EuclideanSpace ℝ (Fin 3) =>
        G.meanDeriv x.1.2 (x.1.1 • x.2) :=
      G.contDiff_meanDeriv.comp ((contDiff_snd.comp contDiff_fst).prodMk
        ((contDiff_fst.comp contDiff_fst).smul contDiff_snd))
    exact ((contDiff_fst.comp contDiff_fst).smul h0).add (hm.clm_apply contDiff_snd)
  injective' := by
    rintro ⟨s, p⟩ u v h
    by_cases hs : s = 0
    · subst hs
      rw [G.shrinkFun_zero, G.shrinkFun_zero] at h
      exact G.fderiv_injective' _ _ h
    · rw [G.shrinkFun_of_ne_zero hs, G.shrinkFun_of_ne_zero hs, add_right_inj] at h
      exact smul_right_injective _ hs
        (G.injective' p (sub_left_injective (smul_right_injective _ (inv_ne_zero hs) h)))
  fderiv_injective' q u := by
    rw [(G.hasFDerivAt_shrinkFun q.1 q.2 u).fderiv]
    exact G.fderiv_injective' _ _

theorem shrink_one (p : P) (u : EuclideanSpace ℝ (Fin 3)) :
    G.shrink.toFun (1, p) u = G.toFun p u := by
  show G.shrinkFun (1, p) u = _
  simp [G.shrinkFun_of_ne_zero one_ne_zero]

theorem shrink_zero (p : P) (u : EuclideanSpace ℝ (Fin 3)) :
    G.shrink.toFun (0, p) u = fderiv ℝ (G.toFun p) 0 u :=
  G.shrinkFun_zero p u

/-- Where the motion is the identity, so is the shrunk motion. -/
theorem shrink_of_eq_id {p : P} (h : G.toFun p = id) (s : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    G.shrink.toFun (s, p) u = u := by
  by_cases hs : s = 0
  · subst hs
    rw [G.shrink_zero, h, fderiv_id]
    rfl
  · show G.shrinkFun (s, p) u = u
    rw [G.shrinkFun_of_ne_zero hs, h]
    simp [smul_smul, inv_mul_cancel₀ hs]

end Shrink

/-- The link moved by a map of the motion. -/
def move (G : SpaceMotion P) (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (p : P) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  M.map (G.toFun p) (G.contDiff_apply p).contMDiff (G.injective' p) fun x => by
    rw [mfderiv_eq_fderiv]
    exact G.fderiv_injective' p x

@[simp] theorem move_apply (G : SpaceMotion P) (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (p : P) (i : Fin n) (t : ℝ) : G.move M p i t = G.toFun p (M i t) := rfl

/-- Moving a link gives a smooth family. -/
theorem isLinkFamily_move (G : SpaceMotion P) (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Link.IsLinkFamily (G.move M) := by
  intro i
  exact G.contDiff'.contMDiff.comp
    (contMDiff_fst.prodMk_space ((M.contMDiff i).comp contMDiff_snd))

/-- A map of the motion that is the identity moves no link. -/
theorem move_eq_self (G : SpaceMotion P) (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {p : P}
    (h : ∀ x, G.toFun p x = x) : G.move M p = M :=
  Link.ext fun i t => h (M i t)

/-- Motions with the same map move a link alike. -/
theorem move_congr (G : SpaceMotion P) (G' : SpaceMotion P')
    (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {p : P} {p' : P'}
    (h : ∀ x, G.toFun p x = G'.toFun p' x) : G.move M p = G'.move M p' :=
  Link.ext fun i t => h (M i t)

/-- A motion moves a family of links to a family. -/
theorem isLinkFamily_move_family (G : SpaceMotion P)
    {Q : P → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hQ : Link.IsLinkFamily Q) :
    Link.IsLinkFamily fun p => G.move (Q p) p := fun i =>
  G.contDiff'.contMDiff.comp (contMDiff_fst.prodMk_space (hQ i))

section Concat

open Link.Isotopy Filter Topology

variable (A B : SpaceMotion (P × ℝ)) (h : ∀ p x, A.toFun (p, 1) x = B.toFun (p, 0) x)

/-- Two motions over a time, the second starting where the first ends, one after the other. -/
def concat : SpaceMotion (P × ℝ) where
  toFun q := if q.2 ≤ 1 / 2 then A.toFun (q.1, profile (2 * q.2))
    else B.toFun (q.1, profile (2 * q.2 - 1))
  contDiff' := by
    have hA : ContDiff ℝ ∞ fun x : (P × ℝ) × EuclideanSpace ℝ (Fin 3) =>
        A.toFun (x.1.1, profile (2 * x.1.2)) x.2 :=
      A.contDiff'.comp (f := fun x : (P × ℝ) × EuclideanSpace ℝ (Fin 3) =>
        ((x.1.1, profile (2 * x.1.2)), x.2)) (((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_profile.comp (contDiff_const.mul (contDiff_snd.comp contDiff_fst)))).prodMk
            contDiff_snd)
    have hB : ContDiff ℝ ∞ fun x : (P × ℝ) × EuclideanSpace ℝ (Fin 3) =>
        B.toFun (x.1.1, profile (2 * x.1.2 - 1)) x.2 :=
      B.contDiff'.comp (f := fun x : (P × ℝ) × EuclideanSpace ℝ (Fin 3) =>
        ((x.1.1, profile (2 * x.1.2 - 1)), x.2)) (((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_profile.comp ((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).sub
            contDiff_const))).prodMk contDiff_snd)
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    rcases lt_or_ge x.1.2 (2 / 3) with hx | hx
    · refine hA.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.comp continuous_fst).continuousAt.eventually_lt
        continuousAt_const hx] with y hy
      by_cases hy' : y.1.2 ≤ 1 / 2
      · rw [if_pos hy']
      · rw [if_neg hy', profile_of_le (by simp only [Function.comp_apply] at hy; linarith),
          profile_of_ge (by linarith [not_le.1 hy']), h]
    · refine hB.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_snd.comp continuous_fst).continuousAt
        (show (1 / 2 : ℝ) < x.1.2 by linarith)] with y hy
      rw [if_neg (not_le.2 (show (1 / 2 : ℝ) < y.1.2 from hy))]
  injective' q := by split_ifs <;> exact SpaceMotion.injective' _ _
  fderiv_injective' q := by split_ifs <;> exact SpaceMotion.fderiv_injective' _ _

theorem concat_of_le {q : P × ℝ} (hq : q.2 ≤ 1 / 2) (x : EuclideanSpace ℝ (Fin 3)) :
    (A.concat B h).toFun q x = A.toFun (q.1, profile (2 * q.2)) x :=
  congrFun (if_pos hq : (A.concat B h).toFun q = _) x

theorem concat_of_ge {q : P × ℝ} (hq : 1 / 2 ≤ q.2) (x : EuclideanSpace ℝ (Fin 3)) :
    (A.concat B h).toFun q x = B.toFun (q.1, profile (2 * q.2 - 1)) x := by
  rcases hq.lt_or_eq with hq | hq
  · exact congrFun (if_neg (not_le.2 hq) : (A.concat B h).toFun q = _) x
  · rw [concat_of_le A B h hq.ge, ← hq]
    norm_num [profile_of_ge, profile_of_le, h]

theorem concat_zero (p : P) (x : EuclideanSpace ℝ (Fin 3)) :
    (A.concat B h).toFun (p, 0) x = A.toFun (p, 0) x := by
  rw [concat_of_le A B h (by norm_num), mul_zero, profile_of_le (by norm_num)]

theorem concat_one (p : P) (x : EuclideanSpace ℝ (Fin 3)) :
    (A.concat B h).toFun (p, 1) x = B.toFun (p, 1) x := by
  rw [concat_of_ge A B h (by norm_num), profile_of_ge (by norm_num)]

end Concat

end SpaceMotion

end Lasagna

end
