/-
Values that forget turned arcs forget loops of poles.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.PoleGrid
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.SphereUnseen
import Canon.Lemmas.FloerLinks.Ball.SeenPoint
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Straighten

/-!
# Turned arcs and loops of poles

The sphere is turned until some point off the link is the pole.  Near any other point the loops of
poles then are loops of points of space near a point, and these are forgotten.

## Main results

* `FloerLinks.SphereLoops.forgetsPoleLoops_of_turnedArcs`;
* `FloerLinks.SphereLoops.sphereBlind_of_turnedArcs`.
-/

open scoped Manifold ContDiff Topology
open Knot Metric Set CategoryTheory Filter

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {C : Type*} [Category C] {Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C}
  (hT : HasTurnedArcs Ψ)

include hT

/-- Loops of poles near a point are forgotten. -/
theorem exists_forgetsPoleLoopsIn (L : Link (𝓡 3) S₃ n) (a : E₃) :
    ∃ W ∈ 𝓝 a, Ball.ForgetsPoleLoopsIn Ψ L W := by
  obtain ⟨c, hc⟩ := Lasagna.exists_poleOff L (finite_singleton (Lasagna.turnedPole a))
  obtain ⟨M, hM⟩ := Lasagna.exists_view hc
  let q : S₃ := Lasagna.turnedPole c
  -- the point of space seen from `q`
  let ψ : E₃ → E₃ := fun b => stereoProj (Lasagna.Pole.mulConj q (Lasagna.turnedPole b : E₄))
  have hne : ∀ b, Lasagna.turnedPole b ≠ q →
      Lasagna.Pole.mulConj q (Lasagna.turnedPole b : E₄) 3 ≠ 1 := fun b h =>
    Ball.mulConj_three_ne_one h
  have hψe : ∀ b, Lasagna.turnedPole b ≠ q →
      Lasagna.Pole.sphereTurn q (Lasagna.turnedPole b) = stereoInv (ψ b) := fun b h =>
    Subtype.ext (stereoInv_stereoProj (by
      rw [Lasagna.Pole.norm_mulConj, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul])
      (hne b h)).symm
  have hψc : ∀ b, Lasagna.turnedPole b ≠ q → ContDiffAt ℝ ∞ ψ b := fun b h =>
    ContDiffAt.comp (g := fun z : E₄ × E₄ => Ball.seenFrom z.1 z.2)
      (f := fun b => ((q : E₄), (Lasagna.turnedPole b : E₄))) b
      (Ball.contDiffAt_seenFrom (hne b h))
      (contDiffAt_const.prodMk Lasagna.contDiff_coe_turnedPole.contDiffAt)
  have ha : Lasagna.turnedPole a ≠ q := fun e => hc.2 (mem_singleton_iff.2 e.symm)
  obtain ⟨W, hW, hWf⟩ := exists_forgetsLoopsIn hT M (ψ a)
  have hcont : Continuous Lasagna.turnedPole :=
    Lasagna.contDiff_coe_turnedPole.continuous.subtype_mk fun b => (Lasagna.turnedPole b).2
  have h₁ : {b | Lasagna.turnedPole b ≠ q} ∈ 𝓝 a :=
    (isOpen_ne_fun hcont (continuous_const (y := q))).mem_nhds ha
  have hψa : ContinuousAt ψ a := (hψc a ha).continuousAt
  have h₂ : ψ ⁻¹' W ∈ 𝓝 a := hψa.preimage_mem_nhds hW
  refine ⟨_, inter_mem h₁ h₂, ?_⟩
  intro γ Q hQ hγ hv hloop hmem
  -- turn the pole to `q`
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let p : ℝ → S₃ := fun s => Lasagna.turnedPole (σ s • c)
  have hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ p :=
    ((Lasagna.contDiff_coe_turnedPole.comp (hσs.smul contDiff_const)).contMDiff).codRestrict_sphere
      fun s => (p s).2
  have hU : Link.IsLinkFamily fun z : ℝ × ℝ => L.rotate (Lasagna.Pole.turn (p z.1)) := fun i =>
    (Lasagna.Pole.contMDiff_sphereTurn.comp
      ((hp.comp (contDiff_fst.contMDiff.comp contMDiff_fst)).prodMk
        ((L.contMDiff i).comp contMDiff_snd))).congr fun z => rfl
  have hpole : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun u => Lasagna.turnedPole (γ u) :=
    ((Lasagna.contDiff_coe_turnedPole.comp hγ).contMDiff).codRestrict_sphere
      fun u => (Lasagna.turnedPole (γ u)).2
  let w : ℝ × ℝ → S₃ := fun z =>
    Lasagna.Pole.sphereTurn (p z.1) (Lasagna.turnedPole (γ z.2))
  have hp' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun z : ℝ × ℝ => p z.1 :=
    hp.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff
  have hpole' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun z : ℝ × ℝ => Lasagna.turnedPole (γ z.2) :=
    hpole.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff
  have hw' := Lasagna.Pole.contMDiff_sphereTurn.comp (hp'.prodMk hpole')
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ w := hw'.congr fun z => rfl
  obtain ⟨H, hH, hHv⟩ := exists_seen_family hU hw fun z i t e =>
    (hv z.2).poleOff.1 i t ((Lasagna.Pole.sphereTurn (p z.1)).injective
      (show Lasagna.Pole.sphereTurn (p z.1) (L i t) = w z from e))
  have hper : ∀ s, H (s, 1) = H (s, 0) := fun s => (hHv (s, 1)).unique (by
    have e : w (s, 1) = w (s, 0) := by simp only [w, hloop]
    rw [e]
    exact hHv (s, 0))
  have p0 : p 0 = Lasagna.Pole.pole := by simp [p, hσ, Lasagna.turnedPole_zero]
  have p1 : p 1 = q := by simp [p, q, hσ]
  have e0 : L.rotate (Lasagna.Pole.turn (p 0)) = L := Link.ext fun i t => Subtype.ext (by
    rw [Link.coe_rotate_apply, p0, Lasagna.Pole.turn_pole]
    rfl)
  have hQ0 : Q = fun u => H (0, u) := funext fun u =>
    (seenAt_turnedPole_iff.2 (hv u)).unique (by
      have ew : w (0, u) = Lasagna.turnedPole (γ u) := by
        simp only [w, p0]
        exact Lasagna.Pole.sphereTurn_pole _
      have h := hHv (0, u)
      rw [ew, e0] at h
      exact h)
  have hyc : ContDiff ℝ ∞ fun u => ψ (γ u) := contDiff_iff_contDiffAt.2 fun u =>
    ContDiffAt.comp (g := ψ) (f := γ) u (hψc _ (hmem u).1) hγ.contDiffAt
  have hyl : ψ (γ 1) = ψ (γ 0) := congrArg ψ hloop.symm
  have hMq : M.toSphere = L.rotate (Lasagna.Pole.turn q) := hM
  have hyo : ∀ u i t, M i t ≠ ψ (γ u) := fun u i t e => by
    refine (hv u).poleOff.1 i t ((Lasagna.Pole.sphereTurn q).injective ?_)
    show Lasagna.Pole.sphereTurn q (L i t) = Lasagna.Pole.sphereTurn q (Lasagna.turnedPole (γ u))
    rw [hψe _ (hmem u).1, ← e]
    exact ((seenAt_turnedPole_iff.2 hM).apply i t).symm
  have hyv : ∀ u, SeenAt M.toSphere (stereoInv (ψ (γ u))) (H (1, u)) := fun u => by
    have h := hHv (1, u)
    simp only [w] at h
    rw [p1, hψe _ (hmem u).1] at h
    rw [hMq]
    exact h
  have h1 : Forgotten Ψ fun u => H (1, u) :=
    hWf (fun u => ψ (γ u)) hyc hyl (fun u => (hmem u).2) hyo (fun u => H (1, u)) hyv
  have hf : Forgotten Ψ fun u => H (0, u) := forgotten_of_square hH hper h1
  rw [← hQ0] at hf
  intro N h0 h1
  exact hf hQ h0 h1

/-- **Values that forget turned arcs forget every loop of poles.** -/
theorem forgetsPoleLoops_of_turnedArcs : Ball.ForgetsPoleLoops Ψ :=
  Ball.forgetsPoleLoops_of_local (exists_forgetsPoleLoopsIn hT)

/-- **Values that forget turned arcs do not see the point at infinity.** -/
theorem sphereBlind_of_turnedArcs : Lasagna.SphereBlind Ψ :=
  Ball.sphereBlind_of_forgetsPoleLoops (forgetsPoleLoops_of_turnedArcs hT)

end FloerLinks.SphereLoops

end
