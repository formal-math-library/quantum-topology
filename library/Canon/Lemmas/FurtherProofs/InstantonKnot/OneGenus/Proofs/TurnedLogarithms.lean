/-
Turns of a logarithm along a curve on a surface.
-/
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SmoothModel
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.GroupMaps
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.ClosedOriented
import Canon.Surface.ConjugacyProblem.Proofs.Double.Loops

/-!
# Turns of a logarithm along a curve

A map from a surface to the circle has a covering by the points with a logarithm there, on which
the integers act by full turns.  On a closed surface of genus at least two the turned curve is not
homotopic to the curve itself, for a homotopy from the one to the other has a track that commutes
with the curve and so is a power of one loop with it.

## Main definitions and results

* `InstantonKnot.LogSpace`: the points with a logarithm.
* `InstantonKnot.LogSpace.map`, `InstantonKnot.LogSpace.turn`: maps with a change of the logarithm.
* `InstantonKnot.eq_zero_of_loopHomotopic_turn`: a curve that is homotopic to the turned curve.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Surface (LoopHomotopic)
open NormalSurfaces.Conjugacy (periodLoop)
open FundamentalGroup (fromPath)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S]

/-- The points of a space with a logarithm there of a map to the circle. -/
abbrev LogSpace (v : C(S, Circle)) : Type := {q : S × ℝ // v q.1 = Circle.exp q.2}

namespace LogSpace

variable {v : C(S, Circle)}

/-- A map of the space with a change of the logarithm. -/
def map (h : C(S, S)) (a : C(S, ℝ)) (hv : ∀ x, v (h x) = v x * Circle.exp (a x)) :
    C(LogSpace v, LogSpace v) :=
  ⟨fun q => ⟨(h q.1.1, q.1.2 + a q.1.1), by rw [hv, q.2, Circle.exp_add]⟩, by fun_prop⟩

/-- A change of the logarithm by full turns. -/
def turn (k : ℤ) : C(LogSpace v, LogSpace v) :=
  map (.id S) (.const S (k * (2 * Real.pi))) fun x => by
    rw [ContinuousMap.const_apply, Circle.exp_int_mul_two_pi, mul_one]
    rfl

end LogSpace

/-- The winding number of a loop, by a logarithm along it. -/
theorem loopDegree_fromPath_eq {x : S} (v : C(S, Circle)) (p : Path x x) {Γ : I → ℝ}
    (hΓ : Continuous Γ) (h : ∀ t, v (p t) = Circle.exp (Γ t)) {k : ℤ}
    (hk : Γ 1 = Γ 0 + k * (2 * Real.pi)) :
    Bruschlinsky.loopDegree x v (fromPath (.mk p)) = Multiplicative.ofAdd k :=
  (Circle.fundamentalGroupEquiv_apply_eq_iff (p.map v.continuous) ⟨Γ, hΓ⟩ (fun t => (h t).symm) k).2
    hk

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- On a closed surface of genus at least two a closed curve with a logarithm that is not
null-homotopic is not homotopic to the curve with another logarithm. -/
theorem eq_zero_of_loopHomotopic_turn {g : ℕ} (hg : 2 ≤ g) (s : Surface.ClosedOriented S g)
    {v : C(S, Circle)} {γ : ℝ → LogSpace v} (hγ : Continuous γ) (hp : Periodic γ 1)
    (hn : ∀ z, ¬LoopHomotopic (fun t => (γ t).1.1) fun _ => z) {k : ℤ}
    (h : LoopHomotopic γ (LogSpace.turn k ∘ γ)) : k = 0 := by
  have := s.isOfType.t2Space
  have := s.isOfType.compactSpace
  have := s.isOfType.connectedSpace
  let S₀ : Canon.ClosedOrientedManifold 2 :=
    { carrier := S, orientation := s.orientation.toOther }
  obtain ⟨H, hH, h0, h1, hH1⟩ := h
  have hc : Continuous fun t => (γ t).1.1 := by fun_prop
  have hcp : Periodic (fun t => (γ t).1.1) 1 := fun t => congrArg (fun q => q.1.1) (hp t)
  let r : Path (γ 0).1.1 (γ 0).1.1 :=
    { toFun := fun t => (H (t, 0)).1.1
      continuous_toFun := by fun_prop
      source' := by simp [h0]
      target' := by simp [h1, LogSpace.turn, LogSpace.map] }
  have hcomm := NormalSurfaces.Conjugacy.loop_trans_track (H := fun q => (H q).1.1) (by fun_prop)
    (fun s t => congrArg (fun q => q.1.1) (hH1 s t)) (periodLoop hc hcp) (periodLoop hc hcp) r
    (fun t => by simp [h0]) (fun t => by simp [h1, LogSpace.turn, LogSpace.map]) fun t => rfl
  -- the track and the curve are powers of one loop
  obtain ⟨φ, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType S₀
    (Surface.IsOfType.isSurfaceOfType s.isOfType)
  have h4 : 4 < Canon.homTwoCard S := by
    rw [(Canon.homTwoCard_congr φ.toHomeomorph).trans (Canon.StandardSurface.homTwoCard_surface g)]
    calc 4 < 2 ^ 4 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have hcomm' : Commute (fromPath (Path.Homotopic.Quotient.mk r))
      (fromPath (Path.Homotopic.Quotient.mk (periodLoop hc hcp))) := by
    show (Path.Homotopic.Quotient.mk (periodLoop hc hcp)).trans (.mk r) =
      (Path.Homotopic.Quotient.mk r).trans (.mk (periodLoop hc hcp))
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.2 hcomm
  obtain ⟨d, ⟨i, hi⟩, ⟨n, hn'⟩⟩ := Canon.inCyclic_of_commute_of_not_commute (S := S₀)
    (Canon.exists_not_commute_of_four_lt_homTwoCard s.orientation.toOther h4 _) hcomm'
  have hdeg := loopDegree_fromPath_eq v r (Γ := fun t => (H (t, 0)).1.2) (by fun_prop)
    (fun t => (H (t, 0)).2) (k := k) (by simp [h0, h1, LogSpace.turn, LogSpace.map])
  have hdeg' := loopDegree_fromPath_eq v (periodLoop hc hcp) (Γ := fun t => (γ t).1.2) (by fun_prop)
    (fun t => (γ t).2) (k := 0) (by simpa using congrArg (fun q => q.1.2) (hp 0))
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn _ (NormalSurfaces.Conjugacy.loopHomotopic_const_of_periodLoop_eq_one hc hcp
      (hn'.symm.trans (zpow_zero d)))
  have hd : Bruschlinsky.loopDegree _ v d = 1 := by
    have h0 : Bruschlinsky.loopDegree _ v d ^ n = 1 := by
      rw [← map_zpow, show d ^ n = _ from hn', hdeg', ofAdd_zero]
    have h2 : n * (Bruschlinsky.loopDegree _ v d).toAdd = 0 := by
      simpa using congrArg Multiplicative.toAdd h0
    exact toAdd_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hn0)
  have := hdeg
  rw [← show d ^ i = _ from hi, map_zpow, hd, one_zpow] at this
  exact (ofAdd_eq_one.1 this.symm)

end FurtherProofs.InstantonKnot
