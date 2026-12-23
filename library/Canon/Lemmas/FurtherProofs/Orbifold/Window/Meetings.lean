/-
Times of a path of connections with the same twin traces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.MeetingTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.SystemTerm

/-!
# Twins along a path of connections

A path of connections runs against the gradient of the Chern-Simons function and of a perturbation,
whose factor depends on the time.  Where the two gradients are independent, the twin traces of the
path come again with another factor only countably often.  They come again at the symmetric time, if
the path moves, only countably often.

## Main definition

* `FurtherProofs.Orbifold.TwinBundle.DependsOnTwins`: perturbations which depend on twin traces.

## Main results

* `FurtherProofs.Orbifold.TwinBundle.exists_isBundleMap`: isomorphisms of twins.
* `FurtherProofs.Orbifold.TwinBundle.countable_isTwin`: times with different factors.
* `FurtherProofs.Orbifold.TwinBundle.countable_isTwin_symm`: symmetric times.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (formMap formMap_one_apply pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold.TwinBundle

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [ConnectedSpace X]
  {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o} {R : Set X} (hU : IsFull U) (hR : IsOpen R) (hR' : IsPreconnected R)
  {x : U} (hx : x.1.1 ∈ R) {Y : TwinBundle T e R}

/-- The function of the perturbation `S` depends only on the functions of twin data. -/
def DependsOnTwins [MeasurableSpace X] [BorelSpace X] (Y : TwinBundle T e R)
    (S : SliceTerm Y.bundle) : Prop :=
  ∀ ⦃a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]⦄, Y.bundle.IsConnection a → Y.bundle.IsConnection b →
    (∀ D : TwinData {y : U | y.1.1 ∈ R}, D.eval e Y.sign (Y.trivialization.connection a) =
      D.eval e Y.sign (Y.trivialization.connection b)) → S.function a = S.function b

omit [ConnectedSpace X] in
/-- Combinations of functions of twin data depend only on these functions. -/
theorem IsTerm.dependsOnTwins [MeasurableSpace X] [BorelSpace X]
    {π : List (ℝ × TwinData {y : U | y.1.1 ∈ R})} {S : SliceTerm Y.bundle} (hS : Y.IsTerm π S) :
    Y.DependsOnTwins S := fun a b ha hb h => by
  rw [hS.function_eq ha, hS.function_eq hb, eval, eval]
  exact congrArg List.sum (List.map_congr_left fun t _ => congrArg (t.1 * ·) (h t.2))

include hU hR hR' hx

/-- **Connections with the same twin traces** correspond under an isomorphism which keeps the
functions of all twin data. -/
theorem exists_isBundleMap {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : Y.bundle.IsConnection a)
    (hb : Y.bundle.IsConnection b) (hi : Y.bundle.IsIrreducibleOver R a)
    (h : IsTwin e {y : U | y.1.1 ∈ R} x 1 (Y.trivialization.connection a)
      (Y.trivialization.connection b)) :
    ∃ (Φ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
      Y.bundle.IsBundleMap Y.bundle (.refl X) Φ 1 c ∧
        (∀ y, a y = formMap 1 (Φ y).symm (b y) + c y) ∧ ∀ a' b', Y.bundle.IsConnection a' →
          Y.bundle.IsConnection b' → (∀ y, a' y = formMap 1 (Φ y).symm (b' y) + c y) →
            ∀ D : TwinData {y : U | y.1.1 ∈ R}, D.eval e Y.sign (Y.trivialization.connection a') =
              D.eval e Y.sign (Y.trivialization.connection b') := by
  have hsign : Y.sign * Y.sign = 1 := funext fun y => by
    rcases Y.isSign.eq_one_or y with h | h <;> simp [h]
  obtain ⟨Φ, c, hΦ, h1, h2⟩ := Y.trivialization.exists_isBundleMap_eval_eq Y.trivialization hU hR
    hR' hx Y.isSign Y.isSign ha hb (Y.trivialization.span_loopTransports_eq_top hU hR hR' ha hi hx)
      (hsign.symm ▸ h)
  exact ⟨Φ, c, hΦ, h1, fun a' b' ha' hb' hab D => h2 D a' b' ha' hb' hab⟩

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {S : SliceTerm Y.bundle} (hS : Y.DependsOnTwins S)
  {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : Y.bundle.IsConnectionPath a) {b : ℝ → ℝ}
  {s s' : Set ℝ} (hv : ∀ t ∈ s', ∀ x, pathVelocity a t x = -(b t • S).gradient (a t) x)
  (hs : s ⊆ s') (hirr : ∀ t ∈ s, Y.bundle.IsIrreducibleOver R (a t))
include hS ha hirr

/-- Terms of twin traces do not see the times at which the path has the same twin traces. -/
private theorem isMeetingRelation :
    S.IsMeetingRelation {P | ∃ D, Y.IsTerm [(1, D)] P} a a s s' fun t t' =>
      IsTwin e {y : U | y.1.1 ∈ R} x 1 (Y.trivialization.connection (a t))
        (Y.trivialization.connection (a t')) where
  exists_ne_zero {t b} ht hb hd hb0 := by
    obtain ⟨D, hD⟩ := Y.trivialization.exists_deriv_eval_ne_zero hU hR hR' ⟨_, hx⟩ Y.isSign
      (ha.isConnection t) (hirr t ht) hb hd hb0
    obtain ⟨P, hP⟩ := Y.exists_isTerm [(1, D)]
    refine ⟨P, ⟨D, hP⟩, fun h2 => hD ?_⟩
    have h3 := P.hasDerivAt_function 0 ((ha.isConnection t).line hb)
    have h4 (s : ℝ) : P.function (a t + s • b) =
        D.eval e Y.sign (Y.trivialization.connection (a t + s • b)) := by
      simp [hP.function_eq (((ha.isConnection t).line hb).isConnection s), eval]
    have h5 (x : X) : _root_.deriv (fun s : ℝ => (a t + s • b) x) 0 = b x :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a t x)).deriv.trans (one_smul ℝ _)
    simp only [h4, h5, zero_smul, add_zero, h2] at h3
    exact h3.deriv
  function_eq {t t' P} ht ht' h hP := by
    obtain ⟨D, hP⟩ := hP
    obtain ⟨Φ, c, -, h1, h2⟩ := exists_isBundleMap hU hR hR' hx (ha.isConnection t)
      (ha.isConnection t') (hirr t ht) h
    exact hP.dependsOnTwins (ha.isConnection t) (ha.isConnection t')
      (h2 _ _ (ha.isConnection t) (ha.isConnection t') h1)
  integral_eq {t t' P} q ht ht' h hP := by
    obtain ⟨D, hP⟩ := hP
    obtain ⟨Φ, c, hΦ, h1, h2⟩ := exists_isBundleMap hU hR hR' hx (ha.isConnection t)
      (ha.isConnection t') (hirr t ht) h
    have h3 := hΦ.toFun_eq (S := P) (S' := P) (fun a b ha hb hab =>
      hP.dependsOnTwins ha hb (h2 a b ha hb hab)) (ha.isConnection t') h1
    have h4 := hΦ.gradient_eq (S := q • S) (S' := q • S) (fun a b ha hb hab => by
      rw [SliceTerm.smul_function, SliceTerm.smul_function, hS ha hb (h2 a b ha hb hab)])
      (ha.isConnection t') h1
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [h3, h4, PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [formMap_one_apply, formMap_one_apply, LinearIsometryEquiv.inner_map_map]

include hv hs

/-- **Twins at times with different factors** are countable where the gradients are independent. -/
theorem countable_isTwin : {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ s' ∧ b p.1 ≠ b p.2 ∧
    LinearIndependent ℝ ![S.gradient (a p.1), S.toFun (a p.1)] ∧
    IsTwin e {y : U | y.1.1 ∈ R} x 1 (Y.trivialization.connection (a p.1))
      (Y.trivialization.connection (a p.2))}.Countable :=
  (isMeetingRelation hU hR hR' hx hS ha hirr).countable ha ha (fun t ht => hv t (hs ht)) hv

/-- **Twins at symmetric times** are countable while the path moves. -/
theorem countable_isTwin_symm (L : ℝ) : {t : ℝ | t ∈ s ∧ L - t ∈ s' ∧ b t = b (L - t) ∧
    pathVelocity a t ≠ 0 ∧ IsTwin e {y : U | y.1.1 ∈ R} x 1 (Y.trivialization.connection (a t))
      (Y.trivialization.connection (a (L - t)))}.Countable :=
  (isMeetingRelation hU hR hR' hx hS ha hirr).countable_sub ha ha (fun t ht => hv t (hs ht)) hv L

end FurtherProofs.Orbifold.TwinBundle
