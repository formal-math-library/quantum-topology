/-
Extension of a twist to a larger space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SystemMap
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Tracks

/-!
# Extension of a twist

A twist pulled back along a map `f` is the restriction of one of a larger space if `f` is homotopic
to a map `g` of the larger space: the twist pulled back along `g` is changed by the units of the
tracks of the homotopy.

## Main definitions

* `Canon.EdgeTwist.gauge`: a twist changed by units at the points.

## Main results

* `Canon.EdgeTwist.exists_extension`: the extension.
-/

open Finsupp Set Function HandleCalculus.Gompf

noncomputable section

namespace Canon.EdgeTwist

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type} [CommRing R]

/-- The twist changed by units at the points. -/
def gauge (θ : EdgeTwist X R) (u : X → Rˣ) : EdgeTwist X R where
  val σ := u (σ (simplexVertex 0)) * θ.val σ * (u (σ (simplexVertex 1)))⁻¹
  val_face_one σ := by
    have hv : ∀ (i : Fin 3) (m : Fin 2), σ.face i (simplexVertex m) =
      σ (simplexVertex (i.succAbove m)) := fun i m => congrArg σ (stdSimplex.map_vertex _ _)
    rw [hv, hv, hv, hv, hv, hv, θ.val_face_one]
    simp [Fin.succAbove, Fin.lt_def, mul_assoc]

/-- The map of the changed twist. -/
def gaugeMap (θ : EdgeTwist Y R) (g : C(X, Y)) (u : X → Rˣ) :
    SystemMap ((θ.comap g).gauge u) θ (RingHom.id R) where
  map := g
  unit := u
  unit_mul e := by
    show Units.map (RingHom.id R).toMonoidHom (u _ * θ.val (g.comp e) * (u _)⁻¹) * _ = _
    exact inv_mul_cancel_right _ _

variable {θ : EdgeTwist Z R} {f : C(X, Z)} {i : C(X, Y)} {g : C(Y, Z)}

/-- **Extension of a twist.**  Let the twist on `X` be pulled back along `f`, and let `f` be
homotopic to the map `g` of a larger space on `X`.  Then the twist is the restriction of one of the
larger space that is mapped to the given one over `g`, so that `f` on chains is homotopic to `g` on
the larger space. -/
theorem exists_extension (hi : Injective i) (K : C(unitInterval × X, Z))
    (h₀ : K.curry 0 = f) (h₁ : K.curry 1 = g.comp i) :
    ∃ (η : EdgeTwist Y R) (G : SystemMap η θ (RingHom.id R)), η.comap i = θ.comap f ∧
      G.map = g ∧ ∀ (k : ℕ) (c : TwistedChains X R k),
        G.chainMap k (pushTwisted R i k c) = θ.pushEnd K k c := by
  classical
  let u : Y → Rˣ := extend i (fun x => θ.val (trackSimplex K x)) 1
  have hu : ∀ x, u (i x) = θ.val (trackSimplex K x) := hi.extend_apply _ _
  refine ⟨(θ.comap g).gauge u, θ.gaugeMap g u, ?_, rfl, fun k c => ?_⟩
  · have hv : (((θ.comap g).gauge u).comap i).val = (θ.comap f).val := funext fun σ => by
      have h := θ.val_mul_track K σ
      rw [h₀, h₁] at h
      show u (i _) * θ.val (g.comp (i.comp σ)) * (u (i _))⁻¹ = θ.val (f.comp σ)
      rw [hu, hu, eq_comm, eq_mul_inv_iff_mul_eq]
      exact h
    cases hθ : θ.comap f
    cases hη : ((θ.comap g).gauge u).comap i
    rw [hθ, hη] at hv
    cases hv
    rfl
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single σ a =>
      rw [pushTwisted_single, SystemMap.chainMap_single, pushEnd, linearCombination_single, h₁,
        smul_smul, smul_single, smul_eq_mul, mul_one, ← hu]
      rfl

end Canon.EdgeTwist

end
