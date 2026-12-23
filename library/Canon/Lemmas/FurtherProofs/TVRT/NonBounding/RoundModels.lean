/-
Models of framed bordisms on the product of the circle with a vector space.
-/
import Canon.Lemmas.Bordism.Torus.ModelStr
import Canon.Lemmas.Bordism.Torus.ProductSpheres
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Topology.OrthonormalFrameBundle.Action

/-!
# Framed models on a circle times a vector space

The tangent spaces of the product of the unit circle with a vector space are trivialised by the
clockwise angular speed and the component along the vector space.  So a family of maps of this
product to a space of coordinates and directions, injective with injective derivatives, is a model
of framed bordisms.

## Main definitions

* `FurtherProofs.TVRT.clockTriv`: the trivialisation.
* `FurtherProofs.TVRT.roundModel`: the model of a family of maps.
-/

open Bundle Set Function HigherBord HigherBord.Torus
open scoped ContDiff

noncomputable section

namespace FurtherProofs.TVRT

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The plane of the circle, times a vector space. -/
abbrev RoundSpace (W : Type) : Type := ((i : Fin 1) → Fin (1 + 1) → ℝ) × W

/-- The circle, times a vector space. -/
abbrev roundSet (W : Type) : Set (RoundSpace W) := sphereProd (fun _ : Fin 1 => 1) ×ˢ univ

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The equation of the circle. -/
theorem mem_roundSet {z : RoundSpace W} : z ∈ roundSet W ↔ z.1 0 0 ^ 2 + z.1 0 1 ^ 2 = 1 := by
  simp [sphereProd, Fin.sum_univ_two]

/-- The clockwise angular speed of a vector, and its component along the vector space. -/
def clockSpeed (z : RoundSpace W) : RoundSpace W →ₗ[ℝ] ℝ × W where
  toFun u := (z.1 0 1 * u.1 0 0 - z.1 0 0 * u.1 0 1, u.2)
  map_add' u w := Prod.ext (by simp; ring) rfl
  map_smul' c u := Prod.ext (by simp; ring) rfl

variable [FiniteDimensional ℝ W]

/-- The vectors tangent to the circle times the vector space. -/
theorem mem_tangentSpace_roundSet {z u : RoundSpace W} (hz : z ∈ roundSet W) :
    u ∈ tangentSpace (roundSet W) z ↔ z.1 0 0 * u.1 0 0 + z.1 0 1 * u.1 0 1 = 0 := by
  rw [mem_tangentSpace_sphereProd hz.1]
  simp [Fin.sum_univ_two]

/-- The tangent spaces trivialised by the clockwise speed. -/
def clockTriv (z : RoundSpace W) (hz : z ∈ roundSet W) :
    tangentSpace (roundSet W) z ≃ₗ[ℝ] ℝ × W :=
  { (clockSpeed z).comp (Submodule.subtype _) with
    invFun := fun w => ⟨(fun _ => ![w.1 * z.1 0 1, -(w.1 * z.1 0 0)], w.2),
      (mem_tangentSpace_roundSet hz).2 (by simp; ring)⟩
    left_inv := fun u => by
      have h := (mem_tangentSpace_roundSet hz).1 u.2
      have h1 := mem_roundSet.1 hz
      refine Subtype.ext (Prod.ext (funext fun i => funext fun j => ?_) rfl)
      obtain rfl : i = 0 := Subsingleton.elim _ _
      fin_cases j
      · show (z.1 0 1 * (u : RoundSpace W).1 0 0 - z.1 0 0 * (u : RoundSpace W).1 0 1) *
          z.1 0 1 = (u : RoundSpace W).1 0 0
        linear_combination (u : RoundSpace W).1 0 0 * h1 - z.1 0 0 * h
      · show -((z.1 0 1 * (u : RoundSpace W).1 0 0 - z.1 0 0 * (u : RoundSpace W).1 0 1) *
          z.1 0 0) = (u : RoundSpace W).1 0 1
        linear_combination (u : RoundSpace W).1 0 1 * h1 - z.1 0 1 * h
    right_inv := fun w => by
      have h1 := mem_roundSet.1 hz
      refine Prod.ext ?_ rfl
      show z.1 0 1 * (w.1 * z.1 0 1) - z.1 0 0 * -(w.1 * z.1 0 0) = w.1
      linear_combination w.1 * h1 }

variable {n r d : ℕ}

/-- The model with the framing that goes around the circle clockwise and is constant in the
parameter. -/
def roundModel (hn : 1 + Module.finrank ℝ W = n)
    (f : RoundSpace W × ℝ → (Fin r → ℝ) × (Fin d → ℝ)) (hf : ContDiff ℝ ∞ f)
    (himm : ∀ v ∈ roundSet W, ∀ p ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (fun w => f (w, p)) v))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1, InjOn (fun w => f (w, p)) (roundSet W))
    (L : RoundSpace W → (ℝ × W) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : Continuous fun q : RoundSpace W × (ℝ × W) => L q.1 q.2) :
    Model (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n r d
      (RoundSpace W) where
  M := roundSet W
  isSubmanifold := by
    have h := isSubmanifold_sphereProd (W := W) (fun _ : Fin 1 => 1)
    simpa [← hn] using h
  map := f
  contDiff := hf
  immersive := himm
  injOn := hinj
  base _ := PUnit.unit
  continuous_base := continuous_const
  triv z := (clockTriv (z.1 : RoundSpace W) z.1.2).trans (L z.1)
  continuous_triv := by
    refine (Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin n))).continuous_iff.2 (continuous_const.prodMk ?_)
    have h1 : Continuous fun q : {w : RoundSpace W × RoundSpace W //
        w.1 ∈ roundSet W ∧ w.2 ∈ tangentSpace (roundSet W) w.1} × Icc (0 : ℝ) 1 =>
          ((q.1.1.1, clockSpeed q.1.1.1 q.1.1.2) : RoundSpace W × (ℝ × W)) := by
      have h2 : Continuous fun w : RoundSpace W × RoundSpace W =>
          ((w.1, clockSpeed w.1 w.2) : RoundSpace W × (ℝ × W)) := by
        refine continuous_fst.prodMk (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
        fun_prop
      exact h2.comp (continuous_subtype_val.comp continuous_fst)
    exact hL.comp h1

end FurtherProofs.TVRT
