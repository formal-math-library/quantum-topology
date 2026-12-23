import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.Coordinates

/-!
# The trivial theory with points on bordisms without points

## Main results

* `DefectTQFT.IsTrivialRTTheory.exists_isEulerRTTheory`: on these it is the theory without points.
-/

universe u

open CategoryTheory FurtherTheory

namespace DefectTQFT

open Ribbonisation

variable {k : Type u} [Field k]

/-- **On bordisms without points** the trivial theory with points is the one without points, and the
balls around points have the states of their labels. -/
theorem IsTrivialRTTheory.exists_isEulerRTTheory
    {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k} [Z.Braided] (hZ : IsTrivialRTTheory Z) :
    ∃ ι, IsEulerRTTheory ((addPoints k).functor ⋙ Z) ι ∧
      ∀ (x : SignedPointDefect k) (ε : ℤˣ) (S : DefectObj (eulerRTData k))
        (B : DefectBordism (DefectObj.empty (trivialRTData k)) ((addPoints k).obj S)),
        FurtherTheory.IsPointBall B x ε → ∀ hS μ, ι S μ (stateOf Z B) = (x.1 ε).state S hS μ := by
  obtain ⟨ι, hinj, hrange, hmap, hprod, hball⟩ := hZ
  let κ (S : DefectObj (eulerRTData k)) : PointedSurface S := ⟨(addPoints k).obj S, rfl⟩
  refine ⟨fun S => ι (κ S), ⟨fun S => hinj (κ S), fun S => hrange (κ S),
    fun S T μ ν W d => hmap (κ S) (κ T) μ ν W d ((addPoints k).bordism W) rfl,
    fun S T μ ν ρ a b c h₁ h₂ y z => ?_⟩,
    fun x ε S B hB => hball x ε (κ S) B (isPointBall_iff.2 hB)⟩
  have h := ((addPoints k).complex_tensor S T).symm
  exact (congrFun (PointedSurface.coordinates_eq ι ⟨_, h⟩ ρ _) c).symm.trans
    (hprod (κ S) (κ T) h μ ν ρ a b c h₁ h₂ y z)

end DefectTQFT
