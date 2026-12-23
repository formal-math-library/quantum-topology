import Canon.DefectTQFT.TuraevViro.OrbifoldDatum
import Canon.Lemmas.FurtherTheory.TrivialRT.InvariantStates

/-!
# The point labels of a spherical fusion category are determined

## Main results

* `DefectTQFT.PointDefect.eq_of_state_eq`: a point defect is determined by its state on one sphere.
* `DefectTQFT.signedPointDefect_eq`: the point labels of the orbifold datum are determined.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory DefectTQFT.StratifiedComplex

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- A point defect is determined by its state on one of the spheres of its class. -/
theorem PointDefect.eq_of_state_eq {x y : PointDefect k} {T : DefectObj (eulerRTData k)}
    (hx : .mk T.complex = x.sphere) (hy : .mk T.complex = y.sphere) {μ}
    (h : x.state T hx μ = y.state T hy μ) : x = y := by
  have hxy : x.sphere = y.sphere := hx.symm.trans hy
  have key (S : DefectObj (eulerRTData k)) (hS : .mk S.complex = x.sphere) (ν) :
      x.state S hS ν = y.state S (hS.trans hxy) ν := by
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hx.trans hS.symm)
    obtain ⟨W, hW, -⟩ := exists_isShell e
    obtain ⟨d⟩ := FurtherTheory.EulerRT.nonempty_eulerFraming W μ ν
    rw [← x.value_state hx hS W d hW, h, y.value_state hy (hS.trans hxy) W d hW]
  obtain ⟨c, _, s, _⟩ := x
  obtain ⟨c', _, s', _⟩ := y
  obtain rfl : c = c' := hxy
  obtain rfl : s = s' := funext fun S => funext fun hS => funext (key S hS)
  rfl

/-- The sphere around a point of the other sign is the reversed one. -/
theorem sphere_neg (x : SignedPointDefect k) (ε : ℤˣ) :
    (x.1 (-ε)).sphere = (x.1 ε).sphere.reverse := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact x.2
  · obtain ⟨R, hR⟩ := (x.1 1).sphere.exists_rep
    rw [neg_neg, x.2, ← hR]
    exact (congrArg Class.mk (reverse_reverse_eq R)).symm

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} {S : Fin N → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin N → kˣ} {φ : kˣ} {ε : ℤˣ}

/-- The states of the orbifold datum are determined by the objects and the square roots. -/
theorem IsSphericalPointDefect.eq {x y : PointDefect k} (hx : IsSphericalPointDefect S hS ψ φ ε x)
    (hy : IsSphericalPointDefect S hS ψ φ ε y) : x = y := by
  obtain ⟨⟨K, hK⟩, hTx, hT, h⟩ := hx
  obtain ⟨⟨K', hK'⟩, hTy, hT', h'⟩ := hy
  obtain rfl : K = K' := hT.trans hT'.symm
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming ⟨K, hK⟩
  exact PointDefect.eq_of_state_eq hTx hTy (μ := μ) (funext fun a => (h μ a).trans (h' μ a).symm)

/-- The point labels of the orbifold datum are determined by the objects and the square roots. -/
theorem signedPointDefect_eq {x y : SignedPointDefect k}
    (hx : IsSphericalPointDefect S hS ψ φ ε (x.1 ε) ∧ ∀ T hT μ, (x.1 (-ε)).state T hT μ = 0)
    (hy : IsSphericalPointDefect S hS ψ φ ε (y.1 ε) ∧ ∀ T hT μ, (y.1 (-ε)).state T hT μ = 0) :
    x = y := by
  have h := hx.1.eq hy.1
  have hs := (sphere_neg x ε).trans ((congrArg (·.sphere.reverse) h).trans (sphere_neg y ε).symm)
  obtain ⟨K, hK, hKs⟩ := (x.1 (-ε)).exists_isDefectSphere
  obtain ⟨μ⟩ := FurtherTheory.EulerRT.nonempty_endFraming ⟨K, hKs.1⟩
  have h' : x.1 (-ε) = y.1 (-ε) := PointDefect.eq_of_state_eq (T := ⟨K, hKs.1⟩) hK (hK.trans hs)
    ((hx.2 _ _ μ).trans (hy.2 _ _ μ).symm)
  refine Subtype.ext (funext fun s => ?_)
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl
  exacts [h, by rwa [neg_neg] at h', h', h]

end DefectTQFT
