/-
Auxiliary facts for the examples of Fenn–Rourke moves.
-/
import Canon.Knot.IntFramed
import Canon.Knot.Torus
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Knot.StereographicLinking
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Auxiliary facts for the examples of Fenn–Rourke moves

The examples of surgery on a component with framing `±1` use links with two components, one of
which is removed, the great circle of the 3-sphere with its twisted parallels, and the exchange
of the two complex coordinates of `ℝ⁴ = ℂ²`.  This file collects what they need: the embeddings
of `Fin 1` into `Fin 2`, the coprimality of `k` and `1 - ε k`, the parallel of the twisted tube of
the great circle as a curve on the Clifford torus, the exchange of the coordinates as an
orientation-preserving diffeomorphism of the sphere, and the conjugation of the second
coordinate, a reflection of the sphere that fixes the great circle `z₂ = 0`.
-/

namespace Kirby

open scoped Manifold ContDiff
open Metric

/-- The embedding of `Fin 1` into `Fin 2` with the value `j`. -/
def finOneEmbedding (j : Fin 2) : Fin 1 ↪ Fin 2 :=
  ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The embedding of `Fin 1` into `Fin 2` with the value `j` misses exactly the other element. -/
theorem range_finOneEmbedding {j k : Fin 2} (h : j ≠ k) :
    Set.range (finOneEmbedding j) = {k}ᶜ := by
  ext x
  rw [Set.mem_compl_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact h
  · intro hx
    refine ⟨0, ?_⟩
    change j = x
    omega

/-- An embedding of `Fin 1` into `Fin 2` that misses `0` takes the value `1`. -/
theorem eq_one_of_range_eq {ι : Fin 1 ↪ Fin 2} (h : Set.range ι = {0}ᶜ) (i : Fin 1) :
    ι i = 1 := by
  have h1 : ι i ∈ ({0}ᶜ : Set (Fin 2)) := h ▸ Set.mem_range_self i
  rw [Set.mem_compl_singleton_iff] at h1
  omega

/-- The integers `k` and `1 - ε k` are coprime. -/
theorem gcd_one_sub_mul (k ε : ℤ) : Int.gcd k (1 - ε * k) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨ε, 1, by ring⟩

/-- The point at the parameter `t` of the parallel of the `k` times twisted tube of the great
circle: `(e^{it}, e^{ikt}) / √2`. -/
theorem coe_corePair_tube_one (k : ℤ) (t : ℝ) :
    (((Knot.SphereTube.tube k).corePair 0 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = Knot.torusPoint (1 / √2) (1 / √2) t (k * t) := by
  rw [Knot.Tube.corePair_one, ← inv_sqrt_two_smul_eq_torusPoint]
  exact Knot.SphereTube.tubeFun_one k t

/-- The diffeomorphism of the 3-sphere that exchanges the two complex coordinates. -/
noncomputable def swapDiffeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv Manifold.swapPairs
  contMDiff_toFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) Manifold.swapPairs).of_le le_top
  contMDiff_invFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) Manifold.swapPairs.symm).of_le le_top

/-- The exchange of the two complex coordinates preserves the orientation of the 3-sphere. -/
theorem preserves_swapDiffeomorph :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) swapDiffeomorph :=
  (Manifold.preserves_sphereEquiv_iff 3 Manifold.swapPairs).2 (by rw [det_swapPairs]; norm_num)

/-- The integers `-k` and `1 + ε k` are coprime. -/
theorem gcd_neg_one_add_mul (k ε : ℤ) : Int.gcd (-k) (1 + ε * k) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨ε, 1, by ring⟩

/-- The linear isometry of `ℝ⁴ = ℂ²` that conjugates the second complex coordinate: the
reflection in the hyperplane `y₃ = 0`. -/
noncomputable def conjSecond : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 4 => if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The conjugation of the second complex coordinate changes the sign of the coordinate `y₃` and
keeps the others. -/
theorem conjSecond_apply (y : EuclideanSpace ℝ (Fin 4)) :
    conjSecond y = !₂[y 0, y 1, y 2, -y 3] := by
  ext i
  fin_cases i <;> simp [conjSecond]

/-- The diffeomorphism of the 3-sphere that conjugates the second complex coordinate,
`(z₁, z₂) ↦ (z₁, conj z₂)`: a reflection of the sphere that fixes every point of the great circle
`z₂ = 0`. -/
noncomputable def conjDiffeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv conjSecond
  contMDiff_toFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) conjSecond).of_le le_top
  contMDiff_invFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) conjSecond.symm).of_le le_top

/-- The coordinates of the image of a point of the sphere under the conjugation of the second
complex coordinate. -/
theorem coe_conjDiffeomorph (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (conjDiffeomorph x : EuclideanSpace ℝ (Fin 4)) = !₂[x.1 0, x.1 1, x.1 2, -x.1 3] :=
  conjSecond_apply x.1

/-- The conjugation of the second complex coordinate maps the point `(r₁ e^{iθ}, r₂ e^{iφ})` to
the point `(r₁ e^{iθ}, r₂ e^{-iφ})`. -/
theorem conjSecond_torusPoint (r₁ r₂ θ φ : ℝ) :
    conjSecond (Knot.torusPoint r₁ r₂ θ φ) = Knot.torusPoint r₁ r₂ θ (-φ) := by
  rw [conjSecond_apply]
  simp [Knot.torusPoint]

end Kirby
