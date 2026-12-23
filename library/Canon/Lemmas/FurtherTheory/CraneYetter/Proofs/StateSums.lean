/-
The Crane–Yetter state sums of all triangulations of a smooth 4-manifold.
-/
import Canon.Bridge.Proofs.CraneYetter.CentralCharge
import Canon.Bridge.Proofs.CraneYetter.TriangulationIndependence
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Bridge.Proofs.StateSum.FourManifold.VertexLinks
import Canon.Lemmas.Bordism.PlaneSumEulerCharacteristic
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.HandleCalculus.Dichromatic.Dimensions
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.Triangulation.FundamentalOrientation

/-!
# The state sums of all triangulations

For a modular category of dimension `N` with Gauss sum `a₊` the state sum of Crane, Kauffman and
Yetter of every triangulation of class `C¹` of a closed oriented smooth 4-manifold is `x ^ χ * y ^ σ`,
where `x` is a square root of `N` and `y = a₊ / x`.  On the complex projective plane it is
`a₊ * N`, on the plane with the opposite orientation `a₋ * N`.

## Main results

* `FurtherTheory.CraneYetter.isStateSum_iff_of_isSignature`
* `FurtherTheory.CraneYetter.isStateSum_projectivePlane_iff`
* `FurtherTheory.CraneYetter.isStateSum_neg_projectivePlane_iff`
-/

open CategoryTheory TensorCat AlgebraicTopology
open scoped Manifold ContDiff

universe w v u

namespace FurtherTheory.CraneYetter

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- For a modular category of dimension `x ^ 2` with Gauss sum `x * y` every triangulation of class
`C¹` of a closed oriented 4-manifold with signature `s` has the state sum `x ^ χ * y ^ s` and no
other. -/
theorem isStateSum_iff_of_isSignature (hC : IsModular k θ) {x y : k}
    (hx : x ^ 2 = premodularDim k θ) (hy : x * y = gaussSum k θ 1)
    {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    [IsManifold (𝓡 4) ∞ W] [CompactSpace W] {o : Manifold.Orientation (𝓡 4) W} {s : ℤ}
    (hs : Manifold.IsSignature 1 o s) {T : TriangulationB W} (hT : T.IsOfClass (𝓡 4) 1) (z : k) :
    CraneYetter.IsStateSum k θ W o T z ↔ z = x ^ eulerCharacteristic W * y ^ s := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have := hC.1.1
  obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o hdim
  exact CraneYetter.Bridge.isStateSum_iff_eq_zpow_mul_zpow θ hC.1
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X)
    (DefectTQFT.Walls.hasTrivialMugerCenter_of_isModular hC)
    (hx.trans hC.gaussSum_mul_gaussSum.symm) hy (hT.isCombinatorialFourManifold hdim)
    (oT.isFundamentalCycle_singularChain_iff.2 hoT) hs z

variable [CharZero k]

/-- For a modular category the state sum of the complex projective plane is the product of the
Gauss sum of the twist and the dimension. -/
theorem isStateSum_projectivePlane_iff (hC : IsModular k θ)
    {T : TriangulationB Kirby.ProjectivePlane} (hT : T.IsOfClass (𝓡 4) 1) (z : k) :
    CraneYetter.IsStateSum k θ Kirby.ProjectivePlane Kirby.ProjectivePlane.orientation T z ↔
      z = gaussSum k θ 1 * premodularDim k θ := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (premodularDim k θ) (n := 2) (by norm_num)
  have hx0 : x ≠ 0 := fun h => HandleCalculus.premodularDim_ne_zero k hC.1 (by rw [← hx, h]; simp)
  rw [isStateSum_iff_of_isSignature hC hx (y := gaussSum k θ 1 / x) (by field_simp)
    Kirby.ProjectivePlane.isSignature_orientation hT, Kirby.ProjectivePlane.eulerCharacteristic_eq,
    ← hx]
  have : x ^ (3 : ℤ) * (gaussSum k θ 1 / x) ^ (1 : ℤ) = gaussSum k θ 1 * x ^ 2 := by
    rw [zpow_one, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [this]

/-- For a modular category the state sum of the complex projective plane with the opposite
orientation is the product of the Gauss sum of the inverse twist and the dimension. -/
theorem isStateSum_neg_projectivePlane_iff (hC : IsModular k θ)
    {T : TriangulationB Kirby.ProjectivePlane} (hT : T.IsOfClass (𝓡 4) 1) (z : k) :
    CraneYetter.IsStateSum k θ Kirby.ProjectivePlane (-Kirby.ProjectivePlane.orientation) T z ↔
      z = gaussSum k θ (-1) * premodularDim k θ := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (premodularDim k θ) (n := 2) (by norm_num)
  have hN := HandleCalculus.premodularDim_ne_zero k hC.1
  have hx0 : x ≠ 0 := fun h => hN (by rw [← hx, h]; simp)
  have hg := hC.gaussSum_mul_gaussSum
  have hg0 : gaussSum k θ 1 ≠ 0 := fun h => hN (by rw [← hg, h, zero_mul])
  rw [isStateSum_iff_of_isSignature hC hx (y := gaussSum k θ 1 / x) (by field_simp)
    Kirby.ProjectivePlane.isSignature_orientation.neg_orientation hT,
    Kirby.ProjectivePlane.eulerCharacteristic_eq]
  have : x ^ (3 : ℤ) * (gaussSum k θ 1 / x) ^ (-1 : ℤ) = gaussSum k θ (-1) * premodularDim k θ := by
    rw [zpow_neg_one, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, inv_div,
      ← mul_div_assoc, ← pow_succ, div_eq_iff hg0, mul_right_comm, mul_comm (gaussSum k θ (-1)), hg,
      ← hx]
    ring
  rw [this]

end FurtherTheory.CraneYetter
