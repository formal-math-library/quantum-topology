/-
A semifree algebra with two cycles of degree one of non-exact product.
-/
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinOdd

/-!
# A semifree algebra with two cycles of degree one of non-exact product

The semifree resolution of the exterior algebra on two generators of degree one has two cycles
of degree one above the generators. No nonzero multiple of their product is exact, as the
differential of the exterior algebra vanishes.

* `NonClassicalClause.exists_torusAlgebra`
-/

universe u

open CategoryTheory DirectSum DerivedGeometry

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

variable {k : Type u} [CommRing k]

/-- A cycle above a cycle, along a surjection with acyclic kernel. -/
theorem exists_cycle_resolutionProj [Algebra ℚ k] (A : CommDGAlgCat.{u} k)
    (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0) {n : ℤ} {a : A.obj.carrier}
    (ha : a ∈ A.obj.deg n) (hda : A.obj.d a = 0) :
    ∃ e ∈ (semifreeResolution A).obj.deg n, (semifreeResolution A).obj.d e = 0 ∧
      (resolutionProj A).hom.toAlgHom e = a := by
  obtain ⟨x, rfl⟩ := surjective_resolutionProj A hA a
  obtain ⟨c, hc, hdc⟩ := resolutionProj_exists_primitive A ((semifreeResolution A).obj.d x)
    (by rw [(resolutionProj A).hom.map_d, hda]) ((semifreeResolution A).obj.d_d x)
  refine ⟨(decompose (semifreeResolution A).obj.deg (x - c) n).1, SetLike.coe_mem _, ?_, ?_⟩
  · have h0 : (semifreeResolution A).obj.d (x - c) = 0 := by rw [map_sub, hdc, sub_self]
    refine (CommDGAlgCat.d_decompose (A := semifreeResolution A) (x - c) n).trans ?_
    rw [h0, decompose_zero]
    rfl
  · rw [CommDGAlgCat.map_decompose, map_sub, hc, sub_zero]
    exact decompose_of_mem_same _ ha

variable (k) in
/-- The exterior algebra on a generator of degree one. -/
def oneGenerator : CommDGAlgCat.{u} k :=
  CommDGAlgCat.adjoinOdd (B := groundAlgebra k) 0

variable (k) in
/-- The exterior algebra on two generators of degree one. -/
def twoGenerators : CommDGAlgCat.{u} k :=
  CommDGAlgCat.adjoinOdd (B := oneGenerator k) 0

theorem d_oneGenerator (x : (oneGenerator k).obj.carrier) : (oneGenerator k).obj.d x = 0 := by
  suffices key : ∀ z : CommDGAlgCat.OddExtension (groundAlgebra k),
      CommDGAlgCat.OddExtension.d 0 z = 0 from key x
  intro z
  ext <;> simp

theorem d_twoGenerators (x : (twoGenerators k).obj.carrier) : (twoGenerators k).obj.d x = 0 := by
  suffices key : ∀ z : CommDGAlgCat.OddExtension (oneGenerator k),
      CommDGAlgCat.OddExtension.d 0 z = 0 from key x
  intro z
  ext <;> simp [d_oneGenerator]

theorem twoGenerators_deg_eq_zero (m : ℤ) (hm : m < 0) (a : (twoGenerators k).obj.carrier)
    (ha : a ∈ (twoGenerators k).obj.deg m) : a = 0 := by
  have h₁ : ∀ m : ℤ, m < 0 → ∀ b ∈ (oneGenerator k).obj.deg m, b = 0 := fun m hm b hb => by
    obtain ⟨h, h'⟩ := CommDGAlgCat.OddExtension.mem_deg.1 hb
    exact CommDGAlgCat.OddExtension.ext (eq_zero_of_mem_groundDeg k (by omega) h)
      (eq_zero_of_mem_groundDeg k (by omega) h')
  obtain ⟨h, h'⟩ := CommDGAlgCat.OddExtension.mem_deg.1 ha
  exact CommDGAlgCat.OddExtension.ext (h₁ m hm _ h) (h₁ _ (by omega) _ h')

variable (k) in
/-- A semifree algebra with two cycles of degree one whose product has no nonzero exact
multiple. -/
theorem exists_torusAlgebra [Algebra ℚ k] :
    ∃ (R : CommDGAlgCat.{u} k) (e₁ e₂ : R.obj.carrier), IsSemifree R ∧
      e₁ ∈ R.obj.deg 1 ∧ R.obj.d e₁ = 0 ∧ e₂ ∈ R.obj.deg 1 ∧ R.obj.d e₂ = 0 ∧
      ∀ c : k, c ≠ 0 → ∀ b : R.obj.carrier, R.obj.d b ≠ c • (e₁ * e₂) := by
  let y₁ : (twoGenerators k).obj.carrier :=
    (CommDGAlgCat.toAdjoinOdd (B := oneGenerator k) 0).hom.toAlgHom
      (CommDGAlgCat.oddGenerator (B := groundAlgebra k) 0)
  let y₂ : (twoGenerators k).obj.carrier := CommDGAlgCat.oddGenerator (B := oneGenerator k) 0
  have h₁ : y₁ ∈ (twoGenerators k).obj.deg 1 :=
    (CommDGAlgCat.toAdjoinOdd (B := oneGenerator k) 0).hom.map_mem
      (CommDGAlgCat.oddGenerator_mem (B := groundAlgebra k) 0)
  have h₂ : y₂ ∈ (twoGenerators k).obj.deg 1 :=
    CommDGAlgCat.oddGenerator_mem (B := oneGenerator k) 0
  obtain ⟨e₁, he₁, hd₁, hp₁⟩ := exists_cycle_resolutionProj (twoGenerators k)
    twoGenerators_deg_eq_zero h₁ (d_twoGenerators _)
  obtain ⟨e₂, he₂, hd₂, hp₂⟩ := exists_cycle_resolutionProj (twoGenerators k)
    twoGenerators_deg_eq_zero h₂ (d_twoGenerators _)
  refine ⟨_, e₁, e₂, isSemifree_semifreeResolution _, he₁, hd₁, he₂, hd₂, fun c hc b hb => hc ?_⟩
  have h := congrArg (resolutionProj (twoGenerators k)).hom.toAlgHom hb
  rw [(resolutionProj (twoGenerators k)).hom.map_d, d_twoGenerators, map_smul, map_mul, hp₁,
    hp₂] at h
  let sndTwo : (twoGenerators k).obj.carrier →ₗ[k] (oneGenerator k).obj.carrier :=
    CommDGAlgCat.OddExtension.sndHom (B := oneGenerator k)
  let sndOne : (oneGenerator k).obj.carrier →ₗ[k] k :=
    CommDGAlgCat.OddExtension.sndHom (B := groundAlgebra k)
  have hy : sndOne (sndTwo (y₁ * y₂)) = 1 := by
    have h' : sndTwo (y₁ * y₂) = CommDGAlgCat.oddGenerator (B := groundAlgebra k) 0 := by
      show ((⟨CommDGAlgCat.oddGenerator (B := groundAlgebra k) 0, 0⟩ *
        ⟨0, 1⟩ : CommDGAlgCat.OddExtension (oneGenerator k))).snd = _
      rw [CommDGAlgCat.OddExtension.mul_snd]
      simp only [zero_mul, add_zero]
      exact mul_one _
    rw [h']
    rfl
  have h' := congrArg (fun z => sndOne (sndTwo z)) h
  simp only [map_zero, map_smul, hy, smul_eq_mul, mul_one] at h'
  exact h'.symm

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
