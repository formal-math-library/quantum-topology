/-
The sign by which an automorphism changes the cup pairing.
-/
import Canon.Lemmas.Goldman.Ergodicity.MappingClass
import Canon.Lemmas.GroupHomology.Conjugation

/-!
# The sign by which an automorphism changes the cup pairing

An automorphism of a group that multiplies the class of a two-cycle by a sign multiplies the cup
pairing of cocycles on this cycle by the same sign.

## Main results

* `FurtherTheorems.GoldmanNaturality.mapDomain_sub_zsmul_mem_boundaries₂`
* `FurtherTheorems.GoldmanNaturality.cupPairing_comp_inv`
-/

open CategoryTheory Goldman groupHomology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GoldmanNaturality

variable {π : Type} [Group π]

/-- An automorphism that acts on second homology as an integer multiplies every two-cycle by it, up
to a boundary. -/
theorem mapDomain_sub_zsmul_mem_boundaries₂ (α : MulAut π) (s : ℤ)
    (hα : groupHomology.map (α : π ≃* π).toMonoidHom (trivialResHom _) 2 =
      s • 𝟙 (groupHomology (Rep.trivial ℤ π ℤ) 2))
    {c : π × π →₀ ℤ} (hc : c ∈ cycles₂ (Rep.trivial ℤ π ℤ)) :
    Finsupp.mapDomain (fun ab => (α ab.1, α ab.2)) c - s • c ∈
      boundaries₂ (Rep.trivial ℤ π ℤ) := by
  let f := (α : π ≃* π).toMonoidHom
  have he : (chainsMap₂ f (trivialResHom f)).hom =
      Finsupp.lmapDomain ℤ ℤ fun ab => (α ab.1, α ab.2) := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp [f, trivialResHom, Prod.map]
  let z : cycles₂ (Rep.trivial ℤ π ℤ) := ⟨c, hc⟩
  have h : H2π _ (mapCycles₂ f (trivialResHom f) z) = H2π _ (s • z) := by
    have h1 := congr($(H2π_comp_map f (trivialResHom f)) z)
    rw [hα] at h1
    refine Eq.trans h1.symm ?_
    rw [map_zsmul]
    simp
  have hz := (H2π_eq_iff _ _).1 h
  exact (congrArg (fun w : _ × _ →₀ ℤ => w - s • c ∈ boundaries₂ (Rep.trivial ℤ π ℤ))
    (LinearMap.congr_fun he c)).mp hz

universe u

/-- If an automorphism multiplies a chain by an integer, up to a boundary, then the cup pairing of
two cocycles on it is this integer times the pairing of their composites with the inverse. -/
theorem cupPairing_comp_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] {B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G)} {φ : π →* G}
    (hB : ∀ (h : G) X Y, B (LieGroup.adRepresentation I G h X)
      (LieGroup.adRepresentation I G h Y) = B X Y)
    (α : MulAut π) (s : ℤ) {c : π × π →₀ ℤ}
    (hc : Finsupp.mapDomain (fun ab => (α ab.1, α ab.2)) c - s • c ∈
      boundaries₂ (Rep.trivial ℤ π ℤ))
    {u v : π → GroupLieAlgebra I G}
    (hu : ∀ a b, u (a * b) = LieGroup.adRepresentation I G (φ a) (u b) + u a)
    (hv : ∀ a b, v (a * b) = LieGroup.adRepresentation I G (φ a) (v b) + v a) :
    s • cupPairing I B (φ.comp (α⁻¹ : MulAut π).toMonoidHom) c (fun γ => u ((α⁻¹ : MulAut π) γ))
        (fun γ => v ((α⁻¹ : MulAut π) γ)) = cupPairing I B φ c u v := by
  let f : π → π → 𝕜 := fun a b => B (u (α⁻¹ a))
    (LieGroup.adRepresentation I G (φ (α⁻¹ a)) (v (α⁻¹ b)))
  have h := linearCombination_eq_zero_of_mem_boundaries₂ (f := f) (fun a b d => by
    simp only [f, map_mul, hu (α⁻¹ a) (α⁻¹ b), hv (α⁻¹ b) (α⁻¹ d), Module.End.mul_apply, map_add,
      LinearMap.add_apply, hB]
    ring) hc
  rw [map_sub, sub_eq_zero, Finsupp.linearCombination_mapDomain, map_smul] at h
  rw [cupPairing_eq_linearCombination, cupPairing_eq_linearCombination]
  refine Eq.trans h.symm ?_
  congr 2
  funext ab
  simp [f]

end FurtherTheorems.GoldmanNaturality
