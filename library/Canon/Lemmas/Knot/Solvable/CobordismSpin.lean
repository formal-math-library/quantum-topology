/-
Cup squares across the gluing of a homology product.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.RelativeCohomology.AcyclicEmbedding
import Canon.Lemmas.RelativeCohomology.GluedSpace
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Squares of relative classes of a glued homology product

Let a cobordism `V` which is a homology product be glued to a 4-manifold `W` along `∂W`.  Then
`H²(W', ∂W'; A)` is hit by `H²(W', V; A)` and `H⁴(W', V; A) = H⁴(W, ∂W; A)`, compatibly with
squares; so squares vanish for the glued manifold when they vanish for `W`.

Route: exactness of the triple, and excision of `V`.

## Main results

* `GluedSpace.cochainCup_self_mem_relativeCoboundaries`: the transfer of vanishing squares.
-/

universe u v w

open CategoryTheory AlgebraicTopology Function Set Topology
open scoped NNReal

noncomputable section

namespace GluedSpace

variable {A B N P : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N]
  [TopologicalSpace P] {R : Type w} [CommRing R] {K : Type v} [AddCommGroup K] [Module R K]

/-- If the cup squares of the relative 2-cocycles of `(A, a N)` are relative coboundaries, and
`p : P → B` is an embedding which is bijective on integral homology, then the squares of the
relative 2-cocycles of the glued space modulo the copy of `P` are relative coboundaries. -/
theorem cochainCup_self_mem_relativeCoboundaries (m : K →ₗ[R] K →ₗ[R] K) {a : C(N, A)}
    {b : C(N, B)} (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b) {c₁ : C(ℝ≥0 × N, A)}
    {c₂ : C(ℝ≥0 × N, B)} (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂)
    (h₁ : ∀ y, c₁ (0, y) = a y) (h₂ : ∀ y, c₂ (0, y) = b y) {p : C(P, B)} (hp : IsEmbedding p)
    (hH : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p)))
    (hsq : ∀ ψ ∈ relativeCocycles R A K (range a) 2,
      cochainCup m 2 2 ψ ψ ∈ relativeCoboundaries R A K (range a) 4)
    {φ : singularCochain (GluedSpace a b) K 2}
    (hφ : φ ∈ relativeCocycles R (GluedSpace a b) K (range (inr a b ∘ p)) 2) :
    cochainCup m 2 2 φ φ ∈
      relativeCoboundaries R (GluedSpace a b) K (range (inr a b ∘ p)) 4 := by
  set S := range (inr a b)
  set T := range (inr a b ∘ p) with hT
  have hTS : T ⊆ S := range_comp_subset_range p (inr a b)
  -- the end of the cobordism in the second piece
  let e : B ≃ₜ S := (isClosedEmbedding_inr ha hb).isEmbedding.toHomeomorph
  let p' : C(P, S) := (e : C(B, S)).comp p
  have hp' : IsEmbedding p' := e.isEmbedding.comp hp
  have hp'H : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom p')) := fun k => by
    rw [show TopCat.ofHom p' = TopCat.ofHom p ≫ TopCat.ofHom (e : C(B, S)) from rfl,
      Functor.map_comp, ConcreteCategory.coe_comp]
    exact (singularHomologyLinearEquivOfHomeomorph _ k e).bijective.comp (hH k)
  have hpT : range p' = Subtype.val ⁻¹' T := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
  have : Subsingleton (relativeCohomology R S K (Subtype.val ⁻¹' T) 2) := by
    rw [← hpT]
    exact relativeCohomology.subsingleton_of_forall fun ψ hψ =>
      mem_relativeCoboundaries_of_bijective hp' hp'H hψ
  have hid : MapsTo (ContinuousMap.id (GluedSpace a b)) T S := hTS
  obtain ⟨c', hc'⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero (R := R)
    (A := K) (S := S) 2 hid (fun _ hx => hx) (Submodule.Quotient.mk ⟨φ, hφ⟩)
    (Subsingleton.elim _ _)
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hc'
  change singularCochainMap R K 2 (ContinuousMap.id _) (ψ : singularCochain _ K 2) - φ ∈
    relativeCoboundaries R (GluedSpace a b) K T 2 at hc'
  rw [singularCochainMap_id, LinearMap.id_apply] at hc'
  -- the square of the lift
  let f : C(A, GluedSpace a b) := ⟨inl a b, continuous_inl⟩
  have hm : MapsTo f (range a) S := by
    rintro _ ⟨y, rfl⟩
    exact ⟨b y, (inl_seam y).symm⟩
  have hψψ : cochainCup m 2 2 (ψ : singularCochain _ K 2) ψ ∈
      relativeCoboundaries R (GluedSpace a b) K S 4 := by
    refine (relativeCohomology.mk_eq_zero_iff
      ⟨_, cochainCup_mem_relativeCocycles m ψ.2 ψ.2⟩).1 ?_
    apply (bijective_relativeCohomology_inl (R := R) (K := K) ha hb hc₁ hc₂ h₁ h₂ 4 hm).1
    rw [map_zero, relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
    change singularCochainMap R K (2 + 2) f (cochainCup m 2 2 ψ.1 ψ.1) ∈ _
    rw [show singularCochainMap R K (2 + 2) f (cochainCup m 2 2 ψ.1 ψ.1) =
        cochainCup m 2 2 (singularCochainMap R K 2 f ψ.1) (singularCochainMap R K 2 f ψ.1) from
      funext fun s => (cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom f)) m 2 2
        ψ.1 ψ.1 s).symm]
    exact hsq _ (relativeCocycleMap R K 2 f hm ψ).2
  have hψT : cochainCup m 2 2 (ψ : singularCochain _ K 2) ψ ∈
      relativeCoboundaries R (GluedSpace a b) K T 4 := by
    obtain ⟨η, hη, h⟩ := hψψ
    exact ⟨η, relativeCochains_le_of_subset hTS 3 hη, h⟩
  have e1 : cochainCup m 2 2 φ φ = cochainCup m 2 2 (ψ : singularCochain _ K 2) ψ -
      cochainCup m 2 2 (ψ.1 - φ) ψ.1 - cochainCup m 2 2 φ (ψ.1 - φ) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [e1]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hψT
    (cochainCup_mem_relativeCoboundaries_left m hc' ψ.2.2))
    (cochainCup_mem_relativeCoboundaries_right m hφ.2 hc')

end GluedSpace
