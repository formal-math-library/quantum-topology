import Canon.FurtherTheory.FilteredLieIso
import Canon.GroupTheory.GroupAlgebraCompletion
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Malcev Lie algebras and completed graded Lie algebras

## Main result

* `FurtherTheory.exists_isFilteredLieIso`: a Malcev Lie algebra is the completion of a graded Lie
  algebra when the completed group algebra is that of a graded algebra and its primitive elements
  are the series of elements of the Lie algebra.
-/

noncomputable section

open Group

namespace FurtherTheory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k G A L : Type*} [CommRing k] [Group G] [Ring A] [Algebra k A] [LieRing L]
  [LieAlgebra k L] {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜] {ℳ : ℕ → Submodule k L}

/-- **Malcev Lie algebras from algebra isomorphisms.**  Let `j` be an injective homomorphism from a
graded Lie algebra to a graded algebra, and let `ρ` be a bijective homomorphism from the completed
group algebra of `G` to the completion of the graded algebra that respects the filtrations.  If the
primitive elements are those whose values have all their terms in the image of `j`, then `ρ` gives
an isomorphism of filtered Lie algebras from the Malcev Lie algebra of `G` onto the completion of
the graded Lie algebra. -/
theorem exists_isFilteredLieIso {j : L →ₗ⁅k⁆ A} (hj : Function.Injective j)
    (hdeg : ∀ d, ∀ a ∈ ℳ d, j a ∈ 𝒜 d)
    {ρ : GroupAlgebraCompletion k G →ₐ[k] GradedCompletion 𝒜} (hbij : Function.Bijective ρ)
    (hfil : ∀ z m, ρ z ∈ GradedCompletion.degreeGE 𝒜 m ↔
      z ∈ GroupAlgebraCompletion.filtration k G m)
    (hmal : ∀ z, z ∈ GroupAlgebraCompletion.malcevLie k G ↔
      ∀ d, GradedCompletion.component 𝒜 d (ρ z) ∈ (ℳ d).map j.toLinearMap) :
    ∃ e : GroupAlgebraCompletion.malcevLie k G ≃ₗ[k] GradedCompletion.space ℳ,
      IsFilteredLieIso (fun m => (GroupAlgebraCompletion.filtration k G m).comap
        (SMulMemClass.subtype (GroupAlgebraCompletion.malcevLie k G))) ℳ e ∧
      ∀ x d, GradedCompletion.component 𝒜 d (ρ x.1) = j ((e x).1 d) := by
  choose f hf hf' using fun (x : GroupAlgebraCompletion.malcevLie k G) d =>
    Submodule.mem_map.1 ((hmal x.1).1 x.2 d)
  let e₀ : GroupAlgebraCompletion.malcevLie k G →ₗ[k] GradedCompletion.space ℳ :=
    { toFun := fun x => ⟨fun d => f x d, fun d => hf x d⟩
      map_add' := fun x y => Subtype.ext <| funext fun d => hj <| by
        simp only [Submodule.coe_add, Pi.add_apply, map_add]
        refine ((hf' (x + y) d).trans ?_).trans (congrArg₂ (· + ·) (hf' x d) (hf' y d)).symm
        exact (congrArg _ (map_add ρ x.1 y.1)).trans (map_add _ _ _)
      map_smul' := fun r x => Subtype.ext <| funext fun d => hj <| by
        simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
        refine ((hf' (r • x) d).trans ?_).trans (congrArg (r • ·) (hf' x d)).symm
        exact (congrArg _ (map_smul ρ r x.1)).trans (map_smul _ _ _) }
  have hterm : ∀ x d, GradedCompletion.component 𝒜 d (ρ x.1) = j ((e₀ x).1 d) :=
    fun x d => (hf' x d).symm
  have hbij₀ : Function.Bijective e₀ := by
    refine ⟨fun x y h => Subtype.ext (hbij.1 (GradedCompletion.ext fun d => ?_)), fun v => ?_⟩
    · rw [hterm, hterm, h]
    · obtain ⟨z, hz⟩ := hbij.2 (GradedCompletion.mk 𝒜 fun d => ⟨_, hdeg d _ (v.2 d)⟩)
      have hzm : z ∈ GroupAlgebraCompletion.malcevLie k G := (hmal z).2 fun d =>
        ⟨v.1 d, v.2 d, by rw [hz, GradedCompletion.component_mk]; rfl⟩
      refine ⟨⟨z, hzm⟩, Subtype.ext (funext fun d => hj ?_)⟩
      rw [← hterm, hz, GradedCompletion.component_mk]
  refine ⟨LinearEquiv.ofBijective e₀ hbij₀, ⟨fun x y d => hj ?_, fun x m => ?_⟩, hterm⟩
  · change j ((e₀ ⁅x, y⁆).1 d) = j (∑ q ∈ Finset.antidiagonal d, ⁅(e₀ x).1 q.1, (e₀ y).1 q.2⁆)
    rw [map_sum, ← hterm, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, map_sub,
      map_mul, map_mul, map_sub, GradedCompletion.component_mul, GradedCompletion.component_mul]
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, ← hterm,
      Finset.sum_sub_distrib]
    refine congrArg (_ - ·) ?_
    exact (Finset.Nat.sum_antidiagonal_swap
      (f := fun q => GradedCompletion.component 𝒜 q.1 (ρ y.1) *
        GradedCompletion.component 𝒜 q.2 (ρ x.1))).symm
  · refine (hfil x.1 m).symm.trans (GradedCompletion.mem_degreeGE.trans ?_)
    refine forall₂_congr fun d _ => ?_
    rw [hterm, map_eq_zero_iff _ hj]
    rfl

end FurtherTheory
