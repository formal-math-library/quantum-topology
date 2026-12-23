import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits

/-!
# Fibres over objects without endomorphisms

Over an object of a category whose only endomorphism is the identity, maps to the fibre are
naturally equivalent as soon as they are so in the total space.

## Main results

* `InfinityCat.areNaturallyEquivalent_of_subsingleton_end`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X : SSet.{u}} {D : Type u} [Category.{0} D] {v : (nerve D) _⦋0⦌}

/-- A map to a nerve that sends all vertices to an object without endomorphisms is constant. -/
theorem eq_const_of_subsingleton_end (hv : Subsingleton (nerveEquiv v ⟶ nerveEquiv v))
    {f : K ⟶ nerve D} (hf : ∀ k, f.app (op ⦋0⦌) k = v) : f = SSet.const v := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun k => ?_
  have h : ∀ i, (f.app n k).obj i = nerveEquiv v := fun i => by
    have h₁ := hf (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op k)
    rw [NatTrans.naturality_apply] at h₁
    exact congrArg (fun F : ComposableArrows D 0 => F.obj 0) h₁
  refine CategoryTheory.Functor.ext h fun i j g => ?_
  have : Subsingleton ((f.app n k).obj i ⟶ (f.app n k).obj j) := by
    rw [h i, h j]
    exact hv
  exact Subsingleton.elim _ _

/-- **Natural equivalences restrict to fibres over objects without endomorphisms.** -/
theorem areNaturallyEquivalent_of_subsingleton_end
    (hv : Subsingleton (nerveEquiv v ⟶ nerveEquiv v)) {p : X ⟶ nerve D} [InnerFibration p]
    {f g : K ⟶ (fibre p v : SSet.{u})}
    (h : AreNaturallyEquivalent (f ≫ (fibre p _).ι) (g ≫ (fibre p _).ι)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine SatakeTheory.areNaturallyEquivalent_of_fibre
    (areNaturallyEquivalentOver_of_transformation H h₀ h₁ ?_ hH)
  rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]
  refine eq_const_of_subsingleton_end hv fun ⟨k, t⟩ => ?_
  have key : ∀ c : K ⟶ (fibre p v : SSet.{u}), p.app _ ((c ≫ (fibre p v).ι).app _ k) = v :=
    fun c => (vertex_mem_fibre_iff _ _ _).1 (c.app _ k).2
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  match i with
  | 0 => exact (congrArg (fun φ => p.app _ (φ.app (op ⦋0⦌) k)) h₀).trans (key f)
  | 1 => exact (congrArg (fun φ => p.app _ (φ.app (op ⦋0⦌) k)) h₁).trans (key g)

end InfinityCat
