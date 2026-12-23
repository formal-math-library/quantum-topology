import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.TensorCat.Graded

/-!
# Graded extensions and direct summands isomorphic to the unit object

In the category of finite-dimensional vector spaces every non-zero morphism from the unit object
has a retraction.  This property passes from the component of degree `1` of a grading to the whole
category, so that it holds for every category reached from the vector spaces by graded extensions.
It fails for the representations of a finite group whose order is zero in the field.

## Main results

* `FurtherNotions.unitSplits_fgModuleCat`
* `FurtherNotions.UnitSplits.of_isTensorEquivalent`
* `FurtherNotions.UnitSplits.of_grading`
* `FurtherNotions.not_unitSplits_fdRep`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe x w v v' u u'

namespace FurtherNotions

/-- Every non-zero morphism from the unit object of the category `C` has a retraction. -/
def UnitSplits (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] : Prop :=
  ∀ (V : C) (f : 𝟙_ C ⟶ V), f ≠ 0 → ∃ r : V ⟶ 𝟙_ C, f ≫ r = 𝟙 (𝟙_ C)

/-- In the category of finite-dimensional vector spaces every non-zero morphism from the unit object
has a retraction: a non-zero vector is not in the kernel of some linear form. -/
theorem unitSplits_fgModuleCat (k : Type w) [Field k] : UnitSplits (FGModuleCat.{w} k) := by
  intro V f hf
  have h1 : f.hom.hom (1 : k) ≠ 0 := fun h => hf (FGModuleCat.hom_ext (LinearMap.ext_ring h))
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective f.hom.hom
    (LinearMap.ker_eq_bot'.2 fun (c : k) hc => by
      have h2 : c • f.hom.hom (1 : k) = 0 := by
        rw [← map_smul, smul_eq_mul, mul_one]
        exact hc
      exact (smul_eq_zero.1 h2).resolve_right h1)
  exact ⟨FGModuleCat.ofHom φ, FGModuleCat.hom_ext hφ⟩

/-- The property is invariant under tensor equivalences. -/
theorem UnitSplits.of_isTensorEquivalent {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] (hD : UnitSplits D)
    (e : IsTensorEquivalent k C D) : UnitSplits C := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := e
  intro V f hf
  obtain ⟨r, hr⟩ := hD (F.obj V) (Functor.LaxMonoidal.ε F ≫ F.map f) fun h => hf (by
    apply F.map_injective
    rw [F.map_zero, ← cancel_epi (Functor.LaxMonoidal.ε F), h, comp_zero])
  obtain ⟨s, hs⟩ := F.map_surjective (r ≫ Functor.LaxMonoidal.ε F)
  refine ⟨s, F.map_injective ?_⟩
  rw [F.map_comp, hs, F.map_id, ← cancel_epi (Functor.LaxMonoidal.ε F), Category.comp_id,
    ← Category.assoc, ← Category.assoc, hr, Category.id_comp]

/-- If the component of degree `1` of a grading has the property, so has the graded category: a
morphism from the unit object is zero on the summands of the other degrees. -/
theorem UnitSplits.of_grading {G : Type x} [Group G] {C : Type u} [Category.{v} C]
    [Preadditive C] [MonoidalCategory C] (γ : Grading G C)
    (h : UnitSplits (γ.component 1).FullSubcategory) : UnitSplits C := by
  classical
  intro V f hf
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition V
  obtain ⟨i, hi⟩ : ∃ i, f ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hf
    calc f = (f ≫ e.hom) ≫ 𝟙 b.pt ≫ e.inv := by simp
      _ = ∑ i, (f ≫ e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv := by
        rw [← IsBilimit.total hb, Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
      _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hcon i, zero_comp]
  have hd : d i = 1 := by
    by_contra hne
    exact hi (γ.eq_zero_of_ne (Ne.symm hne) γ.unit_mem (hY i) _)
  obtain ⟨r, hr⟩ := h ⟨Y i, hd ▸ hY i⟩ (ObjectProperty.homMk (f ≫ e.hom ≫ b.π i)) fun h0 =>
    hi (congrArg (fun t => t.hom) h0)
  exact ⟨e.hom ≫ b.π i ≫ r.hom, by simpa using congrArg (fun t => t.hom) hr⟩

/-- For a finite group `G` whose order is zero in the field `k`, the morphism from the trivial
representation to the regular representation has no retraction: a retraction takes the same value
on all elements of `G`. -/
theorem not_unitSplits_fdRep (k G : Type u) [Field k] [Group G] [Finite G]
    (h : (Nat.card G : k) = 0) : ¬ UnitSplits (FDRep k G) := by
  classical
  intro hs
  have := Fintype.ofFinite G
  let s (g : G) : MonoidAlgebra k G := MonoidAlgebra.single g 1
  let X : FDRep k G := FDRep.of (Representation.leftRegular k G)
  have hρ : ∀ g a : G, X.ρ g (s a) = s (g * a) := fun g a =>
    Representation.ofMulAction_single g a 1
  let x : X := ∑ g : G, s g
  have hx : ∀ g : G, X.ρ g x = x := fun g => by
    refine (map_sum (Representation.leftRegular k G g) s _).trans ?_
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ (hρ g)
  have hx0 : x ≠ 0 := fun h0 => by
    have h1 : (∑ g : G, s g).coeff 1 = 0 :=
      congrArg (fun y : MonoidAlgebra k G => y.coeff 1) h0
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
    simp [s, Finsupp.single_apply] at h1
  obtain ⟨r, hr⟩ := hs X (fdRepUnitHom X x hx) fun h0 => hx0 (by
    rw [← fdRepUnitHom_apply_one X x hx, h0]
    rfl)
  let φ : MonoidAlgebra k G →ₗ[k] k := r.hom.hom.hom
  have h1 : φ x = 1 := by
    rw [← fdRepUnitHom_apply_one X x hx]
    exact congrArg (fun t : 𝟙_ (FDRep k G) ⟶ 𝟙_ (FDRep k G) => (t.hom.hom.hom : k →ₗ[k] k) 1) hr
  have h2 : ∀ g : G, φ (s g) = φ (s 1) := fun g => by
    have h3 := fdRep_hom_comm_apply r g (s 1)
    rw [hρ, mul_one] at h3
    exact h3
  refine zero_ne_one (α := k) ?_
  calc (0 : k) = ∑ g : G, φ (s g) := by
        simp [h2, ← Nat.card_eq_fintype_card, h]
    _ = 1 := by rw [← map_sum]; exact h1

end FurtherNotions
