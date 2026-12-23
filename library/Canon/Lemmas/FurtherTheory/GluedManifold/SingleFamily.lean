import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# Morphisms between one-member families

The space of morphisms between two objects of a topological category, in which the morphisms are
injective maps, is a subspace of the space of morphisms between the families with these objects as
their only members, and it is a union of path components there.

* `FurtherTheory.isEmbedding_single_map`
* `FurtherTheory.joined_single_map_iff`
-/

universe u

open CategoryTheory InfinityCat Set Topology

namespace FurtherTheory

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

open OperadicNerve

/-- The space of morphisms between two objects is embedded in the space of morphisms between their
one-member families. -/
theorem isEmbedding_single_map (M N : C) :
    IsEmbedding fun f : M ⟶ N =>
      ((Fam.single hinj).map f : Fam.singleObj U hC M ⟶ Fam.singleObj U hC N) := by
  have hE : Continuous fun F : Fam.singleObj U hC M ⟶ Fam.singleObj U hC N => F.1 0 :=
    (continuous_apply (0 : Fin 1)).comp continuous_subtype_val
  have h : IsEmbedding fun f : M ⟶ N =>
      (Sum.inr ⟨0, f⟩ : Fam.Component (Fam.singleObj U hC M) (Fam.singleObj U hC N) 0) :=
    IsEmbedding.inr.comp (.sigmaMk (σ := fun _ : Fin 1 => M ⟶ N) (i := 0))
  exact .of_comp (Fam.Hom.continuous_ofCopies id (fun f _ => f) (fun f _ => hinj f)
    (fun _ i i' h _ => absurd (Subsingleton.elim i i') h) fun _ => continuous_id) hE h

/-- Two morphisms are joined by a path exactly when the morphisms between one-member families that
they give are. -/
theorem joined_single_map_iff {M N : C} (f g : M ⟶ N) :
    Joined ((Fam.single hinj).map f : Fam.singleObj U hC M ⟶ Fam.singleObj U hC N)
        ((Fam.single hinj).map g) ↔ Joined f g := by
  refine ⟨?_, fun ⟨γ⟩ => ⟨γ.map (isEmbedding_single_map hinj M N).continuous⟩⟩
  rintro ⟨γ⟩
  have hγ : ∀ t, γ t ∈ range fun f : M ⟶ N =>
      ((Fam.single hinj).map f : Fam.singleObj U hC M ⟶ Fam.singleObj U hC N) := by
    intro t
    have h := ((Fam.isLocallyConstant_hom_index _ _).comp_continuous
      γ.continuous).apply_eq_of_preconnectedSpace t 0
    obtain ⟨k, hk⟩ := Fam.Hom.exists_of_index_eq_some (γ t) (a := (0 : Fin 1)) (b := (0 : Fin 1))
      ((congrFun h (0 : Fin 1)).trans (by rw [Function.comp_apply, γ.source]; rfl))
    refine ⟨k, Subtype.ext (funext fun i => ?_)⟩
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hk.symm
  have h1 : JoinedIn ((fun f : M ⟶ N =>
      ((Fam.single hinj).map f : Fam.singleObj U hC M ⟶ Fam.singleObj U hC N)) '' univ)
      ((Fam.single hinj).map f) ((Fam.single hinj).map g) := by
    rw [image_univ]
    exact ⟨γ, hγ⟩
  exact joinedIn_univ.1 (((isEmbedding_single_map hinj M N).isInducing.joinedIn_image
    (mem_univ _) (mem_univ _)).1 h1)

end FurtherTheory
