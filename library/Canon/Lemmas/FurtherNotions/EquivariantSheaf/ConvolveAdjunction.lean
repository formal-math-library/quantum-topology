/-
Adjunctions between convolutions of complexes of coherent sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ZigzagCriteria
import Canon.Lemmas.StatementNotions.CautisKamnitzer.KernelToModules
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Adjunctions between convolutions of complexes of coherent sheaves

An adjunction between two convolutions of complexes of modules with bounded coherent cohomology is
one between the convolutions of complexes of coherent sheaves, with the same unit and counit.

## Main results

* `FurtherNotions.EquivariantSheaf.exists_adjunction_convolve`
-/

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

open FurtherTheory.EquivariantSheaf

noncomputable section

namespace FurtherNotions.EquivariantSheaf

/-- An adjunction restricts to full subcategories that its functors preserve, with the same unit and
counit up to isomorphism. -/
theorem exists_adjunction_of_fullyFaithful {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] {i : C ⥤ C'} {j : D ⥤ D'} (hi : i.FullyFaithful)
    (hj : j.FullyFaithful) {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj : F' ⊣ G') {F : C ⥤ D} {G : D ⥤ C}
    (f : F ⋙ j ≅ i ⋙ F') (g : G ⋙ i ≅ j ⋙ G') :
    ∃ γ : F ⊣ G,
      (∀ {A : D} {A' : D'} (a : j.obj A ≅ A'), ∃ e : j.obj (F.obj (G.obj A)) ≅ F'.obj (G'.obj A'),
        j.map (γ.counit.app A) ≫ a.hom = e.hom ≫ adj.counit.app A') ∧
      ∀ {A : C} {A' : C'} (a : i.obj A ≅ A'), ∃ e : i.obj (G.obj (F.obj A)) ≅ G'.obj (F'.obj A'),
        i.map (γ.unit.app A) ≫ e.hom = a.hom ≫ adj.unit.app A' := by
  refine ⟨adj.restrictFullyFaithful hi hj f.symm g.symm, fun {A A'} a => ?_, fun {A A'} a => ?_⟩
  · refine ⟨f.app _ ≪≫ F'.mapIso (g.app A ≪≫ G'.mapIso a), ?_⟩
    simp
  · refine ⟨g.app _ ≪≫ G'.mapIso (f.app A ≪≫ F'.mapIso a), ?_⟩
    have h : G'.map (f.inv.app A) ≫ G'.map (f.hom.app A) = 𝟙 _ := by
      rw [← G'.map_comp, Iso.inv_hom_id_app, G'.map_id]
    simp [reassoc_of% h]

/-- A triangulated functor sends the cones of a map to those of the isomorphic maps. -/
theorem nonempty_obj_iso_of_distTriang {C D : Type*} [Category* C] [Category* D] [HasZeroObject C]
    [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {h : z ⟶ x⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    {x' y' z' : D} {f' : x' ⟶ y'} {g' : y' ⟶ z'} {h' : z' ⟶ x'⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk f' g' h' ∈ distTriang D) (a : F.obj x ≅ x') (b : F.obj y ≅ y')
    (comm : F.map f ≫ b.hom = a.hom ≫ f') : Nonempty (F.obj z ≅ z') :=
  ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (F.map_distinguished _ hT) hT' a b comm)⟩

/-- A coherent sheaf in one degree, not twisted, as a complex of modules. -/
def ofSheafZeroToModules {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]
    (M : X.Modules) (hM : IsCoherent M) (n : ℤ) :
    (toModules X).obj (ofSheaf M hM n 0) ≅ (DerivedCategory.singleFunctor _ n).obj M :=
  StatementNotions.CautisKamnitzer.ofSheafToModules M hM n 0 ≪≫
    (eqToIso (congrArg (derivedTwist X) neg_zero) ≪≫ derivedTwistZeroIso X).app _

variable {ι κ P : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ] [Fintype κ]
  [Nonempty κ] [Preorder P] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Z : GradedRingDiagram {s : Finset κ // s.Nonempty}} [IsSmoothVariety X] [IsSmoothProjective Y]
  [IsSmoothProjective Z]

/-- **An adjunction between convolutions of complexes of modules** with bounded coherent cohomology
is one between the convolutions of complexes of coherent sheaves, with the same unit and counit. -/
theorem exists_adjunction_convolve {K : BoundedDerived (Y.prod Z)} {R : BoundedDerived (Z.prod Y)}
    {G : DerivedCategory (Y.prod Z).Modules} {H : DerivedCategory (Z.prod Y).Modules}
    (k : (toModules _).obj K ≅ G) (r : (toModules _).obj R ≅ H) {hG : _} {hH : _}
    (adj : boundedCoherentRestrict ((convolution X Y Z).obj G) hG ⊣
      boundedCoherentRestrict ((convolution X Z Y).obj H) hH) :
    ∃ γ : convolve (X := X) K ⊣ convolve R,
      (∀ (A) (A' : BoundedCoherentDerived (X.prod Z)) (a : (toModules _).obj A ≅ A'.obj),
        ∃ e : (toModules _).obj ((convolve K).obj ((convolve R).obj A)) ≅
            ((convolution X Y Z).obj G).obj (((convolution X Z Y).obj H).obj A'.obj),
          (toModules _).map (γ.counit.app A) ≫ a.hom = e.hom ≫ (adj.counit.app A').hom) ∧
      ∀ (A) (A' : BoundedCoherentDerived (X.prod Y)) (a : (toModules _).obj A ≅ A'.obj),
        ∃ e : (toModules _).obj ((convolve R).obj ((convolve K).obj A)) ≅
            ((convolution X Z Y).obj H).obj (((convolution X Y Z).obj G).obj A'.obj),
          (toModules _).map (γ.unit.app A) ≫ e.hom = a.hom ≫ (adj.unit.app A').hom := by
  let i : BoundedDerived (X.prod Y) ⥤ BoundedCoherentDerived (X.prod Y) :=
    (isBoundedCoherent _).lift (toModules _) isBoundedCoherent_toModules
  let j : BoundedDerived (X.prod Z) ⥤ BoundedCoherentDerived (X.prod Z) :=
    (isBoundedCoherent _).lift (toModules _) isBoundedCoherent_toModules
  have hi : i.FullyFaithful := Functor.FullyFaithful.ofCompFaithful (G := (isBoundedCoherent _).ι)
    (Functor.FullyFaithful.ofFullyFaithful (toModules _))
  have hj : j.FullyFaithful := Functor.FullyFaithful.ofCompFaithful (G := (isBoundedCoherent _).ι)
    (Functor.FullyFaithful.ofFullyFaithful (toModules _))
  let f : convolve K ⋙ j ≅ i ⋙ boundedCoherentRestrict ((convolution X Y Z).obj G) hG :=
    Functor.fullyFaithfulCancelRight (isBoundedCoherent _).ι
      (convolveToModules K ≪≫ Functor.isoWhiskerLeft (toModules _) ((convolution X Y Z).mapIso k))
  let g : convolve R ⋙ i ≅ j ⋙ boundedCoherentRestrict ((convolution X Z Y).obj H) hH :=
    Functor.fullyFaithfulCancelRight (isBoundedCoherent _).ι
      (convolveToModules R ≪≫ Functor.isoWhiskerLeft (toModules _) ((convolution X Z Y).mapIso r))
  obtain ⟨γ, h₁, h₂⟩ := exists_adjunction_of_fullyFaithful hi hj adj f g
  refine ⟨γ, fun A A' a => ?_, fun A A' a => ?_⟩
  · obtain ⟨e, he⟩ := h₁ ((isBoundedCoherent _).fullyFaithfulι.preimageIso a : j.obj A ≅ A')
    exact ⟨(isBoundedCoherent _).ι.mapIso e, congrArg (fun f => f.hom) he⟩
  · obtain ⟨e, he⟩ := h₂ ((isBoundedCoherent _).fullyFaithfulι.preimageIso a : i.obj A ≅ A')
    exact ⟨(isBoundedCoherent _).ι.mapIso e, congrArg (fun f => f.hom) he⟩

end FurtherNotions.EquivariantSheaf

end
