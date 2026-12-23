import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.EvaluationTransport

/-!
# Tensoring with an object in the monoidal homotopy category

For an object `b` of a symmetric monoidal infinity-category `C` with tensor product `T`, tensoring
with `b` in the monoidal homotopy category is the functor that `x ↦ T (x, b)` induces on
homotopy categories.  So what holds for the functor of infinity-categories, such as preserving
colimits, is inherited by the tensor product of the homotopy category.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20 and Section 2.0.

## Main results

* `InfinityCat.Operators.nonempty_tensorRight_iso`: the natural isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- A monoidal transformation commutes with the comparison of a tensor product followed by a
morphism, up to identifications of the objects. -/
theorem transport_square {A B : Type*} [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] (F G : A ⥤ B) [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] {p q r : A} (i : p ⊗ q ≅ r) {x x' y w w' : B}
    (hx : x = F.obj p) (hx' : G.obj p = x') (hy : y = F.obj q) (hy' : G.obj q = y)
    (hw : F.obj r = w) (hw' : G.obj r = w') (f : x ⟶ x') (g : w ⟶ w')
    (hf : τ.app p = eqToHom hx.symm ≫ f ≫ eqToHom hx'.symm)
    (hq : τ.app q = eqToHom (hy.symm.trans hy'.symm))
    (hg : τ.app r = eqToHom hw ≫ g ≫ eqToHom hw'.symm) :
    f ▷ y ≫ ((eqToIso hx'.symm ⊗ᵢ eqToIso hy'.symm) ≪≫ Functor.Monoidal.μIso G p q ≪≫
        G.mapIso i ≪≫ eqToIso hw').hom =
      ((eqToIso hx ⊗ᵢ eqToIso hy) ≪≫ Functor.Monoidal.μIso F p q ≪≫ F.mapIso i ≪≫
        eqToIso hw).hom ≫ g := by
  subst hx hx' hw hw' hy
  have hμ := NatTrans.IsMonoidal.tensor (τ := τ) p q
  have hn := τ.naturality i.hom
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg
  subst hf hg
  simp only [eqToIso_refl, Iso.trans_hom, MonoidalCategory.tensorIso_hom, eqToIso.hom,
    Iso.refl_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Category.comp_id, Category.assoc,
    hn]
  simp only [← Category.assoc]
  refine congrArg (· ≫ G.map i.hom) ?_
  rw [show (𝟙 (F.obj p) ⊗ₘ 𝟙 (F.obj q)) = 𝟙 _ by simp, Category.id_comp, hμ, hq]
  simp [MonoidalCategory.tensorHom_def]

/-- The tensor product with `b` in the monoidal homotopy category is induced by `T (-, b)`. -/
theorem nonempty_tensorRight_iso
    {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
    (b : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    Nonempty (underlyingToColours C ⋙ tensorRight (objColour b) ≅
      Truncated.mapHomotopyCategory
          ((truncation 2).map (lift (𝟙 (underlyingSSet C)) (SSet.const b) ≫ T)) ⋙
        underlyingToColours C) := by
  let U := underlyingSSet C
  obtain ⟨i⟩ := nonempty_diagramColour_tensor_iso (C := C) hT (𝟙 U) (SSet.const b)
  let Ψ (z : U _⦋0⦌) := colourFunctor (isOperatorCategory_homotopyIndex (pointwise C U))
    (isOperatorCategory_homotopyIndex C) (pointwiseEval C U z)
  have hP : ∀ (z : U _⦋0⦌) (p : U ⟶ underlyingSSet C),
      (Ψ z).obj (diagramColour p) = objColour (p.app _ z) :=
    fun z p => pointwiseEval_colour_diagramColour p z
  have hb : ∀ z : U _⦋0⦌, objColour b = (Ψ z).obj (diagramColour (SSet.const b)) := fun z =>
    ((hP z _).trans (congrArg objColour (const_app_vertex b z))).symm
  refine ⟨Truncated.HomotopyCategory.mkNatIso (fun z =>
    (eqToIso (hP z (𝟙 U)).symm ⊗ᵢ eqToIso (hb z)) ≪≫
      Functor.Monoidal.μIso (Ψ z) (diagramColour (𝟙 U)) (diagramColour (SSet.const b)) ≪≫
        (Ψ z).mapIso i ≪≫ eqToIso (hP z _)) fun z z' e => ?_⟩
  let e' : Edge (X := U) z z' := Edge.ofTruncated e
  refine transport_square (Ψ z) (Ψ z') (evalTransport C e') i _ (hP z' (𝟙 U)) (hb z) (hb z').symm
    _ (hP z' _) _ _ ?_ ?_ ?_
  · exact evalTransport_app_diagramColour e' (𝟙 U) (hP z _) (hP z' _).symm
  · refine (evalTransport_app_diagramColour e' (SSet.const b) (hP z _) (hP z' _).symm).trans ?_
    let h₀ := congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj U))
      (const_app_vertex b (show U _⦋0⦌ from z))
    let h₁ := congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj U))
      (const_app_vertex b (show U _⦋0⦌ from z'))
    have hid : Truncated.HomotopyCategory.homMk (e'.map (SSet.const b)).toTruncated =
        eqToHom (h₀.trans h₁.symm) := by
      refine (TwoCells.eqToHom_homMk_eqToHom (E := U) (Edge.id b).toTruncated
        (e'.map (SSet.const b)).toTruncated (const_app_edge b e'.edge).symm h₀
          h₁.symm).symm.trans ?_
      rw [show Truncated.HomotopyCategory.homMk (Edge.id b).toTruncated = 𝟙 _ from
        Truncated.HomotopyCategory.homMk_id _, Category.id_comp, eqToHom_trans]
    rw [hid, eqToHom_map]
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  · exact evalTransport_app_diagramColour e' _ (hP z _) (hP z' _).symm

end Operators

end InfinityCat
