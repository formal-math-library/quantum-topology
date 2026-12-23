import Canon.Bridge.Proofs.CraneYetter.Moves.Independence
import Canon.Published2.CraneYetter.FifteenJ

/-!
# The fusion spaces of a tetrahedron

The proofs use two spaces of morphisms of a tetrahedron `abcd` with labelled triangles,
`CraneYetter.Bridge.UpHom` and `CraneYetter.Bridge.DownHom`. They are the official fusion spaces
`Published2.CraneYetter.fusionSpace` of the tetrahedron with its two orientations, up to the order
of the two factors: the official spaces take the objects of `abc` and `acd`, and those of `abd` and
`bcd`, in this order, and the proofs take them in the opposite order. The braidings of the factors
give linear equivalences, and these turn the composite of a vector and a dual vector into a
conjugate of it, so that its trace does not change.

## Main results

* `Published2.Links.CraneYetter.upHomEquiv`, `Published2.Links.CraneYetter.downHomEquiv`: the
  equivalences.
* `Published2.Links.CraneYetter.upHomEquiv_comp_downHomEquiv`: they respect composites.
-/

universe w v u i

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex
open _root_.CraneYetter.Bridge

namespace Published2.Links.CraneYetter

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {ι : Type i} (J : ι → C) {V W : Type*} [LinearOrder V]
  {K : PreAbstractSimplicialComplex V}

/-- The morphisms of the official fusion space of a tetrahedron with the orientation of the vertex
order. -/
noncomputable def posHom (l : K.OrdTriangle → ι) (τ : K.OrdTetrahedron) :
    Published2.CraneYetter.fusionSpace k J l τ 1 ≃ₗ[k]
      (J (l τ.face3) ⊗ J (l τ.face1) ⟶ J (l τ.face2) ⊗ J (l τ.face0)) :=
  (eqToIso (if_pos rfl : Published2.CraneYetter.fusionSpace k J l τ 1 = _)).toLinearEquiv

/-- The morphisms of the official fusion space of a tetrahedron with the opposite orientation. -/
noncomputable def negHom (l : K.OrdTriangle → ι) (τ : K.OrdTetrahedron) :
    Published2.CraneYetter.fusionSpace k J l τ (-1) ≃ₗ[k]
      (J (l τ.face2) ⊗ J (l τ.face0) ⟶ J (l τ.face3) ⊗ J (l τ.face1)) :=
  (eqToIso (if_neg (by decide) :
    Published2.CraneYetter.fusionSpace k J l τ (-1) = _)).toLinearEquiv

variable (f : (Fin 3 → W) → ι) (p : V → W)

/-- The labels of the ordered triangles of a complex, when the triples of points of `W` have the
labels `f` and the vertices lie at the points `p`. -/
def triangleLabel (t : K.OrdTriangle) : ι :=
  f ![p t.1.1, p t.1.2.1, p t.1.2.2]

/-- Every quadruple of points, increasing or not, is that of the vertices of a tetrahedron. -/
theorem exists_comp_toFun_eq (q : Fin 4 → W) :
    ∃ τ : (⊤ : PreAbstractSimplicialComplex (Fin 4)).OrdTetrahedron, q ∘ τ.toFun = q :=
  ⟨⟨(0, 1, 2, 3), by decide, by decide, by decide, Finset.insert_nonempty _ _⟩, by
    funext i
    fin_cases i <;> rfl⟩

/-- The maps of a tetrahedron from `acd ⊗ abc` to `bcd ⊗ abd` are the official fusion space of the
tetrahedron with the orientation of the vertex order. -/
noncomputable def upHomEquiv (τ : K.OrdTetrahedron) :
    UpHom J f (p ∘ τ.toFun) ≃ₗ[k]
      Published2.CraneYetter.fusionSpace k J (triangleLabel f p) τ 1 :=
  (Linear.homCongr k (β_ (J (triangleLabel f p τ.face1)) (J (triangleLabel f p τ.face3)))
    (β_ (J (triangleLabel f p τ.face0)) (J (triangleLabel f p τ.face2)))) ≪≫ₗ (posHom k J _ τ).symm

/-- The maps of a tetrahedron from `bcd ⊗ abd` to `acd ⊗ abc` are the official fusion space of the
tetrahedron with the orientation opposite to the vertex order. -/
noncomputable def downHomEquiv (τ : K.OrdTetrahedron) :
    DownHom J f (p ∘ τ.toFun) ≃ₗ[k]
      Published2.CraneYetter.fusionSpace k J (triangleLabel f p) τ (-1) :=
  (Linear.homCongr k (β_ (J (triangleLabel f p τ.face0)) (J (triangleLabel f p τ.face2)))
    (β_ (J (triangleLabel f p τ.face1)) (J (triangleLabel f p τ.face3)))) ≪≫ₗ (negHom k J _ τ).symm

/-- The composite of two maps of a tetrahedron is a conjugate of the composite of the corresponding
elements of the official fusion spaces. -/
theorem upHomEquiv_comp_downHomEquiv (τ : K.OrdTetrahedron) (g : UpHom J f (p ∘ τ.toFun))
    (h : DownHom J f (p ∘ τ.toFun)) :
    posHom k J _ τ (upHomEquiv k J f p τ g) ≫ negHom k J _ τ (downHomEquiv k J f p τ h) =
      (β_ (J (triangleLabel f p τ.face1)) (J (triangleLabel f p τ.face3))).inv ≫ (g ≫ h) ≫
        (β_ (J (triangleLabel f p τ.face1)) (J (triangleLabel f p τ.face3))).hom := by
  have key : ∀ {X Y X' Y' : C} (e : X ≅ X') (e' : Y ≅ Y') (g : X ⟶ Y) (h : Y ⟶ X),
      Linear.homCongr k e e' g ≫ Linear.homCongr k e' e h = e.inv ≫ (g ≫ h) ≫ e.hom := by
    simp [Linear.homCongr_apply]
  simp only [upHomEquiv, downHomEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact key _ _ g h

end Published2.Links.CraneYetter
