import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Components

/-!
# The edges of a staircase

The component of an edge of a staircase is its edge `x i` when it crosses the step `i`, and
degenerate otherwise.

## Main results

* `FurtherProofs.RelativeLoops.IsStaircase.nonempty_iso`
* `FurtherProofs.RelativeLoops.nonempty_iso_of_components`
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RelativeLoops

open HigherCat HigherCat.Bridge HigherCat.SegalDiagram

section

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : SegalDiagram P)

include hP in
/-- Objects with isomorphic components are isomorphic. -/
theorem nonempty_iso_of_components {m : ℕ} {A B : gammaLevel P m}
    (h : ∀ i, Nonempty ((gammaPr P (SegalGamma.segalMorphism m i)).obj A ≅
      (gammaPr P (SegalGamma.segalMorphism m i)).obj B)) : Nonempty (A ≅ B) :=
  have := hP m
  ⟨(gammaSegal P m).preimageIso (Pi.isoMk fun i => (h i).some)⟩

end

variable {W : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hW : ∀ m, IsPinned (W.obj m))

/-- The image of an edge of an image is an edge of the image under the composite. -/
theorem gammaPr_obj_edgeOf {m m' m'' l : ℕ} {g : @Quiver.Hom SegalGamma _ m m'}
    {g' : @Quiver.Hom SegalGamma _ m' m''} {g'' : @Quiver.Hom SegalGamma _ m m''}
    (e : g ≫ g' = g'') (Z : levelPoint (W.obj m) l) (j k : Fin (l + 1)) :
    (gammaPr (simplexDiagram hW 1) g').obj ⟨edgeOf _ (mapPoint (W.map g) Z) j k⟩ =
      (gammaPr (simplexDiagram hW 1) g'').obj ⟨edgeOf _ Z j k⟩ :=
  congrArg HoPoint.mk ((congrArg (mapPoint (W.map g'))
    (IsPinned.mapPoint_edgeOf (W.map g) Z j k).symm).trans (mapPoint_mapPoint e _))

variable {hW} {Z : levelPoint (W.obj (3 : ℕ)) 3} {x : Fin 3 → levelPoint (W.obj (1 : ℕ)) 1}

/-- The components of the edges of a staircase. -/
theorem IsStaircase.nonempty_iso (hZ : IsStaircase hW Z x) (i : Fin 3) {j k : Fin 4}
    (hjk : j ≤ k) :
    Nonempty ((gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 3 i)).obj
      ⟨edgeOf _ Z j k⟩ ≅ ⟨edgeOf _ (x i) ((stepMap i).toOrderHom j)
        ((stepMap i).toOrderHom k)⟩) := by
  obtain ⟨e⟩ := hZ i
  let θ : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe j (j ⊔ k) le_sup_left
  refine ⟨eqToIso (congrArg HoPoint.mk (IsPinned.mapPoint_edgeOf _ Z j k)) ≪≫
    (HoPoint.map (hZ' := (hW (1 : ℕ)).segal 1) ((W.obj (1 : ℕ)).map θ.op)).mapIso e ≪≫
      eqToIso (congrArg HoPoint.mk ?_)⟩
  refine IsPinned.levelMap_levelMap ?_ (x i)
  ext q
  fin_cases q
  · rfl
  · exact congrArg Fin.val ((congrArg (stepMap i).toOrderHom (sup_of_le_right hjk)).trans
      (sup_of_le_right ((stepMap i).toOrderHom.monotone hjk)).symm)

/-- The components of two edges of a staircase on the same sides of the step are isomorphic. -/
theorem IsStaircase.nonempty_iso_of_eq (hZ : IsStaircase hW Z x) (i : Fin 3) {j k j' k' : Fin 4}
    (hjk : j ≤ k) (hjk' : j' ≤ k')
    (h : (stepMap i).toOrderHom j = (stepMap i).toOrderHom j')
    (h' : (stepMap i).toOrderHom k = (stepMap i).toOrderHom k') :
    Nonempty ((gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 3 i)).obj
      ⟨edgeOf _ Z j k⟩ ≅ (gammaPr (simplexDiagram hW 1) (SegalGamma.segalMorphism 3 i)).obj
        ⟨edgeOf _ Z j' k'⟩) := by
  obtain ⟨e⟩ := hZ.nonempty_iso i hjk
  obtain ⟨e'⟩ := hZ.nonempty_iso i hjk'
  rw [h, h'] at e
  exact ⟨e ≪≫ e'.symm⟩

end FurtherProofs.RelativeLoops
