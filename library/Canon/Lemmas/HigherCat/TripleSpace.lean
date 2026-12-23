import Canon.Lemmas.HigherCat.PathArrow

/-!
# Composable triples of arrows

For four objects of an (n+1)-uple simplicial space the n-uple simplicial space of composable
triples of arrows, with their composites, is formed from `X_{3, •}` as the space of composition
witnesses is from `X_{2, •}`. Its four faces are composition witnesses; they satisfy the
simplicial identities and are natural in the space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The four vertices of a tetrahedron. -/
noncomputable def vertices₃ :
    X.curry _⦋3⦌ ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0).op)
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1).op)
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3).op)))

/-- The n-uple simplicial space of composable triples of arrows with their composites over four
objects: its level `k` is the homotopy fibre of `X_{3, k} ⟶ (X_{0, k})⁴` over the degenerate
images of the objects. -/
noncomputable def tripleSpace (x y z w : X.Obj) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor X.vertices₃
    (lift (X.objPoint x) (lift (X.objPoint y) (lift (X.objPoint z) (X.objPoint w))))

/-- The witness for composing the first two arrows of a triple: the face opposite vertex `3`. -/
noncomputable def tripleFace₃ (x y z w : X.Obj) : X.tripleSpace x y z w ⟶ X.compSpace x y z :=
  hoPullbackFunctor.map (X.curry.δ 3) (𝟙 _)
    (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)))
    (by
      ext : 1
      · simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp]; rfl
      · ext : 1 <;> simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)

/-- The face of a triple opposite vertex `2`. -/
noncomputable def tripleFace₂ (x y z w : X.Obj) : X.tripleSpace x y z w ⟶ X.compSpace x y w :=
  hoPullbackFunctor.map (X.curry.δ 2) (𝟙 _)
    (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))
    (by
      ext : 1
      · simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp]; rfl
      · ext : 1 <;> simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)

/-- The face of a triple opposite vertex `1`. -/
noncomputable def tripleFace₁ (x y z w : X.Obj) : X.tripleSpace x y z w ⟶ X.compSpace x z w :=
  hoPullbackFunctor.map (X.curry.δ 1) (𝟙 _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (by
      ext : 1
      · simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp]; rfl
      · ext : 1 <;> simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)

/-- The face of a triple opposite vertex `0`. -/
noncomputable def tripleFace₀ (x y z w : X.Obj) : X.tripleSpace x y z w ⟶ X.compSpace y z w :=
  hoPullbackFunctor.map (X.curry.δ 0) (𝟙 _) (snd _ _)
    (by
      ext : 1
      · simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp]; rfl
      · ext : 1 <;> simp [vertices₃, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
          SimplexCategory.const_comp] <;> rfl)
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)

variable (x y z w : X.Obj)

theorem tripleFace_first :
    X.tripleFace₃ x y z w ≫ X.compFirst x y z = X.tripleFace₂ x y z w ≫ X.compFirst x y w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp

theorem tripleFace_second :
    X.tripleFace₃ x y z w ≫ X.compSecond x y z = X.tripleFace₀ x y z w ≫ X.compFirst y z w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp

theorem tripleFace_third :
    X.tripleFace₁ x y z w ≫ X.compSecond x z w = X.tripleFace₀ x y z w ≫ X.compSecond y z w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
  · simp

theorem tripleFace_left :
    X.tripleFace₃ x y z w ≫ X.compComposite x y z = X.tripleFace₁ x y z w ≫ X.compFirst x z w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp

theorem tripleFace_right :
    X.tripleFace₀ x y z w ≫ X.compComposite y z w =
      X.tripleFace₂ x y z w ≫ X.compSecond x y w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp

theorem tripleFace_total :
    X.tripleFace₁ x y z w ≫ X.compComposite x z w =
      X.tripleFace₂ x y z w ≫ X.compComposite x y w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    congr 2
    ext i; fin_cases i <;> rfl
  · ext : 1 <;> simp

variable {X} {Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map induced on composable triples by a map of (n+1)-uple simplicial spaces. -/
noncomputable def tripleSpaceMap (f : X ⟶ Y) :
    X.tripleSpace x y z w ⟶ Y.tripleSpace (objMap f x) (objMap f y) (objMap f z) (objMap f w) :=
  hoPullbackFunctor.map ((curryMap f).app (op ⦋3⦌)) (𝟙 _)
    ((curryMap f).app (op ⦋0⦌) ⊗ₘ ((curryMap f).app (op ⦋0⦌) ⊗ₘ
      ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌))))
    (by
      ext : 1
      · simp [vertices₃]
      · ext : 1
        · simp [vertices₃]
        · ext : 1 <;> simp [vertices₃])
    (by
      ext : 1
      · simp [objPoint_comp_curryMap]
      · ext : 1
        · simp [objPoint_comp_curryMap]
        · ext : 1 <;> simp [objPoint_comp_curryMap])

theorem tripleSpaceMap_comp_tripleFace₃ (f : X ⟶ Y) :
    tripleSpaceMap x y z w f ≫ Y.tripleFace₃ _ _ _ _ =
      X.tripleFace₃ x y z w ≫ compSpaceMap f x y z := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · exact (curryMap_naturality f _).symm
  · ext : 1
    · simp
    · ext : 1 <;> simp

theorem tripleSpaceMap_comp_tripleFace₂ (f : X ⟶ Y) :
    tripleSpaceMap x y z w f ≫ Y.tripleFace₂ _ _ _ _ =
      X.tripleFace₂ x y z w ≫ compSpaceMap f x y w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · exact (curryMap_naturality f _).symm
  · ext : 1
    · simp
    · ext : 1 <;> simp

theorem tripleSpaceMap_comp_tripleFace₁ (f : X ⟶ Y) :
    tripleSpaceMap x y z w f ≫ Y.tripleFace₁ _ _ _ _ =
      X.tripleFace₁ x y z w ≫ compSpaceMap f x z w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · exact (curryMap_naturality f _).symm
  · ext : 1
    · simp
    · ext : 1 <;> simp

theorem tripleSpaceMap_comp_tripleFace₀ (f : X ⟶ Y) :
    tripleSpaceMap x y z w f ≫ Y.tripleFace₀ _ _ _ _ =
      X.tripleFace₀ x y z w ≫ compSpaceMap f y z w := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ rfl ?_
  · exact (curryMap_naturality f _).symm
  · ext : 1
    · simp
    · ext : 1 <;> simp

theorem compSpaceMap_id : compSpaceMap (𝟙 X) x y z = 𝟙 (X.compSpace x y z) := by
  ext k : 2
  dsimp only [compSpaceMap, hoPullbackFunctor.map]
  refine Eq.trans ?_ (hoPullback.map_id _ _)
  congr 1

theorem compSpaceMap_comp {Z : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    compSpaceMap (f ≫ g) x y z =
      compSpaceMap f x y z ≫ compSpaceMap g (objMap f x) (objMap f y) (objMap f z) := by
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  apply hoPullbackFunctor.map_congr
  · rw [curryMap_comp]; rfl
  · exact (Category.comp_id _).symm
  · rw [curryMap_comp]
    ext : 1 <;> simp

end NUpleSimplicialSpace

end HigherCat
