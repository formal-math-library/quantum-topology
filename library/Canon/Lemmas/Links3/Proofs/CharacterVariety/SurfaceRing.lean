import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Bridge.Proofs.CharacterVariety.CharRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupEquiv
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Density

/-!
# The representation ring of a surface group

`Canon.CharacterVariety.HandlebodyDensity.SurfaceRing g` is the universal representation ring of the
group of the closed surface of genus `g`. It is isomorphic to the ring `CharacterVariety.RepRing` of
that group, by an isomorphism that carries the universal matrices to the universal matrices.

## Main results

* `surfaceGroupEquiv`: the two standard presentations of the surface group agree.
* `surfaceRingEquiv`, `map_surfaceRingEquiv_univMatrix`: the isomorphism of representation rings.
-/

open Canon.CharacterVariety Canon.SurfaceWord

noncomputable section

namespace Published3.Links.SurfaceRing

variable (g : ℕ)

/-- The two ways to index the standard generators of a surface group. -/
def generatorEquiv : Fin g × Fin 2 ≃ Fin g ⊕ Fin g where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- The two relators are the same product of commutators. -/
private theorem map_orientableWord :
    FreeGroup.freeGroupCongr (generatorEquiv g) (orientableWord g) = SurfaceGroup.relator g := by
  rw [orientableWord, SurfaceGroup.relator, map_list_prod, List.map_ofFn]
  congr 2

/-- The two standard presentations of the group of the closed surface of genus `g` define isomorphic
groups. -/
def surfaceGroupEquiv : PresentedGroup {orientableWord g} ≃* SurfaceGroup g :=
  QuotientGroup.congr _ _ (FreeGroup.freeGroupCongr (generatorEquiv g))
    ((Subgroup.map_normalClosure _ (FreeGroup.freeGroupCongr (generatorEquiv g)).toMonoidHom
      (FreeGroup.freeGroupCongr (generatorEquiv g)).surjective).trans (congrArg _ (by
        rw [Set.image_singleton]
        exact congrArg _ (map_orientableWord g))))

/-- The isomorphism carries standard generators to standard generators. -/
theorem surfaceGroupEquiv_of (p : Fin g × Fin 2) :
    surfaceGroupEquiv g (PresentedGroup.of p) = PresentedGroup.of (generatorEquiv g p) :=
  rfl

/-- The two versions of the universal representation ring of the group of the closed surface of
genus `g` are isomorphic. -/
def surfaceRingEquiv :
    CharacterVariety.RepRing ℂ (SurfaceGroup g) ≃ₐ[ℂ] HandlebodyDensity.SurfaceRing g :=
  (CharacterVariety.repRingEquiv (SurfaceGroup g)).trans
    (representationRingCongr (surfaceGroupEquiv g).symm)

/-- The isomorphism carries the universal matrix of every group element to its universal matrix. -/
theorem map_surfaceRingEquiv_univMatrix (x : PresentedGroup {orientableWord g}) :
    (CharacterVariety.RepRing.univMatrix ℂ _ (surfaceGroupEquiv g x)).map (surfaceRingEquiv g) =
      universalMatrix _ x := by
  ext i j
  have h := congrFun (congrFun (CharacterVariety.map_repRingEquiv_univMatrix (SurfaceGroup g)
    (surfaceGroupEquiv g x)) i) j
  refine (congrArg (representationRingCongr (surfaceGroupEquiv g).symm) h).trans
    ((evalRepresentation_universalMatrix _ _ i j).trans ?_)
  exact congrArg (fun y => universalMatrix _ y i j) ((surfaceGroupEquiv g).symm_apply_apply x)

end Published3.Links.SurfaceRing
