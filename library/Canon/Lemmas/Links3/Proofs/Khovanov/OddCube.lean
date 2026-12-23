import Canon.Lemmas.Links3.Proofs.Khovanov.OddPointHomology
import Canon.Published3.Khovanov.OddCube

/-!
# The odd Khovanov cube on the arcs of a diagram

The proofs of invariance of odd Khovanov homology work with a cube `KhovanovOdd.circleCube` of parts
of one exterior algebra, that on the arcs of the diagram.  It is isomorphic to the official cube of
one quantum degree, which has the exterior algebras on the circles of the resolutions.

## Main results

* `Published3.Links.OddCube.exists_equiv`: the two cubes are isomorphic if their signs correspond.
* `Published3.Links.OddCube.exists_oddCube`: every cube on the arcs of a diagram is an official one.
* `Published3.Links.OddCube.exists_circleCube`: every official cube is a cube on the arcs.
-/

noncomputable section

namespace Published3.Links.OddCube

open Diagram Function KhovanovOdd _root_.OddKhovanov Published3.OddKhovanov

universe u

variable {R : Type u} [CommRing R] {D : PD} (o : D.Orientation) (j : ℤ)

/-- The quantum degree of the cube on the arcs, which is not shifted by the numbers of the positive
and the negative crossings. -/
abbrev arcDegree : ℤ :=
  j - (Finset.univ.filter fun c => D.sign o c = 1).card +
    2 * (Finset.univ.filter fun c => D.sign o c = -1).card

/-- The resolution of a set of crossings has as many `1`s as the set has elements. -/
theorem weight_stateOfSet (L : Finset D.Crossing) : ModCube.weight (D.stateOfSet L) = L.card := by
  simp [ModCube.weight, PD.stateOfSet]

/-- The chains at a resolution, as elements of the exterior algebra on the arcs. -/
def arcMap (L : Finset D.Crossing) : ChainGroup R D →ₗ[R] ExteriorAlgebra R (D.Edge → R) :=
  LinearMap.proj (D.stateOfSet L) ∘ₗ orsChain R

/-- The chains of a set of crossings become those of the same quantum degree on the arcs. -/
theorem arcMap_mem {L : Finset D.Crossing} {x : ChainGroup R D} (hx : x ∈ cubePiece R o j L) :
    arcMap L x ∈ pointPiece R (D.circleOf (D.stateOfSet L)) (ModCube.weight (D.stateOfSet L))
      (arcDegree o j) :=
  ((ModCube.mem_chainsOf).1 ((map_orsChain_chainPiece o _ j).le ⟨x, hx.2, rfl⟩) _).1

/-- The chains of a set of crossings are the chains of the same quantum degree on the arcs. -/
theorem bijective_restrict_arcMap (L : Finset D.Crossing) :
    Bijective ((arcMap (R := R) L).restrict fun _ => arcMap_mem o j (L := L)) := by
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hx⟩ ⟨_, ⟨y, rfl⟩, hy⟩ h
    have h1 (z) : arcMap L (LinearMap.single R (CircleExterior R D) (D.stateOfSet L) z) =
        orsEmbed R _ z := congrArg (orsEmbed R _) (Pi.single_eq_same _ z)
    exact Subtype.ext (congrArg (LinearMap.single R (CircleExterior R D) (D.stateOfSet L))
      (orsEmbed_injective _ ((h1 x).symm.trans ((congrArg Subtype.val h).trans (h1 y)))))
  · rintro ⟨w, hw⟩
    obtain ⟨y, hy, hy0⟩ : ∃ y : D.State → ExteriorAlgebra R (D.Edge → R),
        y (D.stateOfSet L) = w ∧ ∀ v ≠ D.stateOfSet L, y v = 0 :=
      ⟨update 0 (D.stateOfSet L) w, update_self .., fun _ hv => update_of_ne hv ..⟩
    obtain ⟨x, hx, rfl⟩ := (map_orsChain_chainPiece o
      (L.card - (Finset.univ.filter fun c => D.sign o c = -1).card) j).ge
        (ModCube.mem_chainsOf.2 fun v => by
          rcases eq_or_ne v (D.stateOfSet L) with rfl | hv
          · exact ⟨hy ▸ hw, fun h => absurd (by rw [weight_stateOfSet, sub_add_cancel]) h⟩
          · rw [hy0 v hv]
            exact ⟨zero_mem _, fun _ => rfl⟩)
    refine ⟨⟨x, ⟨x (D.stateOfSet L), funext fun v => ?_⟩, hx⟩, Subtype.ext hy⟩
    rcases eq_or_ne v (D.stateOfSet L) with rfl | hv
    · exact Pi.single_eq_same _ _
    · exact (Pi.single_eq_of_ne hv _).trans
        (orsEmbed_injective v ((hy0 v hv).trans (map_zero (orsEmbed R v)).symm)).symm

variable {a : Arrows D} {ε κ : Edge D → ℤˣ} {k : D.Crossing → ZMod 4}
  {η : D.State → D.Crossing → ℤˣ}

/-- **The cube of one quantum degree.** If the signs `η` on the arcs are the signs `ε` of the edges,
corrected by the signs by which the maps differ, then the cube on the arcs is isomorphic to the
official cube. -/
theorem exists_equiv (h : IsAnticommuting a ε) (hκ : IsEdgeUnit k a κ)
    (hη : IsOddSign R D.circleOf (tailMark D k) (headMark D k) η)
    (he : ∀ e : Edge D, η e.source e.crossing = ε e * κ e) :
    ∃ f : ∀ L, (oddCube R o a ε h j).obj L ≃ₗ[R]
        (circleCube (isPointCube_marks D k) D.circleOf_surjective hη (arcDegree o j)).obj
          (D.stateOfSet L),
      ∀ L c hc x, (f (insert c L) (((oddCube R o a ε h j).map L c hc).hom x)).1 =
        (circleCube (isPointCube_marks D k) D.circleOf_surjective hη (arcDegree o j)).edge
          (D.stateOfSet L) c (f L x).1 := by
  refine ⟨fun L => LinearEquiv.ofBijective _ (bijective_restrict_arcMap o j L),
    fun L c hc x => ?_⟩
  change orsChain R (((ε (edgeOfSet hc) : ℤ) : R) • edgeHom R a (edgeOfSet hc) x.1)
    (D.stateOfSet (insert c L)) = ((η (D.stateOfSet L) c : ℤˣ) : ℤ) •
      pointEdge R D.circleOf (tailMark D k) (headMark D k) (D.stateOfSet L) c
        (orsChain R x.1 (D.stateOfSet L))
  rw [map_smul, hκ.orsChain_edgeHom, ← target_edgeOfSet hc, Pi.smul_apply, Pi.single_eq_same,
    Int.cast_smul_eq_zsmul, smul_smul, ← Units.val_mul, ← he]
  rfl

/-- Every cube on the arcs of a diagram is isomorphic to an official cube, with any arrows. -/
theorem exists_oddCube (a : Arrows D)
    (hη : IsOddSign ℤ D.circleOf (tailMark D k) (headMark D k) η) :
    ∃ (ε : Edge D → ℤˣ) (h : IsAnticommuting a ε) (f : ∀ L, (oddCube R o a ε h j).obj L ≃ₗ[R]
        (circleCube (isPointCube_marks D k) D.circleOf_surjective
          (hη.baseChange (R := R) D.circleOf_surjective) (arcDegree o j)).obj (D.stateOfSet L)),
      ∀ L c hc x, (f (insert c L) (((oddCube R o a ε h j).map L c hc).hom x)).1 =
        (circleCube (isPointCube_marks D k) D.circleOf_surjective
          (hη.baseChange (R := R) D.circleOf_surjective) (arcDegree o j)).edge
            (D.stateOfSet L) c (f L x).1 := by
  obtain ⟨κ, hκ⟩ := exists_isEdgeUnit (k := k) a
  refine ⟨_, OddPointHomology.isAnticommuting_mul hκ hη, exists_equiv o j _ hκ _ fun e => ?_⟩
  rw [mul_assoc, Int.units_mul_self, mul_one]

/-- Every official cube is isomorphic to a cube on the arcs, with any marked points. -/
theorem exists_circleCube (k : D.Crossing → ZMod 4) (h : IsAnticommuting a ε) :
    ∃ (η : D.State → D.Crossing → ℤˣ)
      (hη : IsOddSign R D.circleOf (tailMark D k) (headMark D k) η)
      (f : ∀ L, (oddCube R o a ε h j).obj L ≃ₗ[R]
        (circleCube (isPointCube_marks D k) D.circleOf_surjective hη (arcDegree o j)).obj
          (D.stateOfSet L)),
      ∀ L c hc x, (f (insert c L) (((oddCube R o a ε h j).map L c hc).hom x)).1 =
        (circleCube (isPointCube_marks D k) D.circleOf_surjective hη (arcDegree o j)).edge
          (D.stateOfSet L) c (f L x).1 := by
  obtain ⟨κ, hκ⟩ := exists_isEdgeUnit (k := k) a
  refine ⟨_, hκ.isOddSign h, exists_equiv o j h hκ _ fun e => ?_⟩
  rw [cubeSign, dif_pos e.2]
  rfl

end Published3.Links.OddCube
