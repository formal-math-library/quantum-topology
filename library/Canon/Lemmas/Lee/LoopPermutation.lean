/-
The Lee homology of a planar diagram code under a permutation of its components without crossings.
-/
import Canon.Lemmas.Lee.MoveEquivariant

/-!
# Lee homology and permutations of the components without crossings

The components of a diagram code that meet no crossing are numbered, and nothing in the cube of
resolutions depends on their order.  A permutation `σ` of these components permutes the arcs of
the code (`Diagram.PD.loopPermEdge`), the circles of every state (`Diagram.PD.loopPermCircle`)
and the generators of the cube of resolutions (`KhovanovB.PlanarCube.loopPermEquiv`), without
changing the incidence numbers or the degrees.  Hence it acts on the Lee homology of a planar
code by an isomorphism that respects the filtration, commutes with the changes of the labels of
the circles through darts and carries the change of the label of the component `l` to the change
of the label of the component `σ l` (`KhovanovB.exists_intertwines_of_loopPerm`).
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- The permutation of the arcs of a diagram that permutes the components without crossings by
`σ` and fixes the arcs between crossings. -/
def loopPermEdge (D : PD) (σ : Equiv.Perm (Fin D.loops)) : Equiv.Perm D.Edge :=
  Equiv.sumCongr (Equiv.refl _) σ

/-- The arc at a dart is fixed. -/
theorem loopPermEdge_edgeOf (σ : Equiv.Perm (Fin D.loops)) (d : D.Dart) :
    D.loopPermEdge σ (D.edgeOf d) = D.edgeOf d :=
  rfl

/-- The component without crossings `l` goes to the component `σ l`. -/
theorem loopPermEdge_inr (σ : Equiv.Perm (Fin D.loops)) (l : Fin D.loops) :
    D.loopPermEdge σ (Sum.inr l) = Sum.inr (σ l) :=
  rfl

/-- The permutation of the circles of a state that permutes the components without crossings by
`σ` and fixes the circles through crossings. -/
def loopPermCircle (D : PD) (σ : Equiv.Perm (Fin D.loops)) (s : D.State) :
    Equiv.Perm (D.Circle s) :=
  Equiv.sumCongr (Equiv.refl _) σ

/-- The circle of the image of an arc is the image of the circle of the arc. -/
theorem circleOf_loopPermEdge (σ : Equiv.Perm (Fin D.loops)) (s : D.State) (z : D.Edge) :
    D.circleOf s (D.loopPermEdge σ z) = D.loopPermCircle σ s (D.circleOf s z) := by
  induction z using D.edge_cases with
  | dart d => rfl
  | loop i => rfl

end PD

end Diagram

namespace KhovanovB

open FilteredComplex Diagram Diagram.PD CubeCommutes

variable {D : PD}

/-- The identity reordering of the crossings gives every state the sign `1`. -/
theorem CubeRelabel.reorderSign_refl {n : ℕ} (s : Fin n → Bool) :
    CubeRelabel.reorderSign (Equiv.refl (Fin n)) s = 1 := by
  unfold CubeRelabel.reorderSign CubeRelabel.inversions
  rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h => lt_asymm h.1 h.2.2.2),
    pow_zero]

/-- The permutation of the generators of the cube of resolutions of a diagram given by a
permutation `σ` of its components without crossings: the state is kept, the circles through
crossings keep their labels, and the component `σ l` gets the label of the component `l`. -/
def PlanarCube.loopPermEquiv (D : PD) (σ : Equiv.Perm (Fin D.loops)) :
    Equiv.Perm (Σ s : D.State, D.Circle s → Bool) :=
  Equiv.sigmaCongrRight fun s => Equiv.arrowCongr (D.loopPermCircle σ s) (Equiv.refl Bool)

/-- The image of a generator labels the circle through the image of an arc as the generator
labels the circle through the arc. -/
theorem PlanarCube.loopPermEquiv_snd (σ : Equiv.Perm (Fin D.loops))
    (x : Σ s : D.State, D.Circle s → Bool) (z : D.Edge) :
    (PlanarCube.loopPermEquiv D σ x).2 (D.circleOf x.1 (D.loopPermEdge σ z)) =
      x.2 (D.circleOf x.1 z) := by
  rw [D.circleOf_loopPermEdge]
  show x.2 ((D.loopPermCircle σ x.1).symm (D.loopPermCircle σ x.1 (D.circleOf x.1 z))) = _
  rw [Equiv.symm_apply_apply]

/-- Permuting the components without crossings carries the change of the label of the circle
through an arc to the change of the label of the circle through its image. -/
theorem PlanarCube.loopPermEquiv_flip (σ : Equiv.Perm (Fin D.loops)) (a : D.Edge)
    (x : Σ s : D.State, D.Circle s → Bool) :
    PlanarCube.loopPermEquiv D σ (CubeDegree.flip D.circleOf a x) =
      CubeDegree.flip D.circleOf (D.loopPermEdge σ a) (PlanarCube.loopPermEquiv D σ x) := by
  obtain ⟨s, ℓ⟩ := x
  refine congrArg (Sigma.mk s) (funext fun C : D.Circle s => ?_)
  show Function.update ℓ (D.circleOf s a) (!ℓ (D.circleOf s a)) ((D.loopPermCircle σ s).symm C) =
    Function.update (fun C => ℓ ((D.loopPermCircle σ s).symm C))
      (D.circleOf s (D.loopPermEdge σ a))
      (!ℓ ((D.loopPermCircle σ s).symm (D.circleOf s (D.loopPermEdge σ a)))) C
  rw [D.circleOf_loopPermEdge, Equiv.symm_apply_apply]
  by_cases hC : C = D.loopPermCircle σ s (D.circleOf s a)
  · subst hC
    rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hC,
      Function.update_of_ne fun h => hC (by rw [← h, Equiv.apply_symm_apply])]

/-- Permuting the components without crossings does not change the degree of a generator. -/
theorem PlanarCube.qDegree_loopPermEquiv (σ : Equiv.Perm (Fin D.loops))
    (x : Σ s : D.State, D.Circle s → Bool) :
    CubeDegree.qDegree (PlanarCube.loopPermEquiv D σ x) = CubeDegree.qDegree x := by
  obtain ⟨s, ℓ⟩ := x
  unfold CubeDegree.qDegree
  congr 1
  exact Equiv.sum_comp (D.loopPermCircle σ s).symm fun C => (if ℓ C then -1 else 1 : ℤ)

/-- Permuting the components without crossings of a planar diagram does not change the incidence
numbers of its cube of resolutions, for symmetric structure constants. -/
theorem PlanarCube.cubeIncidence_loopPermEquiv (hD : D.IsPlanar) (σ : Equiv.Perm (Fin D.loops))
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c = m b a c)
    (hΔ : ∀ a b c, Δ a b c = Δ a c b) (x y : Σ s : D.State, D.Circle s → Bool) :
    CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        m Δ (PlanarCube.loopPermEquiv D σ x) (PlanarCube.loopPermEquiv D σ y) =
      CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) m Δ x y := by
  have key := CubeRelabel.cubeIncidence_relabel (circleOf := D.circleOf)
    (circleOf' := D.circleOf) (π := Equiv.refl D.Crossing) (ξ := D.loopPermEdge σ)
    (D.loopPermEdge σ).surjective
    (fun s z₁ z₂ => by
      show D.circleOf s z₁ = D.circleOf s z₂ ↔
        D.circleOf s (D.loopPermEdge σ z₁) = D.circleOf s (D.loopPermEdge σ z₂)
      rw [D.circleOf_loopPermEdge, D.circleOf_loopPermEdge,
        (D.loopPermCircle σ s).injective.eq_iff])
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) m Δ hm hΔ (fun s c => Or.inl ⟨rfl, rfl⟩)
    (fun s c hs hne => by
      rcases hD.circleOf_merge_or_split s c hs with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
      · exact h2
      · exact absurd h1 hne)
    x y (PlanarCube.loopPermEquiv D σ x) (PlanarCube.loopPermEquiv D σ y) rfl
    (PlanarCube.loopPermEquiv_snd σ x) rfl (PlanarCube.loopPermEquiv_snd σ y)
  rw [key, CubeRelabel.reorderSign_refl, CubeRelabel.reorderSign_refl, one_mul, one_mul]

/-- **The cube of resolutions under a permutation of the components without crossings.**  The
cube of resolutions of a planar code, with Lee's structure constants, has the same filtered
homology as itself compatibly with the changes of the label of the circle through the image of
an arc under the permutation and through the arc. -/
theorem filteredEquivOver_cube_of_loopPerm (hD : D.IsPlanar) (σ : Equiv.Perm (Fin D.loops))
    (k : ℤ) :
    FilteredEquivOver
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k)
      (fun a : D.Edge => LinearMap.funLeft ℚ ℚ (CubeDegree.flip D.circleOf (D.loopPermEdge σ a)))
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + k)
      (fun a : D.Edge => LinearMap.funLeft ℚ ℚ (CubeDegree.flip D.circleOf a)) := by
  have key := filteredEquivOver_reindex
    (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (PlanarCube.loopPermEquiv D σ) (fun _ => 1)
    (fun x y => by
      rw [Matrix.of_apply, Matrix.of_apply, Units.val_one, one_mul, mul_one,
        PlanarCube.cubeIncidence_loopPermEquiv hD σ leeMulCoeff leeComulCoeff (by decide)
          (by decide)])
    (fun x => CubeDegree.qDegree x + k)
    (fun a : D.Edge => CubeDegree.flipPerm D.circleOf (D.loopPermEdge σ a))
    (fun a : D.Edge => CubeDegree.flipPerm D.circleOf a)
    (fun a g g' => by
      simp only [Matrix.of_apply, CubeDegree.flipPerm_apply]
      rw [CubeDegree.cubeIncidence_flip D.circleOf _ _ (mergeOrSplit_of_isPlanar hD)
        leeMulCoeff leeComulCoeff (by decide) (by decide) (by decide) (by decide)])
    (fun a x => PlanarCube.loopPermEquiv_flip σ a x) (fun a x => rfl)
  have hdeg : (fun x : Σ s : D.State, D.Circle s → Bool =>
      CubeDegree.qDegree (PlanarCube.loopPermEquiv D σ x) + k) =
      fun x => CubeDegree.qDegree x + k := by
    funext x
    rw [PlanarCube.qDegree_loopPermEquiv]
  rw [hdeg] at key
  exact key

/-- **Lee homology under a permutation of the components without crossings.**  A permutation
`σ` of the components without crossings of a planar code acts on its Lee homology by an
isomorphism that respects the filtration in both directions, commutes with the change of the
label of the circle through every dart, and carries the change of the label of the component
`l` to the change of the label of the component `σ l`. -/
theorem exists_intertwines_of_loopPerm (hD : D.IsPlanar) (o : D.Orientation)
    (σ : Equiv.Perm (Fin D.loops)) :
    ∃ Φ : LeeHomology D ≃ₗ[ℚ] LeeHomology D,
      (∀ n v, v ∈ leeFiltration D o n ↔ Φ v ∈ leeFiltration D o n) ∧
      (∀ (d : D.Dart) v, Φ (leeFlipH hD (D.edgeOf d) v) = leeFlipH hD (D.edgeOf d) (Φ v)) ∧
      ∀ (l : Fin D.loops) v, Φ (leeFlipH hD (Sum.inr l) v) = leeFlipH hD (Sum.inr (σ l)) (Φ v) := by
  have h1 := filteredEquivOver_cube o hD
  have h2 := ((h1.comap (D.loopPermEdge σ)).symm.trans
    (filteredEquivOver_cube_of_loopPerm hD σ _)).trans h1
  obtain ⟨Φ, hΦ, hΦT⟩ := h2.symm.exists_linearEquiv
  exact ⟨Φ, hΦ,
    fun d v => hΦT (D.edgeOf d) (leeFlip_comp_leeDifferential hD _)
      (leeFlip_comp_leeDifferential hD _) v,
    fun l v => hΦT (Sum.inr l) (leeFlip_comp_leeDifferential hD _)
      (leeFlip_comp_leeDifferential hD _) v⟩

end KhovanovB
