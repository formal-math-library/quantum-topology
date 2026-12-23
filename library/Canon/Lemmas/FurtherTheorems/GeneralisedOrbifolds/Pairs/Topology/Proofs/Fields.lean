/-
The surgeries of the bordisms between surfaces.
-/
import Canon.Lemmas.Bordism.GluingConnected
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Proofs.Tubes
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Topology.SphereSurgery
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Topology.SurgeryPieces

/-!
# The topology of a system of pairs with surgery

The ball, the two solid tori with a given boundary `T`, and the complement of both in the
three-sphere, as morphisms of the category of surfaces and bordisms; the bordisms that are connected
are joined by changes of the solid torus, and all bordisms are joined to connected ones by tubes.
These are the topological fields of `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData`.

## Main definitions and results

* `BordismB.ballClass`, `BordismB.capClass`: the ball.
* `BordismB.solidClass`, `BordismB.turnedClass`, `BordismB.exteriorClass`: the solid tori and their
  common complement in the three-sphere.
* `BordismB.hom_of_isConnected`: connected bordisms are joined by changes of a solid torus.
* `BordismB.hom_of_tube`: bordisms are joined to connected ones by tubes.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold (exactPairing)

section General

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

theorem isConnected_id (M : ClosedOrientedManifold m) [ConnectedSpace M.carrier] :
    Hom.IsConnected (𝟙 M) :=
  ⟨cylinder M, rfl, connectedSpace_cylinder M⟩

/-- Connected classes compose along a manifold with a point. -/
theorem Hom.IsConnected.comp {f : M ⟶ N} {g : N ⟶ P} (hf : IsConnected f) (hg : IsConnected g)
    [Nonempty N.carrier] : IsConnected (f ≫ g) := by
  obtain ⟨V, rfl, hV⟩ := hf
  obtain ⟨W, rfl, hW⟩ := hg
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing V W
  exact ⟨X, (mk_comp_mk_eq_of_isGluing h).symm,
    FurtherTheorems.GeneralisedOrbifolds.connectedSpace_of_isGluing h⟩

/-- A manifold without a point is isomorphic to the empty one. -/
theorem nonempty_or_iso (M : ClosedOrientedManifold m) :
    Nonempty M.carrier ∨ Nonempty (M ≅ 𝟙_ (ClosedOrientedManifold m)) := by
  refine (isEmpty_or_nonempty M.carrier).symm.imp_right fun (_ : IsEmpty M.carrier) => ?_
  exact ⟨ClosedOrientedManifold.isoOfDiffeo (N := ClosedOrientedManifold.empty m)
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }
    (Manifold.Orientation.preserves_of_isEmpty _ _ _)⟩

end General

/-- The sphere. -/
private abbrev S2 : ClosedOrientedManifold 2 := ClosedOrientedManifold.sphere 2

theorem isConnected_id_sphere : Hom.IsConnected (𝟙 S2) :=
  have : ConnectedSpace S2.carrier := Manifold.connectedSpace_sphere 2
  isConnected_id S2

/-! ### The ball -/

/-- The ball as a filling of the sphere. -/
def ballClass : 𝟙_ (ClosedOrientedManifold 2) ⟶ ClosedOrientedManifold.sphere 2 :=
  Hom.mk (HandleCalculus.exists_standardBall one_le_two).choose

/-- The ball as a bordism from the sphere. -/
def capClass : ClosedOrientedManifold.sphere 2 ⟶ 𝟙_ (ClosedOrientedManifold 2) :=
  Hom.mk (HandleCalculus.exists_standardBall one_le_two).choose.reverse

theorem isConnected_ballClass : Hom.IsConnected ballClass :=
  ⟨_, rfl, (HandleCalculus.exists_standardBall one_le_two).choose_spec.choose_spec.connectedSpace⟩

theorem isConnected_capClass : Hom.IsConnected capClass :=
  ⟨_, rfl, (HandleCalculus.exists_standardBall one_le_two).choose_spec.choose_spec.connectedSpace⟩

/-- Two balls form the three-sphere. -/
theorem ballClass_comp_capClass : ballClass ≫ capClass = Hom.mk (sphere 2) :=
  (HandleCalculus.exists_standardBall one_le_two).choose_spec.choose_spec.comp_reverse

/-! ### The solid tori -/

section Torus

variable {T : ClosedOrientedManifold 2} (e : TorusCoordinates T)
  (he : T.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e)

/-- The solid torus, as a bordism from its boundary. -/
def solidClass : T ⟶ 𝟙_ (ClosedOrientedManifold 2) := Hom.mk (solidTorus e he).reverse

/-- The solid torus in which the second coordinate bounds. -/
def turnedClass : T ⟶ 𝟙_ (ClosedOrientedManifold 2) := Hom.mk (turnedSolidTorus e he).reverse

include e in
theorem connectedSpace_of_torusCoordinates : ConnectedSpace T.carrier :=
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  e.symm.surjective.connectedSpace e.symm.continuous

/-- The two solid tori have a common complement in the three-sphere. -/
theorem exists_exterior : ∃ f : 𝟙_ (ClosedOrientedManifold 2) ⟶ T,
    f ≫ solidClass e he = ballClass ≫ capClass ∧ f ≫ turnedClass e he = ballClass ≫ capClass ∧
      Hom.IsConnected (solidClass e he) ∧ Hom.IsConnected (turnedClass e he) ∧
        Hom.IsConnected f := by
  obtain ⟨τ, σ, ψ, h⟩ := FurtherTheorems.GeneralisedOrbifolds.exists_isTubeSurgery_sphere
  obtain ⟨C, ⟨i₁, i₂, hi⟩, j₁, j₂, hj⟩ := h.exists_isGluing e he
  have := connectedSpace_of_torusCoordinates e
  have : ConnectedSpace (sphere 2).carrier := Hom.isConnected_mk.1
    (ballClass_comp_capClass ▸ isConnected_ballClass.comp isConnected_capClass)
  have hS : Hom.mk (sphere 2).reverse = ballClass ≫ capClass := by
    rw [← Hom.reverse_mk, ← ballClass_comp_capClass]
    exact (Hom.reverse_comp ballClass capClass).trans
      (congrArg (Hom.comp · _) (Hom.reverse_reverse ballClass))
  exact ⟨Hom.mk C.reverse, (Hom.mk_comp_mk_eq_of_isGluing hi.reverse).trans hS,
    (Hom.mk_comp_mk_eq_of_isGluing hj.reverse).trans hS,
    ⟨_, rfl, hi.connectedSpace_left⟩, ⟨_, rfl, hj.connectedSpace_left⟩,
    ⟨_, rfl, hi.connectedSpace_right⟩⟩

/-- The common complement of the two solid tori in the three-sphere. -/
def exteriorClass : 𝟙_ (ClosedOrientedManifold 2) ⟶ T := (exists_exterior e he).choose

theorem exteriorClass_comp_solidClass :
    exteriorClass e he ≫ solidClass e he = ballClass ≫ capClass :=
  (exists_exterior e he).choose_spec.1

theorem exteriorClass_comp_turnedClass :
    exteriorClass e he ≫ turnedClass e he = ballClass ≫ capClass :=
  (exists_exterior e he).choose_spec.2.1

include e in
theorem isConnected_id_torus : Hom.IsConnected (𝟙 T) :=
  have := connectedSpace_of_torusCoordinates e
  isConnected_id T

theorem isConnected_solidClass : Hom.IsConnected (solidClass e he) :=
  (exists_exterior e he).choose_spec.2.2.1

theorem isConnected_turnedClass : Hom.IsConnected (turnedClass e he) :=
  (exists_exterior e he).choose_spec.2.2.2.1

theorem isConnected_exteriorClass : Hom.IsConnected (exteriorClass e he) :=
  (exists_exterior e he).choose_spec.2.2.2.2

/-- **Connected bordisms are joined by changes of a solid torus.** -/
theorem hom_of_isConnected {M N : ClosedOrientedManifold 2} {f f' : M ⟶ N}
    (hf : Hom.IsConnected f) (hf' : Hom.IsConnected f') (Q : (M ⟶ N) → Prop)
    (hQ : ∀ E : M ⟶ T ⊗ N, Q (E ≫ solidClass e he ▷ N ≫ (λ_ N).hom) →
      Q (E ≫ turnedClass e he ▷ N ≫ (λ_ N).hom)) (h : Q f) : Q f' := by
  obtain ⟨W, rfl, _⟩ := hf
  obtain ⟨W', rfl, _⟩ := hf'
  have : ConnectedSpace W.reverse.carrier := ‹ConnectedSpace W.carrier›
  have : ConnectedSpace W'.reverse.carrier := ‹ConnectedSpace W'.carrier›
  have key : ∀ (A : BordismB (ClosedOrientedManifold.empty 2) T) (E : T ⊗ N ⟶ M),
      Hom.reverse ((λ_ N).inv ≫ (Hom.mk A : 𝟙_ (ClosedOrientedManifold 2) ⟶ T) ▷ N ≫ E) =
        (Hom.reverse E : M ⟶ T ⊗ N) ≫ (Hom.mk A.reverse : T ⟶ 𝟙_ (ClosedOrientedManifold 2)) ▷ N ≫
          (λ_ N).hom := fun A E => by
    refine (Hom.reverse_comp _ _).trans ?_
    refine (congrArg₂ Hom.comp (Hom.reverse_comp _ _) (Hom.reverse_leftUnitor_inv N)).trans ?_
    refine (congrArg (fun g => Hom.comp (Hom.comp (Hom.reverse E) g) (λ_ N).hom)
      ((Hom.reverse_tensor _ _).trans (congrArg (Hom.tensor _) (Hom.reverse_id N)))).trans ?_
    exact Category.assoc (obj := ClosedOrientedManifold 2) _ _ _
  rw [← BordismB.reverse_reverse W']
  rw [← BordismB.reverse_reverse W] at h
  exact hom_of_connected e he (W := W.reverse) (W' := W'.reverse) (Q := fun g => Q (Hom.reverse g))
    (fun E hE => by rw [key] at hE ⊢; exact hQ _ hE) h

end Torus

/-! ### Tubes -/

/-- Every surface with a point is joined to itself by a connected bordism through the sphere. -/
theorem exists_through_sphere {M : ClosedOrientedManifold 2} (hM : Nonempty M.carrier) :
    ∃ (f : M ⟶ S2) (g : S2 ⟶ M), Hom.IsConnected (f ≫ g) := by
  obtain ⟨f, hf⟩ := exists_isConnected (N := S2) (Or.inl hM)
  obtain ⟨g, hg⟩ := exists_isConnected (M := S2) (Or.inr hM)
  exact ⟨f, g, hf.comp hg⟩

/-- **Bordisms are joined to connected ones by tubes.** -/
theorem hom_of_tube {M N : ClosedOrientedManifold 2} (h : Nonempty M.carrier ∨ Nonempty N.carrier)
    (Q : (M ⟶ N) → Prop) (connected : ∀ f, Hom.IsConnected f → Q f)
    (tube : ∀ E : (S2 ⊗ S2.reverse) ⊗ M ⟶ N,
      Q ((λ_ M).inv ≫ (exactPairing S2).coevaluation' ▷ M ≫ E) →
        Q ((λ_ M).inv ≫ ((exactPairing S2).coevaluation' ≫
          (capClass ≫ ballClass) ▷ S2.reverse) ▷ M ≫ E))
    (f : M ⟶ N) : Q f :=
  tube_induction two_pos (HandleCalculus.exists_standardBall one_le_two).choose_spec.choose_spec h
    connected tube f

end BordismB
