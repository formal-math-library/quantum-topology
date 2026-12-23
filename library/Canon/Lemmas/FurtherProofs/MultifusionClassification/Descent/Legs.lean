import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Cancel
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.OrbitCentre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Slices
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.RestrictedMaps

/-!
# The base changes of coherent sections over the orbits

Let `D` be an equivariant family over a free model of the fibre functors of `E`. The coherent
sections over the orbits of the parity restrict to those over the positive slices. These
restrictions are base changes, and they are natural.

## Main definitions

* `orbitLeg P D hD s p`: the restriction to the slice of `p`.

## Main results

* `orbitLeg_map`: it is natural;
* `isBaseChange_orbitLeg`: it is a base change.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open CoherentSections PositiveSlice

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E)

variable {P} in
theorem proj_map_pow (z : Parity.{u}) (p : P.Obj) :
    (Orbits.proj P.parity).map (P.parity.pow z p) = 𝟙 _ := by
  unfold IdInvolution.pow
  split
  · exact (Orbits.proj P.parity).map_id p
  · exact Orbits.proj_map_app P.parity p

theorem precompose_comp_proj (s : Sign P.parity) {p q : P.Obj} (f : p ⟶ q) :
    precompose (s := s) (p := 𝟭 P.Obj) (fun _ => rfl) f ⋙ source s (𝟭 P.Obj) p ⋙
      Orbits.proj P.parity = source s (𝟭 P.Obj) q ⋙ Orbits.proj P.parity := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y g => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ((Orbits.proj P.parity).map_comp g.1 _).trans ((congrArg (_ ≫ ·) ?_).trans
    (Category.comp_id _))
  exact proj_map_pow _ _

/-- The identity in a slice. -/
def sliceIdentity (s : Sign P.parity) (p : P.Obj) : PositiveSlice s (𝟭 P.Obj) p :=
  ⟨p, 𝟙 p, s.sign_id p⟩

variable (D : P.Obj ⥤ SuperMultifusion k)
    (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p))
    (s : Sign P.parity) [Finite (ConnectedComponents (Orbits P.parity))]

/-- The base changes of the coherent sections over the orbits. -/
noncomputable def orbitLeg (p : P.Obj) : orbitSections P D hD ⟶
    (restrictFamily P ((rectify s).obj ⟨D, hD⟩).obj).obj p :=
  have := finite_connectedComponents (contracts_positiveSlice_id s p)
  overRestrict (t := (P.fiber.obj p).functor) (F := sliceFamily P D s p)
    (faithful_orbitFamily P D hD) (fun u => faithful_centred (source s (𝟭 P.Obj) p ⋙ D) u)
    (source s (𝟭 P.Obj) p ⋙ Orbits.proj P.parity) (sliceHom P D hD s p)

theorem orbitLeg_map {p q : P.Obj} (f : p ⟶ q) : orbitLeg P D hD s p ≫
    (restrictFamily P ((rectify s).obj ⟨D, hD⟩).obj).map f = orbitLeg P D hD s q := by
  have := finite_connectedComponents (contracts_positiveSlice_id s p)
  have := finite_connectedComponents (contracts_positiveSlice_id s q)
  have h₁ := overRestrict_map (t := (P.fiber.obj p).functor) (F := sliceFamily P D s p)
    (G := sliceFamily P D s q) (faithful_orbitFamily P D hD)
    (fun u => faithful_centred (source s (𝟭 P.Obj) p ⋙ D) u)
    (fun u => faithful_centred (source s (𝟭 P.Obj) q ⋙ D) u)
    (source s (𝟭 P.Obj) p ⋙ Orbits.proj P.parity) (sliceHom P D hD s p)
    (precompose (s := s) (p := 𝟭 P.Obj) (fun _ => rfl) f)
    (Functor.whiskerRight (precomposeHom (s := s) (p := 𝟭 P.Obj) (fun _ => rfl) D f)
      (underlyingCentral k (SuperVec k).1))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h₁).trans ?_
  refine (overRestrict_change (faithful_orbitFamily P D hD)
    (fun u => faithful_centred (source s (𝟭 P.Obj) q ⋙ D) u) _ _ (P.fiber.map f).iso).trans ?_
  refine congrArg (· ≫ restrictedMap _ _) ?_
  refine overMap_congr _ _ (precompose_comp_proj P s f) fun x => ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  have h₂ := restrictAlong_inv_pow hD (s.abs (f ≫ x.hom)) (s.sign (f ≫ x.hom))
  rw [s.abs_comp_pow] at h₂
  have h₃ : Groupoid.inv (P.fiber.map (f ≫ x.hom)) ≫ P.fiber.map f =
      Groupoid.inv (P.fiber.map x.hom) := by
    rw [P.fiber.map_comp]
    simp
  have h₄ := congrArg (fun α => NatTrans.app α (D.obj x.right).toCentralCat)
    ((restrictAlong.map_comp (Groupoid.inv (P.fiber.map (f ≫ x.hom))) (P.fiber.map f)).symm.trans
      (congrArg restrictAlong.map h₃))
  refine Eq.trans ?_ h₄
  refine Eq.trans ?_ (congrArg (· ≫ _) h₂)
  refine congrArg (· ≫ _) ?_
  exact Category.id_comp _

theorem orbitLeg_value (p : P.Obj) :
    have := finite_connectedComponents (contracts_positiveSlice_id s p)
    orbitLeg P D hD s p ≫ restrictHom (P.fiber.obj p).functor
      (valueOver (sliceFamily P D s p)
        (fun u => faithful_centred (source s (𝟭 P.Obj) p ⋙ D) u) (sliceIdentity P s p)) =
      orbitValue P D hD p := by
  have := finite_connectedComponents (contracts_positiveSlice_id s p)
  refine (overRestrict_value (t := (P.fiber.obj p).functor) (F := sliceFamily P D s p)
    (faithful_orbitFamily P D hD) (fun u => faithful_centred (source s (𝟭 P.Obj) p ⋙ D) u)
    (source s (𝟭 P.Obj) p ⋙ Orbits.proj P.parity) (sliceHom P D hD s p)
      (sliceIdentity P s p)).trans ?_
  have h : Groupoid.inv (P.fiber.map (𝟙 p)) = 𝟙 _ := by
    rw [P.fiber.map_id]
    simp
  refine (congrArg (fun u => orbitValue P D hD p ≫ (restrictAlong.map u).app
    (D.obj p).toCentralCat) h).trans ?_
  refine (congrArg (fun u => orbitValue P D hD p ≫ NatTrans.app u
    (D.obj p).toCentralCat) (restrictAlong.map_id _)).trans (Category.comp_id _)

variable [Finite (ConnectedComponents P.Obj)] [IsMultifusion k E] [IsAlgClosed k] [CharZero k]

theorem isBaseChange_orbitLeg (p : P.Obj) : IsBaseChange (t := (P.fiber.obj p).functor)
    (Y := (((rectify s).obj ⟨D, hD⟩).obj.obj p).toCentralCat) (orbitLeg P D hD s p) := by
  have h := contracts_positiveSlice_id s p
  refine IsBaseChange.of_comp
    (valueCentred h (source s (𝟭 P.Obj) p ⋙ D) (sliceIdentity P s p)).2 ?_
  exact (orbitLeg_value P D hD s p).symm ▸ isBaseChange_orbitValue P D hD p

end FurtherProofs.MultifusionClassification
