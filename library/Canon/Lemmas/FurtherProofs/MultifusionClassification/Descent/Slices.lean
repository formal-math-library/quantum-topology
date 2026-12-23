import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.OrbitSections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.CentredSections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Restriction

/-!
# Families over the slices of a free model

Let `D` be an equivariant family of multifusion 2-categories with centre `sVect` over a free model
of the fibre functors of `E`, and let `s` be a sign of its morphisms. The coherent sections of `D`
over the positive slices are again an equivariant family.

## Main definitions

* `rectify s`, `rectifyUnit s`: this family, and the map of `D` to it;
* `sliceHom P D hD s p`: the comparison of the family over the orbits with that over the slice of
  `p`.
-/

universe u v w

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open CoherentSections PositiveSlice

/-- Sections of small diagrams. -/
def Sections.toSmallSections {V : Type w} [Category.{v} V] {θ : IdInvolution V}
    (S : Sections.{u} θ) : SmallSections.{u, v, w, u} θ where
  obj hP F := S.obj hP F
  map hP hQ _ _ r η := S.map hP hQ r η
  const hP _ _ c := S.const hP c
  map_id hP F := S.map_id hP F
  map_comp hP hQ hR _ _ _ r η s ζ := S.map_comp hP hQ hR r η s ζ
  comp_const hP _ _ _ f c := S.comp_const hP f c
  const_map hP hQ _ _ _ c r η := S.const_map hP hQ c r η
  map_onFunctor hP F := S.map_onFunctor hP F

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] {P : FreeModel k E}

/-- The equivariant families of coherent sections over the slices. -/
noncomputable def rectify (s : Sign P.parity) :
    EquivariantFunctor P.parity (SuperMultifusion.parityAction (k := k)) ⥤
      EquivariantFunctor P.parity (SuperMultifusion.parityAction (k := k)) :=
  EquivariantFunctor.extend s (p := 𝟭 P.Obj) (fun _ => rfl)
    (sections (SuperMultifusion.parityAction (k := k)) fun _ => rfl).toSmallSections
      (contracts_positiveSlice_id s)

/-- Equivariant families map to those of coherent sections over the slices. -/
noncomputable def rectifyUnit (s : Sign P.parity) : 𝟭 (EquivariantFunctor P.parity
    (SuperMultifusion.parityAction (k := k))) ⟶ rectify s :=
  EquivariantFunctor.extendUnit s (p := 𝟭 P.Obj) (fun _ => rfl)
    (sections (SuperMultifusion.parityAction (k := k)) fun _ => rfl).toSmallSections
      (contracts_positiveSlice_id s)

section

variable (D : P.Obj ⥤ SuperMultifusion k)

theorem restrictFamily_map_comp {q r : P.Obj} (f : q ⟶ r) {t : SuperFiberFunctor k E}
    (u : P.fiber.obj r ⟶ t) : (restrictFamily P D).map f ≫
      (restrictAlong.map u).app (D.obj r).toCentralCat =
        (restrictAlong.map (P.fiber.map f ≫ u)).app (D.obj q).toCentralCat ≫
          (restrictOver t.functor).map (D.map f).1 := by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_
    ((restrictAlong.map (P.fiber.map f ≫ u)).naturality (D.map f).1))
  exact congrArg ((restrictOver (P.fiber.obj q).functor).map (D.map f).1 ≫ ·) (congrArg
    (fun α => NatTrans.app α (D.obj r).toCentralCat)
      (restrictAlong.map_comp (P.fiber.map f) u)).symm

variable {D} (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p))

include hD

theorem restrictFamily_map_pow (z : Parity.{u}) (p : P.Obj) :
    (restrictFamily P D).map (P.parity.pow z p) = 𝟙 _ := by
  unfold IdInvolution.pow
  split
  · exact (restrictFamily P D).map_id p
  · exact restrictFamily_map_parity P D p (hD p)

theorem restrictAlong_inv_pow {p q : P.Obj} (g : p ⟶ q) (z : Parity.{u}) :
    (restrictAlong.map (Groupoid.inv (P.fiber.map g))).app (D.obj q).toCentralCat ≫
        (restrictOver (P.fiber.obj p).functor).map (D.map (P.parity.pow z q)).1 =
      (restrictAlong.map (Groupoid.inv (P.fiber.map (g ≫ P.parity.pow z q)))).app
        (D.obj q).toCentralCat := by
  have h := restrictFamily_map_comp D (P.parity.pow z q)
    (Groupoid.inv (P.fiber.map (g ≫ P.parity.pow z q)))
  rw [restrictFamily_map_pow hD z q] at h
  have h₁ : P.fiber.map (P.parity.pow z q) ≫ Groupoid.inv (P.fiber.map (g ≫ P.parity.pow z q)) =
      Groupoid.inv (P.fiber.map g) := by
    rw [P.fiber.map_comp]
    simp
  rw [h₁] at h
  exact h.symm.trans (Category.id_comp _)

end

variable (P) (D : P.Obj ⥤ SuperMultifusion k)
    (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p))
    (s : Sign P.parity) (p : P.Obj)

/-- The family over a slice. -/
def sliceFamily : PositiveSlice s (𝟭 P.Obj) p ⥤ CentralCat.{u, u} k (Fin 1) (SuperVec k).1 :=
  (source s (𝟭 P.Obj) p ⋙ D) ⋙ underlyingCentral k (SuperVec k).1

/-- The comparison of the family over the orbits with that over a slice. -/
def sliceHom : (source s (𝟭 P.Obj) p ⋙ Orbits.proj P.parity) ⋙ orbitFamily P D hD ⟶
    sliceFamily P D s p ⋙ restrictOver (P.fiber.obj p).functor where
  app x := (restrictAlong.map (Groupoid.inv (P.fiber.map x.hom))).app (D.obj x.right).toCentralCat
  naturality x y f := by
    refine (restrictFamily_map_comp D f.1 (Groupoid.inv (P.fiber.map y.hom))).trans ?_
    have h : P.fiber.map f.1 ≫ Groupoid.inv (P.fiber.map y.hom) =
        Groupoid.inv (P.fiber.map x.hom) := by
      have h₁ : P.fiber.map x.hom ≫ P.fiber.map f.1 = P.fiber.map y.hom :=
        (P.fiber.map_comp _ _).symm.trans (congrArg P.fiber.map f.2)
      rw [← h₁]
      simp
    rw [h]
    rfl

end FurtherProofs.MultifusionClassification
