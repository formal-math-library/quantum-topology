/-
Averages of twists over the group algebra of a wall.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.CupDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.GradedWall
import Canon.Lemmas.FurtherTheory.RTDefect.PairingCrossing

/-!
# Averages over the group algebra of a wall

At the wall of the group algebra neither the twist nor its square has the average `1`.  So a strand
between the two factors of the pairing of this algebra changes the pairing if it makes a wrong turn.

## Main results

* `FurtherTheory.RTDefect.average_ne`: the averages are not `1`.
* `FurtherTheory.RTDefect.pairing_strand_ne`: strands with wrong turns.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat
open DefectTQFT.RTDefect DefectTQFT.RTDefect.GradedAlgebra RefinedNotions

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

section Functor

variable {V W : Type*} [Category* V] [MonoidalCategory V] [Category* W] [MonoidalCategory W]

/-- The image of a morphism from the unit to a square. -/
def mapCopairing (K : V ⥤ W) [K.Monoidal] {X : V} (s : 𝟙_ V ⟶ X ⊗ X) :
    𝟙_ W ⟶ K.obj X ⊗ K.obj X :=
  Functor.LaxMonoidal.ε K ≫ K.map s ≫ Functor.OplaxMonoidal.δ K X X

/-- It is natural in the functor. -/
theorem mapCopairing_natural {K K' : V ⥤ W} [K.Monoidal] [K'.Monoidal] (e : K ⟶ K')
    [NatTrans.IsMonoidal e] {X : V} (s : 𝟙_ V ⟶ X ⊗ X) :
    mapCopairing K s ≫ (e.app X ⊗ₘ e.app X) = mapCopairing K' s := by
  have h : Functor.OplaxMonoidal.δ K X X ≫ (e.app X ⊗ₘ e.app X) =
      e.app (X ⊗ X) ≫ Functor.OplaxMonoidal.δ K' X X := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ K X X)]
    simp [NatTrans.IsMonoidal.tensor_assoc]
  simp [mapCopairing, h, NatTrans.IsMonoidal.unit_assoc]

/-- The image under a composition. -/
theorem mapCopairing_comp {U : Type*} [Category* U] [MonoidalCategory U] (K : V ⥤ W) (L : W ⥤ U)
    [K.Monoidal] [L.Monoidal] {X : V} (s : 𝟙_ V ⟶ X ⊗ X) :
    mapCopairing (K ⋙ L) s = mapCopairing L (mapCopairing K s) := by
  simp [mapCopairing]

/-- A morphism of algebras keeps averages. -/
theorem average_of_hom {A B : Mon W} (φ : A ⟶ B) (t t' : 𝟭 W ⟶ 𝟭 W) {s : 𝟙_ W ⟶ A.X ⊗ A.X}
    (h : s ≫ (t.app A.X ⊗ₘ t'.app A.X) ≫ μ[A.X] = η[A.X]) :
    (s ≫ (φ.hom ⊗ₘ φ.hom)) ≫ (t.app B.X ⊗ₘ t'.app B.X) ≫ μ[B.X] = η[B.X] := by
  have h₁ (t : 𝟭 W ⟶ 𝟭 W) : φ.hom ≫ t.app B.X = t.app A.X ≫ φ.hom := t.naturality φ.hom
  have key : (φ.hom ⊗ₘ φ.hom) ≫ (t.app B.X ⊗ₘ t'.app B.X) =
      (t.app A.X ⊗ₘ t'.app A.X) ≫ (φ.hom ⊗ₘ φ.hom) := by
    simp only [Functor.id_obj] at h₁ ⊢
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (Eq.trans (by rw [h₁, h₁])
      (tensorHom_comp_tensorHom _ _ _ _).symm)
  rw [Category.assoc, reassoc_of% key, ← IsMonHom.mul_hom, ← IsMonHom.one_hom φ.hom, ← h]
  simp only [Category.assoc]

end Functor

section Prod

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [BraidedCategory E] (F : C ⥤ E) (G : D ⥤ E)
  [F.Monoidal] [G.Monoidal]

/-- Two pairs with a second member that is closed. -/
theorem tensorδ_close (X : E) {Y : E} (g : Y ⟶ 𝟙_ E) :
    tensorδ X Y X Y ≫ ((X ◁ g ≫ (ρ_ X).hom) ⊗ₘ (X ◁ g ≫ (ρ_ X).hom)) =
      (X ⊗ X) ◁ ((g ⊗ₘ g) ≫ (λ_ _).hom) ≫ (ρ_ _).hom := by
  have : IsIso (tensorμ X Y X Y) :=
    ⟨tensorδ X Y X Y, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  have h := tensorμ_natural (𝟙 X) g (𝟙 X) g
  rw [id_tensorHom, id_tensorHom_id, id_tensorHom] at h
  rw [← cancel_epi (tensorμ X Y X Y), ← Category.assoc, tensorμ_tensorδ, Category.id_comp,
    ← tensorHom_comp_tensorHom, rightUnitor_monoidal, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, reassoc_of% h]

/-- The image of a morphism paired with the unit. -/
theorem mapCopairing_prod {A : C} (s : 𝟙_ C ⟶ A ⊗ A) :
    mapCopairing (F.prod G ⋙ foldedTensor E) (X := (A, 𝟙_ D)) (s, (λ_ (𝟙_ D)).inv) ≫
      ((F.obj A ◁ Functor.OplaxMonoidal.η G ≫ (ρ_ _).hom) ⊗ₘ
        (F.obj A ◁ Functor.OplaxMonoidal.η G ≫ (ρ_ _).hom)) = mapCopairing F s := by
  have hG : Functor.LaxMonoidal.ε G ≫ G.map (λ_ (𝟙_ D)).inv ≫
      Functor.OplaxMonoidal.δ G (𝟙_ D) (𝟙_ D) ≫
        (Functor.OplaxMonoidal.η G ⊗ₘ Functor.OplaxMonoidal.η G) ≫ (λ_ (𝟙_ E)).hom = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
      ← Functor.OplaxMonoidal.left_unitality_assoc, Iso.inv_hom_id_assoc, Functor.Monoidal.ε_η]
  change (((λ_ (𝟙_ E)).inv ≫ (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε G)) ≫
    (F.map s ⊗ₘ G.map (λ_ (𝟙_ D)).inv) ≫
      (Functor.OplaxMonoidal.δ F A A ⊗ₘ Functor.OplaxMonoidal.δ G _ _) ≫
        @tensorδ E _ _ (reverseBraiding E) _ _ _ _) ≫ _ = _
  simp only [Category.assoc]
  rw [@tensorδ_close E _ _ (reverseBraiding E) (F.obj A) _ (Functor.OplaxMonoidal.η G),
    ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id]
  simp only [Category.assoc]
  rw [hG, tensorHom_id, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  rfl

end Prod

section Graded

attribute [local instance] GradedAlgebra.frobenius homDecEq

/-- The copairing of the wall is that of the group algebra. -/
theorem copairing_surface : η[surface.obj] ≫ Δ[surface.obj] =
    mapCopairing gradedProduct.pairing (X := (all, 𝟙_ Graded))
      (η[all] ≫ Δ[all], (λ_ (𝟙_ Graded)).inv) := by
  let K := gradedProduct.pairing
  let f : 𝟙_ (Graded × Graded) ⟶ (all, 𝟙_ Graded) := (η[all], 𝟙 _)
  let g : (all, 𝟙_ Graded) ⟶ (all, 𝟙_ Graded) ⊗ (all, 𝟙_ Graded) := (Δ[all], (λ_ (𝟙_ Graded)).inv)
  have h : f ≫ g = (η[all] ≫ Δ[all], (λ_ (𝟙_ Graded)).inv) := Prod.ext rfl (Category.id_comp _)
  rw [← h]
  change (Functor.LaxMonoidal.ε K ≫ K.map f) ≫ K.map g ≫ Functor.OplaxMonoidal.δ K _ _ = _
  rw [mapCopairing, Functor.map_comp]
  simp only [Category.assoc]
  rfl

section Image

variable {D : Type 1} [Category.{0} D] [MonoidalCategory D] [BraidedCategory D]
  (F G : Graded ⥤ D) [F.Braided] [G.Braided] (H : gradedProduct.carrier ⥤ D) [H.Monoidal]
  (e : gradedProduct.pairing ⋙ H ≅ F.prod G ⋙ foldedTensor D) (he : NatTrans.IsMonoidal e.hom)

include he in
/-- An average over the algebra of the wall is one over the group algebra. -/
theorem average_of_surface (t t' : 𝟭 D ⟶ 𝟭 D) (v v' : all ⟶ all)
    (ht : t.app (F.obj all) = F.map v) (ht' : t'.app (F.obj all) = F.map v')
    (hF : Function.Injective (F.map : (𝟙_ _ ⟶ all) → _))
    (h : letI A := H.mapMon.obj ⟨surface.obj⟩
      mapCopairing H (η[surface.obj] ≫ Δ[surface.obj]) ≫ (t.app A.X ⊗ₘ t'.app A.X) ≫ μ[A.X] =
        η[A.X]) :
    η[all] ≫ Δ[all] ≫ (v ⊗ₘ v') ≫ μ[all] = η[all] := by
  let φ := pairOneIso F G gradedProduct H e he ⟨all⟩
  have hs : mapCopairing H (η[surface.obj] ≫ Δ[surface.obj]) ≫ (φ.hom.hom ⊗ₘ φ.hom.hom) =
      mapCopairing F (η[all] ≫ Δ[all]) := by
    let p := F.obj all ◁ Functor.OplaxMonoidal.η G ≫ (ρ_ (F.obj all)).hom
    have hφ : φ.hom.hom = e.hom.app (all, 𝟙_ Graded) ≫ p := by
      change (𝟙 _ ≫ e.hom.app (all, 𝟙_ Graded) ≫ (β_ (F.obj all) (G.obj (𝟙_ Graded))).hom) ≫
        Functor.OplaxMonoidal.η G ▷ F.obj all ≫ (λ_ (F.obj all)).hom = _
      rw [Category.id_comp, Category.assoc, ← BraidedCategory.braiding_naturality_right_assoc,
        braiding_leftUnitor]
    have h₂ := mapCopairing_natural e.hom (X := (all, 𝟙_ Graded))
      (η[all] ≫ Δ[all], (λ_ (𝟙_ Graded)).inv)
    rw [mapCopairing_comp, ← copairing_surface] at h₂
    rw [hφ, ← mapCopairing_prod F G, ← h₂]
    exact (congrArg _ (tensorHom_comp_tensorHom _ _ _ _).symm).trans (Category.assoc _ _ _).symm
  have h₁ : mapCopairing F (η[all] ≫ Δ[all]) ≫ (F.map v ⊗ₘ F.map v') ≫
      μ[(F.mapMon.obj ⟨all⟩).X] = η[(F.mapMon.obj ⟨all⟩).X] := by
    rw [← hs, ← ht, ← ht']
    exact average_of_hom φ.hom t t' h
  have h₂ : mapCopairing F (η[all] ≫ Δ[all]) ≫ (F.map v ⊗ₘ F.map v') ≫
      μ[(F.mapMon.obj ⟨all⟩).X] =
        Functor.LaxMonoidal.ε F ≫ F.map (η[all] ≫ Δ[all] ≫ (v ⊗ₘ v') ≫ μ[all]) := by
    change (_ ≫ _ ≫ _) ≫ _ ≫ Functor.LaxMonoidal.μ F all all ≫ F.map μ[all] = _
    simp
  exact hF ((cancel_epi (Functor.LaxMonoidal.ε F)).1 (h₂.symm.trans h₁))

end Image

/-- The product of the regions beside the wall of the group algebra. -/
abbrev gradedSides := regionProduct (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
  (θ := fun _ => gradedTwist) gradedRegions (ownRegions gradedWall)

/-- The functor of this wall. -/
abbrev gradedFunctor :=
  wallFunctor (C := fun _ : PUnit.{2} => Graded) (θ := fun _ => gradedTwist)
    (fun _ _ => gradedProduct) gradedRegions _ (ownWall gradedWall).2.1 (ownWall gradedWall).2.2

open scoped CategoryTheory.Obj in
attribute [local instance] Functor.obj.instComonObj in
/-- The copairing of the algebra of this wall. -/
abbrev gradedCopairing :=
  η[gradedFunctor.obj surface.obj] ≫ Δ[gradedFunctor.obj surface.obj]

/-- It is the image of the copairing of the label. -/
theorem gradedCopairing_eq :
    gradedCopairing = mapCopairing gradedFunctor (η[surface.obj] ≫ Δ[surface.obj]) := by
  simp [gradedCopairing, mapCopairing]

/-- The twists that the halves of a strand make if it turns wrongly. -/
abbrev wrongTurns : List ((𝟭 gradedSides.carrier ⟶ 𝟭 gradedSides.carrier) ×
    (𝟭 gradedSides.carrier ⟶ 𝟭 gradedSides.carrier)) :=
  [(gradedSides.twist.inv, 𝟙 _), (gradedSides.twist.inv ≫ gradedSides.twist.inv, 𝟙 _),
    (gradedSides.twist.hom ≫ gradedSides.twist.hom, 𝟙 _), (𝟙 _, gradedSides.twist.inv),
    (𝟙 _, gradedSides.twist.hom)]

/-- They do not have the average `1`. -/
theorem average_ne {t t' : 𝟭 gradedSides.carrier ⟶ 𝟭 gradedSides.carrier}
    (ht : (t, t') ∈ wrongTurns) :
    letI A := (ownWall gradedWall).mon gradedRegions
    gradedCopairing ≫ (t.app A.X ⊗ₘ t'.app A.X) ≫ μ[A.X] ≠ η[A.X] := by
  intro h
  rw [gradedCopairing_eq] at h
  let E {n : ℕ} (f : Fin n → PUnit.{2}) := gradedRegions f
  let S : Finset PUnit.{2} := ownRegions gradedWall
  have hr : PUnit.unit ∈ S := (ownWall gradedWall).2.1
  have hb := bijective_regionFunctor_map (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
    (θ := fun _ => gradedTwist) (E := E)
    (Finset.eq_singleton_iff_unique_mem.2 ⟨hr, fun _ _ => rfl⟩) hr (𝟙_ _) all
  let F := regionFunctor (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
    (θ := fun _ => gradedTwist) E S hr
  have h₁ : gradedSides.twist.hom.app (F.obj all) = F.map (gradedTwist.hom.app all) :=
    twist_factorFunctor (k := ZMod 7) (C := fun _ : PUnit.{2} => Graded)
      (θ := fun _ => gradedTwist) E S.toList.get _ _ all
  have h₂ : gradedSides.twist.inv.app (F.obj all) = F.map (gradedTwist.inv.app all) := by
    rw [← cancel_epi (gradedSides.twist.hom.app (F.obj all)), Iso.hom_inv_id_app, h₁]
    exact (F.map_id _).symm.trans ((congrArg F.map (gradedTwist.hom_inv_id_app all).symm).trans
      (F.map_comp _ _))
  have h₃ : gradedTwist.inv.app all = gradedTwist.hom.app all ≫ gradedTwist.hom.app all :=
    (cancel_epi (gradedTwist.hom.app all)).1 ((gradedTwist.hom_inv_id_app all).trans (by decide))
  have h₄ : 𝟙 (F.obj all) = F.map (𝟙 all) := (F.map_id _).symm
  obtain ⟨v, v', ht, ht', hv⟩ : ∃ v v' : all ⟶ all, t.app (F.obj all) = F.map v ∧
      t'.app (F.obj all) = F.map v' ∧ η[all] ≫ Δ[all] ≫ (v ⊗ₘ v') ≫ μ[all] ≠ η[all] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, h₂.trans (congrArg F.map h₃), h₄, by decide⟩
    · refine ⟨gradedTwist.hom.app all, _, ?_, h₄, by decide⟩
      rw [NatTrans.comp_app, h₂, ← F.map_comp, h₃]
      exact congrArg F.map (by decide)
    · exact ⟨gradedTwist.hom.app all ≫ gradedTwist.hom.app all, _, by
        rw [F.map_comp, ← h₁]; rfl, h₄, by decide⟩
    · exact ⟨_, _, h₄, h₂.trans (congrArg F.map h₃), by decide⟩
    · exact ⟨_, _, h₄, h₁, by decide⟩
  exact hv (average_of_surface F F _ (wallFunctorIso (C := fun _ : PUnit.{2} => Graded)
    (θ := fun _ => gradedTwist) (fun _ _ => gradedProduct) E S hr hr)
      (isMonoidal_wallFunctorIso _ _ _ _ _) t t' v v' ht ht' hb.1 h)

attribute [local instance] regionPivotal

/-- A strand from the first factor of the pairing around it to the second factor that makes the
turn `T` changes the pairing, unless `T` undoes going around the factor. -/
theorem pairing_strand_ne (hR : IsRibbon gradedSides.twist) {first c : Bool}
    {T t : 𝟭 gradedSides.carrier ⟶ 𝟭 gradedSides.carrier}
    (hT : T ≫ (if first then gradedSides.twist.inv else 𝟙 _) =
      t ≫ if c then gradedSides.twist.inv else gradedSides.twist.hom)
    (ht : (t, 𝟙 _) ∈ wrongTurns) :
    let A := (ownAlgebra gradedRegions gradedWall hR).obj
    ((λ_ (A ⊗ A ⊗ 𝟙_ _)).inv ≫ gradedCopairing ▷ (A ⊗ A ⊗ 𝟙_ _) ≫ (α_ A A (A ⊗ A ⊗ 𝟙_ _)).hom ≫
      A ◁ ((α_ A A (A ⊗ 𝟙_ _)).inv ≫ μ[A] ▷ (A ⊗ 𝟙_ _)) ≫ T.app A ▷ (A ⊗ A ⊗ 𝟙_ _) ≫
        (α_ A A (A ⊗ 𝟙_ _)).inv ≫ strandCrossing c A A ▷ (A ⊗ 𝟙_ _) ≫ (α_ A A (A ⊗ 𝟙_ _)).hom ≫
          A ◁ ((α_ A A (𝟙_ _)).inv ≫ regularAct gradedSides.twist first (-1) ⟨A⟩ ▷ 𝟙_ _)) ≫
      pairingWith (𝟙 A) ≠ pairingWith (𝟙 A) := by
  intro A h
  have hA := sideTurn_pairing
    ((isDeltaSeparableSymmetric_iff_pairing hR.1 _).1
      (ownAlgebra gradedRegions gradedWall hR).isDeltaSeparableSymmetric).2
    ((DefectTQFT.isDeltaSeparableSymmetric_iff hR _).1
      (ownAlgebra gradedRegions gradedWall hR).isDeltaSeparableSymmetric).2
  refine average_ne ht (Eq.trans ?_ (average_of_regularAct hA hT h))
  rw [NatTrans.id_app]
  exact congrArg (fun x => gradedCopairing ≫ x ≫ μ) (tensorHom_id _ _)

end Graded

end FurtherTheory.RTDefect

end
