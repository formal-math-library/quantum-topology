import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.BaseChange

/-!
# Compatibility with colimits over the base with one object and its identity

The nerve of the category with one object and one morphism, mapped to the nerve of pointed
finite sets by the constant map at `{*, 1}`, is a base with a single object and no operation
but the identity of that object, in one variable.  Over this base the nerve of a category `D`
is its own fibre, the functors associated to the only edge are the nerves of the functors
naturally isomorphic to the identity of `D`, and so are the functors of the only operation in
its variable.  Hence the nerve of `D` is compatible with colimits indexed by the nerve of `J`
exactly when `D` admits colimits indexed by `J`.

## Main results

* `InfinityCat.OneObjectBase.isAssociatedFunctor_iff`: the functors associated to an edge of the
  base are the nerves of the functors naturally isomorphic to the identity.
* `InfinityCat.OneObjectBase.isTensorFunctor_iff`: so are the functors of an operation in its
  variable.
* `InfinityCat.OneObjectBase.isCompatibleWithColimitsOfShape_iff`: compatibility with colimits
  over this base is the existence of the colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace OneObjectBase

variable {J D : Type u} [Category.{u} J] [Category.{u} D]

/-- The nerve of the category with one object and one morphism has a single vertex. -/
theorem vertex_eq (Y : (nerve (Discrete PUnit.{u + 1})) _⦋0⦌) :
    Y = nerveEquiv.symm (Discrete.mk PUnit.unit) :=
  nerveEquiv.injective (Subsingleton.elim _ _)

/-- Every map to the nerve of the category with one object and one morphism is constant. -/
theorem hom_eq_const {X : SSet.{u}} (φ : X ⟶ nerve (Discrete PUnit.{u + 1}))
    (y : (nerve (Discrete PUnit.{u + 1})) _⦋0⦌) : φ = const y := by
  ext Δ x

/-- The nerve of a category `D`, mapped to the nerve of the category with one object and one
morphism, is its own fibre. -/
noncomputable def fibreIso (P : D ⥤ Discrete PUnit.{u + 1})
    (y : (nerve (Discrete PUnit.{u + 1})) _⦋0⦌) :
    nerve D ≅ (fibre (nerveMap P) y : SSet.{u}) where
  hom := Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _ (hom_eq_const _ _))
  inv := (fibre (nerveMap P) y).ι
  hom_inv_id := Subcomplex.lift_ι _ _
  inv_hom_id := by
    rw [← cancel_mono (fibre (nerveMap P) y).ι, Category.assoc, Subcomplex.lift_ι,
      Category.comp_id, Category.id_comp]

/-- The identification of the nerve of `D` with its fibre, followed by the inclusion of the
fibre, is the identity. -/
theorem fibreIso_hom_ι (P : D ⥤ Discrete PUnit.{u + 1})
    (y : (nerve (Discrete PUnit.{u + 1})) _⦋0⦌) :
    (fibreIso P y).hom ≫ (fibre (nerveMap P) y).ι = nerveMap (𝟭 D) := by
  have h : (fibreIso P y).hom ≫ (fibre (nerveMap P) y).ι = 𝟙 _ := (fibreIso P y).hom_inv_id
  rw [h]
  ext Δ x
  rfl

/-- For a functor to the category with one object and one morphism, the edge of every
isomorphism is coCartesian. -/
theorem isCoCartesianEdge_mk₁_of_isIso (P : D ⥤ Discrete PUnit.{u + 1}) {x y : D} (f : x ⟶ y)
    [IsIso f] : IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z g w _
  exact ⟨inv f ≫ g, ⟨Subsingleton.elim _ _, IsIso.hom_inv_id_assoc f g⟩, fun h hh => by
    rw [← hh.2, IsIso.inv_hom_id_assoc]⟩

/-- Over the nerve of the category with one object and one morphism, the functors associated
to an edge are, through the identification of the fibres with the nerve of `D`, the nerves of
the functors naturally isomorphic to the identity of `D`. -/
theorem isAssociatedFunctor_iff (P : D ⥤ Discrete PUnit.{u + 1})
    {s t : (nerve (Discrete PUnit.{u + 1})) _⦋0⦌} (f : Edge s t)
    (F : (fibre (nerveMap P) s : SSet.{u}) ⟶ fibre (nerveMap P) t) :
    IsAssociatedFunctor (nerveMap P) f F ↔
      ∃ Φ : D ⥤ D, Nonempty (Φ ≅ 𝟭 D) ∧
        F = (fibreIso P s).inv ≫ nerveMap Φ ≫ (fibreIso P t).hom := by
  obtain rfl := vertex_eq s
  obtain rfl := vertex_eq t
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
  constructor
  · exact exists_iso_of_isAssociatedFunctor P g (G := 𝟭 D) (G' := 𝟭 D) (𝟭 D) (𝟙 (𝟭 D))
      (fibreIso P _) (fibreIso_hom_ι P _) (fibreIso P _) (fibreIso_hom_ι P _)
      (Functor.punit_ext' _ _) (fun j => isCoCartesianEdge_mk₁_of_isIso P _)
  · rintro ⟨Φ, ⟨α⟩, rfl⟩
    exact isAssociatedFunctor_of_transformation P g (G := 𝟭 D) (G' := 𝟭 D) Φ
      (α.inv ≫ (Functor.rightUnitor Φ).inv)
      (fibreIso P _) (fibreIso_hom_ι P _) (fibreIso P _) (fibreIso_hom_ι P _)
      (Functor.punit_ext' _ _) (fun j => isCoCartesianEdge_mk₁_of_isIso P _)

/-- The constant map at `{*, 1}` sends every edge of the nerve of the category with one object
and one morphism to the edge `ρ^j` from `{*, 1}` to `{*, 1}`, the identity. -/
theorem const_app_edge_eq_rho (x : (nerve (Discrete PUnit.{u + 1})) _⦋1⦌) (j : Fin 1) :
    (const (NFin.pt 1) : nerve (Discrete PUnit.{u + 1}) ⟶ NFin.{u}).app _ x =
      (NFin.rho 1 j).edge := by
  refine (const_app_one_eq_mk₁_id (FinPtd.of.{u} 1) x).trans (congrArg ComposableArrows.mk₁ ?_)
  funext a
  change some a = if a = j then some (0 : Fin 1) else none
  rw [if_pos (Subsingleton.elim a j)]
  exact congrArg some (Subsingleton.elim _ _)

/-- The constant map at `{*, 1}` sends every edge of the nerve of the category with one object
and one morphism to the edge from `{*, 1}` to `{*, 1}` sending `1` to `1`, the identity. -/
theorem const_app_edge_eq_fold (x : (nerve (Discrete PUnit.{u + 1})) _⦋1⦌) :
    (const (NFin.pt 1) : nerve (Discrete PUnit.{u + 1}) ⟶ NFin.{u}).app _ x =
      (NFin.fold 1).edge := by
  refine (const_app_one_eq_mk₁_id (FinPtd.of.{u} 1) x).trans (congrArg ComposableArrows.mk₁ ?_)
  funext a
  exact congrArg some (Subsingleton.elim _ _)

/-- Every edge of the nerve of the category with one object and one morphism is coCartesian
for the constant map at `{*, 1}` to the nerve of pointed finite sets. -/
theorem isCoCartesianEdge_const (x : (nerve (Discrete PUnit.{1})) _⦋1⦌) :
    IsCoCartesianEdge (const (NFin.pt 1) : nerve (Discrete PUnit.{1}) ⟶ NFin.{0}) x := by
  obtain ⟨a, ha⟩ : ∃ a, (nerve (Discrete PUnit.{1})).δ 1 x = nerveEquiv.symm a :=
    ⟨_, (Equiv.symm_apply_apply _ _).symm⟩
  obtain ⟨b, hb⟩ : ∃ b, (nerve (Discrete PUnit.{1})).δ 0 x = nerveEquiv.symm b :=
    ⟨_, (Equiv.symm_apply_apply _ _).symm⟩
  obtain ⟨g, rfl⟩ := exists_eq_mk₁ x ha hb
  have h : (const (NFin.pt 1) : nerve (Discrete PUnit.{1}) ⟶ NFin.{0}) =
      nerveMap ((Functor.const (Discrete PUnit.{1})).obj (FinPtd.of.{0} 1)) :=
    (nerveMap_const _).symm
  rw [h]
  exact (isCoCartesianEdge_nerveMap_mk₁_iff
    ((Functor.const (Discrete PUnit.{1})).obj (FinPtd.of.{0} 1)) g).2 fun z g' w hw =>
      ⟨eqToHom (Subsingleton.elim _ _), ⟨((Category.id_comp w).symm.trans hw).symm,
        Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩

/-- Over the nerve of the category with one object and one morphism, mapped to the nerve of
pointed finite sets by the constant map at `{*, 1}`, the functors of an operation with one
variable, in that variable, are the nerves of the functors naturally isomorphic to the
identity of `D`. -/
theorem isTensorFunctor_iff (P : D ⥤ Discrete PUnit.{u + 1})
    {Xs Y : (nerve (Discrete PUnit.{u + 1})) _⦋0⦌}
    {X : Fin 1 → (nerve (Discrete PUnit.{u + 1})) _⦋0⦌} (e : ∀ j, Edge Xs (X j))
    (f : Edge Xs Y) (i : Fin 1)
    (V : ∀ j : {j : Fin 1 // j ≠ i}, (fibre (nerveMap P) (X j) : SSet.{u}) _⦋0⦌)
    (G : (fibre (nerveMap P) (X i) : SSet.{u}) ⟶ fibre (nerveMap P) Y) :
    IsCompatibleWithColimitsOfShape.IsTensorFunctor (nerveMap P) e f i V G ↔
      ∃ Φ : D ⥤ D, Nonempty (Φ ≅ 𝟭 D) ∧
        G = (fibreIso P (X i)).inv ≫ nerveMap Φ ≫ (fibreIso P Y).hom := by
  constructor
  · rintro ⟨F, T, L, hF, hT, rfl, hi, -⟩
    obtain ⟨ΦT, ⟨αT⟩, rfl⟩ := (isAssociatedFunctor_iff P f T).1 hT
    obtain ⟨ΦF, ⟨αF⟩, hΦF⟩ := (isAssociatedFunctor_iff P (e i) (F i)).1 (hF i)
    have hΦL := nerveMap_functorOfNerveMap
      ((fibreIso P (X i)).hom ≫ L ≫ (fibreIso P Xs).inv)
    generalize functorOfNerveMap ((fibreIso P (X i)).hom ≫ L ≫ (fibreIso P Xs).inv) = ΦL
      at hΦL
    have hLF : AreNaturallyEquivalent (nerveMap (ΦL ⋙ ΦF)) (nerveMap (𝟭 D)) := by
      have key := (hi.comp_left (fibreIso P (X i)).hom).comp_right (fibreIso P (X i)).inv
      have e1 : ((fibreIso P (X i)).hom ≫ L ≫ F i) ≫ (fibreIso P (X i)).inv =
          nerveMap (ΦL ⋙ ΦF) := by
        rw [nerveMap_comp', hΦL, hΦF]
        simp
      have e2 : ((fibreIso P (X i)).hom ≫ 𝟙 _) ≫ (fibreIso P (X i)).inv = nerveMap (𝟭 D) := by
        rw [Category.comp_id, Iso.hom_inv_id]
        ext Δ x
        rfl
      rwa [e1, e2] at key
    obtain ⟨β⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap hLF
    refine ⟨ΦL ⋙ ΦT, ⟨Functor.isoWhiskerRight ((Functor.rightUnitor ΦL).symm ≪≫
      Functor.isoWhiskerLeft ΦL αF.symm ≪≫ β) ΦT ≪≫ Functor.leftUnitor ΦT ≪≫ αT⟩, ?_⟩
    rw [nerveMap_comp', hΦL]
    simp
  · rintro ⟨Φ, hΦ, rfl⟩
    refine ⟨fun j => (fibreIso P Xs).inv ≫ nerveMap (𝟭 D) ≫ (fibreIso P (X j)).hom,
      (fibreIso P Xs).inv ≫ nerveMap Φ ≫ (fibreIso P Y).hom,
      (fibreIso P (X i)).inv ≫ nerveMap (𝟭 D) ≫ (fibreIso P Xs).hom,
      fun j => (isAssociatedFunctor_iff P (e j) _).2 ⟨𝟭 D, ⟨Iso.refl _⟩, rfl⟩,
      (isAssociatedFunctor_iff P f _).2 ⟨Φ, hΦ, rfl⟩, ?_, ?_, fun j => ?_⟩
    · have h1 : nerveMap (𝟭 D) = 𝟙 (nerve D) := by
        ext Δ x
        rfl
      rw [h1]
      simp
    · have h1 : nerveMap (𝟭 D) = 𝟙 (nerve D) := by
        ext Δ x
        rfl
      have h2 : ((fibreIso P (X i)).inv ≫ nerveMap (𝟭 D) ≫ (fibreIso P Xs).hom) ≫
          (fibreIso P Xs).inv ≫ nerveMap (𝟭 D) ≫ (fibreIso P (X i)).hom = 𝟙 _ := by
        rw [h1]
        simp
      rw [h2]
      exact areNaturallyEquivalent_refl _
    · exact absurd (Subsingleton.elim _ _) j.2

/-- Over the base with the single object `{*, 1}` and no operation but its identity, the nerve
of the category with one object and one morphism mapped to the nerve of pointed finite sets by
the constant map at `{*, 1}`, the nerve of a category `D` is compatible with colimits indexed
by the nerve of `J` exactly when `D` admits colimits indexed by `J`: the only operation has
one variable, and its functors in that variable are naturally isomorphic to the identity. -/
theorem isCompatibleWithColimitsOfShape_iff (P : D ⥤ Discrete PUnit.{u + 1}) :
    IsCompatibleWithColimitsOfShape (nerve J)
        (const (NFin.pt 1) : nerve (Discrete PUnit.{u + 1}) ⟶ NFin.{u}) (nerveMap P) ↔
      Limits.HasColimitsOfShape J D := by
  constructor
  · intro h
    have h1 := h.1 (nerveEquiv.symm (Discrete.mk PUnit.unit)) rfl
    exact hasColimitsOfShape_nerve_nerve_iff.1 (h1.of_iso (fibreIso P _).symm)
  · intro H
    refine ⟨fun Y _ => (hasColimitsOfShape_nerve_nerve_iff.2 H).of_iso (fibreIso P Y),
      fun n Xs Y X e f he hf i V G hG => ?_⟩
    have hn : n = 1 := by
      have h1 : (const (NFin.pt 1) : nerve (Discrete PUnit.{u + 1}) ⟶ NFin.{u}).app _ f.edge =
          ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)) :=
        const_app_one_eq_mk₁_id (FinPtd.of.{u} 1) f.edge
      have h2 : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)) =
          ComposableArrows.mk₁ (FinPtd.fold.{u} n) := h1.symm.trans hf
      obtain ⟨h3, -, -⟩ := (mk₁_eq_mk₁_iff _ _).1 h2
      exact (congrArg ULift.down h3).symm
    subst hn
    obtain ⟨Φ, ⟨α⟩, rfl⟩ := (isTensorFunctor_iff P e f i V G).1 hG
    have : Limits.PreservesColimitsOfShape J Φ := preservesColimitsOfShape_of_natIso α.symm
    exact PreservesColimitsOfShape.iso_comp_iso (fibreIso P (X i)).symm (fibreIso P Y)
      ((preservesColimitsOfShape_nerve_nerveMap_iff _).2 inferInstance)

end OneObjectBase

end InfinityCat
