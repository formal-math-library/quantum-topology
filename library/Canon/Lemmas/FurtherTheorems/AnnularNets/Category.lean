import Canon.Lemmas.FurtherTheorems.AnnularNets.Bijective
import Canon.Lemmas.FurtherTheorems.AnnularNets.Colours
import Canon.Lemmas.FurtherTheorems.AnnularNets.StackClass
import Canon.Lemmas.FurtherTheorems.AnnularNets.StackExists
import Canon.Lemmas.FurtherTheorems.AnnularNets.Straight

/-!
# The category of string nets on the annulus

The families of coloured points of the circle and the combinations of nets on the annulus between
them, modulo the null combinations of discs, are a category, in which nets are composed by stacking.
Cutting the nets along a radius is an equivalence to the category of cut nets.

## Main definitions and results

* `FurtherTheorems.AnnularNets.existsUnique_comp`, `NetHom.comp`: stacking is well defined.
* `FurtherTheorems.AnnularNets.netCat`: the category.
* `FurtherTheorems.AnnularNets.cutFunctor`, `FurtherTheorems.AnnularNets.cutFunctor_map_mk`: the functor
  that cuts nets along a radius, and the morphism of a net.
* `FurtherTheorems.AnnularNets.isEquivalence_cutFunctor`: it is an equivalence.
* `FurtherTheorems.AnnularNets.exists_equivalence_tubeCat`: the tube category of a spherical fusion
  category.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Autonomous Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

section Pivotal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

variable {V W V₁ V₂ V₃ : CirclePoints C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Linear maps on the space of nets are determined by their values on the nets. -/
theorem NetHom.ext {M : Type*} [AddCommGroup M] [Module k M] {f g : NetHom k V W →ₗ[k] M}
    (h : ∀ G, f (NetHom.mk k G) = g (NetHom.mk k G)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring (h G))

/-- **Stacking is well defined**: there is exactly one bilinear map on the spaces of nets that
carries any two nets to every stack of them. -/
theorem existsUnique_comp (hC : IsUnitCentral C) (V₁ V₂ V₃ : CirclePoints C) :
    ∃! f : NetHom k V₁ V₂ →ₗ[k] NetHom k V₂ V₃ →ₗ[k] NetHom k V₁ V₃,
      ∀ (G₁ : Net V₁ V₂) (G₂ : Net V₂ V₃) (G : Net V₁ V₃), IsStack G₁ G₂ G →
        f (NetHom.mk k G₁) (NetHom.mk k G₂) = NetHom.mk k G := by
  let e : NetHom k V₁ V₃ ≃ₗ[k] _ := .ofBijective _ (toTube_bijective k hC)
  refine ⟨((TensorCat.Tube.comp k _ _ _).compl₁₂ (toTube k hC) (toTube k hC)).compr₂ e.symm,
    fun G₁ G₂ G h => ?_, fun f hf => NetHom.ext k fun G₁ => NetHom.ext k fun G₂ => ?_⟩
  · exact e.injective ((e.apply_symm_apply _).trans (h.toTube_eq k hC).symm)
  · obtain ⟨G, hG⟩ := exists_isStack G₁ G₂
    rw [hf G₁ G₂ G hG]
    exact e.injective ((hG.toTube_eq k hC).trans (e.apply_symm_apply _).symm)

/-- The composition of nets: stacking. -/
noncomputable def NetHom.comp (hC : IsUnitCentral C) (V₁ V₂ V₃ : CirclePoints C) :
    NetHom k V₁ V₂ →ₗ[k] NetHom k V₂ V₃ →ₗ[k] NetHom k V₁ V₃ :=
  (existsUnique_comp k hC V₁ V₂ V₃).choose

/-- A stack is the composite. -/
theorem NetHom.comp_mk (hC : IsUnitCentral C) {G₁ : Net V₁ V₂} {G₂ : Net V₂ V₃} {G : Net V₁ V₃}
    (h : IsStack G₁ G₂ G) :
    comp k hC V₁ V₂ V₃ (mk k G₁) (mk k G₂) = mk k G :=
  (existsUnique_comp k hC V₁ V₂ V₃).choose_spec.1 G₁ G₂ G h

/-- The map to the tube category carries composites to composites. -/
theorem toTube_comp (hC : IsUnitCentral C) (f : NetHom k V₁ V₂) (g : NetHom k V₂ V₃) :
    toTube k hC (NetHom.comp k hC V₁ V₂ V₃ f g) =
      TensorCat.Tube.comp k _ _ _ (toTube k hC f) (toTube k hC g) := by
  have key : (NetHom.comp k hC V₁ V₂ V₃).compr₂ (toTube k hC) =
      (TensorCat.Tube.comp k _ _ _).compl₁₂ (toTube k hC) (toTube k hC) :=
    NetHom.ext k fun G₁ => NetHom.ext k fun G₂ => by
      obtain ⟨G, hG⟩ := exists_isStack G₁ G₂
      exact (congrArg (toTube k hC) (NetHom.comp_mk k hC hG)).trans (hG.toTube_eq k hC)
  exact LinearMap.congr_fun₂ key f g

/-- **The category of string nets on the annulus**: its objects are the families of coloured points
of the circle off its base point, its morphisms the combinations of nets modulo the null
combinations of discs, and the composite is the stack. -/
noncomputable def netCat (hC : IsUnitCentral C) : Cat.{max w v u, u} :=
  @Cat.of (CirclePoints C)
    { Hom := NetHom k
      id := fun V => NetHom.mk k (exists_straight V).choose
      comp := fun f g => NetHom.comp k hC _ _ _ f g
      id_comp := fun f => (toTube_bijective k hC).1 (by
        rw [toTube_comp, toTube_of_isStraight k hC _ (exists_straight _).choose_spec,
          TensorCat.Tube.id_comp])
      comp_id := fun f => (toTube_bijective k hC).1 (by
        rw [toTube_comp, toTube_of_isStraight k hC _ (exists_straight _).choose_spec,
          TensorCat.Tube.comp_id])
      assoc := fun f g h => (toTube_bijective k hC).1 (by
        rw [toTube_comp, toTube_comp, toTube_comp, toTube_comp, TensorCat.Tube.assoc]) }

/-- Nets can be added, and stacking is additive. -/
noncomputable instance (hC : IsUnitCentral C) : Preadditive (netCat k hC) where
  homGroup V W := inferInstanceAs (AddCommGroup (NetHom k (C := C) V W))
  add_comp _ _ _ := LinearMap.map_add₂ (NetHom.comp k hC _ _ _)
  comp_add _ _ _ f := map_add (NetHom.comp k hC _ _ _ f)

/-- Nets have multiples, and stacking is linear. -/
noncomputable instance (hC : IsUnitCentral C) : Linear k (netCat k hC) where
  homModule V W := inferInstanceAs (Module k (NetHom k (C := C) V W))
  smul_comp _ _ _ := LinearMap.map_smul₂ (NetHom.comp k hC _ _ _)
  comp_smul _ _ _ f := map_smul (NetHom.comp k hC _ _ _ f)

omit [Preadditive C] [PivotalCategoryB C] in
/-- The object of the strands at the boundary points. -/
theorem lineObj_downLine (V : CirclePoints C) :
    lineObj (downLine V.points) = listObj (fun X => X) V.colours := by
  rw [← lineObj_map_true, CirclePoints.colours, List.map_map]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The identity between equal objects. -/
theorem homCast_id {X Y : C} (e : X = Y) :
    homCast k e e (TensorCat.Tube.id k X) = TensorCat.Tube.id k Y := by
  subst e
  rfl

/-- Cutting nets along a radius, as a functor from the nets on the annulus to the cut nets. -/
noncomputable def cutFunctor (hC : IsUnitCentral C) : netCat k hC ⥤ TensorCat.CutNetCat k C where
  obj V := TensorCat.CutNetCat.obj k (CirclePoints.colours V)
  map {V W} f := homCast k (lineObj_downLine V) (lineObj_downLine W) (toTube k hC f)
  map_id V := (congrArg _ (toTube_of_isStraight k hC _ (exists_straight V).choose_spec)).trans
    (homCast_id k _)
  map_comp f g := (congrArg _ (toTube_comp k hC f g)).trans (homCast_comp k _ _ _ _ _)

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- **Every list of colours** is that of coloured points of the circle. -/
theorem exists_colours (L : List C) : ∃ V : CirclePoints C, V.colours = L := by
  have key : ∀ (L : List C) (a : ℝ), a < 1 → ∃ P : List (ℝ × C), P.map Prod.snd = L ∧
      P.Pairwise (fun x y => x.1 < y.1) ∧ ∀ x ∈ P, x.1 ∈ Ioo a 1 := by
    intro L
    induction L with
    | nil => exact fun a _ => ⟨[], rfl, .nil, by simp⟩
    | cons X L ih =>
      intro a ha
      obtain ⟨b, hab, hb⟩ := exists_between ha
      obtain ⟨P, rfl, hP, hb'⟩ := ih b hb
      exact ⟨(b, X) :: P, rfl, List.pairwise_cons.2 ⟨fun x hx => (hb' x hx).1, hP⟩,
        List.forall_mem_cons.2 ⟨⟨hab, hb⟩, fun x hx => ⟨hab.trans (hb' x hx).1, (hb' x hx).2⟩⟩⟩
  obtain ⟨P, h, hP, hm⟩ := key L 0 one_pos
  exact ⟨⟨P, hP, hm⟩, h⟩

/-- **Cutting along a radius**: a net that crosses a radius before all boundary points in one
strand coloured `X` goes to the class of the morphism `X ⊗ V ⟶ W ⊗ X` which is its value in the rest
of the annulus. -/
theorem cutFunctor_map_mk (hC : IsUnitCentral C) {a b : ℝ} {X : C}
    {c : 𝟙_ C ⟶ lineObj (downLine W.points ++ ([(X, true)] ++
      (oppositeLine (downLine V.points) ++ [(X, false)])))} {N : Net V W} (hab : a < b)
    (hb : b < a + 1) (hVW : IsBase V W b) (H : IsCut N a b X c) :
    (cutFunctor k hC).map (X := V) (Y := W) (NetHom.mk k N) =
      TensorCat.Tube.mk k X (X ◁ eqToHom (lineObj_downLine V).symm ≫ cutHom k X X V W c ≫
        eqToHom (lineObj_downLine W) ▷ X) :=
  (congrArg _ (H.toTube_eq k hC hab hb hVW)).trans (homCast_mk k _ _ _)

instance (hC : IsUnitCentral C) : (cutFunctor k hC).Additive where
  map_add {V W f g} := (congrArg (homCast k _ _) (map_add (toTube k hC) f g)).trans
    (map_add (homCast k (lineObj_downLine V) (lineObj_downLine W)) _ _)

instance (hC : IsUnitCentral C) : (cutFunctor k hC).Linear k where
  map_smul {V W} f x := (congrArg (homCast k _ _) (map_smul (toTube k hC) x f)).trans
    (map_smul (homCast k (lineObj_downLine V) (lineObj_downLine W)) _ _)

/-- **The string nets on the annulus are the cut nets**: cutting along a radius is an
equivalence. -/
theorem isEquivalence_cutFunctor (hC : IsUnitCentral C) : (cutFunctor k hC).IsEquivalence where
  faithful := ⟨fun {V W} f g h => (toTube_bijective k hC).1 ((homCast k _ _).injective h)⟩
  full := ⟨fun {V W} f => by
    obtain ⟨f, rfl⟩ := (homCast k (lineObj_downLine V) (lineObj_downLine W)).surjective f
    obtain ⟨f, rfl⟩ := (toTube_bijective k hC).2 f
    exact ⟨f, rfl⟩⟩
  essSurj := ⟨fun L => by
    obtain ⟨V, rfl⟩ := exists_colours L
    exact ⟨V, ⟨Iso.refl _⟩⟩⟩

end Pivotal

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [TensorCat.IsFusion k C]

/-- **The tube category is the category of string nets on the annulus** of a spherical fusion
category: the equivalence sends coloured points of the circle to the list of their colours. -/
theorem exists_equivalence_tubeCat : ∃ (hC : IsUnitCentral C)
    (e : netCat k hC ≌ TensorCat.TubeCat k C), e.functor.Additive ∧ e.functor.Linear k ∧
      ∀ V : CirclePoints C, e.functor.obj V = TensorCat.TubeCat.obj k V.colours := by
  have hC :=
    isUnitCentral_of_surjective k (TensorCat.IsFusion.unit_end (k := k) (C := C)).surjective
  have := isEquivalence_cutFunctor k hC
  exact ⟨hC, (cutFunctor k hC).asEquivalence, inferInstanceAs (cutFunctor k hC).Additive,
    inferInstanceAs ((cutFunctor k hC).Linear k), fun _ => rfl⟩

end Fusion

end FurtherTheorems.AnnularNets
