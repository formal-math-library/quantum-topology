/-
The fibres of a relative nerve and the functors between them.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibration
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Fibres of relative nerves

Let `p` be the projection of the nerve of `I` relative to a diagram `F`, followed by an
isomorphism `e : N(I) ⟶ S`.  The fibre of `p` over the image of an object `X` is `F X`, and the
functor associated to the image of a morphism `f` is `F f` when the values are quasicategories.

## Main results

* `InfinityCat.Monadicity.isCoCartesianFibration_proj_comp`
* `InfinityCat.Monadicity.fibreValueIso`
* `InfinityCat.Monadicity.isAssociatedFunctor_fibreTransport`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {S : SSet.{u}}

/-- A coCartesian edge stays one when an isomorphism follows the map. -/
theorem isCoCartesianEdge_comp_iso {M B : SSet.{u}} {p : M ⟶ B} (e : B ⟶ S) [IsIso e]
    {a : M _⦋1⦌} (ha : IsCoCartesianEdge p a) : IsCoCartesianEdge (p ≫ e) a := by
  intro n σ τ w hσ
  obtain ⟨L, h₁, h₂⟩ := ha n σ (τ ≫ inv e) (by
    rw [← cancel_mono e]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact w) hσ
  exact ⟨L, h₁, by rw [← Category.assoc, h₂, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- The vertex of the nerve at an object. -/
abbrev objVertex (X : I) : (nerve I) _⦋0⦌ :=
  ComposableArrows.mk₀ X

variable (F) in
/-- The tautological family over the constant map at an object. -/
def constFamily (X : I) : Family (SSet.const (objVertex X) : F.obj X ⟶ nerve I) F where
  val _ a := a
  compat {k l} ψ a := by
    change (F.map (𝟙 X ≫ 𝟙 X)).app (op l) ((F.obj X).map ψ.op a) = (F.obj X).map ψ.op a
    rw [Category.comp_id, F.map_id]
    rfl

variable (F) in
/-- The inclusion of a value into the relative nerve, over the object. -/
def valueIncl (X : I) : F.obj X ⟶ relativeNerve F :=
  (constFamily F X).toHom

/-- A value lies over its object. -/
theorem valueIncl_proj (X : I) :
    valueIncl F X ≫ Export.relativeNerve.proj F = SSet.const (objVertex X) :=
  rfl

variable (F) (e : nerve I ⟶ S) [IsIso e] (X : I)

/-- The fibre over the image of an object lies over the object. -/
theorem fibre_ι_proj :
    (fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex X))).ι ≫
        Export.relativeNerve.proj F = SSet.const (objVertex X) := by
  rw [← cancel_mono e, Category.assoc, fibre_ι_comp, const_comp]

/-- A value as a map into the fibre over its object. -/
def valueToFibre :
    F.obj X ⟶ (fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex X)) : SSet.{u}) :=
  Subcomplex.lift (valueIncl F X) (range_le_fibre _ _ _ (by
    rw [← Category.assoc, valueIncl_proj, const_comp]))

/-- The fibre over an object as a map into the value. -/
def fibreToValue :
    (fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex X)) : SSet.{u}) ⟶ F.obj X where
  app k := ↾fun a => (Family.ofHom _ (fibre_ι_proj F e X)).val k.unop a
  naturality k l f := ConcreteCategory.hom_ext _ _ fun a => by
    refine Eq.trans ?_ ((Family.ofHom _ (fibre_ι_proj F e X)).compat f.unop a)
    change _ = (F.map (𝟙 X ≫ 𝟙 X)).app l _
    rw [Category.comp_id, F.map_id]
    rfl

/-- The fibre over the image of an object is the value there. -/
def fibreValueIso :
    F.obj X ≅ (fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex X)) : SSet.{u}) where
  hom := valueToFibre F e X
  inv := fibreToValue F e X
  hom_inv_id := by
    ext k a
    change (Family.ofHom _ (fibre_ι_proj F e X)).val k.unop ((valueToFibre F e X).app k a) = a
    refine ((Family.ofHom_comp _ (fibre_ι_proj F e X) (valueToFibre F e X) k.unop a).symm.trans ?_)
    exact congrArg (fun φ : Family _ F => φ.val k.unop a) (constFamily F X).ofHom_toHom
  inv_hom_id := by
    rw [← cancel_mono (fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex X))).ι,
      Category.assoc, Category.id_comp, valueToFibre, Subcomplex.lift_ι]
    refine hom_ext (b := SSet.const (objVertex X))
      ((Category.assoc _ _ _).trans ((congrArg (fibreToValue F e X ≫ ·) (valueIncl_proj X)).trans
        (comp_const _ _))) (fibre_ι_proj F e X) fun k a => ?_
    refine (Family.ofHom_comp _ (valueIncl_proj X) (fibreToValue F e X) k a).trans ?_
    exact congrArg (fun φ : Family _ F => φ.val k ((fibreToValue F e X).app (op k) a))
      (constFamily F X).ofHom_toHom

variable {F} {e} {X} {Y : I} (f : X ⟶ Y)

/-- The edge of the nerve of a morphism. -/
abbrev homEdge : (nerve I) _⦋1⦌ :=
  ComposableArrows.mk₁ f

/-- Identities compose away on the right. -/
theorem comp_id_id {X Y : I} (g : X ⟶ Y) : g ≫ 𝟙 Y ≫ 𝟙 Y = g := by
  rw [Category.comp_id, Category.comp_id]

/-- The arrows of a chain compose. -/
theorem map_id_map {n : ℕ} (c : ComposableArrows I n) {i j l : Fin (n + 1)} (u : i ≤ j)
    (v : j ≤ l) :
    c.map (homOfLE u) ≫ 𝟙 _ ≫ c.map (homOfLE v) = c.map (homOfLE (u.trans v)) := by
  rw [Category.id_comp, ← Functor.map_comp]
  rfl

variable (F) in
/-- The family pushing a value forward along a morphism, over the edge of the morphism. -/
def pushFamily : Family (snd (F.obj X) Δ[1] ≫ yonedaEquiv.symm (homEdge f)) F where
  val k a := (F.map ((homEdge f).map
    (homOfLE (Fin.zero_le ((stdSimplex.objEquiv a.2).toOrderHom (Fin.last k.len)))))).app (op k) a.1
  compat {k l} ψ a := by
    refine (map_map_apply F _ _ _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map _) ψ.op a.1)
    refine congrArg (fun g => (F.map g).app (op l) ((F.obj X).map ψ.op a.1)) ?_
    exact map_id_map (homEdge f) (Fin.zero_le _)
      ((stdSimplex.objEquiv a.2).toOrderHom.monotone (Fin.le_last _))

variable (F) in
/-- Pushing a value forward along a morphism, as a map into the relative nerve. -/
def pushHom : F.obj X ⊗ Δ[1] ⟶ relativeNerve F :=
  (pushFamily F f).toHom

/-- Pushing forward lies over the edge. -/
theorem pushHom_proj :
    pushHom F f ≫ Export.relativeNerve.proj F = snd _ _ ≫ yonedaEquiv.symm (homEdge f) :=
  rfl

/-- Pushing forward starts at the value. -/
theorem ι₀_pushHom : ι₀ ≫ pushHom F f = valueIncl F X := by
  ext k a
  refine simplex_ext ?_ fun m θ => ?_
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j g => by
      exact ((homEdge f).map_id 0).trans (comp_id_id (𝟙 X)).symm
  · refine (map_map_apply F _ _ _).trans ?_
    refine (map_map_apply F _ _ _).trans ?_
    refine congrArg (fun g => (F.map g).app (op m) ((F.obj X).map θ.op a)) ?_
    exact (comp_id_id _).trans ((homEdge f).map_id 0)

/-- Pushing forward ends at the image under the morphism. -/
theorem ι₁_pushHom : ι₁ ≫ pushHom F f = F.map f ≫ valueIncl F Y := by
  ext k a
  refine simplex_ext ?_ fun m θ => ?_
  · exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j g => by
      exact ((homEdge f).map_id 1).trans (comp_id_id (𝟙 Y)).symm
  · refine (map_map_apply F _ _ _).trans ?_
    refine (map_map_apply F _ _ _).trans ?_
    refine Eq.trans ?_ ((map_eqToHom_heq F rfl _).eq.symm)
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map f) θ.op a)
    refine congrArg (fun g => (F.map g).app (op m) ((F.obj X).map θ.op a)) ?_
    exact comp_id_id f

variable (F) (e) in
/-- The functor between fibres given by the value of the diagram at a morphism. -/
def fibreTransport :
    (fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex X)) : SSet.{u}) ⟶
      fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex Y)) :=
  (fibreValueIso F e X).inv ≫ F.map f ≫ (fibreValueIso F e Y).hom

/-- The last values of the components of pushing forward are degenerate. -/
theorem lastValue_pushHom (x : (F.obj X) _⦋0⦌) :
    lastValue (show RelativeNerveSimplex F ⦋1⦌ from
      yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ pushHom F f)) rfl =
      (F.obj Y).σ 0 ((F.map f).app _ x) := by
  refine Eq.symm ?_
  refine Eq.trans ?_ (map_map_apply F _ _ _).symm
  refine Eq.trans ?_ (map_map_apply F _ _ _).symm
  change (F.obj Y).σ 0 ((F.map f).app _ x) = _
  rw [← SSet.σ_naturality_apply]
  have key : ∀ (g : X ⟶ Y) (z : (F.obj X) _⦋1⦌), g = f → z = (F.obj X).σ 0 x →
      (F.map f).app (op ⦋1⦌) ((F.obj X).σ 0 x) = (F.map g).app (op ⦋1⦌) z := by
    rintro g z rfl rfl
    rfl
  refine key _ _ ?_ ?_
  · exact comp_id_id f
  · refine (congrArg Prod.fst ((F.obj X ⊗ Δ[1]).map_id_apply (op ⦋1⦌) _)).trans ?_
    exact congrArg (fun q : ⦋1⦌ ⟶ ⦋0⦌ => (F.obj X).map q.op x)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))

/-- The components of pushing forward are coCartesian. -/
theorem isCoCartesianEdge_pushHom (hF : ∀ i, Quasicategory (F.obj i)) (x : (F.obj X) _⦋0⦌) :
    IsCoCartesianEdge (Export.relativeNerve.proj F)
      (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ pushHom F f)) :=
  isCoCartesianEdge_proj hF _ (SSet.JoyalHorn.nonempty_invStruct_of_edge_eq
    (e := (Edge.id ((F.map f).app _ x))) (lastValue_pushHom f x).symm ⟨.invStructId _⟩)

/-- The functor associated to the image of a morphism is the value of the diagram there. -/
theorem isAssociatedFunctor_fibreTransport (hF : ∀ i, Quasicategory (F.obj i))
    (E : SSet.Edge (e.app _ (objVertex X)) (e.app _ (objVertex Y)))
    (hE : E.edge = e.app _ (homEdge f)) :
    IsAssociatedFunctor (Export.relativeNerve.proj F ≫ e) E (fibreTransport F e f) := by
  refine ⟨(fibreValueIso F e X).inv ▷ Δ[1] ≫ pushHom F f, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (pushHom F f), pushHom_proj, Category.assoc,
      whiskerRight_snd_assoc, hE, ← yonedaEquiv_symm_comp]
  · refine isCoCartesianEdge_comp_iso e ?_
    convert isCoCartesianEdge_pushHom f hF ((fibreValueIso F e X).inv.app _ x) using 2
    rw [lift_whiskerRight_assoc, const_comp]
  · rw [ι₀_comp_assoc, ι₀_pushHom]
    exact (Iso.inv_comp_eq _).2 (show valueIncl F X = valueToFibre F e X ≫ _ from rfl)
  · rw [ι₁_comp_assoc, ι₁_pushHom, fibreTransport, Category.assoc, Category.assoc]
    exact congrArg (fun g => (fibreValueIso F e X).inv ≫ F.map f ≫ g) (show valueIncl F Y = valueToFibre F e Y ≫ _ from rfl)

/-- The projection of the relative nerve of a diagram of quasicategories, followed by an
isomorphism, is a coCartesian fibration: pushed edges are coCartesian lifts. -/
theorem isCoCartesianFibration_proj_comp (hF : ∀ i, Quasicategory (F.obj i)) (e : nerve I ⟶ S)
    [IsIso e] : IsCoCartesianFibration (Export.relativeNerve.proj F ≫ e) := by
  refine ⟨⟨innerFibrations.comp_mem _ _ (innerFibration_proj F hF).mem
    (innerFibration_of_isIso e).mem⟩, fun x g hg => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, e.app _ c = g :=
    ⟨(inv e).app _ g, congr($(NatTrans.congr_app (IsIso.inv_hom_id e) _) g)⟩
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : I) (f : X ⟶ Y), c = homEdge f :=
    ⟨_, _, (show ComposableArrows I 1 from c).hom,
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  have hx : x ∈ (fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex X))).obj (op ⦋0⦌) := by
    refine (vertex_mem_fibre_iff _ _ _).2 (hg.symm.trans ?_)
    rw [← δ_naturality_apply]
    exact congrArg (e.app _) (ComposableArrows.ext₀ rfl)
  let z := (fibreValueIso F e X).inv.app _ ⟨x, hx⟩
  have hz : (valueIncl F X).app _ z = x :=
    congrArg Subtype.val (congr($(NatTrans.congr_app (fibreValueIso F e X).inv_hom_id _)
      (⟨x, hx⟩ : (fibre (Export.relativeNerve.proj F ≫ e) (e.app _ (objVertex X)) : SSet.{u})
        _⦋0⦌)))
  refine ⟨yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ pushHom F f), ?_, ?_,
    isCoCartesianEdge_comp_iso e (isCoCartesianEdge_pushHom f hF z)⟩
  · refine (δ_one_component _ _).trans ?_
    rw [ι₀_pushHom]
    exact hz
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, ← Category.assoc (pushHom F f), pushHom_proj,
      Category.assoc, lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]

end

end InfinityCat.Monadicity
