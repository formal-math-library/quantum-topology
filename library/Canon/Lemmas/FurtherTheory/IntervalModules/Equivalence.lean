import Canon.Lemmas.FurtherTheory.IntervalModules.Placement
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SingularContraction

/-!
# Little intervals and associative algebras

The spaces of rectilinear morphisms of unions of intervals with a given operation are
contractible, and every family of algebra colours is isomorphic to the colours of a family of
unions of intervals.  So the families of unions of intervals are equivalent, as an ∞-category, to
the families of algebra colours (Lurie, *Higher algebra*, Example 5.1.0.7).

## Main results

* `FurtherTheory.LittleIntervals.weakEquivalence_intervalModulesFunctor`.
* `FurtherTheory.LittleIntervals.exists_isEquivalence_intervalModules`.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat Topology ChainFactorization Opposite
open Simplicial SSet SimplicialCategory FieldTheoryResults.DefectTriple
open scoped unitInterval

noncomputable section

namespace FurtherTheory

namespace LittleIntervals

/-! ### Spheres of positive dimension -/

/-- A locally constant function has one value on a sphere of positive dimension. -/
theorem apply_boundary_eq {X : TopCat.{0}} {D : Type*} {f : X → D} (hf : IsLocallyConstant f)
    {n : ℕ} (β : (∂Δ[n + 2] : SSet.{0}) ⟶ TopCat.toSSet.obj X) (d : SimplexCategoryᵒᵖ)
    (a : (∂Δ[n + 2] : SSet.{0}).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    f (TopCat.toSSetObjEquiv X d (β.app d a) t) =
      f (TopCat.toSSetObj₀Equiv (β.app (op ⦋0⦌) (boundaryVertex (n + 1) 0))) := by
  have hpath : ∀ (d : SimplexCategoryᵒᵖ) (a : (∂Δ[n + 2] : SSet.{0}).obj d) t t',
      f (TopCat.toSSetObjEquiv X d (β.app d a) t) =
        f (TopCat.toSSetObjEquiv X d (β.app d a) t') := by
    intro d a t t'
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
    exact (hf.comp_continuous (TopCat.toSSetObjEquiv X d (β.app d a)).continuous
      ).apply_eq_of_preconnectedSpace t t'
  have hface : ∀ (d d' : SimplexCategoryᵒᵖ) (g : d ⟶ d') (a : (∂Δ[n + 2] : SSet.{0}).obj d) t,
      TopCat.toSSetObjEquiv X d' (β.app d' ((∂Δ[n + 2] : SSet.{0}).map g a)) t =
        TopCat.toSSetObjEquiv X d (β.app d a) (stdSimplex.map g.unop t) := by
    intro d d' g a t
    rw [NatTrans.naturality_apply β g a]
    rfl
  have hvert : ∀ (v : (∂Δ[n + 2] : SSet.{0}) _⦋0⦌) s,
      TopCat.toSSetObjEquiv X (op ⦋0⦌) (β.app _ v) s = TopCat.toSSetObj₀Equiv (β.app _ v) :=
    fun v s => congrArg (TopCat.toSSetObjEquiv X (op ⦋0⦌) (β.app _ v)) (Subsingleton.elim _ _)
  obtain ⟨i, hi⟩ : ∃ i, boundaryVertex (n + 1) i =
      (∂Δ[n + 2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op a :=
    ⟨stdSimplex.obj₀Equiv ((∂Δ[n + 2] : SSet.{0}).map
      (SimplexCategory.const ⦋0⦌ d.unop 0).op a).1, Subtype.ext (Equiv.symm_apply_apply _ _)⟩
  have h₁ := hface d (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ d.unop 0).op a (stdSimplex.vertex 0)
  rw [← hi, hvert] at h₁
  let e : (∂Δ[n + 2] : SSet.{0}) _⦋1⦌ :=
    ⟨stdSimplex.edge (n + 2) 0 i (Fin.zero_le _), by simp [boundary_obj_eq_univ]⟩
  have he : ∀ j : Fin 2, (∂Δ[n + 2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e =
      boundaryVertex (n + 1) (![0, i] j) := fun j => by
    refine Subtype.ext (stdSimplex.obj₀Equiv.injective ?_)
    fin_cases j <;> rfl
  have h₂ := fun j : Fin 2 => hface (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e
    (stdSimplex.vertex 0)
  simp only [he, hvert] at h₂
  refine (hpath d a t _).trans ((congrArg f h₁).symm.trans ?_)
  exact (congrArg f (h₂ 1)).trans ((hpath _ e _ _).trans (congrArg f (h₂ 0)).symm)

/-! ### Relabelling algebra colours -/

/-- A bijection of the points of two families of algebra colours over a map of the members. -/
def relabel {X Y : ModuleFamily.{w}} (hX : X.points.2 = ∅) (hY : Y.points.2 = ∅)
    (α : Fin X.card → Fin Y.card) (e : Fin X.points.1 ≃ Fin Y.points.1)
    (h : ∀ a, Y.index (e a) = α (X.index a)) : X ⟶ Y :=
  ⟨(⟨(fun a => some (e a), fun b => [e.symm b]), fun _ => List.nodup_singleton _, fun a b => by
      rw [List.mem_singleton, Option.some_inj, Equiv.eq_symm_apply], fun a ha => by
      rw [hX] at ha
      exact ha.elim, fun b hb => by
      rw [hY] at hb
      exact hb.elim⟩, fun i => some (α i)), fun a => congrArg some (h a).symm⟩

/-- Families of algebra colours with as many colours in each member are isomorphic. -/
theorem nonempty_iso {X Y : ModuleFamily.{w}} (hX : X.points.2 = ∅) (hY : Y.points.2 = ∅)
    (α : Fin X.card ≃ Fin Y.card) (e : Fin X.points.1 ≃ Fin Y.points.1)
    (h : ∀ a, Y.index (e a) = α (X.index a)) : Nonempty (X ≅ Y) :=
  ⟨{ hom := relabel hX hY α e h
     inv := relabel hY hX α.symm e.symm fun b => by
      rw [Equiv.eq_symm_apply, ← h, Equiv.apply_symm_apply]
     hom_inv_id := ModuleFamily.hom_ext (funext fun a => congrArg some (e.symm_apply_apply a))
      (funext fun a => congrArg (fun x => [x]) (e.symm_apply_apply a))
      (funext fun i => congrArg some (α.symm_apply_apply i))
     inv_hom_id := ModuleFamily.hom_ext (funext fun a => congrArg some (e.apply_symm_apply a))
      (funext fun a => congrArg (fun x => [x]) (e.apply_symm_apply a))
      (funext fun i => congrArg some (α.apply_symm_apply i)) }⟩

/-! ### The equivalence -/

/-- The families of algebra colours. -/
abbrev AlgebraFamilies : Type w :=
  ObjectProperty.FullSubcategory fun X : ModuleFamily.{w} => X.points.2 = ∅

/-- The comparison of morphisms with operations, with values in the families of algebra
colours. -/
def toAlgebraFamilies : RectFam.{w} 1 ⥤ AlgebraFamilies.{w} :=
  ObjectProperty.lift _ intervalModulesFunctor.1 fun _ => rfl

/-- It is constant on edges. -/
theorem isConstantOnEdges_toAlgebraFamilies :
    CoherentNerve.IsConstantOnEdges toAlgebraFamilies.{w} := fun _ _ e =>
  ObjectProperty.hom_ext _ (isConstantOnEdges_intervalModulesFunctor e)

/-- Every family of algebra colours is isomorphic to that of a family of unions of intervals. -/
instance essSurj_toAlgebraFamilies : toAlgebraFamilies.{w}.EssSurj where
  mem_essImage Y := by
    let c : Fin Y.obj.card → ℕ := fun i => Nat.card {a // Y.obj.index a = i}
    let e : Fin (∑ i, c i) ≃ Fin Y.obj.points.1 := (finSigmaFinEquiv (n := c)).symm.trans
      ((Equiv.sigmaCongrRight fun i => (Finite.equivFin {a // Y.obj.index a = i}).symm).trans
        (Equiv.sigmaFiberEquiv Y.obj.index))
    obtain ⟨f⟩ := nonempty_iso (X := modulesOf (RectFam.cubes.{w} (n := 1) c)) rfl Y.property
      (Equiv.refl _) e fun a =>
        ((Finite.equivFin {a // Y.obj.index a = _}).symm (finSigmaFinEquiv.symm a).2).2
    exact ⟨RectFam.cubes c, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso f⟩⟩

/-- **The comparison is a weak equivalence of topological categories** onto the families of algebra
colours: the rectilinear morphisms with a given operation form a contractible space, and the
families isomorphic to the colours of a union of intervals are those of algebra colours. -/
theorem weakEquivalence_intervalModulesFunctor :
    (∀ (A B : RectFam.{w} 1) (φ : intervalModulesFunctor.1.obj A ⟶ intervalModulesFunctor.1.obj B),
      ContractibleSpace {F : A ⟶ B // intervalModulesFunctor.1.map F = φ}) ∧
    ∀ Y : ModuleFamily.{w},
      (∃ A, Nonempty (intervalModulesFunctor.1.obj A ≅ Y)) ↔ Y.points.2 = ∅ := by
  refine ⟨fun _ _ => contractibleSpace_operation, fun Y => ⟨fun ⟨A, ⟨e⟩⟩ => ?_, fun h => ?_⟩⟩
  · refine Set.eq_empty_iff_forall_notMem.2 fun j hj => ?_
    obtain ⟨_, _, _, h, _⟩ := e.hom.1.1.exists_fibre_eq hj
    exact h
  · exact ⟨_, ⟨(ObjectProperty.ι _).mapIso (toAlgebraFamilies.{w}.objObjPreimageIso ⟨Y, h⟩)⟩⟩

/-- **Little intervals are associative algebras**: the map of the families of unions of intervals
to the families of colours of left modules is an equivalence onto the part of the families of
algebra colours. -/
theorem exists_isEquivalence_intervalModules :
    ∃ π : (cubeFamilies.{w} 1 : SSet.{w}) ⟶ nerve AlgebraFamilies.{w},
      π ≫ nerveMap (ObjectProperty.ι _) = intervalModules ∧ IsEquivalence π := by
  have : ∀ X Y : RectFam.{w} 1, KanComplex (sHom X Y) := fun X Y =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))
  let H : SimplicialNerve (RectFam.{w} 1) ⟶ nerve AlgebraFamilies.{w} :=
    { app := fun Δ => ↾fun S =>
        CoherentNerve.toNerveApp isConstantOnEdges_toAlgebraFamilies Δ.unop.len S
      naturality := fun Δ Δ' g => by
        ext S
        exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_toAlgebraFamilies g.unop S }
  have hH : IsEquivalence H := by
    refine CoherentNerve.isEquivalence_of_toNerveApp isConstantOnEdges_toAlgebraFamilies
      (fun X Y φ => ?_) (fun X Y F G h => ?_) (fun X Y n β => ?_) fun _ _ => rfl
    · have := contractibleSpace_operation φ.hom
      obtain ⟨F, hF⟩ := (inferInstance : Nonempty {F : X ⟶ Y // operation F = φ.hom})
      exact ⟨F, ObjectProperty.hom_ext _ hF⟩
    · replace h : operation F = operation G := congrArg (fun φ => φ.hom) h
      have := contractibleSpace_operation (operation F)
      obtain ⟨γ⟩ := PathConnectedSpace.joined
        (⟨F, rfl⟩ : {F' : X ⟶ Y // operation F' = operation F}) ⟨G, h.symm⟩
      rw [RectFam.homEquiv'_eq, RectFam.homEquiv'_eq]
      exact (exists_edge_toSSet_iff_joined (TopCat.of (X ⟶ Y)) F G).2
        ⟨γ.map continuous_subtype_val⟩
    · let F₀ : X ⟶ Y := TopCat.toSSetObj₀Equiv (β.app (op ⦋0⦌) (boundaryVertex (n + 1) 0))
      have := contractibleSpace_operation (operation F₀)
      obtain ⟨x₀, ⟨K⟩⟩ := (contractible_iff_id_nullhomotopic
        {F : X ⟶ Y // operation F = operation F₀}).1 inferInstance
      refine exists_extension_of_contraction (X := TopCat.of (X ⟶ Y))
        {F | operation F = operation F₀} x₀.1 ⟨fun q => (K (q.2, q.1)).1,
          continuous_subtype_val.comp (K.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
        (fun F => congrArg Subtype.val (K.map_zero_left F))
        (fun F => congrArg Subtype.val (K.map_one_left F)) ∂Δ[n + 2].ι β fun d a t => ?_
      exact apply_boundary_eq (X := TopCat.of (X ⟶ Y)) (f := fun F : X ⟶ Y => operation F)
        (intervalModulesFunctor.2 X Y) β d a t
  refine ⟨RectFam.nerveIso.inv ≫ H, ?_, ?_⟩
  · rw [intervalModules, Category.assoc]
    rfl
  · have := hH.1
    have := (isEquivalence_of_isIso (RectFam.nerveIso.{w} (n := 1)).hom).2.1
    exact (isEquivalence_of_isIso RectFam.nerveIso.inv).comp hH

end LittleIntervals

end FurtherTheory
