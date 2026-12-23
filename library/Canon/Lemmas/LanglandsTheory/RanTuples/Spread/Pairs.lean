import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections

/-!
# Tuples with a further point over the operations

A tuple over an operation with a further point of `X_dR` over the same animated algebra is a point
of the elements of the pairs; the incidences are those chains of pairs each of whose vertices has
its point in the graphs of its tuple.  So a map to the incidences is a map to the tuples and one
to `X_dR` that are incident at each vertex.

## Main results

* `LanglandsTheory.RanTuples.isIso_pairToProduct`: pairs are tuples with a point.
* `LanglandsTheory.RanTuples.exists_incidenceLift`: maps to the incidences.
* `LanglandsTheory.RanTuples.incident_of_edges`: an incidence stays one when the tuple is replaced
  by the tuple of the whole operation along the same map of algebras.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement
open scoped MonoidalCategory

noncomputable section

namespace LanglandsTheory.RanTuples

/-- A map over a base between maps with unique lifts from the first vertex that is bijective on
vertices is an isomorphism. -/
theorem isIso_of_bijective_vertices {S P Q : SSet.{u}} {p : P ⟶ S} {q : Q ⟶ S}
    (hp : IsDiscreteLeftFibration p) (hq : IsDiscreteLeftFibration q) (f : P ⟶ Q) (hf : f ≫ q = p)
    (h₀ : Function.Bijective (f.app (op ⦋0⦌))) : IsIso f := by
  have hf' : ∀ {n} (x : P.obj n), q.app n (f.app n x) = p.app n x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hf _) x
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  all_goals obtain ⟨n⟩ := n
  · intro a b h
    refine hp.simplex_ext (by rw [← hf' a, ← hf' b, h]) (h₀.1 ?_)
    rw [← vertexOf_app, ← vertexOf_app, h]
  · intro y
    obtain ⟨x₀, hx₀⟩ := h₀.2 (vertexOf y 0)
    obtain ⟨x, ⟨hx, hx'⟩, -⟩ := hp n.len (q.app _ y) x₀ (by rw [← hf', hx₀, ← vertexOf_app])
    exact ⟨x, hq.simplex_ext ((hf' x).trans hx) (by rw [vertexOf_app, hx', hx₀])⟩

/-- Simplices of a fibre product are equal if both their parts are. -/
theorem pullback_simplex_ext {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {n : SimplexCategoryᵒᵖ}
    {a b : (pullback f g).obj n} (h₁ : (pullback.fst f g).app n a = (pullback.fst f g).app n b)
    (h₂ : (pullback.snd f g).app n a = (pullback.snd f g).app n b) : a = b := by
  obtain ⟨n⟩ := n
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext (SSet.yonedaEquiv.injective ?_)
    (SSet.yonedaEquiv.injective ?_))
  all_goals
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  · exact h₁
  · exact h₂

/-- Simplices with the same image form one of the fibre product. -/
theorem exists_pullback_simplex {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)
    {n : SimplexCategoryᵒᵖ} {a : A.obj n} {b : B.obj n} (h : f.app n a = g.app n b) :
    ∃ z, (pullback.fst f g).app n z = a ∧ (pullback.snd f g).app n z = b := by
  obtain ⟨n⟩ := n
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)
    (SSet.yonedaEquiv.injective ?_)), ?_, ?_⟩
  · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, h]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tuples with a further point over the operations. -/
abbrev pairElements : Over (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) :=
  nerveElements reducedChains (operationPairFunctor X)

/-- The element of a vertex. -/
abbrev pairAt (w : (pairElements X).left _⦋0⦌) : (operationPairFunctor X).Elements :=
  ((pullback.snd reducedChains (nerveMap (CategoryOfElements.π (operationPairFunctor X)))).app
    _ w : ComposableArrows _ 0).obj 0

/-- The tuple of a pair. -/
abbrev pairTuple : (pairElements X).left ⟶ (operationTuples X).left :=
  (elementsOverMap reducedChains (operationPairTuple X)).left

/-- The further point of a pair of elements. -/
def pairPointFunctor :
    (operationPairFunctor X).Elements ⥤
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements where
  obj e := ⟨e.1.2, e.2.down.2⟩
  map f := ⟨f.1.2, congrArg (fun x => x.down.2) f.2⟩

/-- The point of `X_dR` of a pair. -/
def pairPoint : (pairElements X).left ⟶ (schemeDeRham X).points :=
  SSet.Subcomplex.lift
    (CartesianMonoidalCategory.lift (pullback.snd _ _ ≫ nerveMap (pairPointFunctor X))
      (pullback.fst _ _ ≫ CartesianMonoidalCategory.snd _ _))
    (by
      rintro d _ ⟨p, rfl⟩
      exact (congrArg (fun z : ComposableArrows (OperationWithAlgebra k) _ =>
        z ⋙ CategoryTheory.Prod.snd _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := reducedChains (k := k))
            (g := nerveMap (CategoryOfElements.π (operationPairFunctor X)))) d) p)).symm)

theorem pairPoint_proj :
    pairPoint X ≫ (schemeDeRham X).proj = pairTuple X ≫ operationTuples.toAlgebras X :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans
    ((CartesianMonoidalCategory.lift_snd _ _).trans (pullback.lift_fst_assoc _ _ _ _).symm)

theorem isDiscreteLeftFibration_schemeDeRham :
    IsDiscreteLeftFibration (schemeDeRham X).proj :=
  Prestack.isDiscreteLeftFibration_functorDeRham ((Scheme.schemePoints (CommRingCat.of k)).obj X)

theorem isDiscreteLeftFibration_pairTuple : IsDiscreteLeftFibration (pairTuple X) := by
  refine (isDiscreteLeftFibration_nerveElements reducedChains (operationTupleFunctor X)).of_comp ?_
  exact (elementsOverMap_fst reducedChains (operationPairTuple X)).symm ▸
    isDiscreteLeftFibration_nerveElements reducedChains (operationPairFunctor X)

/-- A pair as a tuple with a point. -/
def pairToProduct :
    (pairElements X).left ⟶ pullback (operationTuples.toAlgebras X) (schemeDeRham X).proj :=
  pullback.lift (pairTuple X) (pairPoint X) (pairPoint_proj X).symm

theorem pairAt_mk (σ : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋0⦌)
    (a : (operationPairFunctor X).obj (((reducedChains (k := k)).app _ σ).obj 0)) :
    pairAt X (elementsOverMk reducedChains (operationPairFunctor X) σ a) = ⟨_, a⟩ := by
  rw [pairAt, snd_elementsOverMk]
  exact liftElements_obj_zero _ _ _

/-- Pairs are tuples with a point. -/
theorem isIso_pairToProduct : IsIso (pairToProduct X) := by
  refine isIso_of_bijective_vertices (isDiscreteLeftFibration_pairTuple X)
    ((isDiscreteLeftFibration_schemeDeRham X).pullback_fst _) _ (pullback.lift_fst _ _ _) ⟨?_, ?_⟩
  · intro w w' h
    have h₁ : (pairTuple X).app _ w = (pairTuple X).app _ w' := by
      have := congrArg ((pullback.fst (operationTuples.toAlgebras X) (schemeDeRham X).proj).app _) h
      rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pairToProduct,
        pullback.lift_fst] at this
    have h₂ : (pairPoint X).app _ w = (pairPoint X).app _ w' := by
      have := congrArg ((pullback.snd (operationTuples.toAlgebras X) (schemeDeRham X).proj).app _) h
      rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pairToProduct,
        pullback.lift_snd] at this
    obtain ⟨σ, ⟨x, y⟩, rfl⟩ := exists_elementsOverMk _ w
    obtain ⟨σ', ⟨x', y'⟩, rfl⟩ := exists_elementsOverMk _ w'
    replace h₁ := (elementsOverMap_mk reducedChains (operationPairTuple X) _ _).symm.trans
      (h₁.trans (elementsOverMap_mk reducedChains (operationPairTuple X) _ _))
    obtain rfl : σ = σ' := by
      have := congrArg ((pullback.fst reducedChains _).app _) h₁
      rwa [fst_elementsOverMk, fst_elementsOverMk] at this
    obtain rfl : x = x' := congrArg ULift.down (elementsOverMk_injective _ h₁)
    have hy : (pairPointFunctor X).obj
          (pairAt X (elementsOverMk reducedChains (operationPairFunctor X) σ ⟨(x, y)⟩)) =
        (pairPointFunctor X).obj
          (pairAt X (elementsOverMk reducedChains (operationPairFunctor X) σ ⟨(x, y')⟩)) :=
      congrArg (fun z => ((Subtype.val z).1 : ComposableArrows _ 0).obj 0) h₂
    replace hy := (congrArg (pairPointFunctor X).obj (pairAt_mk X σ ⟨(x, y)⟩)).symm.trans
      (hy.trans (congrArg (pairPointFunctor X).obj (pairAt_mk X σ ⟨(x, y')⟩)))
    obtain rfl : y = y' := eq_of_heq (Sigma.mk.inj hy).2
    rfl
  · intro v
    obtain ⟨σ, ⟨x⟩, hx⟩ := exists_elementsOverMk _
      ((pullback.fst (operationTuples.toAlgebras X) (schemeDeRham X).proj).app _ v)
    let z := (pullback.snd (operationTuples.toAlgebras X) (schemeDeRham X).proj).app _ v
    have hz : (schemeDeRham X).proj.app _ z = σ.2 := by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := operationTuples.toAlgebras X) (g := (schemeDeRham X).proj)) (op ⦋0⦌)) v
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hx] at this
      exact this.symm.trans (congrArg Prod.snd (fst_elementsOverMk _ σ _))
    suffices h : ∃ y, (pairPoint X).app _
        (elementsOverMk reducedChains (operationPairFunctor X) σ ⟨(x, y)⟩) = z by
      obtain ⟨y, hy⟩ := h
      refine ⟨elementsOverMk reducedChains (operationPairFunctor X) σ ⟨(x, y)⟩,
        SSet.yonedaEquiv.symm.injective (pullback.hom_ext (SSet.yonedaEquiv.injective ?_)
        (SSet.yonedaEquiv.injective ?_))⟩
      all_goals
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, ← NatTrans.comp_app_apply, pairToProduct]
      · rw [pullback.lift_fst, hx]
        exact elementsOverMap_mk reducedChains (operationPairTuple X) σ _
      · rw [pullback.lift_snd]
        exact hy
    clear_value z
    obtain ⟨⟨c, A⟩, hc⟩ := z
    obtain rfl : A = σ.2 := hz
    have key : ∀ (e : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
        {R : CommAlgCat.{u} k}, e.1 = R → ∃ y, e = ⟨R, y⟩ := fun e R h => h ▸ ⟨e.2, rfl⟩
    obtain ⟨y, hy⟩ := key ((c : ComposableArrows _ 0).obj 0)
      (congrArg (fun C : ComposableArrows (CommAlgCat.{u} k) 0 => C.obj 0) hc)
    have hA : ∀ w : (pairElements X).left _⦋0⦌, (Subtype.val ((pairPoint X).app _ w)).2 =
        ((pullback.fst reducedChains (nerveMap (CategoryOfElements.π (operationPairFunctor X)))).app
          _ w).2 := fun _ => rfl
    refine ⟨y, Subtype.ext (Prod.ext (ComposableArrows.ext₀ ?_) ((hA _).trans (congrArg Prod.snd
      (fst_elementsOverMk reducedChains (F := operationPairFunctor X) σ ⟨(x, y)⟩))))⟩
    exact (congrArg (pairPointFunctor X).obj (pairAt_mk X σ ⟨(x, y)⟩)).trans hy.symm

/-- The incidences among the pairs. -/
def incidenceInclusion : (operationIncidence X).left ⟶ (pairElements X).left :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ nerveMap (operationIncidenceProperty X).ι)
    ((pullback.condition (f := reducedChains (k := k))
      (g := nerveMap ((operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X)))).trans
      (Category.assoc (pullback.snd _ _) (nerveMap (operationIncidenceProperty X).ι)
        (nerveMap (CategoryOfElements.π (operationPairFunctor X)))).symm)

theorem incidenceInclusion_fst :
    incidenceInclusion X ≫ pullback.fst reducedChains
      (nerveMap (CategoryOfElements.π (operationPairFunctor X))) = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem incidenceInclusion_snd :
    incidenceInclusion X ≫ pullback.snd reducedChains
      (nerveMap (CategoryOfElements.π (operationPairFunctor X))) =
        pullback.snd _ _ ≫ nerveMap (operationIncidenceProperty X).ι :=
  pullback.lift_snd _ _ _

theorem incidenceInclusion_pairTuple :
    incidenceInclusion X ≫ pairTuple X = (operationIncidence X).hom := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (incidenceInclusion X ≫ ·)
      (elementsOverMap_fst reducedChains (operationPairTuple X))).trans ?_
    exact (incidenceInclusion_fst X).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (incidenceInclusion X ≫ ·)
      (elementsOverMap_snd reducedChains (operationPairTuple X))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (incidenceInclusion_snd X)).trans ?_)
    exact (Category.assoc _ _ _).trans (pullback.lift_snd _ _ _).symm

theorem incidenceInclusion_pairPoint :
    incidenceInclusion X ≫ pairPoint X = operationIncidencePoint X := by
  refine (cancel_mono (SSet.Subcomplex.ι _)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (incidenceInclusion X ≫ ·)
    (SSet.Subcomplex.lift_ι _ _)).trans (Eq.trans ?_ (SSet.Subcomplex.lift_ι _ _).symm))
  refine (CartesianMonoidalCategory.comp_lift _ _ _).trans
    (congrArg₂ CartesianMonoidalCategory.lift ?_ ?_)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (incidenceInclusion_snd X)).trans
      (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (incidenceInclusion_fst X))

instance : Mono (incidenceInclusion X) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun a b h => ?_
  obtain ⟨n⟩ := n
  have h₁ := congrArg ((pullback.fst reducedChains
    (nerveMap (CategoryOfElements.π (operationPairFunctor X)))).app (op n)) h
  have h₂ := congrArg ((pullback.snd reducedChains
    (nerveMap (CategoryOfElements.π (operationPairFunctor X)))).app (op n)) h
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, incidenceInclusion_fst] at h₁
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, incidenceInclusion_snd] at h₂
  refine pullback_simplex_ext h₁ ?_
  let c : ComposableArrows (operationIncidenceProperty X).FullSubcategory _ :=
    (pullback.snd reducedChains (nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)))).app (op n) a
  let c' : ComposableArrows (operationIncidenceProperty X).FullSubcategory _ :=
    (pullback.snd reducedChains (nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)))).app (op n) b
  have hc : c ⋙ (operationIncidenceProperty X).ι = c' ⋙ (operationIncidenceProperty X).ι := h₂
  change c = c'
  refine CategoryTheory.Functor.ext
    (fun i => ObjectProperty.FullSubcategory.ext (Functor.congr_obj hc i)) fun i j f =>
      (operationIncidenceProperty X).ι.map_injective ?_
  simpa [eqToHom_map] using Functor.congr_hom hc f

/-- A vertex of the pairs is incident. -/
abbrev Incident (w : (pairElements X).left _⦋0⦌) : Prop :=
  operationIncidenceProperty X (pairAt X w)

theorem incident_incidenceInclusion (z : (operationIncidence X).left _⦋0⦌) :
    Incident X ((incidenceInclusion X).app _ z) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (incidenceInclusion_snd X) (op ⦋0⦌)) z
  rw [Incident, pairAt, ← NatTrans.comp_app_apply, h]
  exact ObjectProperty.FullSubcategory.property _

/-- A simplex of pairs with all vertices incident is an incidence. -/
theorem exists_incidenceInclusion {n : SimplexCategory} (w : (pairElements X).left.obj (op n))
    (h : ∀ i, Incident X (vertexOf w i)) :
    ∃ z, (incidenceInclusion X).app _ z = w := by
  let c : ComposableArrows (operationPairFunctor X).Elements n.len :=
    (pullback.snd reducedChains (nerveMap (CategoryOfElements.π (operationPairFunctor X)))).app
      (op n) w
  have hc : ∀ i, operationIncidenceProperty X (c.obj i) := fun i => by
    have := h i
    rw [Incident, pairAt, ← vertexOf_app] at this
    exact this
  let c' : ComposableArrows (operationIncidenceProperty X).FullSubcategory n.len :=
    (operationIncidenceProperty X).lift c hc
  let σ := (pullback.fst reducedChains
    (nerveMap (CategoryOfElements.π (operationPairFunctor X)))).app (op n) w
  obtain ⟨z, hz₁, hz₂⟩ := exists_pullback_simplex reducedChains
    (nerveMap ((operationIncidenceProperty X).ι ⋙ CategoryOfElements.π (operationPairFunctor X)))
    (a := σ) (b := (c' : (nerve _).obj (op n)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := reducedChains)
      (g := nerveMap (CategoryOfElements.π (operationPairFunctor X)))) (op n)) w)
  refine ⟨z, pullback_simplex_ext ?_ ?_⟩
  · exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (incidenceInclusion_fst X) (op n)) z).trans
      hz₁
  · exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (incidenceInclusion_snd X) (op n)) z).trans
      (congrArg ((nerveMap (operationIncidenceProperty X).ι).app (op n)) hz₂)

variable {X} in
/-- A map to pairs with all vertices incident is one to the incidences. -/
theorem exists_incidenceLift {T : SSet.{u + 1}} (f : T ⟶ (pairElements X).left)
    (h : ∀ v, Incident X (f.app _ v)) :
    ∃ g : T ⟶ (operationIncidence X).left, g ≫ incidenceInclusion X = f := by
  choose g hg using fun (n : SimplexCategoryᵒᵖ) (z : T.obj n) =>
    exists_incidenceInclusion X (n := n.unop) (f.app n z) fun i => by
      rw [vertexOf_app]
      exact h _
  have hinj : ∀ n, Function.Injective ((incidenceInclusion X).app n) := fun n =>
    (mono_iff_injective _).1 inferInstance
  refine ⟨{ app := fun n => ↾(g n), naturality := fun n m θ =>
    ConcreteCategory.hom_ext _ _ fun z => hinj m ?_ }, NatTrans.ext (funext fun n =>
      ConcreteCategory.hom_ext _ _ fun z => hg n z)⟩
  exact (hg m _).trans ((NatTrans.naturality_apply f θ z).trans
    ((congrArg ((pairElements X).left.map θ) (hg n z)).symm.trans
      (NatTrans.naturality_apply (incidenceInclusion X) θ _).symm))

/-- An incidence stays one when the tuple of a part is replaced by that of the operation it is a
part of, moved along the same map of algebras. -/
theorem incident_of_homs {e₀ : (operationTupleFunctor X).Elements}
    {w w' : (operationPairFunctor X).Elements}
    (f : e₀ ⟶ (NatTrans.mapElements (operationPairTuple X)).obj w)
    (f' : e₀ ⟶ (NatTrans.mapElements (operationPairTuple X)).obj w')
    (h₀ : w'.1.1 = e₀.1.1) (hf' : f'.1.1 = eqToHom h₀.symm)
    (hA : w.1.2 = w'.1.2) (hg : f.1.2 ≫ eqToHom hA = f'.1.2)
    (hy : HEq w.2.down.2 w'.2.down.2) (hw : operationIncidenceProperty X w) :
    operationIncidenceProperty X w' := by
  obtain ⟨⟨ρ, R⟩, ⟨x, y⟩⟩ := w
  obtain ⟨⟨ρ', R'⟩, ⟨x', y'⟩⟩ := w'
  obtain ⟨⟨ρ₀, R₀⟩, ⟨x₀⟩⟩ := e₀
  obtain rfl : R = R' := hA
  obtain rfl : ρ' = ρ₀ := h₀
  obtain rfl : y = y' := eq_of_heq hy
  refine ⟨f.1.1.post.hecke_of_meets f.1.1.map_root hw.1, fun t => ?_⟩
  obtain ⟨i, hi⟩ := hw.2 t
  refine ⟨FactorisationOperation.labelMap f.1.1 i, hi.trans (congrArg (fun p => _ ≫ _ ≫ p) ?_)⟩
  have e : x.1 i =
      (algSpec _).map f.1.2.op ≫ x₀.1 (FactorisationOperation.labelMap f.1.1 i) :=
    (congrFun (congrArg (fun z => z.down.1) f.2) i).symm
  have e' : x'.1 (FactorisationOperation.labelMap f.1.1 i) =
      (algSpec _).map f'.1.2.op ≫ x₀.1 (FactorisationOperation.labelMap f'.1.1
        (FactorisationOperation.labelMap f.1.1 i)) :=
    (congrFun (congrArg (fun z => z.down.1) f'.2) _).symm
  have hg' : f.1.2 = f'.1.2 := (Category.comp_id _).symm.trans hg
  have hl : ∀ j, FactorisationOperation.labelMap f'.1.1 j = j := fun j => by
    refine (congrArg (fun q => FactorisationOperation.labelMap q j) hf').trans ?_
    exact FactorisationOperation.labelMap_id j
  have e₁ : (algSpec _).map f.1.2.op ≫ x₀.1 (FactorisationOperation.labelMap f.1.1 i) =
      x'.1 (FactorisationOperation.labelMap f.1.1 i) :=
    Eq.trans (congrArg₂ (fun (q : R₀ ⟶ R) (l : FactorisationOperation.Label ρ') =>
      (algSpec (CommRingCat.of k)).map q.op ≫ x₀.1 l) hg' (hl _).symm) e'.symm
  exact congrArg CommaMorphism.left (e.trans e₁)

/-- The element of a vertex of the tuples. -/
abbrev tupleAt (v : (operationTuples X).left _⦋0⦌) : (operationTupleFunctor X).Elements :=
  ((pullback.snd reducedChains (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app
    _ v : ComposableArrows _ 0).obj 0

theorem tupleAt_pairTuple (w : (pairElements X).left _⦋0⦌) :
    tupleAt X ((pairTuple X).app _ w) =
      (NatTrans.mapElements (operationPairTuple X)).obj (pairAt X w) :=
  congrArg (fun c : ComposableArrows (operationTupleFunctor X).Elements 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (elementsOverMap_snd reducedChains (operationPairTuple X)) (op ⦋0⦌)) w)

theorem tupleAt_vertexOf {m : SimplexCategory} (z : (operationTuples X).left.obj (op m))
    (i : Fin (m.len + 1)) :
    tupleAt X (vertexOf z i) = ((pullback.snd reducedChains
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app (op m) z :
        ComposableArrows (operationTupleFunctor X).Elements m.len).obj i := by
  exact congrArg (fun C : ComposableArrows (operationTupleFunctor X).Elements 0 => C.obj 0)
    (vertexOf_app (pullback.snd reducedChains
      (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) z i).symm

theorem π_map_eqToHom_comp {F : OperationWithAlgebra k ⥤ Type (u + 1)} {a b c d : F.Elements}
    (h : a = b) (g : b ⟶ c) (h' : c = d) :
    (eqToHom h ≫ g ≫ eqToHom h').1 =
      eqToHom (congrArg Sigma.fst h) ≫ g.1 ≫ eqToHom (congrArg Sigma.fst h') := by
  subst h h'
  simp

/-- An incidence stays one along two edges of tuples out of one vertex over the same edge of
algebras, the second of which has a constant operation. -/
theorem incident_of_edges (ε ε' : (operationTuples X).left _⦋1⦌)
    (w w' : (pairElements X).left _⦋0⦌) (h₀ : vertexOf ε' (0 : Fin 2) = vertexOf ε (0 : Fin 2))
    (hw : (pairTuple X).app _ w = vertexOf ε (1 : Fin 2))
    (hw' : (pairTuple X).app _ w' = vertexOf ε' (1 : Fin 2))
    (hA : (operationTuples.toAlgebras X).app _ ε' = (operationTuples.toAlgebras X).app _ ε)
    (x : (nerve FactorisationOperation.{u + 1}) _⦋0⦌)
    (hx : ((operationTuples X).hom.app _ ε').1 =
      (nerve FactorisationOperation.{u + 1}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)
    (hy : (pairPoint X).app _ w' = (pairPoint X).app _ w) (hi : Incident X w) :
    Incident X w' := by
  let c : ComposableArrows (operationTupleFunctor X).Elements 1 :=
    (pullback.snd reducedChains (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app
      (op ⦋1⦌) ε
  let c' : ComposableArrows (operationTupleFunctor X).Elements 1 :=
    (pullback.snd reducedChains (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app
      (op ⦋1⦌) ε'
  have hc : ∀ η : (operationTuples X).left _⦋1⦌,
      ((pullback.snd reducedChains (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app
        (op ⦋1⦌) η : ComposableArrows (operationTupleFunctor X).Elements 1) ⋙
          CategoryOfElements.π (operationTupleFunctor X) =
        (reducedChains (k := k)).app (op ⦋1⦌) ((operationTuples X).hom.app _ η) := fun η =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := reducedChains)
      (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) (op ⦋1⦌)) η).symm
  have e₀ : c.obj 0 = c'.obj 0 := by
    rw [← tupleAt_vertexOf, ← tupleAt_vertexOf, h₀]
  have e₁ : c.obj 1 = (NatTrans.mapElements (operationPairTuple X)).obj (pairAt X w) := by
    rw [← tupleAt_pairTuple, hw, tupleAt_vertexOf]
  have e₁' : c'.obj 1 = (NatTrans.mapElements (operationPairTuple X)).obj (pairAt X w') := by
    rw [← tupleAt_pairTuple, hw', tupleAt_vertexOf]
  have hp : (pairPointFunctor X).obj (pairAt X w') = (pairPointFunctor X).obj (pairAt X w) :=
    congrArg (fun z => ((Subtype.val z).1 : ComposableArrows _ 0).obj 0) hy
  obtain ⟨hR, hy'⟩ := Sigma.mk.inj hp
  let l : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)
  have hop : c' ⋙ CategoryOfElements.π _ ⋙ CategoryTheory.Prod.fst _ _ =
      ((nerve FactorisationOperation.{u + 1}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x :
        ComposableArrows FactorisationOperation.{u + 1} 1) :=
    (congrArg (fun F => F ⋙ CategoryTheory.Prod.fst _ _) (hc ε')).trans hx
  have halg : c' ⋙ CategoryOfElements.π _ ⋙ CategoryTheory.Prod.snd _ _ =
      c ⋙ CategoryOfElements.π _ ⋙ CategoryTheory.Prod.snd _ _ :=
    (congrArg (fun F => F ⋙ CategoryTheory.Prod.snd _ _) (hc ε')).trans
      ((congrArg (fun a => ((animatedAlgebras.reducedPiZero k).app (op ⦋1⦌) a :
        ComposableArrows (CommAlgCat.{u} k) 1)) hA).trans
        (congrArg (fun F => F ⋙ CategoryTheory.Prod.snd _ _) (hc ε)).symm)
  have hop' : ∃ h, (c'.map l).1.1 = eqToHom h := by
    have h := Functor.congr_hom hop l
    have hid : ((nerve FactorisationOperation.{u + 1}).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x :
          ComposableArrows FactorisationOperation.{u + 1} 1).map l = 𝟙 _ := by
      change (x : ComposableArrows FactorisationOperation.{u + 1} 0).map _ = _
      exact (congrArg _ (Subsingleton.elim _ (𝟙 _))).trans
        ((x : ComposableArrows FactorisationOperation.{u + 1} 0).map_id _)
    erw [hid, Category.id_comp, eqToHom_trans] at h
    exact ⟨_, h⟩
  obtain ⟨hρ, hop'⟩ := hop'
  refine incident_of_homs X (eqToHom e₀.symm ≫ c.map l ≫ eqToHom e₁) (c'.map l ≫ eqToHom e₁') ?_ ?_
    hR.symm ?_ hy'.symm hi
  · exact (congrArg (fun e : (operationTupleFunctor X).Elements => e.1.1) e₁').symm.trans hρ.symm
  · rw [← Category.id_comp (c'.map l), Category.assoc, ← eqToHom_refl _ rfl, π_map_eqToHom_comp]
    simp [hop']
    rfl
  · have h := Functor.congr_hom halg l
    rw [π_map_eqToHom_comp, ← Category.id_comp (c'.map l), Category.assoc, ← eqToHom_refl _ rfl,
      π_map_eqToHom_comp]
    simp
    erw [show (c'.map l).1.2 = _ from h, Category.assoc, Category.assoc]
    erw [eqToHom_trans, eqToHom_trans]
    rfl

end LanglandsTheory.RanTuples

end
