import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationPrestack
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The classical prestack of the chains over an operation

Let a category be cofibred in groupoids over operations and algebras.  Its objects over one
operation form a prestack in groupoids on algebras, and a map of operations moves them by chosen
images.  When the points over animated algebras are the chains of objects over the reduced
quotients of `π₀`, the prestack of the points over an operation is the de Rham prestack of this
one, and the chosen images give a lift of the map of operations.

## Main definitions

* `LanglandsSpectral.operationFibre`: the prestack in groupoids over an operation.
* `LanglandsSpectral.operationTransport`: the morphism along a map of operations.
* `LanglandsSpectral.operationFibreIso`: the comparison with the points over an operation.

## Main results

* `LanglandsSpectral.exists_operationPrestackMap_transport`: transport lifts the map of operations.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

section Fibre

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

/-- A map over an operation keeps it. -/
theorem fiber_map_fst {ρ : B} {a b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : a ⟶ b) :
    (p.map φ.1).1 = eqToHom (a.2.trans b.2.symm) := by
  have := φ.2
  exact (IsHomLift.fac' (p ⋙ CategoryTheory.Prod.fst _ _) (𝟙 ρ) φ.1).trans (by simp)

include hlift hfac in
/-- **The objects over one operation**, as a prestack in groupoids on algebras. -/
def operationFibre (ρ : B) : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor
    (Functor.Fiber.fiberInclusion (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := ρ) ⋙
      p ⋙ CategoryTheory.Prod.snd _ _)
  exists_lift a S f := by
    let g : p.obj a.1 ⟶ ((p.obj a.1).1, S) := Prod.mkHom (𝟙 _) (f : (p.obj a.1).2 ⟶ S)
    obtain ⟨b, φ, hφ⟩ := hlift a.1 g
    have hb : p.obj b = ((p.obj a.1).1, S) := IsHomLift.codomain_eq p g φ
    have hm := IsHomLift.fac' p g φ
    have hl : (p ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 ρ) φ :=
      IsHomLift.of_fac' _ _ _ a.2 ((congrArg Prod.fst hb).trans a.2) (by
        change (p.map φ).1 = _
        rw [hm]
        simp [g])
    refine ⟨⟨b, (congrArg Prod.fst hb).trans a.2⟩, ⟨φ, hl⟩,
      IsHomLift.of_fac' _ _ _ rfl (congrArg Prod.snd hb) ?_⟩
    change (p.map φ).2 = _
    rw [hm]
    simp [g]
    rfl
  isStronglyCocartesian {a b} φ :=
    ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {c} g φ' h => by
      have h₁ := fiber_map_fst p φ
      have h₂ := fiber_map_fst p φ'
      have e : (p.obj b.1).1 = (p.obj c.1).1 := b.2.trans c.2.symm
      let w : p.obj b.1 ⟶ p.obj c.1 :=
        Prod.mkHom (eqToHom e) (g : (p.obj b.1).2 ⟶ (p.obj c.1).2)
      obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := hfac φ.1 φ'.1 w
        (Prod.ext (((congrArg (· ≫ eqToHom e) h₁).trans (eqToHom_trans _ e)).trans h₂.symm) h.symm)
      refine ⟨⟨χ, IsHomLift.of_fac' _ _ _ b.2 c.2 ((congrArg Prod.fst hχ).trans (by simp [w]))⟩,
        ⟨congrArg Prod.snd hχ, Functor.Fiber.hom_ext hc⟩, fun χ' hχ' => ?_⟩
      exact Functor.Fiber.hom_ext (hu χ'.1
        ⟨Prod.ext (fiber_map_fst p χ') hχ'.1, congrArg Subtype.val hχ'.2⟩)

variable {ρ σ : B} (f : ρ ⟶ σ)

include hlift in
/-- An object over the source has an image over the target. -/
theorem exists_transportObj (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    ∃ (b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ) (φ : a.1 ⟶ b.1)
      (h : (p.obj a.1).2 = (p.obj b.1).2),
      p.map φ = Prod.mkHom (eqToHom a.2 ≫ f ≫ eqToHom b.2.symm) (eqToHom h) := by
  let g : p.obj a.1 ⟶ (σ, (p.obj a.1).2) :=
    Prod.mkHom (eqToHom (show (p.obj a.1).1 = ρ from a.2) ≫ f) (𝟙 _)
  obtain ⟨b, φ, hφ⟩ := hlift a.1 g
  have hb : p.obj b = (σ, (p.obj a.1).2) := IsHomLift.codomain_eq p g φ
  refine ⟨⟨b, congrArg Prod.fst hb⟩, φ, (congrArg Prod.snd hb).symm,
    (IsHomLift.fac' p g φ).trans (Prod.ext ?_ ?_)⟩
  · simp [g]
  · simp [g]

/-- The chosen image. -/
def transportObj (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ :=
  (exists_transportObj p hlift f a).choose

/-- The map to the chosen image. -/
def transportHom (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    a.1 ⟶ (transportObj p hlift f a).1 :=
  (exists_transportObj p hlift f a).choose_spec.choose

/-- The image is over the same algebra. -/
theorem transportObj_snd (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    (p.obj a.1).2 = (p.obj (transportObj p hlift f a).1).2 :=
  (exists_transportObj p hlift f a).choose_spec.choose_spec.choose

/-- The map to the image lies over that of operations. -/
theorem map_transportHom (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    p.map (transportHom p hlift f a) =
      Prod.mkHom (eqToHom a.2 ≫ f ≫ eqToHom (transportObj p hlift f a).2.symm)
        (eqToHom (transportObj_snd p hlift f a)) :=
  (exists_transportObj p hlift f a).choose_spec.choose_spec.choose_spec

include hfac in
/-- Maps of objects have unique images. -/
theorem existsUnique_transportMap {a b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : a ⟶ b) :
    ∃! χ : (transportObj p hlift f a).1 ⟶ (transportObj p hlift f b).1,
      p.map χ = Prod.mkHom
        (eqToHom ((transportObj p hlift f a).2.trans (transportObj p hlift f b).2.symm))
        (eqToHom (transportObj_snd p hlift f a).symm ≫ (p.map φ.1).2 ≫
          eqToHom (transportObj_snd p hlift f b)) ∧
      transportHom p hlift f a ≫ χ = φ.1 ≫ transportHom p hlift f b := by
  refine hfac _ _ _ ?_
  rw [p.map_comp, map_transportHom, map_transportHom]
  refine Prod.ext ?_ ?_
  · simp [fiber_map_fst p φ]
  · simp

/-- **Transport along a map of operations**: chosen images. -/
def operationTransport : (operationFibre p hlift hfac ρ).toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac σ).toBasedCategory where
  obj a := transportObj p hlift f a
  map {a b} φ := ⟨(existsUnique_transportMap p hlift hfac f φ).choose,
    IsHomLift.of_fac' _ _ _ (transportObj p hlift f a).2 (transportObj p hlift f b).2
      ((congrArg Prod.fst (existsUnique_transportMap p hlift hfac f φ).choose_spec.1.1).trans
        (by simp))⟩
  map_id a := by
    refine Subtype.ext ((existsUnique_transportMap p hlift hfac f (𝟙 a)).choose_spec.2
      (𝟙 (transportObj p hlift f a).1) ⟨?_, ?_⟩).symm
    · refine (p.map_id _).trans (Prod.ext ?_ ?_)
      · simp
      · change _ = eqToHom _ ≫ (p.map (𝟙 a.1)).2 ≫ eqToHom _
        simp
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {a b c} φ ψ := by
    obtain ⟨h₁, h₁'⟩ := (existsUnique_transportMap p hlift hfac f φ).choose_spec.1
    obtain ⟨h₂, h₂'⟩ := (existsUnique_transportMap p hlift hfac f ψ).choose_spec.1
    refine Subtype.ext ((existsUnique_transportMap p hlift hfac f (φ ≫ ψ)).choose_spec.2
      ((existsUnique_transportMap p hlift hfac f φ).choose ≫
        (existsUnique_transportMap p hlift hfac f ψ).choose) ⟨?_, ?_⟩).symm
    · rw [p.map_comp, h₁, h₂]
      refine Prod.ext ?_ ?_
      · simp
      · change _ = eqToHom _ ≫ (p.map (φ.1 ≫ ψ.1)).2 ≫ eqToHom _
        simp
    · rw [reassoc_of% h₁', h₂']
      exact (Category.assoc φ.1 ψ.1 _).symm
  w := CategoryTheory.Functor.ext (fun a => (transportObj_snd p hlift f a).symm)
    fun a b φ => congrArg Prod.snd
      (existsUnique_transportMap p hlift hfac f φ).choose_spec.1.1

/-- The maps to the images are natural. -/
def transportTransformation :
    Functor.Fiber.fiberInclusion (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := ρ) ⟶
      (operationTransport p hlift hfac f).toFunctor ⋙
        Functor.Fiber.fiberInclusion (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := σ) where
  app a := transportHom p hlift f a
  naturality _ _ φ := (existsUnique_transportMap p hlift hfac f φ).choose_spec.1.2.symm

/-- The map of nerves of a functor to a category with small morphisms. -/
def smallNerveMap {D : Type (u + 1)} [Category.{0} D] (q : C ⥤ D) :
    (nerve C : SSet.{u + 1}) ⟶ nerve D where
  app _ := ↾fun x => x ⋙ q

/-- The nerve of the objects over an operation is the fibre of the nerve. -/
theorem isPullback_nerveMap_fiberInclusion {D : Type (u + 1)} [Category.{0} D] (q : C ⥤ D)
    (d : D) :
    IsPullback (nerveMap (Functor.Fiber.fiberInclusion (p := q) (S := d)) :
        (nerve (q.Fiber d) : SSet.{u + 1}) ⟶ nerve C)
      (stdSimplex.isTerminalObj₀.from _) (smallNerveMap q)
      (SSet.const (nerveEquiv.symm d) : Δ[0] ⟶ nerve D) := by
  have w : (nerveMap (Functor.Fiber.fiberInclusion (p := q) (S := d)) :
        (nerve (q.Fiber d) : SSet.{u + 1}) ⟶ nerve C) ≫ smallNerveMap q =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (nerveEquiv.symm d) :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
      (Functor.assoc x _ _).trans (congrArg (x ⋙ ·) Functor.Fiber.fiberInclusion_comp_eq_const)
  refine IsPullback.mk' w (fun T φ φ' h _ => ?_) fun T a b h => ?_
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t => ?_
    let F₁ : ComposableArrows (q.Fiber d) n.unop.len := φ.app n t
    let F₂ : ComposableArrows (q.Fiber d) n.unop.len := φ'.app n t
    have h₁ : F₁ ⋙ Functor.Fiber.fiberInclusion = F₂ ⋙ Functor.Fiber.fiberInclusion :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h n) t
    show F₁ = F₂
    refine CategoryTheory.Functor.ext
      (fun i => Functor.Fiber.fiberInclusion_obj_inj (CategoryTheory.Functor.congr_obj h₁ i))
      fun i j g => Functor.Fiber.fiberInclusion.map_injective ?_
    simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h₁ g
  · have hF : ∀ (n : SimplexCategoryᵒᵖ) (t : T.obj n),
        (a.app n t : ComposableArrows C n.unop.len) ⋙ q = (Functor.const _).obj d :=
      fun n t => ConcreteCategory.congr_hom (NatTrans.congr_app h n) t
    refine ⟨{ app := fun n => ↾fun t => Functor.Fiber.inducedFunctor (hF n t)
              naturality := fun n m g => ?_ }, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · refine ConcreteCategory.hom_ext _ _ fun t => ?_
      let G₁ : ComposableArrows (q.Fiber d) m.unop.len :=
        Functor.Fiber.inducedFunctor (hF m (T.map g t))
      let G₂ : ComposableArrows (q.Fiber d) m.unop.len :=
        (nerve (q.Fiber d)).map g (Functor.Fiber.inducedFunctor (hF n t))
      have h₁ : G₁ ⋙ Functor.Fiber.fiberInclusion = G₂ ⋙ Functor.Fiber.fiberInclusion :=
        ConcreteCategory.congr_hom (a.naturality g) t
      show G₁ = G₂
      refine CategoryTheory.Functor.ext
        (fun i => Functor.Fiber.fiberInclusion_obj_inj (CategoryTheory.Functor.congr_obj h₁ i))
        fun i j e => Functor.Fiber.fiberInclusion.map_injective ?_
      simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h₁ e
    · ext n t
      rfl

end Fibre

section Points

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- The chains of objects under the points of the de Rham prestack. -/
abbrev fibreChains (ρ : Operation π) : (operationFibre p hlift hfac ρ).deRham.points ⟶ nerve C :=
  ClassicalPrestack.deRhamPoints (operationFibre p hlift hfac ρ) ≫
    nerveMap (Functor.Fiber.fiberInclusion (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := ρ))

/-- They lie over the operation. -/
theorem fibreChains_fst (ρ : Operation π) :
    fibreChains hlift hfac ρ ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) =
      SSet.const (nerveEquiv.symm ρ) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (isPullback_nerveMap_fiberInclusion (p ⋙ CategoryTheory.Prod.fst _ _) ρ).w).trans ?_)
  exact ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _))

/-- They lie over the reduced quotients of the algebras. -/
theorem fibreChains_snd (ρ : Operation π) :
    fibreChains hlift hfac ρ ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
      (operationFibre p hlift hfac ρ).deRham.proj ≫ animatedAlgebras.reducedPiZero k :=
  (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (isPullback_fibreProduct (operationFibre p hlift hfac ρ).pointsProjection
      (animatedAlgebras.reducedPiZero k)).w)

include hc in
/-- The points over an operation are the chains of objects over it. -/
theorem isPullback_fibreChains (ρ : Operation π) :
    ∃ e : (operationFibre p hlift hfac ρ).deRham.points ≅ operationPoints ω ρ,
      e.hom ≫ pullback.snd _ _ ≫ c = fibreChains hlift hfac ρ ∧
      e.hom ≫ operationPoints.base ω a ρ = (operationFibre p hlift hfac ρ).deRham.proj := by
  let F := operationFibre p hlift hfac ρ
  have hb : pullback.snd _ ω ≫ ω = (SSet.const (nerveEquiv.symm ρ) :
      operationPoints ω ρ ⟶ nerve (Operation π)) :=
    pullback.condition.symm.trans (SSet.comp_const _ _)
  have hcω : c ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) = ω := by
    have h := congrArg (· ≫ fst _ _) hc.w
    simpa using h
  have hca : c ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
      a ≫ animatedAlgebras.reducedPiZero k := by
    have h := congrArg (· ≫ snd _ _) hc.w
    simpa using h
  let u : F.deRham.points ⟶ W := hc.lift (fibreChains hlift hfac ρ)
    (lift (SSet.const (nerveEquiv.symm ρ)) F.deRham.proj) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [fibreChains_fst]
      · simp [fibreChains_snd]
        rfl)
  have hu₁ : u ≫ c = fibreChains hlift hfac ρ := hc.lift_fst _ _ _
  have hu₂ : u ≫ lift ω a = lift (SSet.const (nerveEquiv.symm ρ)) F.deRham.proj := hc.lift_snd _ _ _
  have huω : u ≫ ω = SSet.const (nerveEquiv.symm ρ) := by
    have h := congrArg (· ≫ fst _ _) hu₂
    simpa using h
  have hua : u ≫ a = F.deRham.proj := by
    have h := congrArg (· ≫ snd _ _) hu₂
    simpa using h
  let c' : operationPoints ω ρ ⟶ F.points :=
    (isPullback_nerveMap_fiberInclusion (p ⋙ CategoryTheory.Prod.fst _ _) ρ).lift
      (pullback.snd _ _ ≫ c) (pullback.fst _ _)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hcω).trans pullback.condition.symm))
  have hc' : c' ≫ nerveMap (Functor.Fiber.fiberInclusion
      (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := ρ)) = pullback.snd _ _ ≫ c :=
    IsPullback.lift_fst _ _ _ _
  let back : operationPoints ω ρ ⟶ F.deRham.points :=
    (isPullback_fibreProduct F.pointsProjection (animatedAlgebras.reducedPiZero k)).lift c'
      (operationPoints.base ω a ρ) (by
        have e : F.pointsProjection = nerveMap (Functor.Fiber.fiberInclusion
          (p := p ⋙ CategoryTheory.Prod.fst _ _) (S := ρ)) ≫
            nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) := rfl
        refine ((congrArg (c' ≫ ·) e).trans (Category.assoc _ _ _).symm).trans ?_
        exact (congrArg (· ≫ _) hc').trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hca).trans (Category.assoc _ _ _).symm)))
  have hb₁ : back ≫ ClassicalPrestack.deRhamPoints F = c' := IsPullback.lift_fst _ _ _ _
  have hb₂ : back ≫ F.deRham.proj = operationPoints.base ω a ρ := IsPullback.lift_snd _ _ _ _
  refine ⟨⟨pullback.lift (stdSimplex.isTerminalObj₀.from _) u
    ((SSet.comp_const _ _).trans huω.symm), back, ?_, ?_⟩, ?_, ?_⟩
  · refine (isPullback_fibreProduct F.pointsProjection _).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hb₁).trans
        ((isPullback_nerveMap_fiberInclusion (p ⋙ CategoryTheory.Prod.fst _ _) ρ).hom_ext ?_
          (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc').trans ?_)
      refine (pullback.lift_snd_assoc _ _ _ _).trans (hu₁.trans ?_)
      exact (congrArg (· ≫ _) (Category.id_comp _)).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hb₂).trans ?_)
      exact (pullback.lift_snd_assoc _ _ _ _).trans (hua.trans (Category.id_comp _).symm)
  · refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (hc.hom_ext ?_ ?_)
    · simp only [Category.assoc, Category.id_comp]
      rw [pullback.lift_snd_assoc, hu₁]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hb₁)).trans hc'
    · simp only [Category.assoc, Category.id_comp]
      rw [pullback.lift_snd_assoc, hu₂]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, hb]
        exact SSet.comp_const _ _
      · simp [hb₂]
  · rw [pullback.lift_snd_assoc, hu₁]
  · exact (pullback.lift_snd_assoc _ _ _ _).trans hua

include hc in
/-- The de Rham prestack of the objects over an operation is the prestack of the points over it. -/
def operationFibreIso (ρ : Operation π) :
    (operationFibre p hlift hfac ρ).deRham ≅ operationPrestack ω a hW ρ :=
  ObjectProperty.isoMk _ (Over.isoMk (isPullback_fibreChains hlift hfac hc ρ).choose
    (isPullback_fibreChains hlift hfac hc ρ).choose_spec.2)

/-- The comparison keeps the chains of objects. -/
@[reassoc]
theorem operationFibreIso_hom_chains (ρ : Operation π) :
    Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).hom ≫ pullback.snd _ _ ≫ c =
      fibreChains hlift hfac ρ :=
  (isPullback_fibreChains hlift hfac hc ρ).choose_spec.1

/-- The operations under the maps to the images are the map of operations. -/
theorem transformationFunctor_fst {ρ σ : Operation π} (f : ρ ⟶ σ) :
    InfinityCat.transformationFunctor (transportTransformation p hlift hfac f) ⋙
        p ⋙ CategoryTheory.Prod.fst _ _ =
      CategoryTheory.Prod.fst _ _ ⋙ ComposableArrows.mk₁ f := by
  refine CategoryTheory.Functor.ext (fun ⟨b, a⟩ => ?_) ?_
  · fin_cases b
    · exact a.2
    · exact (transportObj p hlift f a).2
  · rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨g, φ⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    have aux : ∀ {x r y : Operation π} (h : x = y) (h₁ : x = r) (h₂ : r = y),
        eqToHom h = eqToHom h₁ ≫ 𝟙 r ≫ eqToHom h₂ := by
      rintro _ _ _ h rfl rfl
      simp
    have h₀ := fiber_map_fst p φ
    have h₁ := fiber_map_fst p ((operationTransport p hlift hfac f).map φ)
    fin_cases b <;> fin_cases b'
    · change (p.map (𝟙 _ ≫ φ.1)).1 = _ ≫ 𝟙 ρ ≫ _
      refine ((congrArg (fun m => (p.map m).1) (Category.id_comp φ.1)).trans h₀).trans ?_
      exact aux _ _ _
    · change (p.map (transportHom p hlift f a ≫
        ((operationTransport p hlift hfac f).map φ).1)).1 = _ ≫ f ≫ _
      refine ((congrArg Prod.fst (p.map_comp (transportHom p hlift f a) _)).trans
        (congrArg₂ (· ≫ ·) (congrArg Prod.fst (map_transportHom p hlift f a)) h₁)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · change (p.map (𝟙 _ ≫ ((operationTransport p hlift hfac f).map φ).1)).1 = _ ≫ 𝟙 σ ≫ _
      refine ((congrArg (fun m => (p.map m).1)
        (Category.id_comp ((operationTransport p hlift hfac f).map φ).1)).trans h₁).trans ?_
      exact aux _ _ _

/-- The maps to the images are constant in the algebras. -/
theorem transformationFunctor_snd {ρ σ : Operation π} (f : ρ ⟶ σ) :
    InfinityCat.transformationFunctor (transportTransformation p hlift hfac f) ⋙
        p ⋙ CategoryTheory.Prod.snd _ _ =
      CategoryTheory.Prod.snd _ _ ⋙ (operationFibre p hlift hfac ρ).p := by
  let T := operationTransport p hlift hfac f
  refine CategoryTheory.Functor.ext (fun ⟨b, a⟩ => ?_) ?_
  · fin_cases b
    · rfl
    · exact (transportObj_snd p hlift f a).symm
  · rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨g, φ⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    have hT : (p.map (T.map φ).1).2 = eqToHom (transportObj_snd p hlift f a).symm ≫
        (p.map φ.1).2 ≫ eqToHom (transportObj_snd p hlift f a') :=
      congrArg Prod.snd (existsUnique_transportMap p hlift hfac f φ).choose_spec.1.1
    have hm : (p.map (transportHom p hlift f a)).2 = eqToHom (transportObj_snd p hlift f a) :=
      congrArg Prod.snd (map_transportHom p hlift f a)
    have e₀ : ∀ {x y : CommAlgCat.{u} k} (m : x ⟶ y), m = eqToHom rfl ≫ m ≫ eqToHom rfl := by
      simp
    have e₁ : ∀ {x y x' y' : CommAlgCat.{u} k} (m : x ⟶ y) (h : x = x') (h' : y = y'),
        eqToHom h ≫ eqToHom h.symm ≫ m ≫ eqToHom h' = eqToHom rfl ≫ m ≫ eqToHom h' := by
      rintro _ _ _ _ m rfl rfl
      simp
    fin_cases b <;> fin_cases b'
    · exact ((congrArg (fun m => (p.map m).2) (Category.id_comp φ.1)).trans (e₀ _))
    · refine (congrArg Prod.snd (p.map_comp (transportHom p hlift f a) (T.map φ).1)).trans ?_
      exact (congrArg₂ (· ≫ ·) hm hT).trans (e₁ (p.map φ.1).2 _ _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact ((congrArg (fun m => (p.map m).2) (Category.id_comp (T.map φ).1)).trans hT)

include hc in
/-- A map to the points is determined by its chains of objects, operations and algebras. -/
theorem points_hom_ext {Z : SSet.{u + 1}} {g g' : Z ⟶ W} (h₁ : g ≫ c = g' ≫ c)
    (h₂ : g ≫ ω = g' ≫ ω) (h₃ : g ≫ a = g' ≫ a) : g = g' :=
  hc.hom_ext h₁ ((CartesianMonoidalCategory.comp_lift _ _ _).trans
    ((congrArg₂ lift h₂ h₃).trans (CartesianMonoidalCategory.comp_lift _ _ _).symm))

/-- The chains of objects of the transports. -/
def transportPath {ρ σ : Operation π} (f : ρ ⟶ σ) :
    (operationFibre p hlift hfac ρ).deRham.points ⊗ (Δ[1] : SSet.{u + 1}) ⟶ nerve C :=
  ClassicalPrestack.deRhamPoints (operationFibre p hlift hfac ρ) ▷ _ ≫
    InfinityCat.nerveHomotopy (transportTransformation p hlift hfac f)

/-- The operations under the path are the map of operations. -/
theorem transportPath_fst {ρ σ : Operation π} (f : ρ ⟶ σ) :
    transportPath hlift hfac f ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
  have key : InfinityCat.nerveHomotopy (transportTransformation p hlift hfac f) ≫
      smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) =
        snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
    ext n ⟨s, t⟩
    exact (Functor.assoc _ _ _).trans (congrArg
      ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' s ⋙ ·)
      (transformationFunctor_fst hlift hfac f))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans ?_)
  rfl

include hc hW in
/-- **Transport lifts a map of operations**: it gives a map of the prestacks of points with paths
to it over the map of operations, constant in the algebras. -/
theorem exists_operationPrestackMap_transport {ρ σ : Operation π} (f : ρ ⟶ σ) :
    ∃ L : operationPoints ω ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W,
      L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
        L ≫ a = fst _ _ ≫ operationPoints.base ω a ρ ∧ ι₀ ≫ L = pullback.snd _ _ ∧
          ι₁ ≫ L = Prestack.Hom.points ((operationFibreIso hlift hfac hc hW ρ).inv ≫
            ClassicalPrestack.deRhamMap (operationTransport p hlift hfac f) ≫
              (operationFibreIso hlift hfac hc hW σ).hom) ≫ pullback.snd _ _ := by
  let e := operationFibreIso hlift hfac hc hW ρ
  let e' := operationFibreIso hlift hfac hc hW σ
  let T := ClassicalPrestack.deRhamMap (operationTransport p hlift hfac f)
  let F := operationFibre p hlift hfac ρ
  have hp := transportPath_fst hlift hfac f
  have hs : transportPath hlift hfac f ≫ nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) =
      fst _ _ ≫ F.deRham.proj ≫ animatedAlgebras.reducedPiZero k := by
    have key : InfinityCat.nerveHomotopy (transportTransformation p hlift hfac f) ≫
        nerveMap (p ⋙ CategoryTheory.Prod.snd _ _) = fst _ _ ≫ F.pointsProjection := by
      ext n ⟨s, t⟩
      exact (Functor.assoc _ _ _).trans (congrArg
        ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' s ⋙ ·)
        (transformationFunctor_snd hlift hfac f))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans ?_)
    refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans (isPullback_fibreProduct F.pointsProjection
      (animatedAlgebras.reducedPiZero k)).w
  let L₀ : F.deRham.points ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W := hc.lift (transportPath hlift hfac f)
    (lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) (fst _ _ ≫ F.deRham.proj)) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [hp]
        rfl
      · simp [hs])
  have hωc : c ≫ smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _) = ω := by
    have h := congrArg (· ≫ fst _ _) hc.w
    simpa using h
  have h₂ : L₀ ≫ lift ω a = lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
      (fst _ _ ≫ F.deRham.proj) := hc.lift_snd _ _ _
  have h₂ω : L₀ ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
    have h := congrArg (· ≫ fst _ _) h₂
    simpa using h
  have h₂a : L₀ ≫ a = fst _ _ ≫ F.deRham.proj := by
    have h := congrArg (· ≫ snd _ _) h₂
    simpa using h
  have hinv : Prestack.Hom.points e.inv ≫ Prestack.Hom.points e.hom = 𝟙 _ :=
    congrArg (fun m => Prestack.Hom.points m) e.inv_hom_id
  refine ⟨Prestack.Hom.points e.inv ▷ _ ≫ L₀, ?_, ?_, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂ω).trans ?_)
    rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂a).trans ?_)
    refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    exact Prestack.Hom.points_proj e.inv
  · refine points_hom_ext hc ?_ ?_ ?_
    · refine (congrArg (fun m => ι₀ ≫ Prestack.Hom.points e.inv ▷ _ ≫ m)
        (hc.lift_fst _ _ _)).trans (Eq.trans ?_ ((congrArg (· ≫ pullback.snd _ ω ≫ c) hinv).trans
          (Category.id_comp _)))
      refine Eq.trans ?_ ((congrArg (Prestack.Hom.points e.inv ≫ ·)
        (operationFibreIso_hom_chains hlift hfac hc hW ρ)).symm.trans (Category.assoc _ _ _).symm)
      exact congrArg (fun m => Prestack.Hom.points e.inv ≫ ClassicalPrestack.deRhamPoints F ≫ m)
        (InfinityCat.ι₀_nerveHomotopy (transportTransformation p hlift hfac f))
    · refine ((congrArg (fun m => ι₀ ≫ Prestack.Hom.points e.inv ▷ _ ≫ m) h₂ω).trans ?_).trans
        pullback.condition
      refine (show _ = ι₀ ≫ snd (operationPoints ω ρ) _ ≫
        SSet.yonedaEquiv.symm (nerve.edgeMk f).edge from rfl).trans ((ι₀_snd_assoc _ _).trans ?_)
      rw [SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq]
      exact (SSet.comp_const _ _).symm
    · refine (congrArg (fun m => ι₀ ≫ Prestack.Hom.points e.inv ▷ _ ≫ m) h₂a).trans ?_
      exact Prestack.Hom.points_proj e.inv
  · refine points_hom_ext hc ?_ ?_ ?_
    · refine (congrArg (fun m => ι₁ ≫ Prestack.Hom.points e.inv ▷ _ ≫ m)
        (hc.lift_fst _ _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (fun m => Prestack.Hom.points e.inv ≫ Prestack.Hom.points T ≫ m)
        (operationFibreIso_hom_chains hlift hfac hc hW σ)).symm
      exact congrArg (fun m => Prestack.Hom.points e.inv ≫ ClassicalPrestack.deRhamPoints F ≫ m)
        (InfinityCat.ι₁_nerveHomotopy (transportTransformation p hlift hfac f))
    · refine (congrArg (fun m => ι₁ ≫ Prestack.Hom.points e.inv ▷ _ ≫ m) h₂ω).trans ?_
      refine Eq.trans ?_ (congrArg (Prestack.Hom.points (e.inv ≫ T ≫ e'.hom) ≫ ·)
        pullback.condition)
      refine (show _ = ι₁ ≫ snd (operationPoints ω ρ) _ ≫
        SSet.yonedaEquiv.symm (nerve.edgeMk f).edge from rfl).trans ((ι₁_snd_assoc _ _).trans ?_)
      rw [SSet.const_comp, yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq]
      exact ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)).symm
    · refine (congrArg (fun m => ι₁ ≫ Prestack.Hom.points e.inv ▷ _ ≫ m) h₂a).trans ?_
      refine (Prestack.Hom.points_proj e.inv).trans ?_
      exact (Prestack.Hom.points_proj (e.inv ≫ T ≫ e'.hom)).symm

end Points

end LanglandsSpectral
