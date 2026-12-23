import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift
import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion
import Canon.Lemmas.InfinityCat.CommutativeModules.Over
import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily

/-!
# A module at one point and the algebra at the others

Let `N` be a module over a commutative algebra `A`.  Every pointed finite set with a marked point
carries the object of `Mod_A(C)^⊗` with the module `N` at the marked point and with `A` at the
others: its value at a semi-inert map is the value of `N` at the image of the marked point.

## Main definitions

* `InfinityCat.MarkedPointed.push`: a marked point pushed along a semi-inert map.
* `InfinityCat.MarkedPointed.values`: the values of a module.

## Main results

* `InfinityCat.MarkedPointed.exists_isPlacing`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MarkedPointed

/-- A marked point pushed along squares. -/
theorem push_triangle {c a a' b b' d d' : FinPtd.{u}} (x : c ⟶ a) (x' : c ⟶ a') (g : a ⟶ a')
    (hx : x ≫ g = x') (e : a = b) (e' : a' = b') (h : b ⟶ b')
    (hg : g = eqToHom e ≫ h ≫ eqToHom e'.symm) (s : b ⟶ d) (s' : b' ⟶ d') (k : d ⟶ d')
    (hs : h ≫ s' = s ≫ k) : (x ≫ eqToHom e ≫ s) ≫ k = x' ≫ eqToHom e' ≫ s' := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
  subst hg hx
  simp only [Category.assoc, hs]

/-- The marked points of a chain pushed along a chain of semi-inert maps. -/
def push :
    (matchedPairs target.{u} semiInertArrows.source : SSet.{u}) ⟶ nerve MarkedPointed.{u} where
  app d := ↾fun p ↦
    let y : ComposableArrows MarkedPointed.{u} d.unop.len := p.1.1
    let s : ComposableArrows FinPtd.SemiInertArrow.{u} d.unop.len := p.1.2
    let h : y ⋙ Under.forget _ = s ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc := p.2
    { obj := fun k ↦ Under.mk
        ((y.obj k).hom ≫ eqToHom (Functor.congr_obj h k) ≫ (s.obj k).obj.hom)
      map := fun g ↦ Under.homMk (s.map g).hom.right
        (push_triangle _ _ _ (Under.w (y.map g)) _ _ _ (Functor.congr_hom h g) _ _ _
          (Arrow.w (s.map g).hom))
      map_id := fun k ↦ Under.UnderMorphism.ext (congrArg (fun g ↦ g.hom.right) (s.map_id k))
      map_comp := fun f g ↦
        Under.UnderMorphism.ext (congrArg (fun g ↦ g.hom.right) (s.map_comp f g)) }
  naturality _ _ _ := rfl

/-- The pushed points lie in the targets of the semi-inert maps. -/
theorem push_target : push.{u} ≫ target =
    (matchedPairs target semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target :=
  rfl

/-- Every pointed set marked at the base point. -/
def unmarked : NFin.{u} ⟶ nerve MarkedPointed.{u} :=
  nerveMap
    { obj := fun T ↦ Under.mk (show FinPtd.of.{u} 1 ⟶ T from fun _ ↦ none)
      map := fun f ↦ Under.homMk f }

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  (N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌)

/-- The chain of a module is constant. -/
theorem chain_eq_const : N.1.1.chain = const (NFin.pt 1) :=
  yonedaEquiv.injective (((vertex_mem_fibre_iff _ _ _).1 N.2).trans (yonedaEquiv_const _).symm)

/-- The values of a module at the maps out of `⟨1⟩`. -/
noncomputable def values : nerve MarkedPointed.{u} ⟶ C :=
  Subcomplex.lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (nerveMap toArrows.{u}))
    (by
      rintro Δ _ ⟨s, rfl⟩
      exact mem_matchedPairs_congr (chain_eq_const N).symm (mem_matchedPairs_toArrows _ s)) ≫
    N.1.1.map

/-- The values lie over the targets. -/
theorem values_comp : values N ≫ q = target :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) N.1.1.map_proj)

/-- The values at null maps are those of the algebra. -/
theorem values_null {d : SimplexCategoryᵒᵖ} (x : (nerve MarkedPointed.{u}).obj d)
    (hx : x ∈ null.obj d) :
    (values N).app d x = (algebraSection q A).app d (target.app d x) := by
  have hA : N.1.1.algebra = const A :=
    yonedaEquiv.injective (((vertex_mem_fibre_iff _ _ _).1 N.1.2).trans (yonedaEquiv_const _).symm)
  refine (N.1.1.map_null d ⟨((const (stdSimplex.obj₀Equiv.symm 0) :
      nerve MarkedPointed.{u} ⟶ Δ[0]).app d x, (nerveMap toArrows).app d x),
    mem_matchedPairs_congr (chain_eq_const N).symm (mem_matchedPairs_toArrows _ x)⟩ hx).trans ?_
  rw [hA]
  rfl

/-- The values send inert maps to coCartesian edges. -/
theorem isInertPreserving_values : IsInertPreserving q (values N) := fun _ he ↦
  N.1.1.map_inert (stdSimplex.obj₀Equiv.symm 0) _
    (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) he

/-- The values at the base points are the algebra. -/
theorem unmarked_values : unmarked ≫ values N = algebraSection q A :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ values_null N _ fun _ _ ↦ rfl

/-- The values of a module, by the values at the maps out of `⟨1⟩`. -/
theorem map_eq_values {Δ : SimplexCategoryᵒᵖ}
    (p : (matchedPairs N.1.1.chain semiInertArrows.source : SSet.{u}).obj Δ)
    (p' : (matchedPairs (const (NFin.pt.{u} 1) : Δ[0] ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}).obj Δ) (h : p.1 = p'.1) :
    N.1.1.map.app Δ p = (values N).app Δ (ofMatched.app Δ p') :=
  congrArg (N.1.1.map.app Δ) (Subtype.ext (h.trans (Prod.ext
    (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
    (ofMatched_comp_toArrows p').symm)))

variable {N} in
/-- A map places a module `N` at the marked points: it lies over the pointed sets and has, at a
semi-inert map, the value of `N` at the image of the marked point. -/
def IsPlacing (V : nerve MarkedPointed.{u} ⟶ C)
    (F : nerve MarkedPointed.{u} ⟶ (commutativeModulesOver q A : SSet.{u})) : Prop :=
  F ≫ commutativeModulesOver.proj q A = target ∧
    ∀ (n : SimplexCategoryᵒᵖ) (y : (nerve MarkedPointed.{u}).obj n) (Δ : SimplexCategoryᵒᵖ)
      (p : (matchedPairs (CommutativeModuleSimplex.chain (F.app n y).1)
        semiInertArrows.source : SSet.{u}).obj Δ)
      (p' : (matchedPairs target semiInertArrows.source : SSet.{u}).obj Δ),
      p'.1 = ((SSet.yonedaEquiv.symm y).app Δ p.1.1, p.1.2) →
        (CommutativeModuleSimplex.map (F.app n y).1).app Δ p = V.app Δ (push.app Δ p')

/-- **A module at the marked point.**  A module over `A` gives, at every pointed set with a marked
point, the object of `Mod_A(C)^⊗` with this module at the marked point and `A` at the others. -/
theorem exists_isPlacing :
    ∃ F : nerve MarkedPointed.{u} ⟶ (commutativeModulesOver q A : SSet.{u}),
      IsPlacing (values N) F := by
  have hsec : IsOperadMap (𝟙 NFin.{u}) q (unmarked ≫ values N) :=
    (congrArg (IsOperadMap _ _) (unmarked_values N)).mpr (isOperadMap_algebraSection q A)
  have hA : algebraOfOperadMap hsec = A :=
    Subtype.ext ((congrArg (homVertexEquiv _ _) (unmarked_values N)).trans
      (Equiv.apply_symm_apply _ _))
  have key : ∀ B, B = A → (∃ F : nerve MarkedPointed.{u} ⟶ (commutativeModulesOver q B : SSet.{u}),
      IsPlacing (values N) F) →
      ∃ F : nerve MarkedPointed.{u} ⟶ (commutativeModulesOver q A : SSet.{u}),
        IsPlacing (values N) F := by
    rintro B rfl h
    exact h
  refine key _ hA ⟨commutativeModules.insertion push unmarked (values N)
    ((congrArg (push ≫ ·) (values_comp N)).trans push_target)
    (fun Δ p hp ↦ ?_) (fun x p _ hp ↦ isInertPreserving_values N _ hp) hsec,
    commutativeModules.insertion_proj _ _ _ _ _ _ _, fun n y Δ p p' h ↦
      congrArg (fun z ↦ (values N).app Δ (push.app Δ z)) (Subtype.ext h.symm)⟩
  exact (values_null N _ fun i ↦ (hp i).comp_left.comp_left).trans
    (congrArg (fun φ : NFin.{u} ⟶ C ↦ φ.app Δ (semiInertArrows.target.app Δ p.1.2))
      (unmarked_values N)).symm

variable (A) in
/-- The regular module is the algebra at `⟨1⟩`. -/
theorem regularAlgebra_app_pt_one :
    (regularAlgebra q A).app _ (NFin.pt 1) = (regularModule q A).1 :=
  Subtype.ext (congrArg (regularAlgebraSimplex q A)
    ((Equiv.symm_apply_eq _).2 (yonedaEquiv_const _).symm))

variable {N} {F : nerve MarkedPointed.{u} ⟶ (commutativeModulesOver q A : SSet.{u})}

/-- The chain of a placed module. -/
theorem IsPlacing.chain_eq {V : nerve MarkedPointed.{u} ⟶ C} (h : IsPlacing V F)
    {n : SimplexCategoryᵒᵖ} (y : (nerve MarkedPointed.{u}).obj n) :
    CommutativeModuleSimplex.chain (F.app n y).1 = SSet.yonedaEquiv.symm y ≫ target :=
  SSet.yonedaEquiv.injective ((congrArg (fun φ ↦ φ.app n y) h.1).trans
    ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (target.app n) (Equiv.apply_symm_apply SSet.yonedaEquiv y))).symm)

/-- The values of a placed module. -/
theorem IsPlacing.map_eq {V : nerve MarkedPointed.{u} ⟶ C} (h : IsPlacing V F)
    {n : SimplexCategoryᵒᵖ} (y : (nerve MarkedPointed.{u}).obj n) {Δ : SimplexCategoryᵒᵖ}
    (p : (matchedPairs (CommutativeModuleSimplex.chain (F.app n y).1)
      semiInertArrows.source : SSet.{u}).obj Δ) :
    (CommutativeModuleSimplex.map (F.app n y).1).app Δ p = V.app Δ (push.app Δ
      ⟨((SSet.yonedaEquiv.symm y).app Δ p.1.1, p.1.2),
        (congrArg (fun φ : stdSimplex.{u}.obj n.unop ⟶ NFin.{u} ↦ φ.app Δ p.1.1)
          (h.chain_eq y)).symm.trans p.2⟩) :=
  h.2 n y Δ p _ rfl

/-- The algebra of an object over `A`. -/
theorem algebra_eq {n : SimplexCategoryᵒᵖ} (x : (commutativeModulesOver q A : SSet.{u}).obj n) :
    CommutativeModuleSimplex.algebra x.1 = const A :=
  SSet.yonedaEquiv.injective
    (congrArg (fun φ ↦ φ.app n x) (fibre_ι_comp (commutativeModules.toAlgebras q) A))

/-- At the marked pointed set `⟨1⟩` the placed module is the module. -/
theorem IsPlacing.base_eq (h : IsPlacing (values N) F) : F.app _ base = N.1 := by
  refine Subtype.ext (CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' e ↦ ?_)
  · refine (h.chain_eq base).trans (Eq.trans ?_ (chain_eq_const N).symm)
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (Eq.trans ?_ (yonedaEquiv_const _).symm))
    exact (congrArg (target.app _) (Equiv.apply_symm_apply SSet.yonedaEquiv base)).trans
      (ComposableArrows.ext₀ rfl)
  · exact (algebra_eq _).trans (algebra_eq N.1).symm
  · refine (h.map_eq base p).trans (Eq.trans ?_ (map_eq_values N p'
      ⟨p'.1, mem_matchedPairs_congr (chain_eq_const N) p'.2⟩ rfl).symm)
    refine congrArg ((values N).app Δ) ?_
    obtain ⟨⟨θ, s⟩, hp⟩ := p
    obtain ⟨_, hp'⟩ := p'
    obtain rfl := e
    refine CategoryTheory.Functor.hext (fun k ↦ ?_) fun k l g ↦ ?_
    · rfl
    · rfl

/-- Placed at the base points the module is the algebra. -/
theorem IsPlacing.unmarked_comp (h : IsPlacing (values N) F) :
    unmarked ≫ F = regularAlgebra q A := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun T ↦ Subtype.ext ?_
  refine CommutativeModuleSimplex.ext ?_ (algebra_eq _) fun Δ p p' e ↦ ?_
  · refine (h.chain_eq _).trans (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_))
    exact (congrArg (target.app n) (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv T).symm
  · refine (h.map_eq _ p).trans ((values_null N _ fun _ _ ↦ rfl).trans
      (congrArg (fun z ↦ (algebraSection q A).app Δ (semiInertArrows.target.app Δ z.2)) e))

/-- A placed module has coCartesian edges over the inert maps. -/
theorem IsPlacing.isCoCartesianEdge [InnerFibration q] (h : IsPlacing (values N) F)
    (e : (nerve MarkedPointed.{u}) _⦋1⦌) (he : NFin.IsInertEdge (target.app _ e)) :
    IsCoCartesianEdge (commutativeModulesOver.proj q A) (F.app _ e) := by
  have hp : (commutativeModulesOver.proj q A).app _ (F.app _ e) = target.app _ e :=
    congrArg (fun φ ↦ φ.app _ e) h.1
  refine IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q A)
    (commutativeModules.isCoCartesianEdge_proj_of_inert _ (hp.symm ▸ he) fun s hs hT ↦ ?_)
  obtain ⟨T, hT⟩ := hT
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective T
  refine (congrArg (IsCoCartesianEdge q) (h.map_eq e _)).mpr (isInertPreserving_values N _ ?_)
  exact (congrArg NFin.IsInertEdge hT).mpr fun j ↦ ⟨j, rfl, fun _ h ↦ Option.some.inj h⟩

end MarkedPointed

end InfinityCat
