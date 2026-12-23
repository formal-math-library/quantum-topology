import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.TensorUnit
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnaryEdges
import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.InfinityCat.CatTransfer.EdgeEnds
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.FurtherNotions.GluedExcision.EquivalentCocones

/-!
# Operations without inputs among presentable infinity-categories

An operation without inputs of the operad of presentable infinity-categories is an object of its
target.  Two objects `s` of `T` and `y` of `C` give equivalent operations if an equivalence of `T`
with `C` takes `s` to `y`.

## Main results

* `InfinityCat.vertexIso_nullaryOperations`: equivalent operations without inputs.
* `InfinityCat.PrLTensor.exists_objectOperation_eq`: the operations are the objects.
* `InfinityCat.PrLTensor.vertexIso_objectOperation`: equivalent objects.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

/-- The values of the map of an edge at the edges of the interval. -/
theorem yonedaEquiv_symm_app_interval {S : SSet.{u}} {x y : S _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.edge 1 0 1 zero_le_one) = e.edge ∧
      (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.edge 1 0 0 le_rfl) = S.σ 0 x ∧
        (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.edge 1 1 1 le_rfl) = S.σ 0 y := by
  obtain ⟨h₀, h₁⟩ := CatTransfer.symm_app_vertex e
  have key (i : Fin 2) : (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.edge 1 i i le_rfl) =
      S.σ 0 ((SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i)) :=
    (congrArg _ (by ext t; fin_cases t <;> rfl)).trans (σ_naturality_apply _ _ _)
  refine ⟨(congrArg _ (by ext t; fin_cases t <;> rfl)).trans (SSet.yonedaEquiv_symm_app_id e.edge),
    (key 0).trans (congrArg _ h₀), (key 1).trans (congrArg _ h₁)⟩

/-- Two operations without inputs are equivalent if an invertible edge between their targets carries
the first to the second. -/
theorem vertexIso_nullaryOperations {P : SSet.{u}} {q : P ⟶ NFin.{u}} [Quasicategory P]
    [InnerFibration q] {η η' : (nullaryOperations q : SSet.{u}) _⦋0⦌} {z y y' : P _⦋0⦌}
    {c : Edge z y} {c' : Edge z y'} {b : Edge y y'}
    (hc : (homVertexEquiv Δ[1] P).symm η.1 = SSet.yonedaEquiv.symm c.edge)
    (hc' : (homVertexEquiv Δ[1] P).symm η'.1 = SSet.yonedaEquiv.symm c'.edge)
    (σ : Edge.CompStruct c b c') (hb : IsInvertibleEdge b)
    (hq : q.app _ b.edge = NFin.{u}.σ 0 (q.app _ y)) : SSet.VertexIso _ η η' := by
  obtain ⟨H, h₁, h₂⟩ := exists_square_map (Edge.CompStruct.idComp c') σ
  have ec : H.app _ (unitSquareEdge 0 0 1 0).edge = c.edge :=
    ((unitSquareTriangle 1 0).map H).d₂.symm.trans ((congrArg (P.δ 2) h₂).trans σ.d₂)
  have eb : H.app _ (unitSquareEdge 1 0 1 1).edge = b.edge :=
    ((unitSquareTriangle 1 0).map H).d₀.symm.trans ((congrArg (P.δ 0) h₂).trans σ.d₀)
  have ez : H.app _ (unitSquareEdge 0 0 0 1).edge = (Edge.id z).edge :=
    ((unitSquareTriangle 0 1).map H).d₂.symm.trans
      ((congrArg (P.δ 2) h₁).trans (Edge.CompStruct.idComp c').d₂)
  have ec' : H.app _ (unitSquareEdge 0 1 1 1).edge = c'.edge :=
    ((unitSquareTriangle 0 1).map H).d₀.symm.trans
      ((congrArg (P.δ 0) h₁).trans (Edge.CompStruct.idComp c').d₀)
  have hη : SSet.yonedaEquiv.symm c.edge ≫ q = unitArrow := by
    rw [← hc, ← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 η.2,
      Equiv.symm_apply_apply]
  have hη' : SSet.yonedaEquiv.symm c'.edge ≫ q = unitArrow := by
    rw [← hc', ← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 η'.2,
      Equiv.symm_apply_apply]
  obtain ⟨c₁, c₀, c₂⟩ := yonedaEquiv_symm_app_interval c
  have hH : H ≫ q = fst _ _ ≫ unitArrow := by
    rw [← hη]
    refine nerve_square_ext ?_ ?_ ?_ ?_
    · exact congrArg (q.app _) (ec.trans c₁.symm)
    · exact (congrArg (q.app _) eb).trans (hq.trans
        ((congrArg (q.app _) c₂).trans (σ_naturality_apply _ _ _)).symm)
    · exact congrArg (q.app _) (ez.trans c₀.symm)
    · refine (congrArg (q.app _) ec').trans (Eq.trans ?_ (congrArg (q.app _) c₁).symm)
      have h := congrArg SSet.yonedaEquiv (hη'.trans hη.symm)
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] at h
  have hinv (k : (Δ[1] : SSet.{u}) _⦋0⦌) :
      P.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    have h : SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ H) =
        H.app _ (unitSquareEdge i 0 i 1 le_rfl zero_le_one).edge := by
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (H.app _) (Prod.ext (asOrderHom_injective fun l => by fin_cases l <;> rfl)
        (asOrderHom_injective fun l => by fin_cases l <;> rfl))
    rw [h]
    match i with
    | 0 => exact ez ▸ (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id z)
    | 1 => exact eb ▸ (isInvertibleEdge_iff_edge _).1 hb
  let E := Edge.mk' (SSet.yonedaEquiv (curry H))
  have hE : uncurry (SSet.yonedaEquiv.symm E.edge) = H := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  obtain ⟨e₀, e₁⟩ := CatTransfer.homVertexEquiv_symm_ends E
  rw [hE] at e₀ e₁
  obtain ⟨ε, hε, hεi⟩ := exists_invertible_fibre_edge (q := (ihom (Δ[1] : SSet.{u})).map q)
    (s := homVertexEquiv (Δ[1] : SSet.{u}) NFin.{u} unitArrow) (f := E)
    ((isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_curry_of_components H hinv)) (by
      have h : curry H ≫ (ihom (Δ[1] : SSet.{u})).map q =
          SSet.const (homVertexEquiv (Δ[1] : SSet.{u}) NFin.{u} unitArrow) := by
        rw [← MonoidalClosed.curry_natural_right, hH]
        ext m t
        apply Functor.functorHom_ext
        intro Y f
        rfl
      change ((ihom (Δ[1] : SSet.{u})).map q).app _ (SSet.yonedaEquiv (curry H)) = _
      rw [← SSet.yonedaEquiv_comp, h]
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => ((ihom (Δ[1] : SSet.{u})).obj NFin.{u}).map f.op _)
        (SimplexCategory.isTerminalZero.hom_ext _ _))
  have h₀ : ι₀ ≫ H = (homVertexEquiv Δ[1] P).symm η.1 := by
    rw [hc]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← ec, SSet.yonedaEquiv_comp]
    exact congrArg (H.app _) (Prod.ext (asOrderHom_injective fun l => by fin_cases l <;> rfl)
      (asOrderHom_injective fun l => by fin_cases l <;> rfl))
  have h₁ : ι₁ ≫ H = (homVertexEquiv Δ[1] P).symm η'.1 := by
    rw [hc']
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← ec', SSet.yonedaEquiv_comp]
    exact congrArg (H.app _) (Prod.ext (asOrderHom_injective fun l => by fin_cases l <;> rfl)
      (asOrderHom_injective fun l => by fin_cases l <;> rfl))
  have hs : (nullaryOperations q : SSet.{u}).δ 1 ε = η := Subtype.ext
    ((congrArg (((ihom (Δ[1] : SSet.{u})).obj P).δ 1) hε).trans
      ((homVertexEquiv Δ[1] P).symm.injective (e₀.symm.trans h₀)))
  have ht : (nullaryOperations q : SSet.{u}).δ 0 ε = η' := Subtype.ext
    ((congrArg (((ihom (Δ[1] : SSet.{u})).obj P).δ 0) hε).trans
      ((homVertexEquiv Δ[1] P).symm.injective (e₁.symm.trans h₁)))
  have h := nonempty_hoIso_of_edge _ hεi
  rw [← hs, ← ht]
  exact h

namespace PrLTensor

/-- The edge of an operation without inputs. -/
theorem proj_app_operation (η : (nullaryOperations proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    proj.{w, u}.app _ (SSet.yonedaEquiv ((homVertexEquiv (Δ[1] : SSet.{u + 1}) _).symm η.1)) =
      (NFin.fold.{u + 1} 0).edge := by
  rw [← SSet.yonedaEquiv_comp, ← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 η.2,
    Equiv.symm_apply_apply, unitArrow, Equiv.apply_symm_apply]

/-- Every morphism from an empty family to a family with one member is an object of it. -/
theorem exists_objectEdge_eq {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y)
    (hX : X.1 = 0) (hY : Y.1 = 1) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (hC : IsPresentable.{w} C) (y : C _⦋0⦌),
      (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f) = objectEdge hC y := by
  obtain ⟨m, X⟩ := X
  obtain ⟨n, Y⟩ := Y
  obtain rfl : m = 0 := hX
  obtain rfl : n = 1 := hY
  obtain rfl : X = Fin.elim0 := Subsingleton.elim _ _
  obtain ⟨T, rfl⟩ : ∃ T, Y = fun _ => T :=
    ⟨Y 0, funext fun j => congrArg Y (Subsingleton.elim j 0)⟩
  obtain ⟨C, hQ, hC⟩ := T
  let v : (piSSet fun i : {i : Fin 0 // CatFamily.index f.1 i = some (0 : Fin 1)} =>
    ((Fin.elim0 : Fin 0 → PresentableObj.{w, u}) i.1).carrier) _⦋0⦌ := fun i => i.1.elim0
  let y : C _⦋0⦌ := (CatFamily.operation f.1 (0 : Fin 1)).app _ v
  refine ⟨C, hQ, hC, y, congrArg (fun g => (CoherentNerve.ofNerve
    PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
      (Subtype.ext (CatFamily.hom_ext_of_operation (funext fun i => i.elim0) fun j c x => ?_))⟩
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  let g : op ⦋0⦌ ⟶ c := (SimplexCategory.const c.unop ⦋0⦌ 0).op
  refine Eq.trans (b := C.map g y) ?_ (Eq.symm ?_)
  · refine (congrArg ((CatFamily.operation f.1 (0 : Fin 1)).app c) ?_).trans
      (NatTrans.naturality_apply (CatFamily.operation f.1 (0 : Fin 1)) g v)
    exact funext fun i => i.1.elim0
  · exact ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk _ _ _) c) _

/-- **Every operation without inputs is an object** of its target. -/
theorem exists_objectOperation_eq (η : (nullaryOperations proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (hC : IsPresentable.{w} C) (y : C _⦋0⦌),
      η = objectOperation hC y := by
  let E := SSet.yonedaEquiv ((homVertexEquiv (Δ[1] : SSet.{u + 1}) PrLTensor.{w, u}).symm η.1)
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : PresentableFamily.subcategory.{w, u}.Obj) (f : X ⟶ Y),
      E = (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f) := ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ E⟩
  have h := (proj_app_edge_ofNerve f).symm.trans ((congrArg _ hf.symm).trans (proj_app_operation η))
  obtain ⟨C, hQ, hC, y, hy⟩ := exists_objectEdge_eq f
    (congrArg (fun s : ComposableArrows FinPtd.{u + 1} 1 => (s.obj 0).down) h)
    (congrArg (fun s : ComposableArrows FinPtd.{u + 1} 1 => (s.obj 1).down) h)
  exact ⟨C, hQ, hC, y, Subtype.ext ((Equiv.symm_apply_eq _).1
    ((Equiv.eq_symm_apply SSet.yonedaEquiv).2 (hf.trans hy)))⟩

/-- The morphism of families with one member that a functor gives. -/
def functorHom {T C : PresentableObj.{w, u}} (φ : T.carrier ⟶ C.carrier)
    (hφ : SSet.PreservesSmallColimits.{w} φ) :
    PresentableFamily.single T ⟶ PresentableFamily.single C :=
  familyHom (fun _ : Fin 1 => T) (fun _ : Fin 1 => C) (fun _ => some (0 : Fin 1))
    (fun j => piSSetProj (X := fun _ : {i : Fin 1 //
      (fun _ : Fin 1 => some (0 : Fin 1)) i = some j} => T.carrier)
        ⟨0, congrArg some (Subsingleton.elim _ _)⟩ ≫ φ) fun j q x => by
      obtain rfl : q = ⟨0, congrArg some (Subsingleton.elim _ _)⟩ := Subsingleton.elim _ _
      rw [← Category.assoc, piSSetInsert_proj_self, Category.id_comp]
      exact hφ

/-- A functor carries the morphism of an object to that of its value. -/
theorem objectHom_comp_functorHom {T C : PresentableObj.{w, u}} (s : T.carrier _⦋0⦌)
    (φ : T.carrier ⟶ C.carrier) (hφ : SSet.PreservesSmallColimits.{w} φ) :
    objectHom T s ≫ functorHom φ hφ = objectHom C (φ.app _ s) := by
  refine Subtype.ext (CatFamily.hom_ext_of_operation (funext fun i => i.elim0) fun j c x => ?_)
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine (CatFamily.operation_comp_app _ _ _ c x).trans ?_
  refine (ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk _ _ _) c) _).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app
    (CatFamily.operation_homMk _ _ _) c) _).symm
  have key (z) : (CatFamily.operation (objectHom T s).1 (0 : Fin 1)).app c z =
      T.carrier.map (SimplexCategory.const c.unop ⦋0⦌ 0).op s :=
    ConcreteCategory.congr_hom (congr_app (CatFamily.operation_homMk _ _ _) c) z
  refine Eq.trans ?_ (NatTrans.naturality_apply φ (SimplexCategory.const c.unop ⦋0⦌ 0).op s)
  exact congrArg (φ.app c) (key ((CatFamily.restrictInputs
    (PresentableFamily.toCatFamily emptyFamily) (CatFamily.index (objectHom T s).1)
      (CatFamily.index (functorHom φ hφ).1) (0 : Fin 1) ⟨(0 : Fin 1), rfl⟩).app c x))

/-- **The pair of a presentable infinity-category and an object, up to equivalence, determines the
operation without inputs** up to equivalence. -/
theorem vertexIso_objectOperation {T C : SSet.{u}} [T.Quasicategory] [C.Quasicategory]
    (hT : IsPresentable.{w} T) (hC : IsPresentable.{w} C) {ψ : T ⟶ C} (hψ : IsEquivalence ψ)
    {s : T _⦋0⦌} {y : C _⦋0⦌} (h : SSet.VertexIso _ (ψ.app _ s) y) :
    SSet.VertexIso (nullaryOperations proj.{w, u} : SSet.{u + 1}) (objectOperation hT s)
      (objectOperation hC y) := by
  obtain ⟨φ, hφ, rfl⟩ : ∃ φ : T ⟶ C, IsEquivalence φ ∧ φ.app _ s = y := by
    obtain ⟨i⟩ := h
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    have : Mono (SSet.const s : (Δ[0] : SSet.{u}) ⟶ T) :=
      stdSimplex.isTerminalObj₀.mono_from _
    obtain ⟨φ, hφ, hψφ⟩ := FurtherNotions.GluedExcision.exists_comp_eq_of_areNaturallyEquivalent
      (SSet.const s : (Δ[0] : SSet.{u}) ⟶ T) (f := ψ) (a := SSet.const y)
      (by rw [SSet.const_comp]; exact areNaturallyEquivalent_const_of_edge e he)
    let k : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    exact ⟨φ, hψ.of_areNaturallyEquivalent hψφ,
      (congrArg (φ.app _) (const_app_vertex s k)).symm.trans
        ((ConcreteCategory.congr_hom (congr_app hφ (op ⦋0⦌)) k).trans (const_app_vertex y k))⟩
  have hφc : SSet.PreservesSmallColimits.{w} φ := hφ.preservesSmallColimits
  have := innerFibration_proj.{w, u}
  let N := CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj
  let b : PresentableFamily.single (member hT) ⟶ PresentableFamily.single (member hC) :=
    functorHom (T := member hT) (C := member hC) φ hφc
  have hb : objectHom (member hT) s ≫ b = objectHom (member hC) (φ.app _ s) :=
    objectHom_comp_functorHom (T := member hT) (C := member hC) s φ hφc
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff _ _ _).2 hb
  have e₁ : (homVertexEquiv (Δ[1] : SSet.{u + 1}) PrLTensor.{w, u}).symm (objectOperation hT s).1 =
      SSet.yonedaEquiv.symm ((nerve.edgeMk (objectHom (member hT) s)).map N).edge :=
    Equiv.symm_apply_apply _ _
  have e₂ : (homVertexEquiv (Δ[1] : SSet.{u + 1}) PrLTensor.{w, u}).symm
      (objectOperation hC (φ.app _ s)).1 =
      SSet.yonedaEquiv.symm ((nerve.edgeMk (objectHom (member hC) (φ.app _ s))).map N).edge :=
    Equiv.symm_apply_apply _ _
  have e₃ : IsInvertibleEdge ((nerve.edgeMk b).map N) := by
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      ((isInvertibleEdge_single_iff b rfl).2 ?_)
    have h : CatFamily.operation b.1 (0 : Fin 1) = piSSetProj (X := fun _ : {i : Fin 1 //
      (fun _ : Fin 1 => some (0 : Fin 1)) i = some (0 : Fin 1)} => T) ⟨0, rfl⟩ ≫ φ :=
      CatFamily.operation_homMk _ _ _
    refine cast (congrArg IsEquivalence (Eq.symm ?_)) hφ
    refine (congrArg ((piSSetLift (X := fun _ : {i : Fin 1 //
      (fun _ : Fin 1 => some (0 : Fin 1)) i = some (0 : Fin 1)} => T) fun _ => 𝟙 T) ≫ ·) h).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ) (piSSetLift_proj _ _)).trans (Category.id_comp φ))
  have e₄ : proj.{w, u}.app _ ((nerve.edgeMk b).map N).edge = NFin.{u + 1}.σ 0
      (proj.{w, u}.app _ (N.app _ (nerveEquiv.symm (PresentableFamily.single (member hT))))) := by
    refine (proj_app_edge_ofNerve b).trans ?_
    refine Eq.trans ?_ (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{u + 1} 1)).symm
    exact congrArg (fun f => ComposableArrows.mk₁ (X₀ := FinPtd.of.{u + 1} 1) (X₁ := FinPtd.of 1) f)
      (funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  exact vertexIso_nullaryOperations e₁ e₂ (σ.map N) e₃ e₄

end PrLTensor

end InfinityCat
