import Canon.InfinityCat.PresentableOperations
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionRegular

/-!
# Maps into the truth values as an invariant of operations

The maps from a product of infinity-categories to the nerve of the truth values do not see natural
equivalences, the truth values being a poset.  So they give, with their pointwise
order, a map from the operad of presentable infinity-categories to the nerve of the opposite of
the category of partial orders, and equivalent nullary operations give isomorphic maps of such
orders.  This tells the operation of truth from the
operation of falsity.

## Main results

* `InfinityCat.Conjunction.characters`: the invariant.
* `InfinityCat.Conjunction.not_vertexIso_objectOperation_false_true`: falsity and truth are not
  equivalent as nullary operations.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat.Conjunction

open CatTransfer

/-- The maps of an infinity-category to the truth values. -/
def Character (X : CatObj.{u}) : Type u :=
  X.carrier ⟶ nerve Truth.{u}

/-- They are ordered pointwise. -/
instance (X : CatObj.{u}) : PartialOrder (Character X) :=
  PartialOrder.lift (fun g (x : X.carrier _⦋0⦌) =>
      nerveEquiv ((g : X.carrier ⟶ nerve Truth.{u}).app _ x))
    fun _ _ h => nerve_hom_ext fun x => nerveEquiv.injective (congrFun h x)

/-- Maps to the truth values, contravariantly in the infinity-category. -/
def characterFunctor : CatObj.{u} ⥤ PartOrd.{u}ᵒᵖ where
  obj X := op (PartOrd.of (Character X))
  map {X Y} f := (PartOrd.ofHom
    (OrderHom.mk (α := Character Y) (β := Character X)
      (fun g => ((show X.carrier ⟶ Y.carrier from f) ≫
        (show Y.carrier ⟶ nerve Truth.{u} from g) : _))
      fun _ _ h x => h ((show X.carrier ⟶ Y.carrier from f).app _ x))).op
  map_id _ := by
    refine Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun g => ?_)
    exact Category.id_comp (show _ ⟶ nerve Truth.{u} from g)
  map_comp _ _ := by
    refine Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun g => ?_)
    exact Category.assoc _ _ (show _ ⟶ nerve Truth.{u} from g)

/-- The map of a vertex of a function complex takes the value of evaluation. -/
theorem symm_app_eq_evalAt_app {A B : SSet.{w}} (x : A _⦋0⦌) (v : ((ihom A).obj B) _⦋0⦌) :
    ((homVertexEquiv A B).symm v).app _ x = (SSet.evalAt B x).app _ v := by
  rw [homVertexEquiv_symm_eq_lift_ev]
  exact congrArg₂ (fun (a : A _⦋0⦌) (b : ((ihom A).obj B) _⦋0⦌) =>
      ((ihom.ev A).app B).app (op ⦋0⦌) ((a, b) : (A ⊗ (ihom A).obj B) _⦋0⦌))
    (const_app_vertex (X := (ihom A).obj B) x v).symm (const_app_vertex (X := A) v x)

/-- Naturally equivalent functors agree after a map to the truth values. -/
theorem isConstantOnEdges_characterFunctor :
    CoherentNerve.IsConstantOnEdges characterFunctor.{u} := by
  intro X Y e
  refine Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun g => nerve_hom_ext fun x => ?_)
  have h := eq_of_isInvertibleEdge ((isInvertibleEdge_of_edge_eq rfl (e.2 (𝟙 ⦋1⦌)) :
    IsInvertibleEdge (Edge.mk' ((sHom X.carrier Y.carrier).map (𝟙 ⦋1⦌).op e.1))).map
      (SSet.evalAt Y.carrier x ≫ g))
  have key : ∀ v : (sHom X.carrier Y.carrier) _⦋0⦌,
      g.app _ (((homEquiv' X.carrier Y.carrier).symm v).app _ x) =
        (SSet.evalAt Y.carrier x ≫ g).app _ v :=
    fun v => congrArg (g.app _) (symm_app_eq_evalAt_app x v)
  refine (key _).trans (Eq.trans ?_ (key _).symm)
  rw [op_id, CategoryTheory.Functor.map_id_apply] at h
  simp only [Equiv.symm_symm]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h

/-- The invariant on the infinity-category of infinity-categories. -/
def characters : CatInfty.{u} ⟶ nerve PartOrd.{u}ᵒᵖ where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_characterFunctor d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_characterFunctor g.unop S

variable {D : Type (u + 1)} [Category.{u} D] {X : SSet.{u + 1}}
  (G : X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (nerve D))

/-- The value at an end of the arrows of a map to the arrows of a nerve. -/
def endMap (i : Fin 2) : X ⟶ nerve D :=
  G ≫ SSet.evalAt (nerve D) (stdSimplex.obj₀Equiv.symm i)

/-- The ends are the values of the map of a vertex. -/
theorem endMap_app (i : Fin 2) (v : X _⦋0⦌) :
    (endMap G i).app _ v =
      ((homVertexEquiv Δ[1] (nerve D)).symm (G.app _ v)).app _ (stdSimplex.obj₀Equiv.symm i) :=
  (symm_app_eq_evalAt_app _ (G.app _ v)).symm

/-- The edge that a vertex gives. -/
def vertexEdge (v : X _⦋0⦌) : Edge ((endMap G 0).app _ v) ((endMap G 1).app _ v) :=
  Edge.mk (((homVertexEquiv Δ[1] (nerve D)).symm (G.app _ v)).app _
      (intervalEdge 0 1 zero_le_one))
    (by rw [endMap_app, ← (δ_intervalEdge.{u + 1} 0 1 zero_le_one).1]
        exact (δ_naturality_apply _ 1 _).symm)
    (by rw [endMap_app, ← (δ_intervalEdge.{u + 1} 0 1 zero_le_one).2]
        exact (δ_naturality_apply _ 0 _).symm)

/-- An edge gives a commutative square. -/
theorem vertexEdge_comp {v w : X _⦋0⦌} (e : Edge v w) :
    nerve.homEquiv (e.map (endMap G 0)) ≫ nerve.homEquiv (vertexEdge G w) =
      nerve.homEquiv (vertexEdge G v) ≫ nerve.homEquiv (e.map (endMap G 1)) := by
  let I : SSet.{u + 1} := Δ[1]
  let γ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom I).obj (nerve D) := SSet.yonedaEquiv.symm e.edge ≫ G
  let Φ : I ⊗ I ⟶ nerve D := (I ◁ γ) ≫ (ihom.ev I).app (nerve D)
  have h01 : γ.app (op ⦋1⦌) (intervalEdge 0 1 zero_le_one) = G.app _ e.edge := by
    rw [intervalEdge_zero_one]
    exact congrArg (G.app _) (SSet.yonedaEquiv.apply_symm_apply e.edge)
  have hside : ∀ (i : Fin 2) (c : X _⦋0⦌),
      (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i) = c →
        Φ.app _ ((intervalEdge 0 1 zero_le_one, intervalEdge i i le_rfl) : (I ⊗ I) _⦋1⦌) =
          (vertexEdge G c).edge := fun i c hc => by
    change _ = ((homVertexEquiv I (nerve D)).symm (G.app _ c)).app _ _
    rw [homVertexEquiv_symm_eq_lift_ev]
    refine congrArg₂ (fun a b => ((ihom.ev I).app (nerve D)).app (op ⦋1⦌) (a, b)) rfl ?_
    rw [intervalEdge_self, ← hc]
    refine (NatTrans.naturality_apply γ _ _).trans ?_
    exact (const_app_one (A := I) _ _).symm
  have hleg : ∀ i : Fin 2,
      Φ.app _ ((intervalEdge i i le_rfl, intervalEdge 0 1 zero_le_one) : (I ⊗ I) _⦋1⦌) =
        (e.map (endMap G i)).edge := fun i =>
    congrArg₂ (fun (z : I _⦋1⦌) (t : ((ihom I).obj (nerve D)) _⦋1⦌) =>
      ((ihom.ev I).app (nerve D)).app (op ⦋1⦌) ((z, t) : (I ⊗ (ihom I).obj (nerve D)) _⦋1⦌))
      ((intervalEdge_self i).trans
        (const_app_one (A := (ihom I).obj (nerve D)) _ (G.app _ e.edge)).symm) h01
  obtain ⟨hv, hw⟩ := CatTransfer.symm_app_vertex e
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := CatTransfer.exists_compStruct_square Φ (hside 0 v hv) (hleg 1) (hleg 0)
    (hside 1 w hw)
  exact (nerve.homEquiv_comp t).trans (nerve.homEquiv_comp s).symm

/-- Isomorphic vertices give isomorphic maps. -/
theorem nonempty_arrowIso {v w : X _⦋0⦌} (h : SSet.VertexIso X v w) :
    Nonempty (Arrow.mk (nerve.homEquiv (vertexEdge G v)) ≅
      Arrow.mk (nerve.homEquiv (vertexEdge G w))) := by
  obtain ⟨m⟩ := h
  let F : ((truncation 2).obj X).HomotopyCategory ⥤ Arrow D :=
    Truncated.HomotopyCategory.lift (fun v => Arrow.mk (nerve.homEquiv (vertexEdge G v)))
      (fun e => Arrow.homMk (nerve.homEquiv ((Edge.ofTruncated e).map (endMap G 0)))
        (nerve.homEquiv ((Edge.ofTruncated e).map (endMap G 1))) (vertexEdge_comp G _))
      (fun x => by
        ext
        · exact (congrArg nerve.homEquiv (Edge.ext
            (by exact σ_naturality_apply (endMap G 0) 0 x))).trans
            (nerve.homEquiv_id _)
        · exact (congrArg nerve.homEquiv (Edge.ext
            (by exact σ_naturality_apply (endMap G 1) 0 x))).trans
            (nerve.homEquiv_id _))
      (fun h => by
        ext
        · rw [Arrow.comp_left]
          exact nerve.homEquiv_comp ((Edge.CompStruct.ofTruncated h).map (endMap G 0))
        · rw [Arrow.comp_right]
          exact nerve.homEquiv_comp ((Edge.CompStruct.ofTruncated h).map (endMap G 1)))
  exact ⟨F.mapIso m⟩

/-- An edge of a nerve is the arrow of its map. -/
theorem arrow_mk_homEquiv {a b : (nerve D) _⦋0⦌} (e : Edge a b) :
    Arrow.mk (nerve.homEquiv e) = Arrow.mk (e.edge : ComposableArrows D 1).hom := by
  obtain ⟨s, hs₁, hs₀⟩ := e
  subst hs₁ hs₀
  refine congrArg Arrow.mk ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- An isomorphism of arrows of opposite partial orders, as maps of orders. -/
theorem exists_maps_of_arrowIso {A B : PartOrd.{u}} {f f' : op A ⟶ op B}
    (φ : Arrow.mk f ≅ Arrow.mk f') :
    ∃ (α α' : B ⟶ B) (β : A ⟶ A), (∀ g, α (α' g) = g) ∧ (∀ g, α' (α g) = g) ∧
      ∀ g, β (f'.unop g) = f.unop (α g) :=
  ⟨φ.hom.right.unop, φ.inv.right.unop, φ.hom.left.unop,
    fun g => ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop ((Arrow.comp_right _ _).symm.trans
      (congrArg Arrow.Hom.right φ.hom_inv_id))) g,
    fun g => ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop ((Arrow.comp_right _ _).symm.trans
      (congrArg Arrow.Hom.right φ.inv_hom_id))) g,
    fun g => ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop φ.hom.w) g⟩

/-- The invariant on the edges of the operad of presentable infinity-categories. -/
def operadCharacters : PrLTensor.{w, u} ⟶ nerve PartOrd.{u}ᵒᵖ :=
  PrLTensor.inclusion ≫ CatInftyTimes.product ≫ characters

/-- The invariant on the operations without inputs. -/
def operationCharacters : (nullaryOperations PrLTensor.proj.{w, u} : SSet.{u + 1}) ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj (nerve PartOrd.{u}ᵒᵖ) :=
  (nullaryOperations _).ι ≫ (ihom (Δ[1] : SSet.{u + 1})).map operadCharacters

/-- The edge of a map whose arrows are composed with a map. -/
theorem vertexEdge_operation {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T)
    (x : T _⦋0⦌) :
    (vertexEdge operationCharacters (PrLTensor.objectOperation hT x)).edge =
      operadCharacters.app _ (PrLTensor.objectEdge hT x) := by
  change ((homVertexEquiv _ _).symm (homVertexEquiv _ _
    (SSet.yonedaEquiv.symm (PrLTensor.objectEdge hT x) ≫ operadCharacters))).app _ _ = _
  rw [Equiv.symm_apply_apply, intervalEdge_zero_one]
  exact congrArg (operadCharacters.app _)
    ((SSet.yonedaEquiv (X := PrLTensor.{w, u})).apply_symm_apply _)

/-- The value of a functor of products under the edge of an object. -/
theorem exists_characters_objectEdge {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T)
    (x : T _⦋0⦌) :
    ∃ (f : CatFamily.productObj (PresentableFamily.toCatFamily
          (⟨0, Fin.elim0⟩ : PresentableFamily.{w, u})) ⟶
        CatFamily.productObj (PresentableFamily.toCatFamily
          (⟨1, fun _ => PrLTensor.member hT⟩ : PresentableFamily.{w, u}))),
      (∀ v, (show _ ⟶ _ from f).app (op ⦋0⦌) v = fun _ => x) ∧
      Arrow.mk (operadCharacters.app _ (PrLTensor.objectEdge hT x) :
        ComposableArrows PartOrd.{u}ᵒᵖ 1).hom = Arrow.mk (characterFunctor.map f) := by
  refine ⟨CatFamily.productHom ((CoherentNerve.underlying
    (PrLTensor.inclusion.{w, u}.app _ (PrLTensor.objectEdge hT x))).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))),
    fun v => ?_, ?_⟩
  · change (CatFamily.productHom ((CoherentNerve.underlying (EnrichedFunctor.comp SSet
      (CoherentNerve.ofOrderFunctor _) PresentableFamily.subcategory.{w, u}.inclusion)).map
        (CoherentNerve.edgePath _ _
          ((CoherentNerve.up.{u} 1).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).le))).app _ _ = _
    rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_ofOrderFunctor_map_edgePath]
    funext j
    refine Eq.trans (congrArg (fun t => T.map t x) (Subsingleton.elim _ (𝟙 (op ⦋0⦌)))) ?_
    exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id T (op ⦋0⦌)) x
  · refine congrArg (fun t => Arrow.mk (characterFunctor.map t)) ?_
    exact CatInftyTimes.mapOf_product _

/-- **Falsity and truth are not equivalent as operations without inputs.** -/
theorem not_vertexIso_objectOperation_false_true :
    ¬ SSet.VertexIso (nullaryOperations PrLTensor.proj.{w, u} : SSet.{u + 1})
      (PrLTensor.objectOperation isPresentable_nerve.{w, u} (nerveEquiv.symm (ULift.up false)))
      (PrLTensor.objectOperation isPresentable_nerve.{w, u}
        (nerveEquiv.symm (ULift.up true))) := by
  intro h
  obtain ⟨φ⟩ := nonempty_arrowIso operationCharacters h
  obtain ⟨f, hf, ef⟩ := exists_characters_objectEdge isPresentable_nerve.{w, u}
    (nerveEquiv.symm (ULift.up false))
  obtain ⟨f', hf', ef'⟩ := exists_characters_objectEdge isPresentable_nerve.{w, u}
    (nerveEquiv.symm (ULift.up true))
  have key : ∀ {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T) (x : T _⦋0⦌),
      Arrow.mk (nerve.homEquiv (vertexEdge operationCharacters (PrLTensor.objectOperation hT x))) =
        Arrow.mk (operadCharacters.app _ (PrLTensor.objectEdge hT x) :
          ComposableArrows PartOrd.{u}ᵒᵖ 1).hom := fun hT x =>
    (arrow_mk_homEquiv _).trans (congrArg (fun s : ComposableArrows PartOrd.{u}ᵒᵖ 1 =>
      Arrow.mk s.hom) (vertexEdge_operation hT x))
  let ψ : Arrow.mk (characterFunctor.map f) ≅ Arrow.mk (characterFunctor.map f') :=
    eqToIso ((key _ _).trans ef).symm ≪≫ φ ≪≫ eqToIso ((key _ _).trans ef')
  let P : CatObj.{u} := CatFamily.productObj (PresentableFamily.toCatFamily
    (⟨1, fun _ => PrLTensor.member isPresentable_nerve⟩ : PresentableFamily.{w, u}))
  obtain ⟨α, α', β, hαα', hα'α, hsq⟩ := exists_maps_of_arrowIso (B := PartOrd.of (Character P)) ψ
  let point : Bool → P.carrier _⦋0⦌ := fun b _ => nerveEquiv.symm (ULift.up b)
  let lin : nerve Truth.{u} ⟶ P.carrier := piSSetLift fun _ => 𝟙 _
  let g₁ : Character P := (piSSetProj (0 : Fin 1) : P.carrier ⟶ nerve Truth.{u})
  let g₂ : Character P := SSet.const (X := P.carrier) (nerveEquiv.symm (ULift.up true) :
    (nerve Truth.{u}) _⦋0⦌)
  have htop : ∀ g : Character P, g ≤ g₂ := fun g v =>
    le_of_le_of_eq (show (nerveEquiv ((show P.carrier ⟶ nerve Truth.{u} from g).app _ v) :
      Truth.{u}) ≤ ULift.up true from Bool.le_true _)
      ((congrArg nerveEquiv (const_app_vertex (K := nerve Truth.{u}) _ v)).trans
        (nerveEquiv.apply_symm_apply _)).symm
  have hαtop : α g₂ = g₂ :=
    le_antisymm (htop _) ((hαα' g₂).symm.trans_le (α.hom.monotone (htop _)))
  have hf'₁₂ : ((characterFunctor.map f').unop : _ ⟶ _) g₁ =
      ((characterFunctor.map f').unop : _ ⟶ _) g₂ := by
    refine nerve_hom_ext fun v => ?_
    change (piSSetProj (0 : Fin 1)).app _ ((show _ ⟶ _ from f').app _ v) = _
    rw [hf' v]
    exact (const_app_vertex (K := nerve Truth.{u}) _ _).symm
  have hα₁₂ : ((characterFunctor.map f).unop : _ ⟶ _) (α g₁) =
      ((characterFunctor.map f).unop : _ ⟶ _) (α g₂) :=
    (hsq g₁).symm.trans ((congrArg (fun g => β g) hf'₁₂).trans (hsq g₂))
  rw [hαtop] at hα₁₂
  let h₁ : nerve Truth.{u} ⟶ nerve Truth.{u} := lin ≫ (show P.carrier ⟶ _ from α g₁)
  have hv : ∀ v : P.carrier _⦋0⦌, (show P.carrier ⟶ nerve Truth.{u} from α g₁).app _ v =
      h₁.app _ (v (0 : Fin 1)) := fun v =>
    congrArg ((show P.carrier ⟶ nerve Truth.{u} from α g₁).app _)
      (funext fun j => congrArg v (Subsingleton.elim (α := Fin 1) j 0))
  have hfalse : h₁.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up false)) = nerveEquiv.symm (ULift.up true) := by
    refine (hv (point false)).symm.trans ?_
    have := congrArg (fun g : Character _ => (show _ ⟶ nerve Truth.{u} from g).app (op ⦋0⦌)
      (fun i => Fin.elim0 i)) hα₁₂
    refine Eq.trans ?_ (this.trans (const_app_vertex (K := nerve Truth.{u}) _ _))
    exact congrArg ((show P.carrier ⟶ nerve Truth.{u} from α g₁).app _)
      (hf fun i => Fin.elim0 i).symm
  have heq : α g₁ = g₂ := by
    refine le_antisymm (htop _) fun v => ?_
    refine le_trans (le_of_eq ((congrArg nerveEquiv ((const_app_vertex (K := nerve Truth.{u})
      _ v).trans hfalse.symm)))) ?_
    refine le_of_le_of_eq ?_ (congrArg nerveEquiv (hv v)).symm
    have hle : (ULift.up false : Truth.{u}) ≤ nerveEquiv (v (0 : Fin 1)) := Bool.false_le _
    exact le_of_le_of_eq (leOfHom (nerve.homEquiv ((nerve.edgeMk (homOfLE hle)).map h₁)))
      (congrArg nerveEquiv (congrArg (h₁.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _)))
  have h12 : g₁ = g₂ := (hα'α g₁).symm.trans
    ((congrArg α' (heq.trans hαtop.symm)).trans (hα'α g₂))
  have hbad : (ULift.up false : Truth.{u}) = ULift.up true := nerveEquiv.symm.injective
    ((congrArg (fun g : Character P => (show P.carrier ⟶ nerve Truth.{u} from g).app (op ⦋0⦌)
      (point false)) h12).trans (const_app_vertex (K := nerve Truth.{u}) _ _))
  exact Bool.false_ne_true (congrArg ULift.down hbad)

end InfinityCat.Conjunction
