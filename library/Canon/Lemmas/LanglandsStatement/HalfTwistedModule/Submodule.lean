import Canon.LanglandsStatement.HalfTwistedModule
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.ComplexTensor
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CommutativeModules.FullSubmodule
import Canon.Lemmas.InfinityCat.FunctorModuleEdges
import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.InvertibleEdges
import Canon.Lemmas.FurtherNotions.SelfModule.FunctorModule

/-!
# Half-twisted D-modules form a module over complexes

Half-twisted D-modules are closed under tensoring with pullbacks of complexes and under
isomorphisms, so they form a module over complexes, whose underlying infinity-category is that of
half-twisted D-modules.

## Main results

* `LanglandsStatement.halfTwistedModule.exists_isEquivalence_underlying`
* `LanglandsStatement.halfTwistedModule.isCommutativeModule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry FurtherNotions

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- The marked entry of an object without acting points is its underlying object. -/
theorem functorModuleFamily_zero_ι {V B : SSet.{u}} (qB : B ⟶ NFin.{u}) (f : V ⟶ B) :
    functorModuleFamily qB f 0 ≫ (underlying qB).ι = moduleObjectFamily qB f := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (TransformationArrows.fibreStart_ι _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
    (Category.assoc _ _ _))

/-- The marked entry of an object without acting points, on objects. -/
theorem functorModuleFamily_zero_app {V B : SSet.{u}} (qB : B ⟶ NFin.{u}) (f : V ⟶ B)
    (x : (fibre (functorModule.toBase qB f) (NMarked.pt.{u} 0) : SSet.{u}) _⦋0⦌) :
    ((functorModuleFamily qB f 0).app _ x).1 = (moduleObjectFamily qB f).app _ x :=
  congrArg (fun φ => φ.app (op ⦋0⦌) x) (functorModuleFamily_zero_ι qB f)

/-- The marked entry of the target of an edge to an object without acting points. -/
theorem functorModuleFamily_zero_app_δ {V B : SSet.{u}} (qB : B ⟶ NFin.{u}) (f : V ⟶ B)
    (x : (fibre (functorModule.toBase qB f) (NMarked.pt.{u} 0) : SSet.{u}) _⦋0⦌)
    {e : (functorModule qB f : SSet.{u}) _⦋1⦌} (hx : x.1 = (functorModule qB f : SSet.{u}).δ 0 e) :
    ((functorModuleFamily qB f 0).app _ x).1 = B.δ 0 ((functorModule.marked qB f).app _ e) :=
  (functorModuleFamily_zero_app qB f x).trans
    ((congrArg ((functorModule.marked qB f).app _) hx).trans
      (δ_naturality_apply (functorModule.marked qB f) 0 e))

variable [Algebra ℚ k]

/-- Being the marked entry of an object equal to a half-twisted D-module, read through a map that
takes marked entries. -/
theorem exists_halfTwisted_eq_iff
    {F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    {b : (Prestack.QCohTensor (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌} (h : F.1 = b) :
    (∃ G : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, G.1.1 = b) ↔
      F ∈ (halfTwisted L).obj (op ⦋0⦌) :=
  ⟨fun ⟨G, hG⟩ => (Subtype.ext (hG.trans h.symm) : G.1 = F) ▸ G.2, fun hF => ⟨⟨F, hF⟩, h⟩⟩

variable (L) in
/-- The objects of the module of all D-modules on the gerbe whose marked entry is half-twisted
whenever they have no acting points. -/
def halfTwistedEntries :
    Set ((Prestack.sheafModule (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :=
  {w | ∀ y : (fibre (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))) (NMarked.pt.{u + 1} 0) :
        SSet.{u + 1}) _⦋0⦌, y.1 = w →
    ∃ F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌,
      F.1.1 = (moduleObjectFamily (Prestack.qcohProj (squareRootGerbe L).deRham)
        (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))).app _ y}

/-- Half-twisted D-modules as a module are the full submodule of the half-twisted entries. -/
theorem halfTwistedModule_eq : halfTwistedModule L = InfinityCat.fullSubcomplex _
    (objectsOverUnderlying (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))) (halfTwistedEntries L)) :=
  rfl

/-- An object without acting points has half-twisted entry exactly if the underlying D-module is
half-twisted. -/
theorem mem_halfTwistedEntries_iff
    (x : (fibre (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))) (NMarked.pt.{u + 1} 0) :
        SSet.{u + 1}) _⦋0⦌) :
    x.1 ∈ halfTwistedEntries L ↔
      (functorModuleFamily (Prestack.qcohProj (squareRootGerbe L).deRham)
        (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham)) 0).app _ x ∈
          (halfTwisted L).obj (op ⦋0⦌) :=
  have hx := functorModuleFamily_zero_app _ _ x
  ⟨fun h => (exists_halfTwisted_eq_iff hx).1 (h x rfl), fun h y hy => by
    obtain rfl : y = x := Subtype.ext hy
    exact (exists_halfTwisted_eq_iff hx).2 h⟩

/-- D-modules on the gerbe form a module over complexes. -/
theorem isCommutativeModule_sheafModule (Y : Prestack k) :
    IsCommutativeModule (Prestack.qcohProj (Prestack.point k))
      (functorModule.toBase (Prestack.qcohProj Y) (Prestack.pullback (Prestack.toPoint Y)))
      (functorModule.toAlgebra (Prestack.qcohProj Y)
        (Prestack.pullback (Prestack.toPoint Y))) :=
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  isCommutativeModule_functorModule (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymmetricMonoidal_qcohProj hq _) (Prestack.isSymMonFunctor_pullback hq _)

/-- Invertible edges between objects without acting points keep half-twisted entries. -/
theorem mem_halfTwistedEntries_of_invertibleEdge
    {x y : (Prestack.sheafModule (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌} (g : Edge x y)
    (hx : (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))).app _ x = NMarked.pt 0)
    (hg : IsInvertibleEdge g) (hxQ : x ∈ halfTwistedEntries L) : y ∈ halfTwistedEntries L := by
  intro z hz
  obtain ⟨g', hg'⟩ := exists_isInvertibleEdge_fibre_pt_zero
    (isCommutativeModule_sheafModule (squareRootGerbe L).deRham).isCoCartesianFibration
    (x := ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩) (y := z) (g.ofEq rfl hz.symm)
    (isInvertibleEdge_of_edge_eq (f := g) rfl hg)
  exact (exists_halfTwisted_eq_iff (functorModuleFamily_zero_app _ _ z)).2
    (mem_halfTwisted_of_invertibleEdge (g'.map _) (hg'.map _)
      ((mem_halfTwistedEntries_iff _).1 hxQ))

/-- The tensor product of the pullback of a complex and of a half-twisted D-module is half-twisted:
`a₀`, `a₁` and `m` go from a pair to its entries and to its tensor product. -/
theorem mem_halfTwisted_of_tensor_edges
    {a₀ a₁ m : (Prestack.QCohTensor (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌}
    (h₀ : IsCoCartesianEdge (Prestack.qcohProj (squareRootGerbe L).deRham) a₀)
    (h₁ : IsCoCartesianEdge (Prestack.qcohProj (squareRootGerbe L).deRham) a₁)
    (hm : IsCoCartesianEdge (Prestack.qcohProj (squareRootGerbe L).deRham) m)
    (e₀ : (Prestack.qcohProj (squareRootGerbe L).deRham).app _ a₀ = (NFin.rho 2 0).edge)
    (e₁ : (Prestack.qcohProj (squareRootGerbe L).deRham).app _ a₁ = (NFin.rho 2 1).edge)
    (em : (Prestack.qcohProj (squareRootGerbe L).deRham).app _ m =
      (nerve.edgeMk (FinPtd.fold 2)).edge)
    (s₀ : (Prestack.QCohTensor (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 a₀ =
      (Prestack.QCohTensor (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 m)
    (s₁ : (Prestack.QCohTensor (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 a₁ =
      (Prestack.QCohTensor (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 m)
    {v : (Prestack.QCohTensor (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    (hv : (Prestack.QCohTensor (squareRootGerbe L).deRham : SSet.{u + 1}).δ 0 a₀ =
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham)).app _ v)
    {F G : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : F.1 = (Prestack.QCohTensor (squareRootGerbe L).deRham : SSet.{u + 1}).δ 0 a₁)
    (hG : G.1 = (Prestack.QCohTensor (squareRootGerbe L).deRham : SSet.{u + 1}).δ 0 m)
    (h : F ∈ (halfTwisted L).obj (op ⦋0⦌)) : G ∈ (halfTwisted L).obj (op ⦋0⦌) := by
  let Y := (squareRootGerbe L).deRham
  have hv₁ : (Prestack.qcohProj (Prestack.point k)).app _ v = NFin.pt 1 := by
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) v)
      (Prestack.pullback_proj (Prestack.toPoint Y))).symm.trans ?_
    rw [NatTrans.comp_app_apply, ← hv, δ_naturality_apply, e₀]
    exact (NFin.rho 2 0).tgt_eq
  refine (vertex_mem_fullSubcomplex_iff _).2 fun e he => ?_
  exact Prestack.IsNegatedBy.tensor_complex (V := ⟨v, (vertex_mem_fibre_iff _ _ _).2 hv₁⟩)
    (a₀ := Edge.mk a₀ s₀ hv) (a₁ := Edge.mk a₁ s₁ hF.symm) (m := Edge.mk m rfl hG.symm)
    h₀ h₁ hm e₀ e₁ em ((vertex_mem_fullSubcomplex_iff _).1 h e he) (δ_zero_eq_of_mem_negLoops he)

omit [Algebra ℚ k] in
/-- The entries of a pair and of its product: for an edge `e` that forgets the acting point and an
edge `e'` that lets it act, with the same source, the marked entries of `e` and `e'` and an edge
over the acting point. -/
theorem exists_tensor_edges_marked {V B : SSet.{u}} {qV : V ⟶ NFin.{u}} {q : B ⟶ NFin.{u}}
    {f : V ⟶ B} (hV : IsSymmetricMonoidal qV) (hB : IsSymmetricMonoidal q)
    (hf : IsSymMonFunctor qV q f) {e e' : (functorModule q f : SSet.{u}) _⦋1⦌}
    (he : (functorModule.toBase q f).app _ e =
      (nerve.edgeMk (MarkedFin.forgetPoints.{u} 1)).edge)
    (he' : (functorModule.toBase q f).app _ e' = (nerve.edgeMk MarkedFin.markOne.{u}).edge)
    (hce : IsCoCartesianEdge (functorModule.toBase q f) e)
    (hce' : IsCoCartesianEdge (functorModule.toBase q f) e')
    (hsrc : (functorModule q f : SSet.{u}).δ 1 e = (functorModule q f : SSet.{u}).δ 1 e') :
    ∃ (a : B _⦋1⦌) (v : V _⦋0⦌), IsCoCartesianEdge q a ∧
      IsCoCartesianEdge q ((functorModule.marked q f).app _ e) ∧
      IsCoCartesianEdge q ((functorModule.marked q f).app _ e') ∧
      q.app _ a = (NFin.rho 2 0).edge ∧
      q.app _ ((functorModule.marked q f).app _ e) = (NFin.rho 2 1).edge ∧
      q.app _ ((functorModule.marked q f).app _ e') = (nerve.edgeMk (FinPtd.fold 2)).edge ∧
      B.δ 1 a = B.δ 1 ((functorModule.marked q f).app _ e') ∧
      B.δ 1 ((functorModule.marked q f).app _ e) = B.δ 1 ((functorModule.marked q f).app _ e') ∧
      B.δ 0 a = f.app _ v := by
  have hw : (functorModule.toBase q f).app _ ((functorModule q f : SSet.{u}).δ 1 e) =
      NMarked.pt 1 := by
    rw [δ_naturality_apply]
    exact (congrArg (fun g => (NMarked.{u} Unit).δ 1 g) he).trans
      (nerve.edgeMk (MarkedFin.forgetPoints.{u} 1)).src_eq
  obtain ⟨a, ha, hab, ha₁, ha₀⟩ := functorModule.exists_edge_toAlgebra (f := f) hw
  have hmark : ∀ {d : (functorModule q f : SSet.{u}) _⦋1⦌}
      {φ : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0} {ψ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1},
      (functorModule.toBase q f).app _ d = (nerve.edgeMk φ).edge →
      MarkedFin.withMarked.map φ = ψ →
      q.app _ ((functorModule.marked q f).app _ d) = (nerve.edgeMk ψ).edge := by
    rintro d φ _ hd rfl
    refine (congrArg (fun φ => φ.app (op ⦋1⦌) d) (functorModule.marked_comp q f)).trans ?_
    exact (congrArg ((nerveMap MarkedFin.withMarked).app (op ⦋1⦌)) hd).trans (nerveMap_app_mk₁ _ _)
  have hm : B.δ 1 ((functorModule.marked q f).app _ e) =
      B.δ 1 ((functorModule.marked q f).app _ e') := by
    rw [← δ_naturality_apply, hsrc, δ_naturality_apply]
  refine ⟨a, _, ha, functorModule.isCoCartesianEdge_marked hV hB hf hce,
    functorModule.isCoCartesianEdge_marked hV hB hf hce', hab.trans (congrArg (fun g =>
      (nerve.edgeMk g).edge) (?_ : MarkedFin.forgetMarked.app (MarkedFin.of.{u} 1) =
        FinPtd.rho 2 0)), hmark he (withMarked_map_forget.{u, u} 1),
    hmark he' withMarked_map_act.{u, u}, ?_, hm, ha₀⟩
  · funext i
    fin_cases i <;> rfl
  · rw [ha₁, δ_naturality_apply, hm]

/-- Letting a complex act keeps half-twisted entries. -/
theorem mem_halfTwistedEntries_act
    {e e' : (Prestack.sheafModule (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌}
    (he : (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))).app _ e =
        (nerve.edgeMk (MarkedFin.forgetPoints.{u + 1} 1)).edge)
    (he' : (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))).app _ e' =
        (nerve.edgeMk MarkedFin.markOne.{u + 1}).edge)
    (hce : IsCoCartesianEdge (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))) e)
    (hce' : IsCoCartesianEdge (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))) e')
    (hsrc : (Prestack.sheafModule (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 e =
      (Prestack.sheafModule (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 e')
    (hQ : (Prestack.sheafModule (squareRootGerbe L).deRham : SSet.{u + 1}).δ 0 e ∈
      halfTwistedEntries L) :
    (Prestack.sheafModule (squareRootGerbe L).deRham : SSet.{u + 1}).δ 0 e' ∈
      halfTwistedEntries L := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨a, v, ha, hm, hm', ea, em, em', sa, sm, ta⟩ := exists_tensor_edges_marked
    (Prestack.isSymmetricMonoidal_qcohProj hq (Prestack.point k))
    (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint _)) he he' hce hce' hsrc
  let x : (fibre (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))) (NMarked.pt 0) :
        SSet.{u + 1}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff _ _ _).2 (app_δ_zero_eq_pt he)⟩
  let y : (fibre (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
      (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))) (NMarked.pt 0) :
        SSet.{u + 1}) _⦋0⦌ := ⟨_, (vertex_mem_fibre_iff _ _ _).2 (app_δ_zero_eq_pt he')⟩
  exact (mem_halfTwistedEntries_iff y).2 (mem_halfTwisted_of_tensor_edges ha hm hm' ea em em' sa sm
    ta (functorModuleFamily_zero_app_δ _ _ x rfl) (functorModuleFamily_zero_app_δ _ _ y rfl)
    ((mem_halfTwistedEntries_iff x).1 hQ))

/-- **Half-twisted D-modules form a module over complexes.** -/
theorem halfTwistedModule.isCommutativeModule :
    IsCommutativeModule (Prestack.qcohProj (Prestack.point k)) (halfTwistedModule.toBase L)
      (halfTwistedModule.toAlgebra L) :=
  (isCommutativeModule_sheafModule (squareRootGerbe L).deRham).fullSubmodule
    (Q := halfTwistedEntries L) mem_halfTwistedEntries_of_invertibleEdge fun _ _ =>
      mem_halfTwistedEntries_act

/-- Tensoring with complexes keeps D-modules half-twisted: half-twisted D-modules are closed under
coCartesian edges. -/
theorem halfTwistedModule.isPushforwardClosed :
    IsPushforwardClosed (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
        (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham)))
      (objectsOverUnderlying (functorModule.toBase _ _) (halfTwistedEntries L)) :=
  isPushforwardClosed_objectsOverUnderlying
    (isCommutativeModule_sheafModule (squareRootGerbe L).deRham).isCoCartesianFibration
    mem_halfTwistedEntries_of_invertibleEdge fun _ _ => mem_halfTwistedEntries_act

omit [Algebra ℚ k] in
/-- **The underlying infinity-category of a full submodule** is the full subcategory of the marked
entries of its objects without acting points. -/
theorem exists_isEquivalence_underlying_fullSubmodule {V B : SSet.{u}} {qV : V ⟶ NFin.{u}}
    {q : B ⟶ NFin.{u}} {f : V ⟶ B} (hV : IsSymmetricMonoidal qV) (hB : IsSymmetricMonoidal q)
    (hf : IsSymMonFunctor qV q f)
    (hM : IsCommutativeModule qV (functorModule.toBase q f) (functorModule.toAlgebra q f))
    {Q : Set ((underlying q : SSet.{u}) _⦋0⦌)}
    (hQ : ∀ {a b : (underlying q : SSet.{u}) _⦋0⦌} (g : Edge a b), IsInvertibleEdge g →
      a ∈ Q → b ∈ Q)
    {H : Set ((functorModule q f : SSet.{u}) _⦋0⦌)}
    (hH : ∀ {x y : (functorModule q f : SSet.{u}) _⦋0⦌} (g : Edge x y),
      (functorModule.toBase q f).app _ x = NMarked.pt 0 → IsInvertibleEdge g → x ∈ H → y ∈ H)
    (hHQ : ∀ x : (fibre (functorModule.toBase q f) (NMarked.pt.{u} 0) : SSet.{u}) _⦋0⦌,
      x.1 ∈ H ↔ (functorModuleFamily q f 0).app _ x ∈ Q) :
    ∃ o : (fibre ((InfinityCat.fullSubcomplex _ (objectsOverUnderlying (functorModule.toBase q f)
          H)).ι ≫ functorModule.toBase q f) (NMarked.pt.{u} 0) : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex (underlying q : SSet.{u}) Q : SSet.{u}), IsEquivalence o ∧
      o ≫ (InfinityCat.fullSubcomplex (underlying q : SSet.{u}) Q).ι ≫ (underlying q).ι =
        (fibre ((InfinityCat.fullSubcomplex _ (objectsOverUnderlying (functorModule.toBase q f)
          H)).ι ≫ functorModule.toBase q f) (NMarked.pt.{u} 0)).ι ≫
          (InfinityCat.fullSubcomplex _ (objectsOverUnderlying (functorModule.toBase q f) H)).ι ≫
            Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫ arrowEnd _ 0 := by
  obtain ⟨S', hS'ι, hS'⟩ :=
    (isEquivalence_functorModuleFamily_zero hV hB hf).exists_restrict_preimage hQ
  have hset : {x : (fibre (functorModule.toBase q f) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ |
      x.1 ∈ objectsOverUnderlying (functorModule.toBase q f) H} =
        {x | (functorModuleFamily q f 0).app _ x ∈ Q} :=
    Set.ext fun x => (hM.mem_objectsOverUnderlying_zero_iff hH
      ((vertex_mem_fibre_iff _ _ _).1 x.2)).trans (hHQ x)
  obtain ⟨U, hU, hUι⟩ : ∃ U : (InfinityCat.fullSubcomplex
      (fibre (functorModule.toBase q f) (NMarked.pt 0) : SSet.{u})
      {x | x.1 ∈ objectsOverUnderlying (functorModule.toBase q f) H} : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex (underlying q : SSet.{u}) Q : SSet.{u}),
      IsEquivalence U ∧ U ≫ (InfinityCat.fullSubcomplex (underlying q : SSet.{u}) Q).ι =
        (InfinityCat.fullSubcomplex _ _).ι ≫ functorModuleFamily q f 0 :=
    hset.symm ▸ ⟨S', hS', hS'ι⟩
  obtain ⟨θ, hθ, hθι⟩ := exists_isIso_fibre_fullSubfamily (functorModule.toBase q f)
    (objectsOverUnderlying (functorModule.toBase q f) H) (NMarked.pt 0)
  have := hU.1
  have : Quasicategory (fibre ((InfinityCat.fullSubcomplex _ (objectsOverUnderlying
      (functorModule.toBase q f) H)).ι ≫ functorModule.toBase q f) (NMarked.pt 0) : SSet.{u}) :=
    quasicategory_of_iso (asIso θ).symm
  refine ⟨θ ≫ U, (isEquivalence_of_isIso θ).comp hU, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (underlying q).ι) hUι).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (functorModuleFamily_zero_ι _ _)))))).trans ?_)
  exact ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫ arrowEnd _ 0)
      ((Category.assoc _ _ _).trans hθι)).trans (Category.assoc _ _ _))

/-- **The underlying infinity-category of the half-twisted module is that of half-twisted
D-modules.** -/
theorem halfTwistedModule.exists_isEquivalence_underlying :
    ∃ o : (fibre (halfTwistedModule.toBase L) (NMarked.pt.{u + 1} 0) : SSet.{u + 1}) ⟶
        halfTwisted L, IsEquivalence o ∧
      o ≫ (halfTwisted L).ι ≫ (Prestack.QCoh _).ι =
        (fibre (halfTwistedModule.toBase L) (NMarked.pt.{u + 1} 0)).ι ≫
          (halfTwistedModule L).ι ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫
            arrowEnd _ 0 := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  exact exists_isEquivalence_underlying_fullSubmodule
    (Prestack.isSymmetricMonoidal_qcohProj hq (Prestack.point k))
    (Prestack.isSymmetricMonoidal_qcohProj hq _)
    (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint _))
    (isCommutativeModule_sheafModule (squareRootGerbe L).deRham)
    (Q := {G | ∀ e ∈ negLoops L, Prestack.IsNegatedBy (squareRootGerbe L).deRham G e})
    (H := halfTwistedEntries L)
    (fun g hg ha => (vertex_mem_fullSubcomplex_iff _).1
      (mem_halfTwisted_of_invertibleEdge g hg ((vertex_mem_fullSubcomplex_iff _).2 ha)))
    mem_halfTwistedEntries_of_invertibleEdge
    fun x => (mem_halfTwistedEntries_iff x).trans (vertex_mem_fullSubcomplex_iff _)

end LanglandsStatement

end
