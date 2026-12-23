import Canon.Lemmas.DerivedGeometry.DG.TupleTensorEdges
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorQuasiIso
import Canon.Lemmas.DerivedGeometry.DG.UnaryPart
import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.LanglandsTheory.UnitAssociative.EdgeSquares

/-!
# CoCartesian edges over one algebra at a position with one input

An edge of the family of modules that is coCartesian over a degenerate edge of algebras differs
by an invertible edge from the canonical one to tensor products, and the tensor product of one
module is that module.  So at a position with one input its map is a quasi-isomorphism.

## Main results

* `LanglandsTheory.isQuasiIsoAt_semifreeTensorMap`: the tensor product of one module;
* `LanglandsTheory.isQuasiIsoAt_of_coCartesian`: the edges.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- The universal map out of one module is a quasi-isomorphism. -/
theorem isQuasiIsoAt_semifreeTensorMap {R : CommDGAlgCat.{u} k} {p : ℕ}
    (M : Fin p → SemifreeModule R.obj) {S : Finset (Fin p)} {a : Fin p} (hS : S = {a}) :
    (semifreeTensorMap (𝟙 R.obj) M S).IsQuasiIsoAt a := by
  classical
  let pr : MultilinearMap (𝟙 R.obj) (fun b => (M b).toDGModule) S (M a).toDGModule :=
    MultilinearMap.ofSemilinear (𝟙 R.obj) _ a hS _ (AddMonoidHom.id _) (fun h => h)
      (fun _ _ => rfl) (fun _ => rfl)
  obtain ⟨L, hL⟩ := exists_semifreeTensor_lift pr
  obtain ⟨g, hmem, hsmul, hd, hg⟩ := (semifreeTensorMap (𝟙 R.obj) M S).exists_eq_ofSemilinear hS
  have hval : ∀ x, (semifreeTensorMap (𝟙 R.obj) M S).toFun x = g (x a).val := fun x => by
    rw [hg]; rfl
  have hone : ∀ n v (hv : v ∈ (M a).toDGModule.deg n),
      (semifreeTensorMap (𝟙 R.obj) M S).single a n v hv = g v := fun n v hv =>
    (hval _).trans (by simp [DGModule.slot])
  let G : (M a).toDGModule ⟶ (semifreeTensor (𝟙 R.obj) M S).toDGModule :=
    { toLinearMap := { toFun := g, map_add' := g.map_add, map_smul' := hsmul }
      map_mem := fun h => hmem h
      map_d := hd }
  have hGL : L ≫ G = 𝟙 (semifreeTensor (𝟙 R.obj) M S).toDGModule :=
    semifreeTensor_hom_ext fun x =>
      ((congrArg G.toLinearMap (hL x)).trans (hval x).symm :)
  have hLG : ∀ v, L.toLinearMap (g v) = v := fun v => by
    induction v using (M a).toDGModule.induction_deg with
    | zero => exact (congrArg L.toLinearMap g.map_zero).trans (map_zero _)
    | add x y hx hy =>
      exact (congrArg L.toLinearMap (g.map_add x y)).trans
        ((map_add _ _ _).trans (congrArg₂ (· + ·) hx hy))
    | homog n v hv =>
      rw [← hone n v hv]
      exact (hL _).trans (by simp [pr, MultilinearMap.ofSemilinear, DGModule.slot])
  intro n
  refine ⟨fun y hy => ⟨L.toLinearMap y, DGModule.map_mem_cycles L hy, ?_⟩, fun x hx hb => ?_⟩
  · rw [hone]
    exact (congrArg (· ∈ _) (sub_eq_zero.2
      (DFunLike.congr_fun (congrArg DGModule.Hom.toLinearMap hGL) y))).mpr (zero_mem _)
  · rw [hone] at hb
    exact hLG x ▸ DGModule.map_mem_boundaries L hb

/-- The map at level zero of the edge of a map of semifree tuples. -/
theorem moduleEdgeMap_edge {X Y : SemifreeTuple k}
    (F : @Quiver.Hom (SemifreeTuples k) _ X Y) :
    moduleEdgeMap (SemifreeTuples.edge F) ≍ tupleExtension F.hom (op ⦋0⦌) := by
  let g := (tupleConstantForms k).map F
  have h : SemifreeTuples.edge F =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine (congr_arg_heq moduleEdgeMap h).trans (heq_of_eq ?_)
  exact congrArg
    (fun g : (show (moduleTuples k).Obj from X) ⟶ (show (moduleTuples k).Obj from Y) =>
      g.1.app (op ⦋0⦌))
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ g) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))

/-- The edge of a map of tuples over the identity of the algebra lies over a degenerate edge. -/
theorem moduleFamilyToAlgebra_edge_of_algHom {R : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    {n m : FinPtd.{u}} {M : Fin n.card → SemifreeModule R.1.obj}
    {N : Fin m.card → SemifreeModule R.1.obj}
    (F : @Quiver.Hom (SemifreeTuples k) _ ⟨R, n, M⟩ ⟨R, m, N⟩) (hF : F.hom.algHom = 𝟙 R.1) :
    (moduleFamilyToAlgebra k).app (op ⦋1⦌) (SemifreeTuples.edge F) =
      (DGAlgebra k).σ 0 (algebraVertex R) := by
  let g := (tupleConstantForms k).map F
  have h : SemifreeTuples.edge F =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [h]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)) (op ⦋1⦌))
      (ComposableArrows.mk₁ g)).trans ?_
  refine Eq.trans (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)) ?_)
    (SSet.σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (n := 0) 0
      (nerveEquiv.symm R))
  refine Eq.trans ?_ (nerve.σ₀_mk₀_eq (C := (semifreeAlgebras k).Obj) R).symm
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
  exact (tupleExtension_algHom F.hom d).trans ((congrArg (formsMap · d) hF).trans (formsMap_id R d))

variable {v w : (moduleFamily k) _⦋0⦌}

/-- The positions of an edge are those of its map at level zero. -/
theorem moduleFamilyToNFin_eq {X Y : SemifreeTuple k} (φ : (moduleFamily k) _⦋1⦌)
    (h₀ : tupleOf ((moduleFamily k).δ 1 φ) = X) (h₁ : tupleOf ((moduleFamily k).δ 0 φ) = Y)
    {α : X.index ⟶ Y.index} (hα : (moduleEdgeMap φ).indexHom ≍ α) :
    (moduleFamilyToNFin k).app (op ⦋1⦌) φ = ComposableArrows.mk₁
      (show FinPtd.of.{u + 1} X.index.card ⟶ FinPtd.of Y.index.card from α) := by
  subst h₀ h₁
  obtain rfl := eq_of_heq hα
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm


/-- Transport along equalities keeps the map of positions. -/
theorem indexHom_conj_heq {A B A' B' : ModuleTuple.{u} k} (p : A = A') (q : B' = B) (M : A' ⟶ B') :
    (eqToHom p ≫ M ≫ eqToHom q).indexHom ≍ M.indexHom := by
  subst p q
  simp

/-- The map of a degenerate edge is the identity. -/
theorem levelEdgeMap_id (v : (moduleFamily k) _⦋0⦌) : levelEdgeMap (SSet.Edge.id v) = 𝟙 _ := by
  obtain ⟨X, rfl⟩ : ∃ X, tupleVertex X = v := ⟨_, tupleVertex_tupleOf v⟩
  let oneX : @Quiver.Hom (SemifreeTuples k) _ X X := 𝟙 (show SemifreeTuples k from X)
  have he : (SSet.Edge.id (tupleVertex X)).edge = SemifreeTuples.edge oneX :=
    (congrArg ((moduleFamily k).σ 0) (congrArg
        ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl) :
        tupleVertex X = (SemifreeTuples.toFamily k).app (op ⦋0⦌)
          (nerveEquiv.symm (show SemifreeTuples k from X)))).trans
      ((SSet.σ_naturality_apply (SemifreeTuples.toFamily k) (n := 0) 0 _).symm.trans
        (congrArg _ (nerve.σ₀_mk₀_eq (C := SemifreeTuples k) _)))
  have hone : tupleExtension oneX.hom (op ⦋0⦌) = 𝟙 _ :=
    congrArg (fun g : (show (moduleTuples k).Obj from X) ⟶ (show (moduleTuples k).Obj from X) =>
      g.1.app (op ⦋0⦌)) ((tupleConstantForms k).map_id (show SemifreeTuples k from X))
  refine (eqToHom_conj_of_heq _ _ rfl rfl (((congr_arg_heq moduleEdgeMap he).trans
    (moduleEdgeMap_edge oneX)).trans (heq_of_eq hone))).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)


section Unary

/-- The additive map of a map of tuples at a position with one input. -/
def positionHom {A B : ModuleTuple.{u} k} (G : A ⟶ B) {i : Fin A.index.card}
    {j : Fin B.index.card} (h : fibre G.indexHom j = {i}) :
    (A.obj i).carrier →+ (B.obj j).carrier :=
  (ModuleTuple.unaryPart G rfl h).toLinearMap.toAddMonoidHom

/-- It keeps cycles. -/
theorem positionHom_mem_cycles {A B : ModuleTuple.{u} k} (G : A ⟶ B) {i : Fin A.index.card}
    {j : Fin B.index.card} (h : fibre G.indexHom j = {i}) {n : ℤ} {x : (A.obj i).carrier}
    (hx : x ∈ (A.obj i).cycles n) : positionHom G h x ∈ (B.obj j).cycles n :=
  DGModule.map_mem_cycles (ModuleTuple.unaryPart G rfl h) hx

/-- It keeps boundaries. -/
theorem positionHom_mem_boundaries {A B : ModuleTuple.{u} k} (G : A ⟶ B) {i : Fin A.index.card}
    {j : Fin B.index.card} (h : fibre G.indexHom j = {i}) {n : ℤ} {x : (A.obj i).carrier}
    (hx : x ∈ (A.obj i).boundaries n) : positionHom G h x ∈ (B.obj j).boundaries n :=
  DGModule.map_mem_boundaries (ModuleTuple.unaryPart G rfl h) hx

/-- It gives the values. -/
theorem positionHom_spec {A B : ModuleTuple.{u} k} (G : A ⟶ B) {i : Fin A.index.card}
    {j : Fin B.index.card} (h : fibre G.indexHom j = {i}) (x : ∀ d, (A.obj d).Homog) :
    (G.maps j).toFun x = positionHom G h (x i).val :=
  ModuleTuple.unaryPart_spec G rfl h x

variable [Algebra ℚ k] {a b c : (moduleFamily k) _⦋0⦌} {f : SSet.Edge a b} {g : SSet.Edge b c}
  {h : SSet.Edge a c}

/-- At positions with one input the semilinear maps of the short edges of a triangle compose to
that of the long edge up to boundaries, on cycles. -/
theorem unaryPart_sub_mem_boundaries (T : SSet.Edge.CompStruct f g h)
    {i : Fin (vertexTuple a).index.card} {j : Fin (vertexTuple b).index.card}
    {l : Fin (vertexTuple c).index.card} (hf : fibre (levelEdgeMap f).indexHom j = {i})
    (hg : fibre (levelEdgeMap g).indexHom l = {j}) (hh : fibre (levelEdgeMap h).indexHom l = {i})
    {n : ℤ} {x : ((vertexTuple a).obj i).carrier} (hx : x ∈ ((vertexTuple a).obj i).cycles n) :
    positionHom (levelEdgeMap g) hg (positionHom (levelEdgeMap f) hf x) -
        positionHom (levelEdgeMap h) hh x ∈
      ((vertexTuple c).obj l).boundaries n := by
  classical
  have hfg : fibre (levelEdgeMap f ≫ levelEdgeMap g).indexHom l = {i} :=
    (congrArg (fibre · l) (levelEdgeMap_comp_indexHom T)).trans hh
  let y : ∀ d, ((vertexTuple a).obj d).cycles n :=
    Function.update (fun _ => 0) i ⟨x, hx⟩
  have hy : (cycleTuple y i).val = x := by simp [y]
  have key := isHomologousOnCycles_comp T l (e := fun _ => n) y
  rw [positionHom_spec _ hfg, positionHom_spec _ hh, hy,
    show ∑ d ∈ fibre (levelEdgeMap h).indexHom l, n = n by rw [hh, Finset.sum_singleton],
    show positionHom (levelEdgeMap f ≫ levelEdgeMap g) hfg x =
        positionHom (levelEdgeMap g) hg (positionHom (levelEdgeMap f) hf x) from
      ModuleTuple.unaryPart_comp _ rfl hf _ rfl hg rfl hfg x] at key
  exact key

omit [Algebra ℚ k] in
/-- The image of a position under a composite. -/
theorem indexHom_eq_some_of_comp {A B C : ModuleTuple.{u} k} {F : A ⟶ B} {G : B ⟶ C}
    {H : A ⟶ C} (e : (F ≫ G).indexHom = H.indexHom) {i : Fin A.index.card} {j : Fin B.index.card}
    {l : Fin C.index.card} (hF : F.indexHom i = some j) (hH : H.indexHom i = some l) :
    G.indexHom j = some l :=
  calc G.indexHom j = (F.indexHom i).bind G.indexHom := by rw [hF]; rfl
    _ = H.indexHom i := congrFun e i
    _ = some l := hH

omit [Algebra ℚ k] in
/-- A map of positions with a left inverse has single inputs. -/
theorem fibre_eq_singleton_of_comp_id {A B : ModuleTuple.{u} k} {F : A ⟶ B} {G : B ⟶ A}
    (e : (F ≫ G).indexHom = (𝟙 A : A ⟶ A).indexHom) {i : Fin A.index.card}
    {j : Fin B.index.card} (hF : F.indexHom i = some j) : fibre F.indexHom j = {i} := by
  ext d
  rw [mem_fibre, Finset.mem_singleton]
  refine ⟨fun hd => ?_, fun hd => hd ▸ hF⟩
  have h₁ := indexHom_eq_some_of_comp e hd (rfl : (𝟙 A : A ⟶ A).indexHom d = some d)
  have h₂ := indexHom_eq_some_of_comp e hF (rfl : (𝟙 A : A ⟶ A).indexHom i = some i)
  exact Option.some_injective _ (h₁.symm.trans h₂)

/-- After an invertible edge a map stays a quasi-isomorphism at a position with one input. -/
theorem isQuasiIsoAt_of_invStruct (T : SSet.Edge.CompStruct f g h) (I : g.InvStruct)
    {i : Fin (vertexTuple a).index.card} {j : Fin (vertexTuple b).index.card}
    {l : Fin (vertexTuple c).index.card} (hf : fibre (levelEdgeMap f).indexHom j = {i})
    (hq : ((levelEdgeMap f).maps j).IsQuasiIsoAt i)
    (hh : fibre (levelEdgeMap h).indexHom l = {i}) : ((levelEdgeMap h).maps l).IsQuasiIsoAt i := by
  have hi := mem_fibre.1 (hh.symm.subset (Finset.mem_singleton_self i))
  have hij := mem_fibre.1 (hf.symm.subset (Finset.mem_singleton_self i))
  have hjl := indexHom_eq_some_of_comp (levelEdgeMap_comp_indexHom T) hij hi
  have e₁ := (levelEdgeMap_comp_indexHom I.homInvId).trans
    (congrArg ModuleTuple.Hom.indexHom (levelEdgeMap_id b))
  have e₂ := (levelEdgeMap_comp_indexHom I.invHomId).trans
    (congrArg ModuleTuple.Hom.indexHom (levelEdgeMap_id c))
  have hlj := indexHom_eq_some_of_comp e₁ hjl
    (rfl : (𝟙 (vertexTuple b) : _ ⟶ _).indexHom j = some j)
  have hg := fibre_eq_singleton_of_comp_id e₁ hjl
  have hg' := fibre_eq_singleton_of_comp_id e₂ hlj
  have hone : ∀ (d : (moduleFamily k) _⦋0⦌) (p : Fin (vertexTuple d).index.card)
      (hp : fibre (levelEdgeMap (SSet.Edge.id d)).indexHom p = {p}) (z : ((vertexTuple d).obj p).carrier),
      positionHom (levelEdgeMap (SSet.Edge.id d)) hp z = z := fun d p hp z =>
    (ModuleTuple.unaryPart_congr _ rfl hp (levelEdgeMap_id d) rfl (ModuleTuple.fibre_id p) z).trans
      (ModuleTuple.unaryPart_id _ rfl _ z)
  have hb : fibre (levelEdgeMap (SSet.Edge.id b)).indexHom j = {j} := by
    rw [levelEdgeMap_id]; exact ModuleTuple.fibre_id j
  have hc : fibre (levelEdgeMap (SSet.Edge.id c)).indexHom l = {l} := by
    rw [levelEdgeMap_id]; exact ModuleTuple.fibre_id l
  have single : ∀ {A B : ModuleTuple.{u} k} (G : A ⟶ B) {p : Fin A.index.card}
      {q : Fin B.index.card} (hG : fibre G.indexHom q = {p}) {n : ℤ} (z : (A.obj p).carrier)
      (hz : z ∈ (A.obj p).deg n), (G.maps q).single p n z hz = positionHom G hG z :=
    fun G _ _ hG _ z hz => (ModuleTuple.unaryPart_homog G rfl hG z hz).symm
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb' => ?_⟩
  · have hy' := positionHom_mem_cycles (levelEdgeMap I.inv) hg' hy
    obtain ⟨x, hx, hxy⟩ := (hq n).1 _ hy'
    rw [single _ hf] at hxy
    refine ⟨x, hx, ?_⟩
    rw [single _ hh]
    have k₁ := unaryPart_sub_mem_boundaries T hf hg hh hx
    have k₂ := positionHom_mem_boundaries (levelEdgeMap g) hg hxy
    have k₃ := unaryPart_sub_mem_boundaries I.invHomId hg' hg hc hy
    rw [hone] at k₃
    rw [map_sub] at k₂
    simpa using add_mem (sub_mem k₂ k₁) k₃
  · rw [single _ hh] at hb'
    refine (hq n).2 x hx ?_
    rw [single _ hf]
    have hfx := positionHom_mem_cycles (levelEdgeMap f) hf hx
    have k₁ := add_mem (unaryPart_sub_mem_boundaries T hf hg hh hx) hb'
    rw [sub_add_cancel] at k₁
    have k₂ := positionHom_mem_boundaries (levelEdgeMap I.inv) hg' k₁
    have k₃ := unaryPart_sub_mem_boundaries I.homInvId hg hg' hb hfx
    rw [hone] at k₃
    simpa using sub_mem k₂ k₃

end Unary

/-- The extension to level zero of a map of tuples that is a quasi-isomorphism at a position with
one input is one. -/
theorem isQuasiIsoAt_tupleExtension {X Y : SemifreeTuple k}
    (F : X.toModuleTuple ⟶ Y.toModuleTuple) {a : Fin X.index.card} {j : Fin Y.index.card}
    (h : fibre F.indexHom j = {a}) (hF : (F.maps j).IsQuasiIsoAt a) :
    ((tupleExtension F (op ⦋0⦌)).maps j).IsQuasiIsoAt a := by
  let G := tupleExtension F (op ⦋0⦌)
  have hG : fibre G.indexHom j = {a} := (congrArg (fibre · j) (tupleExtension_indexHom F _)).trans h
  have key : ∀ {n : ℤ} (u : (X.obj a).toDGModule.carrier) (hu : u ∈ (X.obj a).toDGModule.deg n)
      (hu' : DGModule.toLevel (X.obj a) (op ⦋0⦌) u ∈
        ((X.level (op ⦋0⦌)).obj a).deg n),
      (G.maps j).single a n (DGModule.toLevel (X.obj a) (op ⦋0⦌) u) hu' =
        DGModule.toLevel (Y.obj j) (op ⦋0⦌) ((F.maps j).single a n u hu) := fun {n} u hu hu' => by
    let x : ∀ b, (X.toModuleTuple.obj b).Homog :=
      DGModule.slot (fun b => (X.toModuleTuple.obj b).zeroHomog) a ⟨n, u, hu⟩
    have e₁ : (G.maps j).single a n (DGModule.toLevel (X.obj a) (op ⦋0⦌) u) hu' =
        (G.maps j).toFun (baseChangeElements X.obj ((constIncl X.alg.1).app (op ⦋0⦌)).hom x) := by
      refine (G.maps j).congr' fun b hb => ?_
      obtain rfl := Finset.eq_of_mem_singleton (hG.subset hb)
      have hx : x b = ⟨n, u, hu⟩ := Function.update_self ..
      refine (Function.update_self ..).trans (DGModule.Homog.ext ?_ ?_)
      · exact (congrArg DGModule.Homog.degree hx).symm
      · exact (congrArg (fun z : (X.obj b).toDGModule.Homog =>
          DGModule.toLevel (X.obj b) (op ⦋0⦌) z.val) hx :).symm
    refine e₁.trans ((SemifreeTuple.constants_comp_maps G j x).symm.trans
      ((congrArg (fun T : X.toModuleTuple ⟶ Y.level (op ⦋0⦌) => (T.maps j).toFun x)
        (constants_tupleExtension F (op ⦋0⦌))).trans ?_))
    change ((crossing F.indexHom _ _).negOnePow : ℤ) • _ = _
    rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    · rfl
    rintro b hb b' hb' ⟨hlt, -⟩
    have hc : fibre (F ≫ Y.constants (op ⦋0⦌)).indexHom j = {a} :=
      (congrArg (fibre · j) (Category.comp_id F.indexHom)).trans h
    exact absurd ((Finset.eq_of_mem_singleton (hc.subset hb)).trans
      (Finset.eq_of_mem_singleton (hc.subset hb')).symm) (ne_of_lt hlt)
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨v, rfl⟩ := DGModule.toLevel_bijective_zero.2 y
    obtain ⟨u, hu, hd⟩ := (hF n).1 v (SemifreePair.mem_cycles_toLevel_zero_iff.1 hy)
    refine ⟨_, SemifreePair.mem_cycles_toLevel_zero_iff.2 hu, ?_⟩
    rw [key u hu.1]
    exact (congrArg (· ∈ _) ((DGModule.toLevel (Y.obj j) (op ⦋0⦌)).map_sub _ _).symm).mpr
      (SemifreePair.mem_boundaries_toLevel_zero_iff.2 hd)
  · obtain ⟨u, rfl⟩ := DGModule.toLevel_bijective_zero.2 x
    have hu := SemifreePair.mem_cycles_toLevel_zero_iff.1 hx
    rw [key u hu.1] at hb
    exact SemifreePair.mem_boundaries_toLevel_zero_iff.2
      ((hF n).2 u hu (SemifreePair.mem_boundaries_toLevel_zero_iff.1 hb))

/-- The map of the edge of a map of semifree tuples, between the vertices of the tuples. -/
theorem exists_edge_levelEdgeMap {X Y : SemifreeTuple k}
    (F : @Quiver.Hom (SemifreeTuples k) _ X Y) :
    ∃ E : SSet.Edge (tupleVertex X) (tupleVertex Y), E.edge = SemifreeTuples.edge F ∧
      levelEdgeMap E = tupleExtension F.hom (op ⦋0⦌) := by
  let g := (tupleConstantForms k).map F
  have h : SemifreeTuples.edge F =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine ⟨SSet.Edge.mk (SemifreeTuples.edge F) ((congrArg _ h).trans (δ_mk₁_moduleTuples g).1)
    ((congrArg _ h).trans (δ_mk₁_moduleTuples g).2), rfl, ?_⟩
  exact (eqToHom_conj_of_heq _ _ rfl rfl (moduleEdgeMap_edge F)).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The image of an edge over a degenerate edge of algebras in the base. -/
theorem moduleFamilyProj_edge (φ : SSet.Edge v w)
    (hA : (moduleFamilyToAlgebra k).app _ φ.edge =
      (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ v)) :
    (moduleFamilyProj k).app _ φ.edge =
      ((DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ v),
        ComposableArrows.mk₁ (show FinPtd.of.{u + 1} (tupleOf v).index.card ⟶
          FinPtd.of (tupleOf w).index.card from (levelEdgeMap φ).indexHom)) :=
  Prod.ext hA (moduleFamilyToNFin_eq φ.edge (congrArg tupleOf φ.src_eq) (congrArg tupleOf φ.tgt_eq)
    (indexHom_conj_heq _ _ _).symm)

/-- The canonical edge to tensor products over the identity of the algebra. -/
theorem exists_transportEdge [Algebra ℚ k] (X : SemifreeTuple k) {Y : SemifreeTuple k}
    (α : X.index ⟶ Y.index) :
    ∃ (w₀ : (moduleFamily k) _⦋0⦌) (E : SSet.Edge (tupleVertex X) w₀),
      IsCoCartesianEdge (moduleFamilyProj k) E.edge ∧
      (moduleFamilyProj k).app _ E.edge =
        ((DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ (tupleVertex X)),
          ComposableArrows.mk₁ (show FinPtd.of.{u + 1} X.index.card ⟶
            FinPtd.of Y.index.card from α)) ∧
      ∀ (a : Fin X.index.card) (j : Fin Y.index.card), fibre α j = {a} →
        ∃ j₀ : Fin (vertexTuple w₀).index.card, fibre (levelEdgeMap E).indexHom j₀ = {a} ∧
          ((levelEdgeMap E).maps j₀).IsQuasiIsoAt a := by
  let t₀ := SemifreeTuples.toTransport X (𝟙 X.alg.1) (m := Y.index.card) α
  obtain ⟨E, hE, hEl⟩ := exists_edge_levelEdgeMap t₀
  have halg : (moduleFamilyToAlgebra k).app _ E.edge =
      (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ (tupleVertex X)) := by
    have h := moduleFamilyToAlgebra_edge_of_algHom t₀ rfl
    replace h := (congrArg ((moduleFamilyToAlgebra k).app (op ⦋1⦌)) hE).trans h
    have h' : (moduleFamilyToAlgebra k).app _ (tupleVertex X) = algebraVertex X.alg :=
      (congrArg ((moduleFamilyToAlgebra k).app (op ⦋0⦌)) E.src_eq).symm.trans
        ((SSet.δ_naturality_apply (moduleFamilyToAlgebra k) 1 E.edge).trans
          ((congrArg ((DGAlgebra k).δ 1) h).trans
            (SSet.δ_comp_σ_succ_apply (S := DGAlgebra k) (i := (0 : Fin 1)) _)))
    exact h.trans (congrArg ((DGAlgebra k).σ 0) h').symm
  refine ⟨_, E, hE ▸ SemifreeTuples.isCoCartesianEdge_edge_toTransport X (𝟙 X.alg.1) α,
    (moduleFamilyProj_edge E halg).trans (congrArg (Prod.mk _) ?_), fun a j hj => ?_⟩
  · exact congrArg (fun γ : X.index ⟶ FinPtd.of Y.index.card => ComposableArrows.mk₁
      (show FinPtd.of.{u + 1} X.index.card ⟶ FinPtd.of Y.index.card from γ))
      ((congrArg ModuleTuple.Hom.indexHom hEl).trans (tupleExtension_indexHom t₀.hom _))
  · rw [hEl]
    refine ⟨j, (congrArg (fibre · j) (tupleExtension_indexHom t₀.hom _)).trans hj, ?_⟩
    exact isQuasiIsoAt_tupleExtension t₀.hom hj (isQuasiIsoAt_semifreeTensorMap X.obj hj)

/-- **An edge that is coCartesian over a degenerate edge of algebras is a quasi-isomorphism at a
position with one input.** -/
theorem isQuasiIsoAt_of_coCartesian [Algebra ℚ k] (φ : SSet.Edge v w)
    (hφ : IsCoCartesianEdge (moduleFamilyProj k) φ.edge)
    (hA : (moduleFamilyToAlgebra k).app _ φ.edge =
      (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ v))
    {a : Fin (vertexTuple v).index.card} {j : Fin (vertexTuple w).index.card}
    (ha : fibre (levelEdgeMap φ).indexHom j = {a}) :
    ((levelEdgeMap φ).maps j).IsQuasiIsoAt a := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensorObj (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have hp := innerFibration_moduleFamilyProj k
  obtain ⟨X, rfl⟩ : ∃ X, tupleVertex X = v := ⟨_, tupleVertex_tupleOf v⟩
  obtain ⟨w₀, E, hEc, hEb, hEq⟩ := exists_transportEdge X (Y := tupleOf w) (levelEdgeMap φ).indexHom
  have hbase := hEb.trans (moduleFamilyProj_edge φ hA).symm
  let S : SSet.{u + 1} := DGAlgebra k ⊗ InfinityCat.NFin.{u + 1}
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hEc.exists_two_simplex φ.edge (φ.src_eq.trans E.src_eq.symm)
    (S.σ 1 ((moduleFamilyProj k).app _ φ.edge))
    ((SSet.δ_comp_σ_succ_apply (S := S) (i := (1 : Fin 2)) _).trans hbase.symm)
    (SSet.δ_comp_σ_self_apply (S := S) (i := (1 : Fin 2)) _)
  let Q : SSet.Edge w₀ w := SSet.Edge.mk ((moduleFamily k).δ 0 σ)
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      ((congrArg ((moduleFamily k).δ 0) hσ₂).trans E.tgt_eq))
    ((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      ((congrArg ((moduleFamily k).δ 0) hσ₁).trans φ.tgt_eq))
  have T : SSet.Edge.CompStruct E Q φ := SSet.Edge.CompStruct.mk σ hσ₂ rfl hσ₁
  have hQ : (moduleFamilyProj k).app _ Q.edge =
      S.σ 0 (S.δ 0 ((moduleFamilyProj k).app _ φ.edge)) :=
    (SSet.δ_naturality_apply (moduleFamilyProj k) 0 σ).trans ((congrArg _ hσ).trans
      (SSet.δ_comp_σ_of_le_apply (S := S) (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) _))
  have hQc : IsCoCartesianEdge (moduleFamilyProj k) Q.edge :=
    IsCoCartesianEdge.second_of_triangle hp σ (by rw [hσ₂]; exact hEc) (by rw [hσ₁]; exact hφ)
  obtain ⟨I⟩ := hQc.invStruct_of_degenerate hQ
  obtain ⟨j₀, hj₀, hq⟩ := hEq a j ha
  exact isQuasiIsoAt_of_invStruct T (I.ofEq rfl) hj₀ hq ha

end LanglandsTheory

end
