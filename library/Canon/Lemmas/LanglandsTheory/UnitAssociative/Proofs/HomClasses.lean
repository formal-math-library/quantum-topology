import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitGenerated
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensorTransfer
import Canon.Lemmas.LanglandsTheory.UnitAssociative.InertEdges

/-!
# Maps of sheaves on classes at a point

A map of quasi-coherent sheaves gives at a dg point an edge of the family of modules between
tuples with one position.  Its map on the homology in degree zero of the shift by `-m` is, by an
identification natural in the sheaf, the map on classes of degree `m` of that edge: homology in
degree `m` is corepresented by the shift by `m` of the algebra.  Along a triangle whose second edge
has one input at a position the classes of the long edge are the images of those of the first.

## Main results

* `LanglandsTheory.exists_valueHomology_shift_classes`: the identification, natural in the sheaf;
* `LanglandsTheory.apply_classValue_triangle`: triangles, with
  `LanglandsTheory.valueEdgeAt_eq_eval` to read off the second edge from sections along the points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits
  CategoryTheory.Pretriangulated Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Koszul DerivedGeometry.Prestack InfinityFoundations

noncomputable section

namespace LanglandsTheory

section Levels

variable {k : Type u} [CommRing k]

/-- The class at level zero of a cycle of the module at a position. -/
def toLevelClasses (X : SemifreeTuple k) (c : Fin X.index.card) (n : ℤ) :
    (X.obj c).toDGModule.homology n →+ ((X.level (op ⦋0⦌)).obj c).homology n :=
  QuotientAddGroup.map _ _
    (AddMonoidHom.mk' (fun z => (⟨DGModule.toLevel (X.obj c) (op ⦋0⦌) z.1,
      SemifreePair.mem_cycles_toLevel_zero_iff.2 z.2⟩ : ((X.level (op ⦋0⦌)).obj c).cycles n))
      fun z z' => Subtype.ext (map_add (DGModule.toLevel (X.obj c) (op ⦋0⦌)) z.1 z'.1))
    fun z hz => AddSubgroup.mem_comap.2 (AddSubgroup.mem_addSubgroupOf.2
      ((SemifreePair.mem_boundaries_toLevel_zero_iff (M := X.obj c) (u := z.1)).2
        (AddSubgroup.mem_addSubgroupOf.1 hz)))

/-- At level zero the module at a position keeps its homology. -/
theorem toLevelClasses_bijective (X : SemifreeTuple k) (c : Fin X.index.card) (n : ℤ) :
    Function.Bijective (toLevelClasses X c n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    have h : (QuotientAddGroup.mk (⟨DGModule.toLevel (X.obj c) (op ⦋0⦌) z.1,
        SemifreePair.mem_cycles_toLevel_zero_iff.2 z.2⟩ : ((X.level (op ⦋0⦌)).obj c).cycles n) :
          ((X.level (op ⦋0⦌)).obj c).homology n) = 0 := hξ
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
      (SemifreePair.mem_boundaries_toLevel_zero_iff.1
        (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h))))
  · obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    obtain ⟨z, rfl⟩ := DGModule.toLevel_bijective_zero.2 z
    exact ⟨QuotientAddGroup.mk (⟨z, SemifreePair.mem_cycles_toLevel_zero_iff.1 hz⟩ :
      (X.obj c).toDGModule.cycles n), rfl⟩

/-- The extension of a map of tuples to level zero, on the cycles of a position with one input. -/
theorem toFun_tupleExtension_singleCycle {X Y : SemifreeTuple k}
    (F : X.toModuleTuple ⟶ Y.toModuleTuple) {a : Fin X.index.card} {j : Fin Y.index.card}
    (h : fibre F.indexHom j = {a}) {n : ℤ} (u : (X.obj a).toDGModule.cycles n)
    (v : ((X.level (op ⦋0⦌)).obj a).cycles n)
    (hv : v.1 = DGModule.toLevel (X.obj a) (op ⦋0⦌) u.1) :
    ((tupleExtension F (op ⦋0⦌)).maps j).toFun (cycleTuple (singleCycle a v)) =
      DGModule.toLevel (Y.obj j) (op ⦋0⦌)
        ((F.maps j).toFun (cycleTuple (singleCycle (B := X.toModuleTuple) a u))) := by
  let G := tupleExtension F (op ⦋0⦌)
  have hG : fibre G.indexHom j = {a} := (congrArg (fibre · j) (tupleExtension_indexHom F _)).trans h
  let x : ∀ b, (X.toModuleTuple.obj b).Homog :=
    cycleTuple (singleCycle (B := X.toModuleTuple) a u)
  have e₁ : (G.maps j).toFun (cycleTuple (singleCycle a v)) =
      (G.maps j).toFun (baseChangeElements X.obj ((constIncl X.alg.1).app (op ⦋0⦌)).hom x) := by
    refine (G.maps j).congr' fun b hb => ?_
    obtain rfl := Finset.eq_of_mem_singleton (hG.subset hb)
    have hx : x b = ⟨n, u.1, u.2.1⟩ :=
      DGModule.Homog.ext rfl (congrArg Subtype.val (Function.update_self ..))
    refine DGModule.Homog.ext (congrArg DGModule.Homog.degree hx).symm ?_
    refine Eq.trans ?_ (congrArg (fun z : (X.obj b).toDGModule.Homog =>
      DGModule.toLevel (X.obj b) (op ⦋0⦌) z.val) hx).symm
    simpa [cycleTuple, singleCycle] using hv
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

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The map at level zero of an edge of a map of semifree tuples. -/
theorem levelEdgeMap_of_edge_eq {X Y : SemifreeTuple k}
    (F : @Quiver.Hom (SemifreeTuples k) _ X Y) (φ : SSet.Edge (tupleVertex X) (tupleVertex Y))
    (h : φ.edge = SemifreeTuples.edge F) : levelEdgeMap φ = tupleExtension F.hom (op ⦋0⦌) := by
  obtain ⟨E, hE, hEl⟩ := exists_edge_levelEdgeMap F
  rw [show φ = E from SSet.Edge.ext (h.trans hE.symm), hEl]

/-- The edge of a map of modules over one algebra is that of its map of tuples. -/
theorem edge_eq_edge_toTuples {P Q : SemifreePair k} (f : P ⟶ Q) :
    SemifreePair.edge f = SemifreeTuples.edge ((SemifreePair.toTuples k).map f) :=
  congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- An edge of a map of pairs has one input. -/
theorem fibre_levelEdgeMap_of_pair_edge {v w : (moduleFamily k) _⦋0⦌} (φ : SSet.Edge v w)
    {P Q : SemifreePair k} {f : P ⟶ Q} (hφ : φ.edge = SemifreePair.edge f)
    (c : Fin (vertexTuple v).index.card) (d : Fin (vertexTuple w).index.card) :
    fibre (levelEdgeMap φ).indexHom d = {c} := by
  obtain ⟨E, hE, -⟩ := exists_edge_levelEdgeMap ((SemifreePair.toTuples k).map f)
  have he : φ.edge = E.edge := hφ.trans ((edge_eq_edge_toTuples f).trans hE.symm)
  obtain rfl : v = tupleVertex P.tuple := φ.src_eq.symm.trans ((congrArg _ he).trans E.src_eq)
  obtain rfl : w = tupleVertex Q.tuple := φ.tgt_eq.symm.trans ((congrArg _ he).trans E.tgt_eq)
  rw [levelEdgeMap_of_edge_eq _ φ (hφ.trans (edge_eq_edge_toTuples _))]
  refine (congrArg (fibre · d) (tupleExtension_indexHom _ _)).trans ?_
  obtain rfl : c = d := Subsingleton.elim (α := Fin 1) c d
  exact ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) c

/-- **The classes of the edges of maps of modules over one algebra.** -/
theorem exists_moduleClassesEquiv (n : ℤ) :
    ∃ T : ∀ (v : (moduleFamily k) _⦋0⦌) (M : SemifreeModule R.1.obj),
        tupleOf v = oneTuple R M → ∀ c : Fin (vertexTuple v).index.card,
          M.toDGModule.homology n ≃+ ((vertexTuple v).obj c).homology n,
      ∀ {v w} {M N : SemifreeModule R.1.obj} (hv : tupleOf v = oneTuple R M)
        (hw : tupleOf w = oneTuple R N) (g : M.toDGModule ⟶ N.toDGModule) (φ : SSet.Edge v w),
        φ.edge = SemifreePair.edge (SemifreePair.ofHom g) →
          ∀ c d (hi : fibre (levelEdgeMap φ).indexHom d = {c}) ξ,
            unaryClass (levelEdgeMap φ) d hi n (T v M hv c ξ) =
              T w N hw d (DGModule.homologyMapDegree g n ξ) := by
  have P : ∀ (X : SemifreeTuple k) (M : SemifreeModule R.1.obj), X = oneTuple R M →
      ∀ c : Fin X.index.card,
      ∃ p : M.toDGModule.homology n ≃+ (X.obj c).toDGModule.homology n,
        ∀ h : X = oneTuple R M, ∀ z : M.toDGModule.cycles n,
          ∃ z' : (X.obj c).toDGModule.cycles n, p (QuotientAddGroup.mk z) = QuotientAddGroup.mk z' ∧
            z'.1 ≍ z.1 := by
    rintro _ M rfl c
    exact ⟨AddEquiv.refl _, fun _ z => ⟨z, rfl, HEq.rfl⟩⟩
  choose p hp using P
  refine ⟨fun v M hv c => (p (tupleOf v) M hv c).trans
    (AddEquiv.ofBijective _ (toLevelClasses_bijective (tupleOf v) c n)), ?_⟩
  intro v w M N hv hw g φ hφ c d hi ξ
  obtain ⟨X, rfl⟩ : ∃ X, tupleVertex X = v := ⟨_, tupleVertex_tupleOf v⟩
  obtain ⟨Y, rfl⟩ : ∃ Y, tupleVertex Y = w := ⟨_, tupleVertex_tupleOf w⟩
  obtain rfl : X = oneTuple R M := hv
  obtain rfl : Y = oneTuple R N := hw
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨z', hz', e'⟩ := hp _ M rfl c rfl z
  obtain ⟨y', hy', f'⟩ := hp _ N rfl d rfl (DGModule.cyclesMap g n z)
  obtain rfl : z' = z := Subtype.ext (eq_of_heq e')
  obtain rfl : y' = DGModule.cyclesMap g n z' := Subtype.ext (eq_of_heq f')
  change unaryClass (levelEdgeMap φ) d hi n
      (toLevelClasses (oneTuple R M) c n (p _ M rfl c (QuotientAddGroup.mk z'))) =
    toLevelClasses (oneTuple R N) d n
      (p _ N rfl d (QuotientAddGroup.mk (DGModule.cyclesMap g n z')))
  rw [hz', hy']
  refine (unaryClass_mk (levelEdgeMap φ) d hi (⟨DGModule.toLevel M (op ⦋0⦌) z'.1,
      SemifreePair.mem_cycles_toLevel_zero_iff.2 z'.2⟩ :
        ((vertexTuple (tupleVertex (oneTuple R M))).obj c).cycles n)).trans
    (congrArg QuotientAddGroup.mk (Subtype.ext ?_))
  obtain rfl : c = d := Subsingleton.elim (α := Fin 1) c d
  let F := (SemifreePair.toTuples k).map (SemifreePair.ofHom g)
  have hF := levelEdgeMap_of_edge_eq F φ (hφ.trans (edge_eq_edge_toTuples _))
  refine (congrArg (fun G : vertexTuple (tupleVertex (oneTuple R M)) ⟶
      vertexTuple (tupleVertex (oneTuple R N)) => (G.maps c).toFun _) hF).trans ?_
  refine (toFun_tupleExtension_singleCycle F.hom (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) c)
    z' _ rfl).trans (congrArg (DGModule.toLevel N (op ⦋0⦌)) ?_)
  exact congrArg g.toLinearMap (congrArg Subtype.val (Function.update_self ..))

/-- With one input the value on classes is the map on homology of that input. -/
theorem apply_classValue_eq_unaryClass {A B : ModuleTuple.{u} k} (G : A ⟶ B)
    {l : Fin B.index.card} {i : Fin A.index.card} (hi : fibre G.indexHom l = {i}) {β : Sort*}
    (F : ∀ n, (B.obj l).homology n → β) {e : Fin A.index.card → ℤ}
    (ξ : ∀ j, (A.obj j).homology (e j)) :
    F _ (classValue G l ξ) = F _ (unaryClass G l hi (e i) (ξ i)) := by
  obtain ⟨x, rfl⟩ : ∃ x : ∀ j, (A.obj j).cycles (e j), (fun j => QuotientAddGroup.mk (x j)) = ξ :=
    ⟨fun j => (ξ j).out, funext fun j => QuotientAddGroup.out_eq' _⟩
  rw [classValue_mk, unaryClass_mk]
  refine apply_mk_congr F (by rw [hi, Finset.sum_singleton]) ((G.maps l).congr' fun j hj => ?_) _ _
  obtain rfl : j = i := Finset.mem_singleton.1 (hi ▸ hj)
  simp [cycleTuple, singleCycle]

variable [Algebra ℚ k] {a b c : (moduleFamily k) _⦋0⦌} {f : SSet.Edge a b} {g : SSet.Edge b c}
  {h : SSet.Edge a c}

/-- **The classes of the long edge of a triangle.**  If the second edge has one input at a position,
the class there of the long edge is the image of that of the first. -/
theorem apply_classValue_triangle (T : SSet.Edge.CompStruct f g h)
    {i : Fin (vertexTuple b).index.card} {l : Fin (vertexTuple c).index.card}
    (hg : fibre (levelEdgeMap g).indexHom l = {i}) {β : Sort*}
    (F : ∀ n, ((vertexTuple c).obj l).homology n → β) {e : Fin (vertexTuple a).index.card → ℤ}
    (ξ : ∀ j, ((vertexTuple a).obj j).homology (e j)) :
    F _ (classValue (levelEdgeMap h) l ξ) =
      F _ (unaryClass (levelEdgeMap g) l hg _ (classValue (levelEdgeMap f) i ξ)) :=
  (apply_classValue_eq_of_homologous (isHomologousOnCycles_comp T)
    (levelEdgeMap_comp_indexHom T) l F ξ).symm.trans (apply_classValue_comp _ l hg _ F ξ)

end Levels

section Shifts

universe v₁ v₂ u₁ u₂ w

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] {D : Type u₂} [Category.{v₂} D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] (G : C ⥤ D)
  [G.CommShift ℤ] (V : C ⥤ AddCommGrpCat.{w}) (H : D ⥤ AddCommGrpCat.{w}) (α : G ⋙ H ≅ V)

include α in
/-- A functor that is corepresented after one commuting with shifts is so at every shift. -/
theorem exists_shift_homEquiv {U U' : D} {m : ℤ} (i : U' ≅ U⟦m⟧)
    (ω : ∀ Z, H.obj Z ≃+ (U ⟶ Z)) (hω : ∀ {Z W} (f : Z ⟶ W) a, ω W (H.map f a) = ω Z a ≫ f) :
    ∃ E : ∀ X, V.obj (X⟦-m⟧) ≃+ (U' ⟶ G.obj X), ∀ {X X'} (f : X ⟶ X') x,
      E X' (V.map ((shiftFunctor C (-m)).map f) x) = E X x ≫ G.map f := by
  let adj : shiftFunctor D m ⊣ shiftFunctor D (-m) := (shiftEquiv D m).toAdjunction
  let pre : ∀ W, (U⟦m⟧ ⟶ W) ≃+ (U' ⟶ W) := fun W =>
    { toFun := fun f => i.hom ≫ f
      invFun := fun f => i.inv ≫ f
      left_inv := fun f => by simp
      right_inv := fun f => by simp
      map_add' := fun f f' => Preadditive.comp_add _ _ _ _ _ _ }
  refine ⟨fun X => ((α.app (X⟦-m⟧)).symm ≪≫
      H.mapIso ((G.commShiftIso (-m)).app X)).addCommGroupIsoToAddEquiv.trans
        ((ω _).trans ((adj.homAddEquiv _ _).symm.trans (pre _))), fun {X X'} f x => ?_⟩
  have h₁ : V.map ((shiftFunctor C (-m)).map f) ≫
      ((α.app (X'⟦-m⟧)).symm ≪≫ H.mapIso ((G.commShiftIso (-m)).app X')).hom =
      ((α.app (X⟦-m⟧)).symm ≪≫ H.mapIso ((G.commShiftIso (-m)).app X)).hom ≫
        H.map ((shiftFunctor D (-m)).map (G.map f)) := by
    have n₁ := α.inv.naturality ((shiftFunctor C (-m)).map f)
    have n₂ := (G.commShiftIso (-m)).hom.naturality f
    simp only [Functor.comp_map] at n₁ n₂
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← Category.assoc, n₁, Category.assoc]
    congr 1
    exact (H.map_comp _ _).symm.trans ((congrArg H.map n₂).trans (H.map_comp _ _))
  change i.hom ≫ (adj.homAddEquiv _ _).symm (ω _ _) =
    (i.hom ≫ (adj.homAddEquiv _ _).symm (ω _ _)) ≫ G.map f
  rw [Category.assoc]
  congr 1
  exact (congrArg (adj.homAddEquiv _ _).symm ((congrArg (ω _)
    (ConcreteCategory.congr_hom h₁ x)).trans (hω _ _))).trans
      (adj.homEquiv_naturality_right_symm _ _)

end Shifts

section Value

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [CharZero k] in
/-- A vertex of the modules is the object of its module. -/
theorem moduleObject_moduleOf (x : (moduleCategory R) _⦋0⦌) :
    moduleObject R (moduleOf R x) = x := by
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  rw [moduleOf_moduleObject]

/-- The class of an edge of modules with a given map. -/
theorem homMk_eq_conj_hoClass {P Q : SemifreeModule R.1.obj} {x y : (moduleCategory R) _⦋0⦌}
    (hx : moduleObject R P = x) (hy : moduleObject R Q = y) (g : P.toDGModule ⟶ Q.toDGModule)
    (e : SSet.Edge x y)
    (he : (moduleCategoryIncl R).app _ e.edge = SemifreePair.edge (SemifreePair.ofHom g)) :
    (SSet.Truncated.HomotopyCategory.homMk e.toTruncated :
        (SSet.hoObj x : SSet.hoFunctor.obj (moduleCategory R)) ⟶ SSet.hoObj y) =
      eqToHom (congrArg SSet.hoObj hx.symm) ≫
        hoClass (DGModule.homClass (DGModule.homCycleOfHom g)) ≫
        eqToHom (congrArg SSet.hoObj hy) := by
  subst hx hy
  rw [SemifreePair.edge_ofHom] at he
  obtain rfl : e = chainMapEdge (R := R) (DGModule.homCycleOfHom g) :=
    SSet.Edge.ext (((mono_iff_injective _).1 inferInstance) he)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))]

variable (R) in
/-- The shift by `n` of the algebra, in the homotopy category of modules. -/
abbrev unitShiftObj (n : ℤ) : SSet.hoFunctor.obj (moduleCategory R) :=
  SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))

/-- Maps out of the shift by `n` of the algebra are the classes of degree `n`. -/
theorem exists_unitShift_homEquiv (n : ℤ) :
    ∃ χ : ∀ x : (moduleCategory R) _⦋0⦌,
        (unitShiftObj R n ⟶ SSet.hoObj x) ≃+ (moduleOf R x).toDGModule.homology n,
      ∀ {x y} (e : SSet.Edge x y) (g : (moduleOf R x).toDGModule ⟶ (moduleOf R y).toDGModule),
        (moduleCategoryIncl R).app _ e.edge = SemifreePair.edge (SemifreePair.ofHom g) →
          ∀ a : unitShiftObj R n ⟶ SSet.hoObj x,
            χ y (a ≫ SSet.Truncated.HomotopyCategory.homMk e.toTruncated) =
              DGModule.homologyMapDegree g n (χ x a) := by
  let := moduleCategoryLinear R
  let t : ∀ x : (moduleCategory R) _⦋0⦌, (unitShiftObj R n ⟶ SSet.hoObj x) ≃+
      (unitShiftObj R n ⟶ SSet.hoObj (moduleObject R (moduleOf R x))) := fun x =>
    { toFun := fun a => a ≫ eqToHom (congrArg SSet.hoObj (moduleObject_moduleOf x).symm)
      invFun := fun a => a ≫ eqToHom (congrArg SSet.hoObj (moduleObject_moduleOf x))
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_add' := fun a a' => Preadditive.add_comp _ _ _ _ _ _ }
  refine ⟨fun x => (t x).trans (hoUnitHomologyEquiv n (moduleOf R x)).toAddEquiv,
    fun {x y} e g he a => ?_⟩
  change hoUnitHomologyEquiv n (moduleOf R y) (t y _) =
    DGModule.homologyMapDegree g n (hoUnitHomologyEquiv n (moduleOf R x) (t x a))
  have h : t y (a ≫ SSet.Truncated.HomotopyCategory.homMk e.toTruncated) =
      t x a ≫ hoClass (DGModule.homClass (DGModule.homCycleOfHom g)) := by
    simp [t, homMk_eq_conj_hoClass (moduleObject_moduleOf x) (moduleObject_moduleOf y) g e he]
  rw [h]
  obtain ⟨c, hc⟩ := hoClass_bijective.2 (t x a)
  rw [← hc, ← hoClass_homComp]
  have hχ : ∀ {Q : SemifreeModule R.1.obj}
      (c : DGModule.homHomology ((SemifreeModule.unit R.1.obj).shift n).toDGModule Q.toDGModule 0),
      hoUnitHomologyEquiv n Q (hoClass c) = unitEvaluation R n Q c := fun c =>
    congrArg (unitEvaluation R n _) (hoHomEquiv.symm_apply_apply c)
  rw [hχ, hχ]
  induction c using QuotientAddGroup.induction_on with
  | H c => exact congrArg QuotientAddGroup.mk (Subtype.ext rfl)

/-- Degree zero homology on the homotopy category is the maps out of the algebra. -/
theorem exists_moduleHomologyHo_homEquiv :
    ∃ ω : ∀ Z : SSet.hoFunctor.obj (moduleCategory R),
        (moduleHomologyHo R ⋙ forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u}).obj Z ≃+
          (unitShiftObj R 0 ⟶ Z),
      ∀ {Z W} (f : Z ⟶ W) a,
        ω W ((moduleHomologyHo R ⋙ forget₂ _ AddCommGrpCat.{u}).map f a) = ω Z a ≫ f := by
  obtain ⟨χ, hχ⟩ := exists_unitShift_homEquiv (R := R) 0
  let ω : ∀ x : (moduleCategory R) _⦋0⦌,
      (moduleHomologyHo R).obj (SSet.hoObj x) ≃+ (unitShiftObj R 0 ⟶ SSet.hoObj x) := fun x =>
    ((eqToIso (Prestack.moduleHomologyHo_obj_mk x)).toLinearEquiv.toAddEquiv).trans (χ x).symm
  refine ⟨fun Z => ω Z.as.as, fun {Z W} f a => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, SSet.hoObj x = Z := ⟨Z.as.as, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y, SSet.hoObj y = W := ⟨W.as.as, rfl⟩
  obtain ⟨e, rfl⟩ : ∃ e : SSet.Edge x y,
      SSet.Truncated.HomotopyCategory.homMk e.toTruncated = f := by
    obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
    obtain ⟨Q, rfl⟩ := exists_eq_moduleObject y
    obtain ⟨c, rfl⟩ := exists_homMk_chainMapEdge f
    exact ⟨_, rfl⟩
  obtain ⟨g, hg, hmap⟩ := Prestack.moduleHomologyHo_map_homMk e
  apply (χ y).injective
  refine ((χ y).apply_symm_apply _).trans (Eq.trans ?_ (hχ e g hg _).symm)
  refine Eq.trans ?_ (congrArg (DGModule.homologyMapDegree g 0) ((χ x).apply_symm_apply _)).symm
  exact ConcreteCategory.congr_hom hmap a

omit [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))]

variable {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
  [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (φ : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

/-- The vertex of the family of modules of the value of a sheaf at the point. -/
abbrev valueVertexAt (v : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : (moduleFamily k) _⦋0⦌ :=
  (Prestack.pointValue hR ≫ moduleCategoryIncl R).app _ v

/-- The edge of the family of modules of the value of a map of sheaves at the point. -/
abbrev valueEdgeAt {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w) :
    SSet.Edge (valueVertexAt hR v) (valueVertexAt hR w) :=
  e.map (Prestack.pointValue hR ≫ moduleCategoryIncl R)

omit [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))] in
/-- The value of a map of sheaves has one input. -/
theorem fibre_valueEdgeAt {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w)
    (c : Fin (vertexTuple (valueVertexAt hR v)).index.card)
    (d : Fin (vertexTuple (valueVertexAt hR w)).index.card) :
    fibre (levelEdgeMap (valueEdgeAt hR e)).indexHom d = {c} := by
  obtain ⟨g, hg, -⟩ := Prestack.moduleHomologyHo_map_homMk (e.map (Prestack.pointValue hR))
  exact fibre_levelEdgeMap_of_pair_edge (valueEdgeAt hR e) hg c d

omit [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))] in
/-- The edge of the value is the value at the point of the map of sections along the points. -/
theorem valueEdgeAt_eq_eval {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w) :
    (valueEdgeAt hR e).edge = ((e.map (QCoh Y).ι).map
      (coCartesianSectionsEval (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ NFin.{u + 1}) y)).edge := by
  have h : Prestack.pointValue hR ≫ moduleCategoryIncl R = (QCoh Y).ι ≫
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) y := by
    rw [Prestack.pointValue_incl, coCartesianSectionsEval]
    exact congrArg (lift (SSet.const y) (𝟙 _) ≫ ·)
      (MonoidalClosed.uncurry_natural_left (QCoh Y).ι _)
  exact congrArg (fun f : (QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k => f.app (op ⦋1⦌) e.edge) h

set_option maxHeartbeats 400000 in
include φ hdist in
/-- **The homology at a point of shifts is the classes of the values**, so that the class of a map
of sheaves acts as the map on classes of the edge of its value. -/
theorem exists_valueHomology_shift_classes (m : ℤ) :
    ∃ ε : ∀ (v : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
        (c : Fin (vertexTuple (valueVertexAt hR v)).index.card),
        (Prestack.valueHomologyGroup hR).obj
            ((SSet.hoObj v : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))⟦-m⟧) ≃+
          ((vertexTuple (valueVertexAt hR v)).obj c).homology m,
      ∀ {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w) c d
        (hi : fibre (levelEdgeMap (valueEdgeAt hR e)).indexHom d = {c})
        (x : (Prestack.valueHomologyGroup hR).obj
          ((SSet.hoObj v : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))⟦-m⟧)),
        ε w d ((Prestack.valueHomologyGroup hR).map
            ((shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (-m)).map
              (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)) x) =
          unaryClass (levelEdgeMap (valueEdgeAt hR e)) d hi m (ε v c x) := by
  have hC := isStableCategory_qcoh Y
  have := hC.quasicategory
  have := quasicategory_moduleCategory R
  have hM := isStableCategory_moduleCategory R
  obtain ⟨_, _, _, _, _, ψ, -, hdistM⟩ := exists_isTriangulated_hoFunctor (moduleCategory R) hM
  obtain ⟨_, -⟩ := exists_isTriangulated_of_preservesSmallColimits
    (Prestack.preservesSmallColimits_pointValue hR) hM.exists_zero φ ψ hC.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y) fun _ => inferInstance) hdist hdistM
  obtain ⟨ω, hω⟩ := exists_moduleHomologyHo_homEquiv (R := R)
  obtain ⟨χ, hχ⟩ := exists_unitShift_homEquiv (R := R) m
  obtain ⟨T, hT⟩ := exists_moduleClassesEquiv (R := R) m
  obtain ⟨a⟩ := nonempty_shift_int_iso ψ ((SemifreeModule.unit R.1.obj).shift 0) m
  obtain ⟨b⟩ := nonempty_shift_add_iso (R := R) (SemifreeModule.unit R.1.obj) 0 m
  obtain ⟨E, hE⟩ := exists_shift_homEquiv (SSet.hoFunctor.map (Prestack.pointValue hR)).toFunctor
    (Prestack.valueHomologyGroup hR) _
    ((Functor.associator _ _ _).symm ≪≫ Prestack.valueHomologyGroupIso hR)
    (a ≪≫ b ≪≫ eqToIso (by rw [zero_add])).symm ω hω
  let val : (moduleCategory R) _⦋0⦌ → (moduleFamily k) _⦋0⦌ := (moduleCategoryIncl R).app _
  let κ : ∀ (z : (moduleCategory R) _⦋0⦌) (c : Fin (vertexTuple (val z)).index.card),
      (unitShiftObj R m ⟶ SSet.hoObj z) ≃+ ((vertexTuple (val z)).obj c).homology m := fun z c =>
    (χ z).trans (T _ _ (tupleOf_moduleCategoryIncl R z) c)
  have hκ : ∀ {z z'} (e : SSet.Edge z z') c d
      (hi : fibre (levelEdgeMap (e.map (moduleCategoryIncl R))).indexHom d = {c})
      (a : unitShiftObj R m ⟶ SSet.hoObj z),
      κ z' d (a ≫ SSet.Truncated.HomotopyCategory.homMk e.toTruncated) =
        unaryClass (levelEdgeMap (e.map (moduleCategoryIncl R))) d hi m (κ z c a) := by
    intro z z' e c d hi a
    obtain ⟨g, hg, -⟩ := Prestack.moduleHomologyHo_map_homMk e
    exact (congrArg (T _ _ (tupleOf_moduleCategoryIncl R z') d) (hχ e g hg a)).trans
      (hT (tupleOf_moduleCategoryIncl R z) (tupleOf_moduleCategoryIncl R z') g
        (e.map (moduleCategoryIncl R)) hg c d hi (χ z a)).symm
  refine ⟨fun v c => (E (SSet.hoObj v)).trans (κ ((Prestack.pointValue hR).app _ v) c),
    fun {v w} e c d hi x => ?_⟩
  have h₁ := hE (SSet.Truncated.HomotopyCategory.homMk e.toTruncated :
    (SSet.hoObj v : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ SSet.hoObj w) x
  have h₂ : (SSet.hoFunctor.map (Prestack.pointValue hR)).toFunctor.map
      (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) =
      SSet.Truncated.HomotopyCategory.homMk (e.map (Prestack.pointValue hR)).toTruncated :=
    Prestack.mapHomotopyCategory_pointValue_homMk hR e
  exact (congrArg (κ _ d) (h₁.trans (congrArg (E (SSet.hoObj v) x ≫ ·) h₂))).trans
    (hκ (e.map (Prestack.pointValue hR)) c d hi (E (SSet.hoObj v) x))

end Value

end LanglandsTheory

end
