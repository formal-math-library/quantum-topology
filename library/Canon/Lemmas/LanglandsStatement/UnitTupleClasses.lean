import Canon.DerivedGeometry.DG.EdgeMap
import Canon.LanglandsStatement.ExponentialCrystal
import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.InfinityCat.Filtered.LeftKan

/-!
# Classes of degree zero of the unit tuples

The multiples of the generator of an algebra as a module over itself, their behaviour along the
edges of the section of unit tuples and along degenerate edges, and the loops that an edge of a
left fibration carries from its start to its end.

## Main results

* `LanglandsStatement.UnitTupleClasses.isFrame_unitCycle`
* `LanglandsStatement.UnitTupleClasses.single_sub_mem`
* `LanglandsStatement.UnitTupleClasses.eq_of_degenerate`
* `LanglandsStatement.UnitTupleClasses.exists_transported_loop`
-/

namespace LanglandsStatement.UnitTupleClasses

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory DerivedGeometry CommDGAlgCat InfinityCat SSet

noncomputable section

variable {k : Type u} [Field k] (R : {A : CommDGAlgCat.{u} k // IsSemifree A})

/-- In a module free on one generator of degree zero the coefficient of a member of degree `n`
has degree `n`. -/
theorem unit_apply_mem {A B : DGAlgCat.{u} k} (φ : A ⟶ B) {n : ℤ} {z : PUnit.{u + 1} →₀ B.carrier}
    (hz : z ∈ ((SemifreeModule.unit A).baseChange φ).toDGModule.deg n) :
    z PUnit.unit ∈ B.deg n := by
  have h : z PUnit.unit ∈ B.deg (n - 0) := hz PUnit.unit
  rwa [sub_zero] at h

/-- The edge of an identity gives the identity at level zero. -/
theorem moduleEdgeMap_degenerate (X : (moduleTuples k).Obj) :
    moduleEdgeMap ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 X))) = 𝟙 ((show SemifreeTuple k from X).level (op ⦋0⦌)) :=
  congrArg (fun g : X ⟶ X => g.1.app (op ⦋0⦌))
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ (𝟙 X)) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))

/-- The differential on a multiple of the generator. -/
theorem unit_d_apply {A B : DGAlgCat.{u} k} (φ : A ⟶ B) (c : B.carrier) :
    ((SemifreeModule.unit A).baseChange φ).toDGModule.d (Finsupp.single PUnit.unit c) =
      (Finsupp.single PUnit.unit (B.d c) : PUnit.{u + 1} →₀ B.carrier) := by
  refine (SemifreeModule.extendD_single _ PUnit.unit c).trans ?_
  change _ + Twist.twist B c • (0 : PUnit.{u + 1} →₀ A.carrier).mapRange φ.toAlgHom (map_zero _) = _
  rw [Finsupp.mapRange_zero, smul_zero, add_zero]

/-- The generator of the algebra as a module over itself. -/
def unitCycle (j : Fin (unitTuple R).index.card) : (levelModule (unitTuple R) j).cycles 0 :=
  ⟨Finsupp.single PUnit.unit 1,
    SemifreeModule.single_mem _ (SetLike.one_mem_graded _) (zero_add _),
    (unit_d_apply _ _).trans ((congrArg (Finsupp.single PUnit.unit) (DGAlgCat.d_unit _)).trans
      (Finsupp.single_zero _))⟩

/-- The generator is a frame. -/
theorem isFrame_unitCycle (j : Fin (unitTuple R).index.card) :
    IsFrame (levelModule (unitTuple R) j) (unitCycle R j) := by
  have hs : ∀ r : ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier,
      r • (unitCycle R j).1 = Finsupp.single PUnit.unit r := fun r =>
    (Finsupp.smul_single r PUnit.unit 1).trans (congrArg _ (mul_one r))
  refine fun n => ⟨fun z hz => ?_, fun r hr hd hb => ?_⟩
  · change PUnit.{u + 1} →₀ ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier at z
    have e : z = Finsupp.single PUnit.unit (z PUnit.unit) := Finsupp.unique_single z
    refine ⟨z PUnit.unit, unit_apply_mem _ hz.1, ?_, ?_⟩
    · have h := (congrArg _ e).symm.trans hz.2
      exact Finsupp.single_eq_zero.1 ((unit_d_apply _ _).symm.trans h)
    · exact (sub_eq_zero.2 ((hs _).trans e.symm)).symm ▸ zero_mem _
  · obtain ⟨w, hw, h⟩ := hb
    change PUnit.{u + 1} →₀ ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier at w
    refine ⟨w PUnit.unit, unit_apply_mem _ hw, ?_⟩
    rw [hs, Finsupp.unique_single w] at h
    exact Finsupp.single_injective _ ((unit_d_apply _ _).symm.trans h)

variable {R}

/-- A cycle acts on classes by multiplication. -/
theorem smul_mk {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) (a : zeroCycles R)
    (x : N.cycles 0) :
    toZeroHomology R a • (QuotientAddGroup.mk x : N.homology 0) =
      DGModule.onCycles N 0 a x :=
  rfl

/-- A multiple of a cycle by a scalar. -/
def scaled {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) (a : k) (x : N.cycles 0) : N.cycles 0 :=
  ⟨(algebraMap k (zeroCycles R) a).1 • x.1,
    by simpa using N.smul_mem (algebraMap k (zeroCycles R) a).2.1 x.2.1, by
      change N.d _ = 0
      rw [N.d_smul x.1 (algebraMap k (zeroCycles R) a).2.1, (algebraMap k (zeroCycles R) a).2.2,
        show N.d x.1 = 0 from x.2.2, zero_smul, smul_zero, smul_zero, add_zero]⟩

/-- A scalar acts on a class by scaling a cycle. -/
theorem algebraMap_smul_mk {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) (a : k)
    (x : N.cycles 0) :
    algebraMap k R.zeroHomology a • (QuotientAddGroup.mk x : N.homology 0) =
      QuotientAddGroup.mk (scaled N a x) :=
  (congrArg (· • (QuotientAddGroup.mk x : N.homology 0))
    ((toZeroHomology R).commutes a).symm).trans (smul_mk N _ x)

/-- The class of the generator, at a tuple of one copy of the algebra. -/
def unitClass (M : SemifreeTuple k) (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    (h : M = unitTuple R) (j : Fin M.index.card) : (levelModule M j).homology 0 := by
  subst h
  exact QuotientAddGroup.mk (unitCycle R j)

/-- The scalar multiples of the class of the generator. -/
def unitMultiple (M : SemifreeTuple k) (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    (h : M = unitTuple R) (j : Fin M.index.card) : k →+ (levelModule M j).homology 0 :=
  AddMonoidHom.mk'
    (fun a => algebraMap k ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology a • unitClass M R h j)
    fun a b => by rw [map_add, add_smul]

/-- The multiples are linear in the scalar. -/
theorem unitMultiple_mul (M : SemifreeTuple k) (R : {A : CommDGAlgCat.{u} k // IsSemifree A})
    (h : M = unitTuple R) (j : Fin M.index.card) (a b : k) :
    unitMultiple M R h j (a * b) =
      algebraMap k ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology a • unitMultiple M R h j b := by
  exact (congrArg (· • unitClass M R h j) (map_mul _ a b)).trans (mul_smul _ _ _)

/-- An edge of unit tuples is that of a map of algebras. -/
theorem unitSection_edge (T : (DGAlgebra k) _⦋1⦌) :
    ∃ σ, moduleEdgeMap ((unitSection k).app _ T) = unitLevelHom σ := by
  let T' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := T
  let φ := (CoherentNerve.underlying T').map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  refine ⟨φ.1.app (op ⦋0⦌), ?_⟩
  refine Eq.trans ?_ (underlying_unitFunctor_app k φ (op ⦋0⦌))
  have hmap : ∀ {X Y : SimplicialThickening (ULift.{u} (Fin 2))} (p : X ⟶ Y),
      (CoherentNerve.underlying (EnrichedFunctor.comp SSet T' (unitFunctor k))).map p =
        (CoherentNerve.underlying (unitFunctor k)).map ((CoherentNerve.underlying T').map p) := by
    intro X Y p
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    exact (congrArg (fun z => (homEquiv' _ _).symm (((unitFunctor k).map _ _).app _ z))
      (Equiv.apply_symm_apply _ _)).symm
  exact congrArg (fun h : (show (moduleTuples k).Obj from unitTuple (T'.obj ⟨⟨0⟩⟩)) ⟶
    (show (moduleTuples k).Obj from unitTuple (T'.obj ⟨⟨1⟩⟩)) => h.1.app (op ⦋0⦌)) (hmap _)

/-- A map of unit tuples is the map of algebras on the coefficient. -/
theorem single_unitLevelHom {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    (σ : (tensorForms R.1).obj (op ⦋0⦌) ⟶ (tensorForms S.1).obj (op ⦋0⦌))
    (i : Fin ((unitTuple R).level (op ⦋0⦌)).index.card)
    (j : Fin ((unitTuple S).level (op ⦋0⦌)).index.card)
    (hij : (unitLevelHom σ).indexHom i = some j)
    (x : (((unitTuple R).level (op ⦋0⦌)).obj i).cycles 0) :
    ((unitLevelHom σ).maps j).single i 0 x.1 x.2.1 =
      sectionUnitMap ((constIncl R.1).app (op ⦋0⦌)).hom ((constIncl S.1).app (op ⦋0⦌)).hom σ.hom
        x.1 := by
  obtain rfl : i = j := Option.some_injective _ hij
  exact congrArg (sectionUnitMap ((constIncl R.1).app (op ⦋0⦌)).hom
    ((constIncl S.1).app (op ⦋0⦌)).hom σ.hom) (by simp [DGModule.slot]; rfl)

/-- A map of modules takes cycles with the class of `c` to cycles with the class of its image. -/
theorem map_sub_mem_boundaries {A B : CommDGAlgCat.{u} k} {N : DGModule A.obj}
    {N' : DGModule B.obj} (g : N.carrier →+ N'.carrier)
    (hmem : ∀ {n : ℤ} {v : N.carrier}, v ∈ N.deg n → g v ∈ N'.deg n)
    (hd : ∀ v, g (N.d v) = N'.d (g v)) {x c : N.cycles 0} {x' c' : N'.cycles 0}
    (hx : (QuotientAddGroup.mk x : N.homology 0) = QuotientAddGroup.mk c)
    (hx' : (QuotientAddGroup.mk x' : N'.homology 0) = QuotientAddGroup.mk c')
    (hg : g c.1 = c'.1) : g x.1 - x'.1 ∈ N'.boundaries 0 := by
  obtain ⟨w, hw, e⟩ := QuotientAddGroup.eq.1 hx
  obtain ⟨w', hw', e'⟩ := QuotientAddGroup.eq.1 hx'
  refine ⟨w' - g w, sub_mem hw' (hmem hw), ?_⟩
  change N.d w = -x.1 + c.1 at e
  change N'.d w' = -x'.1 + c'.1 at e'
  rw [map_sub, ← hd, e, e', map_add, map_neg, hg]
  abel

/-- Along an edge of the structure sheaf the multiples of the generator go to themselves. -/
theorem single_sub_mem (T : (DGAlgebra k) _⦋1⦌) (S : (moduleFamily k) _⦋1⦌)
    (hS : S = (unitSection k).app _ T) {R R' : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    (h : tupleOf ((moduleFamily k).δ 1 S) = unitTuple R)
    (h' : tupleOf ((moduleFamily k).δ 0 S) = unitTuple R')
    (i : Fin (tupleOf ((moduleFamily k).δ 1 S)).index.card)
    (j : Fin (tupleOf ((moduleFamily k).δ 0 S)).index.card)
    (hij : (moduleEdgeMap S).indexHom i = some j) (a : k)
    (x : (levelModule (tupleOf ((moduleFamily k).δ 1 S)) i).cycles 0)
    (x' : (levelModule (tupleOf ((moduleFamily k).δ 0 S)) j).cycles 0)
    (hx : QuotientAddGroup.mk x = unitMultiple _ R h i a)
    (hx' : QuotientAddGroup.mk x' = unitMultiple _ R' h' j a) :
    ((moduleEdgeMap S).maps j).single i 0 x.1 x.2.1 - x'.1 ∈
      (levelModule (tupleOf ((moduleFamily k).δ 0 S)) j).boundaries 0 := by
  subst hS
  obtain rfl : R = (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (semifreeAlgebras k).Obj from T).obj ⟨⟨0⟩⟩ :=
    congrArg SemifreeTuple.alg (h.symm.trans rfl)
  obtain rfl : R' = (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (semifreeAlgebras k).Obj from T).obj ⟨⟨1⟩⟩ :=
    congrArg SemifreeTuple.alg (h'.symm.trans rfl)
  replace hx : QuotientAddGroup.mk x = QuotientAddGroup.mk (scaled _ a (unitCycle _ i)) :=
    hx.trans (algebraMap_smul_mk _ a _)
  replace hx' : QuotientAddGroup.mk x' = QuotientAddGroup.mk (scaled _ a (unitCycle _ j)) :=
    hx'.trans (algebraMap_smul_mk _ a _)
  obtain ⟨σ, hσ⟩ := unitSection_edge T
  generalize moduleEdgeMap ((unitSection k).app _ T) = f at hσ hij ⊢
  subst hσ
  refine Eq.mpr (congrArg (fun z => z - x'.1 ∈ _) (single_unitLevelHom σ i j hij x))
    (map_sub_mem_boundaries (sectionUnitMap _ _ σ.hom) (fun h => unitMap_mem _ _ _ h)
      (fun v => unitMap_d _ _ _ v) hx hx' ?_)
  refine (unitMap_smul _ _ _ _ _).trans (congrArg₂ (· • ·) (σ.hom.toAlgHom.commutes a) ?_)
  exact unitMap_gen _ _ _ PUnit.unit

/-- A cycle of the algebra takes boundaries to boundaries. -/
theorem smul_mem_boundaries {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) {m n : ℤ}
    {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) (hd : R.obj.d r = 0) {y : N.carrier}
    (hy : y ∈ N.boundaries n) : r • y ∈ N.boundaries (m + n) := by
  obtain ⟨w, hw, rfl⟩ := hy
  refine ⟨(m.negOnePow : ℤ) • (r • w), ?_, ?_⟩
  · rw [add_assoc]
    exact zsmul_mem (N.smul_mem hr hw) _
  · rw [map_zsmul, N.d_smul w hr, hd, zero_smul, zero_add, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

/-- Families of classes compatible along a degenerate edge are equal. -/
theorem eq_of_degenerate (X : SemifreeTuple k) (G : (moduleFamily k) _⦋1⦌)
    (hG : G = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 (show (moduleTuples k).Obj from X))))
    (P P' : ∀ M, M = X → ∀ j : Fin M.index.card, (levelModule M j).homology 0)
    (h : ∀ (h₁ : tupleOf ((moduleFamily k).δ 1 G) = X) (h₀ : tupleOf ((moduleFamily k).δ 0 G) = X)
      (i : Fin (tupleOf ((moduleFamily k).δ 1 G)).index.card)
      (j : Fin (tupleOf ((moduleFamily k).δ 0 G)).index.card),
      (moduleEdgeMap G).indexHom i = some j → ∀ (x : (levelModule _ i).cycles 0)
        (x' : (levelModule _ j).cycles 0), QuotientAddGroup.mk x = P _ h₁ i →
          QuotientAddGroup.mk x' = P' _ h₀ j →
            ((moduleEdgeMap G).maps j).single i 0 x.1 x.2.1 - x'.1 ∈
              (levelModule _ j).boundaries 0)
    (j : Fin X.index.card) : P X rfl j = P' X rfl j := by
  subst hG
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (P X rfl j)
  obtain ⟨x', hx'⟩ := QuotientAddGroup.mk_surjective (P' X rfl j)
  have h2 := h rfl rfl j j (congrArg (fun f : X.level (op ⦋0⦌) ⟶ X.level (op ⦋0⦌) => f.indexHom j)
    (moduleEdgeMap_degenerate (show (moduleTuples k).Obj from X))) x x' hx hx'
  generalize hf : moduleEdgeMap ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 (show (moduleTuples k).Obj from X)))) = f at h2
  rw [moduleEdgeMap_degenerate] at hf
  subst hf
  refine hx.symm.trans ((QuotientAddGroup.eq.2 ?_).trans hx')
  have e : ((𝟙 (X.level (op ⦋0⦌)) : X.level (op ⦋0⦌) ⟶ X.level (op ⦋0⦌)).maps j).single j 0 x.1 x.2.1 = x.1 := by
    exact congrArg DGModule.Homog.val (dif_pos rfl)
  have h3 : x.1 - x'.1 ∈ (levelModule X j).boundaries 0 := e ▸ h2
  obtain ⟨w, hw, e'⟩ := neg_mem h3
  exact ⟨w, hw, e'.trans ((neg_sub _ _).trans (sub_eq_neg_add x'.1 x.1))⟩

/-- In a left fibration a loop over a degeneracy moves along an edge to one at its end. -/
theorem exists_transported_loop {X B : SSet.{u}} {q : X ⟶ B} (hq : SSet.leftFibrations q)
    {x y : X _⦋0⦌} (e : SSet.Edge x y) (l : SSet.Edge x x) (hl : q.app _ l.edge = B.σ 0 (q.app _ x)) :
    ∃ (e' : SSet.Edge x y) (ε : SSet.Edge y y), q.app _ ε.edge = B.σ 0 (q.app _ y) ∧
      Nonempty (SSet.Edge.CompStruct l e' e) ∧ Nonempty (SSet.Edge.CompStruct e ε e') := by
  have h1 : B.δ 1 (q.app _ e.edge) = q.app _ x :=
    (SSet.δ_naturality_apply q 1 e.edge).symm.trans (congrArg _ e.src_eq)
  have h0 : B.δ 0 (q.app _ e.edge) = q.app _ y :=
    (SSet.δ_naturality_apply q 0 e.edge).symm.trans (congrArg _ e.tgt_eq)
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hq.exists_triangle l.edge e.edge (B.σ 0 (q.app _ e.edge))
    (l.src_eq.trans e.src_eq.symm)
    ((SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by simp) _).trans
      ((congrArg (B.σ 0) h1).trans hl.symm))
    (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) _)
  let e' : SSet.Edge x y := SSet.Edge.mk (X.δ 0 τ)
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans l.tgt_eq))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans e.tgt_eq))
  have he' : q.app _ e'.edge = q.app _ e.edge :=
    (SSet.δ_naturality_apply q 0 τ).trans ((congrArg (B.δ 0) hτ).trans
      (SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) _))
  obtain ⟨τ', hτ'₂, hτ'₁, hτ'⟩ := hq.exists_triangle e.edge e'.edge (B.σ 1 (q.app _ e.edge))
    (e.src_eq.trans e'.src_eq.symm) (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
    ((SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans he'.symm)
  refine ⟨e', SSet.Edge.mk (X.δ 0 τ') ?_ ?_, ?_, ⟨SSet.Edge.CompStruct.mk τ hτ₂ rfl hτ₁⟩,
    ⟨SSet.Edge.CompStruct.mk τ' hτ'₂ rfl hτ'₁⟩⟩
  · exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ').symm.trans
      ((congrArg (X.δ 0) hτ'₂).trans e.tgt_eq)
  · exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ').symm.trans
      ((congrArg (X.δ 0) hτ'₁).trans e'.tgt_eq)
  · refine (SSet.δ_naturality_apply q 0 τ').trans ((congrArg (B.δ 0) hτ').trans ?_)
    exact (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp) _).trans
      (congrArg (B.σ 0) h0)

/-- A cycle with the class of a nonzero multiple of a frame is a frame. -/
theorem isFrame_of_mk_eq {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) {v : N.cycles 0}
    (hv : IsFrame N v) (w : N.cycles 0) (a : k) (ha : a ≠ 0)
    (hw : (QuotientAddGroup.mk w : N.homology 0) =
      algebraMap k R.zeroHomology a • QuotientAddGroup.mk v) : IsFrame N w := by
  let α : R.obj.carrier := algebraMap k R.obj.carrier a
  let β : R.obj.carrier := algebraMap k R.obj.carrier a⁻¹
  have hαβ : β * α = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have hα : α ∈ R.obj.deg 0 := (algebraMap k (zeroCycles R) a).2.1
  have hβ : β ∈ R.obj.deg 0 := (algebraMap k (zeroCycles R) a⁻¹).2.1
  have hdα : R.obj.d α = 0 := (algebraMap k (zeroCycles R) a).2.2
  have hdβ : R.obj.d β = 0 := (algebraMap k (zeroCycles R) a⁻¹).2.2
  have key : w.1 - α • v.1 ∈ N.boundaries 0 := by
    have h : -w.1 + α • v.1 ∈ N.boundaries 0 := by
      obtain ⟨y, hy, e⟩ := QuotientAddGroup.eq.1 (hw.trans (algebraMap_smul_mk N _ v))
      exact ⟨y, hy, e⟩
    simpa [neg_add_eq_sub] using neg_mem h
  intro n
  refine ⟨fun z hz => ?_, fun r hr hd hb => ?_⟩
  · obtain ⟨r, hr, hd, h⟩ := (hv n).1 z hz
    refine ⟨r * β, by simpa using SetLike.mul_mem_graded hr hβ, ?_, ?_⟩
    · rw [R.obj.d_mul β hr, hd, hdβ]; simp
    · have h2 := smul_mem_boundaries N (by simpa using SetLike.mul_mem_graded hr hβ : r * β ∈ R.obj.deg n)
        (by rw [R.obj.d_mul β hr, hd, hdβ]; simp) key
      rw [add_zero, smul_sub, smul_smul, mul_assoc, hαβ, mul_one] at h2
      have := add_mem h2 h
      rwa [sub_add_sub_cancel] at this
  · have h2 := smul_mem_boundaries N hr hd key
    rw [add_zero, smul_sub, smul_smul] at h2
    have h3 : (r * α) • v.1 ∈ N.boundaries n := by simpa using sub_mem hb h2
    obtain ⟨b, hb', e⟩ := (hv n).2 (r * α) (by simpa using SetLike.mul_mem_graded hr hα)
      (by rw [R.obj.d_mul α hr, hd, hdα]; simp) h3
    refine ⟨b * β, by simpa using SetLike.mul_mem_graded hb' hβ, ?_⟩
    rw [R.obj.d_mul β hb', hdβ, mul_zero, smul_zero, add_zero, e, mul_assoc]
    rw [← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]

end

end LanglandsStatement.UnitTupleClasses
