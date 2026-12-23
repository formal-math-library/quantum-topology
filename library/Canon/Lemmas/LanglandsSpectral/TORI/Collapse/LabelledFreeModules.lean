import Canon.Lemmas.DerivedGeometry.DG.FreeSection
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Free modules with two labellings

A free module on two generators, one in degree zero and one in degree one, is chosen by saying
which generator has degree zero.  Exchanging the generators is an isomorphism, so the two choices
form a section of the family of modules over semifree algebras times two isomorphic points, with
values that differ.

## Main results

* `LanglandsSpectral.ColourCollapse.labelledSection`, with
  `LanglandsSpectral.ColourCollapse.isCoCartesianEdge_labelledSection` and
  `LanglandsSpectral.ColourCollapse.labelledSection_separates`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace LanglandsSpectral.ColourCollapse

variable {k : Type u} [CommRing k]

/-- The two generators. -/
abbrev Label : Type u := ULift.{u} Bool

/-- The generator labelled by the choice has degree zero, the other degree one. -/
def labelDeg (b : Bool) : Label.{u} → ℤ := fun i => if i.down = b then 0 else 1

/-- The bijection of generators between two choices. -/
def relabel (b c : Bool) : Label.{u} ≃ Label.{u} where
  toFun i := ⟨Bool.xor (Bool.xor b c) i.down⟩
  invFun i := ⟨Bool.xor (Bool.xor b c) i.down⟩
  left_inv := fun ⟨i⟩ => by cases b <;> cases c <;> cases i <;> rfl
  right_inv := fun ⟨i⟩ => by cases b <;> cases c <;> cases i <;> rfl

/-- It keeps the degrees. -/
theorem labelDeg_relabel_symm (b c : Bool) (i : Label.{u}) :
    labelDeg b ((relabel b c).symm i) = labelDeg c i := by
  obtain ⟨i⟩ := i
  cases b <;> cases c <;> cases i <;> rfl

/-- The bijections compose. -/
theorem relabel_symm_trans (b c e : Bool) (i : Label.{u}) :
    (relabel b c).symm ((relabel c e).symm i) = (relabel b e).symm i := by
  obtain ⟨i⟩ := i
  cases b <;> cases c <;> cases e <;> cases i <;> rfl

/-- The bijection of a choice with itself is the identity. -/
theorem relabel_symm_self (b : Bool) (i : Label.{u}) : (relabel b b).symm i = i := by
  obtain ⟨i⟩ := i
  cases b <;> cases i <;> rfl

/-- A map of algebras applied to the coefficients, exchanging the generators. -/
def relabelValue {A B : DGAlgCat.{u} k} (φ : A ⟶ B) (b c : Bool) :
    (Label.{u} →₀ A.carrier) →+ (Label.{u} →₀ B.carrier) :=
  (Finsupp.domCongr (relabel b c)).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom φ.toAlgHom.toRingHom.toAddMonoidHom)


/-- The value at a generator. -/
theorem relabelValue_single {A B : DGAlgCat.{u} k} (φ : A ⟶ B) (b c : Bool) (i : Label.{u}) :
    relabelValue φ b c (Finsupp.single ((relabel b c).symm i) 1) = Finsupp.single i 1 := by
  simp [relabelValue]

/-- It commutes with the differentials of free modules. -/
theorem relabelValue_extendD {A B : DGAlgCat.{u} k} (φ : A ⟶ B) (b c : Bool)
    (x : Label.{u} →₀ A.carrier) :
    relabelValue φ b c (SemifreeModule.extendD A (fun _ => 0) x) =
      SemifreeModule.extendD B (fun _ => 0) (relabelValue φ b c x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single j r => simp [relabelValue, SemifreeModule.extendD_single, φ.map_d]

/-- A map of algebras on one level of forms, applied to the coefficients with exchanged
generators. -/
def relabelLevel (b c : Bool) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {n : SimplexCategoryᵒᵖ} (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n) :
    (freeSectionTuple (labelDeg b) R).level n ⟶ (freeSectionTuple (labelDeg c) S).level n where
  algHom := χ
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear χ.hom _ a (ModuleTuple.fibre_id a) _
    (relabelValue χ.hom b c)
    (fun {m} x hx i => (congrArg (fun z => χ.hom.toAlgHom
        ((show Label.{u} →₀ _ from x) ((relabel b c).symm i)) ∈
          ((tensorForms S.1).obj n).obj.deg (m - z)) (labelDeg_relabel_symm b c i)).mp
      (χ.hom.map_mem (hx ((relabel b c).symm i))))
    (fun r (x : Label.{u} →₀ ((tensorForms R.1).obj n).obj.carrier) =>
      Finsupp.ext fun i => map_mul χ.hom.toAlgHom r (x ((relabel b c).symm i)))
    (fun (x : Label.{u} →₀ ((tensorForms R.1).obj n).obj.carrier) => by
      show relabelValue χ.hom b c (SemifreeModule.extendD _
          ((SemifreeModule.free R.1.obj (labelDeg b)).baseChange
            ((constIncl R.1).app n).hom).differential x) =
        SemifreeModule.extendD _ ((SemifreeModule.free S.1.obj (labelDeg c)).baseChange
          ((constIncl S.1).app n).hom).differential (relabelValue χ.hom b c x)
      rw [baseChange_free_differential, baseChange_free_differential]
      exact relabelValue_extendD χ.hom b c x)

/-- The identity keeps everything. -/
theorem relabelLevel_id (b : Bool) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (n : SimplexCategoryᵒᵖ) : relabelLevel b b (𝟙 ((tensorForms R.1).obj n)) = 𝟙 _ :=
  ModuleTuple.Hom.ext rfl rfl fun _ x => Finsupp.ext fun i =>
    congrArg (fun j => (show Label.{u} →₀ _ from (x _).val) j) (relabel_symm_self b i)

/-- They compose. -/
theorem relabelLevel_comp (b c e : Bool) {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {n : SimplexCategoryᵒᵖ} (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n)
    (χ' : (tensorForms S.1).obj n ⟶ (tensorForms T.1).obj n) :
    relabelLevel b e (χ ≫ χ') = relabelLevel b c χ ≫ relabelLevel c e χ' := by
  refine ModuleTuple.Hom.ext rfl (Category.comp_id _).symm fun a x => ?_
  change _ = (Int.negOnePow (crossing _ _ _) : ℤ) • _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · exact Finsupp.ext fun i => (congrArg
      (fun j => χ'.hom.toAlgHom (χ.hom.toAlgHom ((show Label.{u} →₀ _ from (x _).val) j)))
      (relabel_symm_trans b c e i)).symm
  · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : c = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

/-- They commute with pullback of forms. -/
theorem levelMap_relabelLevel (b c : Bool) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n')
    (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n)
    (χ' : (tensorForms R.1).obj n' ⟶ (tensorForms S.1).obj n')
    (h : (tensorForms R.1).map f ≫ χ' = χ ≫ (tensorForms S.1).map f) :
    (freeSectionTuple (labelDeg b) R).levelMap f ≫ relabelLevel b c χ' =
      relabelLevel b c χ ≫ (freeSectionTuple (labelDeg c) S).levelMap f := by
  refine ModuleTuple.Hom.ext h rfl fun a x => ?_
  show (Int.negOnePow (crossing _ _ _) : ℤ) • _ = (Int.negOnePow (crossing _ _ _) : ℤ) • _
  refine congrArg₂ (fun (s : ℤ) w => s • w) rfl ?_
  exact Finsupp.ext fun i => congrArg
    (fun g : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n' =>
      g.hom.toAlgHom ((show Label.{u} →₀ _ from (x a).val) ((relabel b c).symm i))) h

/-- The free module of a choice, in the simplicial category of tuples. -/
abbrev labelObj (b : Bool) (R : (semifreeAlgebras k).Obj) : (moduleTuples k).Obj :=
  freeSectionTuple (labelDeg b) R

/-- The maps of the two free modules over maps of algebras. -/
def relabelHom (b c : Bool) (R S : (semifreeAlgebras k).Obj) :
    (R ⟶[SSet.{u}] S) ⟶ (labelObj b R ⟶[SSet.{u}] labelObj c S) where
  app _ := ↾fun F =>
    ⟨{ app := fun n θ => relabelLevel b c (F.1.app n θ)
       naturality := fun f θ => levelMap_relabelLevel b c f _ _ (F.1.naturality f θ) }, F.2⟩
  naturality _ _ _ := rfl

/-- They keep identities. -/
theorem relabelHom_id (b : Bool) (R : (semifreeAlgebras k).Obj) :
    eId SSet.{u} R ≫ relabelHom b b R R =
      eId SSet.{u} (labelObj b R) := by
  refine NatTrans.ext (funext fun d => ?_)
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  apply Subtype.ext
  refine tupleSimplex_ext rfl ?_
  exact relabelLevel_id b _

/-- They keep composition. -/
theorem relabelHom_comp (b c e : Bool) (R S T : (semifreeAlgebras k).Obj) :
    eComp SSet.{u} R S T ≫ relabelHom b e R T =
      (relabelHom b c R S ⊗ₘ relabelHom c e S T) ≫
        eComp SSet.{u} (labelObj b R) (labelObj c S) (labelObj e T) := by
  refine NatTrans.ext (funext fun d => ?_)
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  apply Subtype.ext
  refine tupleSimplex_ext rfl ?_
  exact relabelLevel_comp b c e _ _

/-- Free modules along a simplex of algebras with chosen labels at its vertices. -/
def labelledFree {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) (semifreeAlgebras k).Obj)
    (β : J → Bool) : EnrichedFunctor SSet.{u} (SimplicialThickening J) (moduleTuples k).Obj where
  obj i := labelObj (β i.as) (S.obj i)
  map i j := S.map i j ≫ relabelHom (β i.as) (β j.as) (S.obj i) (S.obj j)
  map_id i := by rw [EnrichedFunctor.map_id_assoc, relabelHom_id]
  map_comp i j l := by
    rw [EnrichedFunctor.map_comp_assoc, relabelHom_comp (β i.as) (β j.as) (β l.as),
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

/-- **The free modules with two labellings**, over algebras times two isomorphic points. -/
def labelledSection :
    DGAlgebra k ⊗ (nerve (Codiscrete (ULift.{u + 1} Bool)) : SSet.{u + 1}) ⟶ moduleFamily k where
  app d := ↾fun x => labelledFree (J := ULift.{u} (Fin (d.unop.len + 1))) x.1
    fun i => (x.2.obj i.down).as.down
  naturality _ _ _ := rfl

/-- They lie over their algebras and one position. -/
theorem labelledSection_proj :
    labelledSection ≫ moduleFamilyProj k = lift (fst _ _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext d x
    rfl
  · rw [Category.assoc, moduleFamilyProj, lift_snd, lift_snd]
    ext d x
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A map that exchanges the generators on every level is strictly coCartesian. -/
theorem isStrictlyCoCartesianPair_relabel (b c : Bool) {X Y : (semifreeAlgebras k).Obj}
    (f : labelObj b X ⟶ labelObj c Y)
    (hf : ∀ d, ∃ χ, f.1.app d = relabelLevel b c χ) :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) f := by
  refine isStrictlyCoCartesianPair_of_genTuple f
    (fun d j => (relabel b c).symm.trans (gensSingleEquiv
      ((freeSectionTuple (labelDeg b) X).levelModule d) j
        (T := fibre (f.1.app d).indexHom j) ?_)) fun d j i => ?_
  · obtain ⟨χ, hχ⟩ := hf d
    exact (congrArg (fun φ => fibre φ j) (congrArg ModuleTuple.Hom.indexHom hχ)).trans
      (ModuleTuple.fibre_id j)
  · obtain ⟨χ, hχ⟩ := hf d
    revert hχ
    generalize f.1.app d = F
    rintro rfl
    refine DGModule.Homog.ext ?_ ?_
    · refine (Finset.sum_congr (ModuleTuple.fibre_id j) fun _ _ => rfl).trans
        ((Finset.sum_singleton _ j).trans ?_)
      exact (congrArg DGModule.Homog.degree (genTuple_gensSingleEquiv
        ((freeSectionTuple (labelDeg b) X).levelModule d) j (ModuleTuple.fibre_id j)
        ((relabel b c).symm i))).trans (labelDeg_relabel_symm b c i)
    · show relabelValue χ.hom b c (DGModule.Homog.val
          (genTuple (gensSingleEquiv ((freeSectionTuple (labelDeg b) X).levelModule d) j
            (ModuleTuple.fibre_id j) ((relabel b c).symm i)) j)) = Finsupp.single i 1
      refine Eq.trans (congrArg _ (congrArg DGModule.Homog.val (genTuple_gensSingleEquiv
        ((freeSectionTuple (labelDeg b) X).levelModule d) j (ModuleTuple.fibre_id j)
        ((relabel b c).symm i)))) ?_
      change relabelValue _ b c (Finsupp.single ((relabel b c).symm i) 1) = Finsupp.single i 1
      exact relabelValue_single χ.hom b c i

/-- They send every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_labelledSection
    (e : (DGAlgebra k ⊗ (nerve (Codiscrete (ULift.{u + 1} Bool)) : SSet.{u + 1})) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) (labelledSection.app _ e) := by
  let A : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := e.1
  let S := labelledFree A fun i => (e.2.obj i.down).as.down
  refine Eq.mpr (congrArg (InfinityCat.IsCoCartesianEdge (moduleFamilyProj k))
    (CoherentNerve.eq_ofOrderFunctor_mk₁ S)) ?_
  exact CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_relabel _ _ ((CoherentNerve.underlying S).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))
      fun d => ⟨_, rfl⟩)

omit [Algebra ℚ k] in
/-- **The two labellings differ.** -/
theorem labelledSection_separates {a a' : (DGAlgebra k) _⦋0⦌}
    {b b' : ComposableArrows (Codiscrete (ULift.{u + 1} Bool)) 0}
    (h : labelledSection.app (op ⦋0⦌) (a, b) = labelledSection.app (op ⦋0⦌) (a', b')) :
    (b.obj 0).as = (b'.obj 0).as := by
  let P : SemifreeTuple k → Prop := fun T => ∀ (i : Fin T.index.card)
    (e : (T.obj i).basis = Label.{u}), (T.obj i).degree (cast e.symm ⟨true⟩) = 0
  have key : ∀ (A : (DGAlgebra k) _⦋0⦌) (c : ComposableArrows (Codiscrete (ULift.{u + 1} Bool)) 0),
      P ((labelledSection.app (op ⦋0⦌) (A, c)).obj ⟨⟨0⟩⟩) ↔ (c.obj 0).as.down = true := by
    refine fun A c => ⟨fun hP => ?_, fun hc i e => ?_⟩
    · have h0 : labelDeg.{u} (c.obj 0).as.down ⟨true⟩ = 0 := hP (0 : Fin 1) rfl
      revert h0
      cases (c.obj 0).as.down <;> simp [labelDeg]
    · change labelDeg.{u} (c.obj 0).as.down ⟨true⟩ = 0
      simp [labelDeg, hc]
  refine ULift.ext _ _ (Bool.eq_iff_iff.mpr ?_)
  rw [← key a b, ← key a' b', h]

end LanglandsSpectral.ColourCollapse

end
