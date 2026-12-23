import Canon.DerivedGeometry.AlgebrasAgree
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.Algebras
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictCocone
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.DerivedGeometry.SingularSupport.PairTensorSupport
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection

/-!
# The algebra objects of polynomial algebras and their powers

A polynomial algebra gives, over every pointed finite set, the tuple of copies of its complex
over the ground ring and the tuple of copies of itself as a module over itself.  Along maps of
polynomial algebras and pointed maps both take products, so reading a complex as multiples of the
generator is a natural transformation from the first diagram to the second.

## Main definitions and results

* `LanglandsSpectral.UnitPower.powersFunctor k`: the powers of semifree algebras as a functor.
* `LanglandsSpectral.polynomialComparison k`: the natural transformation.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry DerivedGeometry.Koszul InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- Scalars of degree zero from a commutative monoid come out of all inputs as their product. -/
theorem toFun_smul_degree_zero {k : Type u} [CommRing k]
    {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A} {S : Finset (Fin p)}
    {N : DGModule B} (f : MultilinearMap φ M S N) {C : Type u} [CommMonoid C]
    (ψ : C →* A.carrier) (hψ : ∀ c, ψ c ∈ A.deg 0) (b : Fin p → C) (x : ∀ a, (M a).Homog) :
    f.toFun (fun a => (x a).smul (ψ (b a)) (hψ _)) =
      φ.toAlgHom (ψ (∏ a ∈ S, b a)) • f.toFun x := by
  classical
  suffices H : ∀ U : Finset (Fin p), U ⊆ S →
      f.toFun (fun a => if a ∈ U then (x a).smul (ψ (b a)) (hψ _) else x a) =
        φ.toAlgHom (ψ (∏ a ∈ U, b a)) • f.toFun x by
    rw [← H S subset_rfl]
    exact f.congr' fun a ha => (if_pos ha).symm
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp
  | insert a U ha ih =>
    intro hU
    rw [Finset.insert_subset_iff] at hU
    let z : ∀ c, (M c).Homog := fun c => if c ∈ U then (x c).smul (ψ (b c)) (hψ _) else x c
    have e : (fun c => if c ∈ insert a U then (x c).smul (ψ (b c)) (hψ _) else x c) =
        DGModule.slot z a ((z a).smul (ψ (b a)) (hψ _)) := by
      funext c
      rcases eq_or_ne c a with rfl | hc
      · rw [if_pos (Finset.mem_insert_self _ _)]
        simp [z, ha]
      · simp [hc, z]
    rw [e, f.map_smul' hU.1, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, ih hU.2,
      smul_smul, Finset.prod_insert ha, map_mul, map_mul]

end LanglandsSpectral

namespace LanglandsSpectral.UnitPower

variable {k : Type u} [CommRing k] {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}} {p q : ℕ}
  {n n' : SimplexCategoryᵒᵖ}

/-- The product of multiples of the generators is the product of their coefficients times the
generator. -/
theorem toFun_levelHom_smul (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n')
    (γ : FinPtd.of.{u} p ⟶ FinPtd.of q) (j : Fin q) {C : Type u} [CommMonoid C]
    (ψ : C →* ((tensorForms R.1).obj n).obj.carrier)
    (hψ : ∀ c, ψ c ∈ ((tensorForms R.1).obj n).obj.deg 0) (b : Fin p → C)
    (x : ∀ a, (((tuple R p).level n).obj a).Homog)
    (hx : ∀ a ∈ fibre γ j, x a = (gen R p n a).smul (ψ (b a)) (hψ _)) :
    ((levelHom σ γ).maps j).toFun x =
      (show ((tuple S q).level n').alg.obj.carrier from σ.hom.toAlgHom (ψ (∏ a ∈ fibre γ j, b a))) •
        (gen S q n' j).val := by
  refine (((levelHom σ γ).maps j).congr' hx).trans
    (((toFun_smul_degree_zero ((levelHom σ γ).maps j)) ψ hψ b (gen R p n)).trans
      (congrArg (_ • ·) ?_))
  exact (((levelHom σ γ).maps j).congr' fun a ha => (genTuple_of_mem
    (M := (tuple R p).levelModule n) (fun _ : fibre γ j => PUnit.unit) ha).symm).trans
      (toFun_levelHom σ γ j _)

variable (k) in
/-- The powers of semifree algebras, functorially in the algebra and the pointed finite set. -/
def powersFunctor : (semifreeAlgebras k).Obj × FinPtd.{u + 1} ⥤ (moduleTuples k).Obj where
  obj P := tuple P.1 P.2.card
  map {P Q} F := ⟨{
      app := fun n => levelHom (F.1.1.app n) (indexMap F.2)
      naturality := fun n n' f => by
        let R : {A : CommDGAlgCat.{u} k // IsSemifree A} := P.1
        let S : {A : CommDGAlgCat.{u} k // IsSemifree A} := Q.1
        let g : tensorForms R.1 ⟶ tensorForms S.1 := F.1.1
        show (tuple R P.2.card).levelMap f ≫ levelHom (g.app n') (indexMap F.2) =
          levelHom (g.app n) (indexMap F.2) ≫ (tuple S Q.2.card).levelMap f
        rw [levelMap_eq_levelHom, levelMap_eq_levelHom, levelHom_comp, levelHom_comp,
          Category.id_comp, Category.comp_id, g.naturality f] },
    fun n θ => F.1.2 n θ⟩
  map_id P := Subtype.ext <| NatTrans.ext <| funext fun n => levelHom_id
  map_comp F G := Subtype.ext <| NatTrans.ext <| funext fun n => (levelHom_comp _ _ _ _).symm

end LanglandsSpectral.UnitPower

namespace LanglandsSpectral

variable (k : Type u) [Field k]

/-- The diagram of the complexes of polynomial algebras over the pointed finite sets. -/
def polynomialSource :
    PolynomialAlgebraCat k × FinPtd.{u + 1} ⥤ (moduleTuples k).Obj :=
  (polynomialToCommAlg k).prod (𝟭 _) ⋙ algebraOperators k ⋙
    constantFormsFunctor (groundSemifree k)

/-- The diagram of the powers of polynomial algebras over the pointed finite sets. -/
def polynomialTarget :
    PolynomialAlgebraCat k × FinPtd.{u + 1} ⥤ (moduleTuples k).Obj :=
  (polynomialInclusion k).prod (𝟭 _) ⋙ UnitPower.powersFunctor k

variable {k}

/-- The complex of a polynomial algebra, as multiples of the generator. -/
def coordsToMultiples (a : PolynomialAlgebraCat k) :
    (algebraComplex ((polynomialToCommAlg k).obj a)).toDGModule.carrier →+
      (SemifreeModule.unit (polynomialDGAlgebra k a.arity).1.obj).toDGModule.carrier :=
  show _ →+ (PUnit.{u + 1} →₀ a.Ring) from
    (Finsupp.singleAddHom PUnit.unit).comp (ofCoords ((polynomialToCommAlg k).obj a))

theorem coordsToMultiples_mem {a : PolynomialAlgebraCat k} {n : ℤ}
    {v : (algebraComplex ((polynomialToCommAlg k).obj a)).toDGModule.carrier}
    (hv : v ∈ (algebraComplex ((polynomialToCommAlg k).obj a)).toDGModule.deg n) :
    coordsToMultiples a v ∈
      (SemifreeModule.unit (polynomialDGAlgebra k a.arity).1.obj).toDGModule.deg n := by
  by_cases hn : n = 0
  · subst hn
    intro i
    show _ ∈ (polynomialDGAlgebra k a.arity).1.obj.deg (0 - 0)
    rw [sub_zero]
    exact CommDGAlgCat.mem_degreeZeroDeg_zero _
  · have h : v = 0 := val_eq_zero _ (z := ⟨n, v, hv⟩) hn
    rw [h, map_zero]
    exact zero_mem _

/-- The map out of the ground ring takes scalars to constants. -/
theorem fromGround_apply (A : CommDGAlgCat.{u} k) (r : k) :
    (fromGround A).hom.toAlgHom r = algebraMap k A.obj.carrier r :=
  (fromGround A).hom.toAlgHom.commutes r

theorem coordsToMultiples_smul (a : PolynomialAlgebraCat k) (r : k)
    (v : Module.Free.ChooseBasisIndex k ((polynomialToCommAlg k).obj a) →₀ k) :
    (show PUnit.{u + 1} →₀ a.Ring from coordsToMultiples a (r • v)) =
      (show a.Ring from (fromGround (polynomialDGAlgebra k a.arity).1).hom.toAlgHom r) •
        (show PUnit.{u + 1} →₀ a.Ring from coordsToMultiples a v) := by
  have h : ofCoords ((polynomialToCommAlg k).obj a) (r • v) =
      r • (show a.Ring from ofCoords ((polynomialToCommAlg k).obj a) v) :=
    map_smul (Module.Free.chooseBasis k ((polynomialToCommAlg k).obj a)).repr.symm r v
  refine (congrArg (Finsupp.single PUnit.unit) (h.trans (Algebra.smul_def _ _))).trans ?_
  refine Eq.trans ?_ (congrArg (fun c : a.Ring =>
    c • (Finsupp.single PUnit.unit (ofCoords ((polynomialToCommAlg k).obj a) v) :
      PUnit.{u + 1} →₀ a.Ring)) (fromGround_apply (polynomialDGAlgebra k a.arity).1 r).symm)
  exact (Finsupp.smul_single (algebraMap k a.Ring r) PUnit.unit
    (show a.Ring from ofCoords ((polynomialToCommAlg k).obj a) v)).symm

theorem coordsToMultiples_d (a : PolynomialAlgebraCat k)
    (v : (algebraComplex ((polynomialToCommAlg k).obj a)).toDGModule.carrier) :
    coordsToMultiples a ((algebraComplex ((polynomialToCommAlg k).obj a)).toDGModule.d v) =
      (SemifreeModule.unit (polynomialDGAlgebra k a.arity).1.obj).toDGModule.d
        (coordsToMultiples a v) := by
  rw [algebraComplex_d, map_zero]
  show _ = SemifreeModule.extendD _ (fun _ => 0) (Finsupp.single PUnit.unit _)
  rw [SemifreeModule.extendD_single, smul_zero, add_zero]
  exact (Finsupp.single_zero _).symm

/-- The complexes of a polynomial algebra to its powers, over the map out of the ground ring. -/
def comparisonBase (a : PolynomialAlgebraCat k) (p : FinPtd.{u + 1}) :
    (SemifreeOperators.toTuple (R := groundSemifree k)
        (algebraTuple ((polynomialToCommAlg k).obj a) p)).toModuleTuple ⟶
      (UnitPower.tuple (polynomialDGAlgebra k a.arity) p.card).toModuleTuple where
  algHom := fromGround _
  indexHom := 𝟙 _
  maps j := MultilinearMap.ofSemilinear (fromGround (polynomialDGAlgebra k a.arity).1).hom
    (fun _ : Fin p.card => (algebraComplex ((polynomialToCommAlg k).obj a)).toDGModule) j
    (ModuleTuple.fibre_id j) _ (coordsToMultiples a) (fun h => coordsToMultiples_mem h)
    (fun r v => coordsToMultiples_smul a r v) (coordsToMultiples_d a)

/-- The comparison followed by the constants, on a tuple of elements. -/
theorem comparisonBase_constants_maps (a : PolynomialAlgebraCat k) (p : FinPtd.{u + 1})
    (n : SimplexCategoryᵒᵖ) (j : Fin p.card)
    (x : Fin p.card → (algebraComplex ((polynomialToCommAlg k).obj a)).toDGModule.Homog) :
    ((comparisonBase a p ≫
      (UnitPower.tuple (polynomialDGAlgebra k a.arity) p.card).constants n).maps j).toFun x =
      Finsupp.single PUnit.unit (((constIncl (polynomialDGAlgebra k a.arity).1).app n).hom.toAlgHom
        (ofCoords ((polynomialToCommAlg k).obj a) (x j).val)) := by
  refine Eq.trans (b := (UnitPower.tuple (polynomialDGAlgebra k a.arity) p.card |>.obj
    j).toBaseChange
    ((constIncl (polynomialDGAlgebra k a.arity).1).app n).hom (coordsToMultiples a (x j).val)) ?_
      (Finsupp.mapRange_single (hf := _root_.map_zero _))
  change ((crossing _ _ _).negOnePow : ℤ) • _ = _
  rw [show crossing (comparisonBase a p).indexHom _ _ = 0 from crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one]
  exact (one_zsmul _).trans rfl

/-- The comparison at one object, with forms. -/
def comparisonApp (P : PolynomialAlgebraCat k × FinPtd.{u + 1}) :
    (polynomialSource k).obj P ⟶ (polynomialTarget k).obj P :=
  (tupleConstantForms k).map
    (X := (SemifreeOperators.toTuple (R := groundSemifree k)
      (algebraTuple ((polynomialToCommAlg k).obj P.1) P.2) : SemifreeTuples k))
    (Y := (UnitPower.tuple (polynomialDGAlgebra k P.1.arity) P.2.card : SemifreeTuples k))
    (InducedCategory.homMk (comparisonBase P.1 P.2))

/-- The comparisons commute with the maps of polynomial algebras and of positions. -/
theorem comparisonBase_naturality {a b : PolynomialAlgebraCat k} (f : a ⟶ b)
    {p q : FinPtd.{u + 1}} (γ : p ⟶ q) (n : SimplexCategoryᵒᵖ)
    (F : (algebraTuple ((polynomialToCommAlg k).obj a) p : SemifreeOperators (groundAlgebra k)) ⟶
      algebraTuple ((polynomialToCommAlg k).obj b) q)
    (hF : F = (algebraOperators k).map (X := ((polynomialToCommAlg k).obj a, p))
      (Y := ((polynomialToCommAlg k).obj b, q)) ((polynomialToCommAlg k).map f, γ)) :
    ((F.1 : (SemifreeOperators.toTuple (R := groundSemifree k)
        (algebraTuple ((polynomialToCommAlg k).obj a) p)).toModuleTuple ⟶
      (SemifreeOperators.toTuple (R := groundSemifree k)
        (algebraTuple ((polynomialToCommAlg k).obj b) q)).toModuleTuple) ≫ comparisonBase b q) ≫
        (UnitPower.tuple (polynomialDGAlgebra k b.arity) q.card).constants n =
      (comparisonBase a p ≫ (UnitPower.tuple (polynomialDGAlgebra k a.arity) p.card).constants n) ≫
        UnitPower.levelHom ((tensorFormsHom (polynomialMap f)).app n) (UnitPower.indexMap γ) := by
  subst hF
  refine ModuleTuple.Hom.ext (groundAlgebra_hom_ext _ _) ?_ fun j x => ?_
  · change ((γ : FinPtd.of.{u} p.card ⟶ FinPtd.of q.card) ≫ 𝟙 _) ≫ 𝟙 _ =
      (𝟙 _ ≫ 𝟙 _) ≫ UnitPower.indexMap γ
    simp
  let A := (polynomialToCommAlg k).obj a
  let B := (polynomialToCommAlg k).obj b
  let Y : SemifreeTuple k := UnitPower.tuple (polynomialDGAlgebra k a.arity) p.card
  let Y' : SemifreeTuple k := UnitPower.tuple (polynomialDGAlgebra k b.arity) q.card
  let F₁ : (SemifreeOperators.toTuple (R := groundSemifree k) (algebraTuple A p)).toModuleTuple ⟶
      (SemifreeOperators.toTuple (R := groundSemifree k) (algebraTuple B q)).toModuleTuple :=
    ((algebraOperators k).map (X := (A, p)) (Y := (B, q))
      ((polynomialToCommAlg k).map f, γ)).1
  let S : Finset (Fin p.card) := fibre (UnitPower.indexMap γ) j
  let cb : b.Ring →+* ((tensorForms (polynomialDGAlgebra k b.arity).1).obj n).obj.carrier :=
    ((constIncl (polynomialDGAlgebra k b.arity).1).app n).hom.toAlgHom.toRingHom
  let ca : a.Ring →+* ((tensorForms (polynomialDGAlgebra k a.arity).1).obj n).obj.carrier :=
    ((constIncl (polynomialDGAlgebra k a.arity).1).app n).hom.toAlgHom.toRingHom
  let v : b.Ring := (show a.Ring →ₐ[k] b.Ring from f)
    (∏ i ∈ S, (show a.Ring from ofCoords A (x i).val))
  have hzero : (∃ i ∈ S, (x i).degree ≠ 0) → v = 0 := fun ⟨i, hi, hd⟩ => by
    refine (congrArg (show a.Ring →ₐ[k] b.Ring from f) ?_).trans (_root_.map_zero _)
    exact Finset.prod_eq_zero hi
      ((congrArg (ofCoords A) (val_eq_zero A (z := x i) hd)).trans (_root_.map_zero _))
  let W : ((Y'.level n).obj j).carrier :=
    show PUnit.{u + 1} →₀ ((tensorForms (polynomialDGAlgebra k b.arity).1).obj n).obj.carrier from
      Finsupp.single PUnit.unit (cb v)
  refine Eq.trans (b := W) ?_ ?_
  · refine (congrArg (fun G : (SemifreeOperators.toTuple (R := groundSemifree k)
      (algebraTuple A p)).toModuleTuple ⟶ Y'.level n => (G.maps j).toFun x)
      (Category.assoc F₁ (comparisonBase b q) (Y'.constants n))).trans ?_
    let T : (SemifreeOperators.toTuple (R := groundSemifree k)
      (algebraTuple B q)).toModuleTuple ⟶ Y'.level n := comparisonBase b q ≫ Y'.constants n
    let c := crossing F₁.indexHom (fibre (F₁ ≫ T).indexHom j) fun i => (x i).degree
    change ((c).negOnePow : ℤ) • (T.maps j).toFun (MultilinearMap.values F₁.maps x) = W
    have hT : (T.maps j).toFun (MultilinearMap.values F₁.maps x) = W := by
      refine (comparisonBase_constants_maps b q n j _).trans ?_
      exact congrArg (fun w => Finsupp.single PUnit.unit (cb w)) (ofCoords_toCoords B _)
    rw [hT]
    by_cases h : ∃ i ∈ S, (x i).degree ≠ 0
    · have hW : W = 0 := by
        show Finsupp.single PUnit.unit (cb v) = 0
        rw [hzero h, _root_.map_zero, Finsupp.single_zero]
      rw [hW]
      exact smul_zero _
    · push Not at h
      have hfib : fibre (F₁ ≫ T).indexHom j = S :=
        congrArg (fun δ => fibre δ j)
          (show (γ : FinPtd.of.{u} p.card ⟶ FinPtd.of q.card) ≫ (𝟙 _ ≫ 𝟙 _) =
            UnitPower.indexMap γ by
            simp)
      rw [show c = 0 from Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun i' _ => by
        simp [h i (hfib ▸ hi)]]
      exact (congrArg (· • W) (congrArg Units.val Int.negOnePow_zero)).trans (one_zsmul _)
  · symm
    let T : (SemifreeOperators.toTuple (R := groundSemifree k)
      (algebraTuple A p)).toModuleTuple ⟶ Y.level n := comparisonBase a p ≫ Y.constants n
    let L : Y.level n ⟶ Y'.level n :=
      UnitPower.levelHom ((tensorFormsHom (polynomialMap f)).app n) (UnitPower.indexMap γ)
    let c := crossing T.indexHom (fibre (T ≫ L).indexHom j) fun i => (x i).degree
    change ((c).negOnePow : ℤ) • (L.maps j).toFun (MultilinearMap.values T.maps x) = W
    have hc : c = 0 := crossing_id_eq_zero _ _
    rw [hc]
    refine ((congrArg (· • _) (congrArg Units.val Int.negOnePow_zero)).trans (one_zsmul _)).trans ?_
    have hval : ∀ i, (MultilinearMap.values T.maps x i).val =
        (show PUnit.{u + 1} →₀ _ from Finsupp.single PUnit.unit (ca (ofCoords A (x i).val))) :=
      fun i => comparisonBase_constants_maps a p n i x
    have hdeg : ∀ i, (MultilinearMap.values T.maps x i).degree = (x i).degree := fun i =>
      (Finset.sum_congr (ModuleTuple.fibre_id (n := FinPtd.of.{u} p.card) i) fun _ _ => rfl).trans
        (Finset.sum_singleton (fun i => (x i).degree) i)
    by_cases h : ∃ i ∈ S, (x i).degree ≠ 0
    · obtain ⟨i, hi, hd⟩ := h
      refine ((L.maps j).toFun_eq_zero hi _ ?_).trans ?_
      · refine (hval i).trans ?_
        refine (congrArg (Finsupp.single PUnit.unit) ((congrArg ca ((congrArg (ofCoords A)
          (val_eq_zero A (z := x i) hd)).trans (_root_.map_zero _))).trans
            (_root_.map_zero ca))).trans ?_
        exact Finsupp.single_zero _
      · exact ((congrArg (Finsupp.single PUnit.unit) ((congrArg cb (hzero ⟨i, hi, hd⟩)).trans
          (_root_.map_zero cb))).trans (Finsupp.single_zero _)).symm
    push Not at h
    refine (UnitPower.toFun_levelHom_smul _ _ j ca.toMonoidHom
      (fun _ => ((constIncl (polynomialDGAlgebra k a.arity).1).app n).hom.map_mem
        (CommDGAlgCat.mem_degreeZeroDeg_zero _))
      (fun i => (show a.Ring from ofCoords A (x i).val)) _ fun i hi => ?_).trans ?_
    · refine DGModule.Homog.ext ((hdeg i).trans ((h i hi).trans (add_zero _).symm)) ?_
      refine (hval i).trans ?_
      exact (Finsupp.smul_single_one _ _).symm
    · refine (Finsupp.smul_single_one _ _).trans (congrArg (Finsupp.single PUnit.unit) ?_)
      exact congrArg (fun g : CommDGAlgCat.ofAlgebra k a.Ring ⟶ _ => g.hom.toAlgHom
        (∏ i ∈ S, (show a.Ring from ofCoords A (x i).val)))
        (constants_tensorFormsHom (polynomialMap f) n)

variable (k) in
/-- The natural transformation from the complexes of polynomial algebras to their powers. -/
def polynomialComparison : polynomialSource k ⟶ polynomialTarget k where
  app := comparisonApp
  naturality {P Q} F := by
    refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
    let X : SemifreeTuple k := SemifreeOperators.toTuple (R := groundSemifree k)
      (algebraTuple ((polynomialToCommAlg k).obj P.1) P.2)
    let X' : SemifreeTuple k := SemifreeOperators.toTuple (R := groundSemifree k)
      (algebraTuple ((polynomialToCommAlg k).obj Q.1) Q.2)
    let Y : SemifreeTuple k := UnitPower.tuple (polynomialDGAlgebra k P.1.arity) P.2.card
    let Y' : SemifreeTuple k := UnitPower.tuple (polynomialDGAlgebra k Q.1.arity) Q.2.card
    let F₀ : (algebraTuple ((polynomialToCommAlg k).obj P.1) P.2 :
        SemifreeOperators (groundAlgebra k)) ⟶ algebraTuple ((polynomialToCommAlg k).obj Q.1) Q.2 :=
      (algebraOperators k).map (((polynomialToCommAlg k).prod (𝟭 _)).map F)
    let γ := UnitPower.indexMap F.2
    let L : Y.level n ⟶ Y'.level n :=
      UnitPower.levelHom ((tensorFormsHom (polynomialMap F.1)).app n) γ
    let E : X.level n ⟶ X'.level n := levelExtension (R := groundSemifree k) F₀ n
    let T : X.level n ⟶ Y.level n := tupleExtension (comparisonBase P.1 P.2) n
    let T' : X'.level n ⟶ Y'.level n := tupleExtension (comparisonBase Q.1 Q.2) n
    show E ≫ T' = T ≫ L
    refine SemifreeTuple.hom_ext_constants ?_ ?_ ?_
    · refine (congrArg₂ (· ≫ ·) (levelExtension_algHom (R := groundSemifree k) F₀ n)
        (tupleExtension_algHom (comparisonBase Q.1 Q.2) n)).trans ((Category.id_comp _).trans ?_)
      refine Eq.trans ?_ (congrArg (· ≫ (tensorFormsHom (polynomialMap F.1)).app n)
        (tupleExtension_algHom (comparisonBase P.1 P.2) n)).symm
      refine (congrArg (fun φ => formsMap φ n) (groundAlgebra_hom_ext
        (fromGround (polynomialDGAlgebra k Q.1.arity).1)
        (fromGround (polynomialDGAlgebra k P.1.arity).1 ≫ polynomialMap F.1))).trans ?_
      exact formsMap_comp (R := groundSemifree k) (S := polynomialDGAlgebra k P.1.arity)
        (T := polynomialDGAlgebra k Q.1.arity) _ _ n
    · exact (congrArg₂ (· ≫ ·) (levelExtension_indexHom (R := groundSemifree k) F₀ n)
        (tupleExtension_indexHom (comparisonBase Q.1 Q.2) n)).trans
          ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
            (congrArg (· ≫ γ) (tupleExtension_indexHom (comparisonBase P.1 P.2) n).symm)))
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T')
      (constants_levelExtension (R := groundSemifree k) F₀ n)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (constants_tupleExtension (comparisonBase Q.1 Q.2) n)).trans
          (Category.assoc _ _ _).symm)))).trans ?_
    refine (comparisonBase_naturality F.1 F.2 n F₀ rfl).trans ?_
    exact (congrArg (· ≫ L) (constants_tupleExtension (comparisonBase P.1 P.2) n).symm).trans
      (Category.assoc _ _ _)

end LanglandsSpectral
