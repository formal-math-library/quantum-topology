import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.FieldKunnethEdges

/-!
# Negation and maps of tuples of modules

A map of tuples of modules is multilinear, so negation of all inputs is `(-1)^m` on an output with
`m` inputs.  In the homotopy category of the modules over an algebra negation therefore commutes
with a map all of whose fibres are odd and disappears in front of one all of whose fibres are
even.

## Main results

* `LanglandsTheory.negHom_comp_of_odd`, `LanglandsTheory.negHom_comp_of_even`: for maps of tuples;
* `LanglandsTheory.homMk_negEdge_comp_of_odd`, `LanglandsTheory.homMk_negEdge_comp_of_even`: for
  edges of modules over an algebra.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {X Y : SemifreeTuple k}
  (f : (show (moduleTuples k).Obj from X) ⟶ Y)

/-- A map of tuples has one map of positions at all levels. -/
theorem indexHom_app_eq (n : SimplexCategoryᵒᵖ) :
    (f.1.app n).indexHom = (f.1.app (op ⦋0⦌)).indexHom := by
  have h := congrArg ModuleTuple.Hom.indexHom
    (f.1.naturality (SimplexCategory.const ⦋0⦌ n.unop 0).op)
  exact ((Category.id_comp _).symm.trans (h.trans (Category.comp_id _))).symm

/-- Negation in front of a map multiplies each output by `(-1)^m`, `m` the number of inputs. -/
theorem negLevel_comp_maps {n : SimplexCategoryᵒᵖ} (g : X.level n ⟶ Y.level n)
    (j : Fin Y.index.card) (x : ∀ a, ((X.level n).obj a).Homog) :
    ((X.negLevel n ≫ g).maps j).toFun x =
      (((fibre g.indexHom j).card : ℤ).negOnePow : ℤ) • (g.maps j).toFun x := by
  change ((crossing _ _ _).negOnePow : ℤ) • (g.maps j).toFun _ = _
  rw [show crossing (X.negLevel n).indexHom _ _ = 0 from
    Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
  refine ((g.maps j).map_signs (fun _ => 1) x _ fun a _ => ⟨?_, ?_⟩).trans ?_
  · change ∑ b ∈ fibre (𝟙 X.index : X.index ⟶ X.index) a, (x b).degree = _
    exact (Finset.sum_congr (ModuleTuple.fibre_id (n := X.index) a) fun _ _ => rfl).trans
      (Finset.sum_singleton (fun b => (x b).degree) a)
  · change -(x a).val = _
    rw [Int.negOnePow_one]
    exact (neg_one_zsmul _).symm
  · rw [Finset.sum_const, nsmul_one]

/-- Negation in front of an odd number of inputs negates the output. -/
theorem negLevel_comp_maps_of_odd {n : SimplexCategoryᵒᵖ} (g : X.level n ⟶ Y.level n)
    (j : Fin Y.index.card) (h : Odd (fibre g.indexHom j).card)
    (x : ∀ a, ((X.level n).obj a).Homog) :
    ((X.negLevel n ≫ g).maps j).toFun x = -(g.maps j).toFun x := by
  rw [negLevel_comp_maps g j x, Int.negOnePow_odd _ ((Int.odd_coe_nat _).2 h), Units.val_neg,
    Units.val_one, neg_one_zsmul]

/-- Negation in front of an even number of inputs keeps the output. -/
theorem negLevel_comp_maps_of_even {n : SimplexCategoryᵒᵖ} (g : X.level n ⟶ Y.level n)
    (j : Fin Y.index.card) (h : Even (fibre g.indexHom j).card)
    (x : ∀ a, ((X.level n).obj a).Homog) :
    ((X.negLevel n ≫ g).maps j).toFun x = (g.maps j).toFun x := by
  rw [negLevel_comp_maps g j x, Int.negOnePow_even _ ((Int.even_coe_nat _).2 h), Units.val_one,
    one_smul]

/-- Negation behind a map negates each output. -/
theorem comp_negLevel_maps {n : SimplexCategoryᵒᵖ} (g : X.level n ⟶ Y.level n)
    (j : Fin Y.index.card) (x : ∀ a, ((X.level n).obj a).Homog) :
    ((g ≫ Y.negLevel n).maps j).toFun x = -(g.maps j).toFun x := by
  change ((crossing _ _ _).negOnePow : ℤ) • -(g.maps j).toFun x = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ c, c ∈ fibre (g.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
      g.indexHom c = some j := fun c hc => by
    have hc' : (g.indexHom c).bind some = some j := mem_fibre.1 hc
    exact (Option.bind_fun_some _).symm.trans hc'
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- **Negation commutes with a map with odd fibres.** -/
theorem negHom_comp_of_odd (h : ∀ j, Odd (fibre (f.1.app (op ⦋0⦌)).indexHom j).card) :
    X.negHom ≫ f = f ≫ Y.negHom := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  refine ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun j x => ?_
  refine (negLevel_comp_maps_of_odd (f.1.app n) j ?_ x).trans (comp_negLevel_maps _ j x).symm
  exact (indexHom_app_eq f n).symm ▸ h j

/-- **Negation disappears in front of a map with even fibres.** -/
theorem negHom_comp_of_even (h : ∀ j, Even (fibre (f.1.app (op ⦋0⦌)).indexHom j).card) :
    X.negHom ≫ f = f := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  refine ModuleTuple.Hom.ext (Category.id_comp _) (Category.id_comp _) fun j x => ?_
  refine negLevel_comp_maps_of_even (f.1.app n) j ?_ x
  exact (indexHom_app_eq f n).symm ▸ h j

variable {v : (DGAlgebra k) _⦋0⦌}

/-- An edge of modules over an algebra comes from a map of tuples. -/
theorem exists_tupleEdge {a b : (Mod v : SSet.{u + 1}) _⦋0⦌} (φ : SSet.Edge a b) :
    ∃ (X Y : SemifreeTuple k) (f : (show (moduleTuples k).Obj from X) ⟶ Y),
      φ.edge.1 = tupleEdge f ∧ tupleOf a.1 = X ∧ tupleOf b.1 = Y := by
  obtain ⟨X, Y, f, hf⟩ :
      ∃ (X Y : SemifreeTuple k) (f : (show (moduleTuples k).Obj from X) ⟶ Y),
      φ.edge.1 = tupleEdge f :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj from φ.edge.1)⟩
  refine ⟨X, Y, f, hf, ?_, ?_⟩
  · rw [show a.1 = (moduleFamily k).δ 1 (tupleEdge f) from
      ((congrArg Subtype.val φ.src_eq).symm.trans
        (congrArg (fun e => (moduleFamily k).δ 1 e) hf))]
    exact (congrArg tupleOf (δ_mk₁_moduleTuples f).1).trans rfl
  · rw [show b.1 = (moduleFamily k).δ 0 (tupleEdge f) from
      ((congrArg Subtype.val φ.tgt_eq).symm.trans
        (congrArg (fun e => (moduleFamily k).δ 0 e) hf))]
    exact (congrArg tupleOf (δ_mk₁_moduleTuples f).2).trans rfl

/-- The algebra part of negation is the identity. -/
theorem toAlgebras_map_negHom (X : SemifreeTuple k) :
    (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map X.negHom =
      𝟙 ((moduleTuplesToAlgebras k).obj X) :=
  Subtype.ext (NatTrans.ext (funext fun _ => rfl))

/-- The algebra of a chain of maps of tuples is the chain of their algebras. -/
theorem toAlgebra_ofNerve {d : SimplexCategoryᵒᵖ} (x : (nerve (moduleTuples k).Obj).obj d) :
    (moduleFamilyToAlgebra k).app d ((CoherentNerve.ofNerve (moduleTuples k).Obj).app d x) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app d
        (x ⋙ CoherentNerve.underlying (moduleTuplesToAlgebras k)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)) d) x

/-- Negation of a vertex of the modules over an algebra, as an edge there. -/
theorem exists_negEdge (a : (Mod v : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : SSet.Edge a a, N.edge.1 = SemifreeTuple.negEdge (tupleOf a.1) := by
  let X := tupleOf a.1
  have hX : tupleVertex X = a.1 := tupleVertex_tupleOf a.1
  have hmem : tupleEdge X.negHom ∈ (Mod v).obj (op ⦋1⦌) := by
    have h : (moduleFamilyToAlgebra k).app (op ⦋1⦌) ((moduleFamily k).σ 0 a.1) ∈
        (Subcomplex.ofSimplex v).obj (op ⦋1⦌) :=
      (Mod v).map (SimplexCategory.σ (0 : Fin 1)).op a.2
    suffices e : (moduleFamilyToAlgebra k).app (op ⦋1⦌) (tupleEdge X.negHom) =
        (moduleFamilyToAlgebra k).app (op ⦋1⦌) ((moduleFamily k).σ 0 a.1) by
      change _ ∈ (Subcomplex.ofSimplex v).obj (op ⦋1⦌)
      rw [e]
      exact h
    refine Eq.trans ?_ (congrArg (fun z => (moduleFamilyToAlgebra k).app (op ⦋1⦌)
      ((moduleFamily k).σ 0 z)) hX)
    refine (toAlgebra_ofNerve _).trans (Eq.trans ?_ ((congrArg ((moduleFamilyToAlgebra k).app _)
      (SSet.σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (n := 0) 0
        (ComposableArrows.mk₀ (show (moduleTuples k).Obj from X))).symm).trans
          (toAlgebra_ofNerve _)).symm)
    refine congrArg _ (ComposableArrows.ext₁ rfl rfl ?_)
    refine (toAlgebras_map_negHom X).trans (Eq.trans ?_ ((Category.id_comp _).trans
      (Category.comp_id _)).symm)
    exact ((congrArg _ ((ComposableArrows.mk₀ (C := (moduleTuples k).Obj) X).map_id 0)).trans
      ((CoherentNerve.underlying (moduleTuplesToAlgebras k)).map_id _)).symm
  exact ⟨SSet.Edge.mk ⟨_, hmem⟩
    (Subtype.ext ((δ_mk₁_moduleTuples X.negHom).1.trans hX))
    (Subtype.ext ((δ_mk₁_moduleTuples X.negHom).2.trans hX)), rfl⟩

/-- What holds of the map of positions below an edge holds of the map of positions of its map of
tuples. -/
theorem forall_fibre_of_modProj {a b : (Mod v : SSet.{u + 1}) _⦋0⦌} (φ : SSet.Edge a b)
    (hf : φ.edge.1 = tupleEdge f) {P : ℕ → Prop} {m l : FinPtd.{u + 1}} (g : m ⟶ l)
    (hg : (modProj v).app _ φ.edge = ComposableArrows.mk₁ g) (h : ∀ j, P (fibre g j).card)
    (j : Fin Y.index.card) : P (fibre (f.1.app (op ⦋0⦌)).indexHom j).card := by
  have e : ComposableArrows.mk₁ ((moduleTuplesToFinPtd k).map f) = ComposableArrows.mk₁ g := by
    refine Eq.trans ?_ hg
    change _ = (moduleFamilyToNFin k).app (op ⦋1⦌) φ.edge.1
    rw [hf]
    refine Eq.trans ?_ (CoherentNerve.toNerveApp_ofOrderFunctor
      (isConstantOnEdges_moduleTuplesToFinPtd k) 1 (ComposableArrows.mk₁ f)).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (fun F : ComposableArrows FinPtd.{u + 1} 1 =>
    ∀ j, P (fibre F.hom j).card) e).mpr h j

/-- The triangle of negation and a map lies over the algebra of the map. -/
theorem mem_Mod_negHom_comp {a b : (Mod v : SSet.{u + 1}) _⦋0⦌} (φ : SSet.Edge a b)
    (hf : φ.edge.1 = tupleEdge f) :
    (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋2⦌) (ComposableArrows.mk₂ X.negHom f)
      ∈ (Mod v).obj (op ⦋2⦌) := by
  suffices e : (moduleFamilyToAlgebra k).app (op ⦋2⦌) ((CoherentNerve.ofNerve
      (moduleTuples k).Obj).app (op ⦋2⦌) (ComposableArrows.mk₂ X.negHom f)) =
      (moduleFamilyToAlgebra k).app (op ⦋2⦌) ((moduleFamily k).σ 0 φ.edge.1) by
    change _ ∈ (Subcomplex.ofSimplex v).obj (op ⦋2⦌)
    rw [e]
    exact (Mod v).map (SimplexCategory.σ (0 : Fin 2)).op φ.edge.2
  rw [hf]
  refine (toAlgebra_ofNerve _).trans (Eq.trans ?_ ((congrArg ((moduleFamilyToAlgebra k).app _)
    (SSet.σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (n := 1) 0
      (ComposableArrows.mk₁ f)).symm).trans (toAlgebra_ofNerve _)).symm)
  refine congrArg _ (ComposableArrows.ext₂ rfl rfl rfl ?_ ?_)
  · refine (toAlgebras_map_negHom X).trans (Eq.trans ?_ ((Category.id_comp _).trans
      (Category.comp_id _)).symm)
    exact ((CoherentNerve.underlying (moduleTuplesToAlgebras k)).map_id _).symm
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The triangle of a map and negation lies over the algebra of the map. -/
theorem mem_Mod_comp_negHom {a b : (Mod v : SSet.{u + 1}) _⦋0⦌} (φ : SSet.Edge a b)
    (hf : φ.edge.1 = tupleEdge f) :
    (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋2⦌) (ComposableArrows.mk₂ f Y.negHom)
      ∈ (Mod v).obj (op ⦋2⦌) := by
  suffices e : (moduleFamilyToAlgebra k).app (op ⦋2⦌) ((CoherentNerve.ofNerve
      (moduleTuples k).Obj).app (op ⦋2⦌) (ComposableArrows.mk₂ f Y.negHom)) =
      (moduleFamilyToAlgebra k).app (op ⦋2⦌) ((moduleFamily k).σ 1 φ.edge.1) by
    change _ ∈ (Subcomplex.ofSimplex v).obj (op ⦋2⦌)
    rw [e]
    exact (Mod v).map (SimplexCategory.σ (1 : Fin 2)).op φ.edge.2
  rw [hf]
  refine (toAlgebra_ofNerve _).trans (Eq.trans ?_ ((congrArg ((moduleFamilyToAlgebra k).app _)
    (SSet.σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (n := 1) 1
      (ComposableArrows.mk₁ f)).symm).trans (toAlgebra_ofNerve _)).symm)
  refine congrArg _ (ComposableArrows.ext₂ rfl rfl rfl ?_ ?_)
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine (toAlgebras_map_negHom Y).trans (Eq.trans ?_ ((Category.id_comp _).trans
      (Category.comp_id _)).symm)
    exact ((CoherentNerve.underlying (moduleTuplesToAlgebras k)).map_id _).symm

variable [Quasicategory (Mod v : SSet.{u + 1})]

/-- A triangle of maps of tuples over an algebra composes in the homotopy category. -/
theorem homMk_comp_of_triangle {a b c : (Mod v : SSet.{u + 1}) _⦋0⦌} (φ : SSet.Edge a b)
    (ψ : SSet.Edge b c) (χ : SSet.Edge a c) {W : SemifreeTuple k}
    (g : (show (moduleTuples k).Obj from Y) ⟶ W) (hφ : φ.edge.1 = tupleEdge f)
    (hψ : ψ.edge.1 = tupleEdge g) (hχ : χ.edge.1 = tupleEdge (f ≫ g))
    (hmem : (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋2⦌)
      (ComposableArrows.mk₂ f g) ∈ (Mod v).obj (op ⦋2⦌)) :
    Truncated.HomotopyCategory.homMk φ.toTruncated ≫
        Truncated.HomotopyCategory.homMk ψ.toTruncated =
      Truncated.HomotopyCategory.homMk χ.toTruncated := by
  let N := CoherentNerve.ofNerve (moduleTuples k).Obj
  refine (TwoCells.nonempty_compStruct_iff φ ψ χ).1 ⟨SSet.Edge.CompStruct.mk ⟨_, hmem⟩
    (Subtype.ext ?_) (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact (SSet.δ_naturality_apply N (n := 1) 2 _).symm.trans
      ((congrArg (N.app _) (nerve.δ₂_mk₂_eq _ _)).trans hφ.symm)
  · exact (SSet.δ_naturality_apply N (n := 1) 0 _).symm.trans
      ((congrArg (N.app _) (nerve.δ₀_mk₂_eq _ _)).trans hψ.symm)
  · exact (SSet.δ_naturality_apply N (n := 1) 1 _).symm.trans
      ((congrArg (N.app _) (nerve.δ₁_mk₂_eq _ _)).trans hχ.symm)

omit f in
/-- **In the modules over an algebra negation disappears in front of an edge with even fibres.** -/
theorem homMk_negEdge_comp_of_even {a b : (Mod v : SSet.{u + 1}) _⦋0⦌} (φ : SSet.Edge a b)
    {m l : FinPtd.{u + 1}} (g : m ⟶ l) (hg : (modProj v).app _ φ.edge = ComposableArrows.mk₁ g)
    (h : ∀ j, Even (fibre g j).card) (N : SSet.Edge a a)
    (hN : N.edge.1 = SemifreeTuple.negEdge (tupleOf a.1)) :
    Truncated.HomotopyCategory.homMk N.toTruncated ≫
        Truncated.HomotopyCategory.homMk φ.toTruncated =
      Truncated.HomotopyCategory.homMk φ.toTruncated := by
  obtain ⟨X, Y, f, hf, hX, -⟩ := exists_tupleEdge φ
  have e := negHom_comp_of_even f (forall_fibre_of_modProj f φ hf g hg h)
  exact homMk_comp_of_triangle X.negHom N φ φ f (hN.trans (congrArg SemifreeTuple.negEdge hX)) hf
    (hf.trans (congrArg tupleEdge e).symm) (mem_Mod_negHom_comp f φ hf)

/-- **It commutes with an edge with odd fibres.** -/
theorem homMk_negEdge_comp_of_odd {a b : (Mod v : SSet.{u + 1}) _⦋0⦌} (φ : SSet.Edge a b)
    {m l : FinPtd.{u + 1}} (g : m ⟶ l) (hg : (modProj v).app _ φ.edge = ComposableArrows.mk₁ g)
    (h : ∀ j, Odd (fibre g j).card) (N : SSet.Edge a a)
    (hN : N.edge.1 = SemifreeTuple.negEdge (tupleOf a.1)) (N' : SSet.Edge b b)
    (hN' : N'.edge.1 = SemifreeTuple.negEdge (tupleOf b.1)) :
    Truncated.HomotopyCategory.homMk N.toTruncated ≫
        Truncated.HomotopyCategory.homMk φ.toTruncated =
      Truncated.HomotopyCategory.homMk φ.toTruncated ≫
        Truncated.HomotopyCategory.homMk N'.toTruncated := by
  obtain ⟨X, Y, f, hf, hX, hY⟩ := exists_tupleEdge φ
  have e := negHom_comp_of_odd f (forall_fibre_of_modProj f φ hf g hg h)
  have hm := mem_Mod_comp_negHom f φ hf
  let d := (Mod v : SSet.{u + 1}).δ 1 (⟨_, hm⟩ : (Mod v : SSet.{u + 1}) _⦋2⦌)
  have hd : d.1 = tupleEdge (f ≫ Y.negHom) :=
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (n := 1) 1 _).symm.trans
      (congrArg _ (nerve.δ₁_mk₂_eq _ _))
  let χ : SSet.Edge a b := SSet.Edge.mk d
    (Subtype.ext ((congrArg (fun z => (moduleFamily k).δ 1 z) hd).trans
      ((δ_mk₁_moduleTuples (f ≫ Y.negHom)).1.trans
        ((congrArg tupleVertex hX.symm).trans (tupleVertex_tupleOf a.1)))))
    (Subtype.ext ((congrArg (fun z => (moduleFamily k).δ 0 z) hd).trans
      ((δ_mk₁_moduleTuples (f ≫ Y.negHom)).2.trans
        ((congrArg tupleVertex hY.symm).trans (tupleVertex_tupleOf b.1)))))
  exact (homMk_comp_of_triangle X.negHom N φ χ f (hN.trans (congrArg SemifreeTuple.negEdge hX)) hf
    (hd.trans (congrArg tupleEdge e).symm) (mem_Mod_negHom_comp f φ hf)).trans
    (homMk_comp_of_triangle f φ N' χ Y.negHom hf (hN'.trans (congrArg SemifreeTuple.negEdge hY))
      hd hm).symm

end LanglandsTheory

end
