import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.LanglandsTheory.UnitAssociative.FieldKunnethLevel
import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensorTransfer
import Canon.Lemmas.LanglandsTheory.UnitAssociative.InertEdges

/-!
# The Künneth formula for coCartesian edges over a field algebra

A coCartesian edge of the family of modules that does not move the algebra computes the tensor
products of the modules at its start.  Over a field algebra its map at level zero is therefore a
tensor product on homology at every position with an input.

## Main results

* `LanglandsTheory.isHomologyTensor_levelEdgeMap`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry DerivedGeometry.Koszul
  DerivedGeometry.SemifreeTuples

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- Renaming twice gives a map back. -/
theorem eq_eqToHom_conj {A B A' B' : ModuleTuple.{u} k} (p : A = A') (q : B = B') (G : A' ⟶ B') :
    G = eqToHom p.symm ≫ (eqToHom p ≫ G ≫ eqToHom q.symm) ≫ eqToHom q := by
  subst p q
  simp

/-- The edge of a map of the simplicial category of tuples. -/
abbrev tupleEdge {X Y : (moduleTuples k).Obj} (f : X ⟶ Y) : (moduleFamily k) _⦋1⦌ :=
  (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- At level zero the edge of a map of tuples is the map. -/
theorem exists_levelEdgeMap_eq {v w : (moduleFamily k) _⦋0⦌} (φ : SSet.Edge v w)
    {X Y : (moduleTuples k).Obj} (f : X ⟶ Y) (h : φ.edge = tupleEdge f) :
    ∃ (pa : vertexTuple v = SemifreeTuple.level X (op ⦋0⦌))
      (pb : vertexTuple w = SemifreeTuple.level Y (op ⦋0⦌)),
      levelEdgeMap φ = eqToHom pa ≫ f.1.app (op ⦋0⦌) ≫ eqToHom pb.symm := by
  have e : moduleEdgeMap (tupleEdge f) = f.1.app (op ⦋0⦌) :=
    congrArg (fun g : X ⟶ Y => g.1.app (op ⦋0⦌))
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
        (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  have pa : vertexTuple v = SemifreeTuple.level X (op ⦋0⦌) :=
    (congrArg vertexTuple ((φ.src_eq.symm.trans (congrArg _ h)))).trans rfl
  have pb : vertexTuple w = SemifreeTuple.level Y (op ⦋0⦌) :=
    (congrArg vertexTuple ((φ.tgt_eq.symm.trans (congrArg _ h)))).trans rfl
  exact ⟨pa, pb, eqToHom_conj_of_heq _ _ pa pb
    ((congr_arg_heq moduleEdgeMap h).trans (heq_of_eq e))⟩

/-- An edge with an inverse has one input at each position of its end. -/
theorem exists_fibre_eq_singleton {v w : (moduleFamily k) _⦋0⦌} {φ : SSet.Edge v w}
    (I : φ.InvStruct) (l : Fin (vertexTuple w).index.card) :
    ∃ i, fibre (levelEdgeMap φ).indexHom l = {i} ∧ fibre (levelEdgeMap I.inv).indexHom i = {l} := by
  have h₁ := levelEdgeMap_comp_indexHom I.homInvId
  have h₂ := levelEdgeMap_comp_indexHom I.invHomId
  rw [levelEdgeMap_id] at h₁ h₂
  obtain ⟨i, hi, hil⟩ := Option.bind_eq_some_iff.1 (congrFun h₂ l)
  exact ⟨i, fibre_eq_singleton_of_comp_id h₁ hil, fibre_eq_singleton_of_comp_id h₂ hi⟩

variable [Algebra ℚ k]

/-- **A coCartesian edge of tuples over a field algebra is a tensor product on homology.** -/
theorem isHomologyTensor_tupleEdge {X Y : (moduleTuples k).Obj} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge (moduleFamilyProj k) (tupleEdge f))
    (hA : (moduleFamilyToAlgebra k).app _ (tupleEdge f) =
      (DGAlgebra k).σ 0 (algebraVertex (SemifreeTuple.alg X)))
    (hF : IsField (SemifreeTuple.alg X).1.zeroHomology)
    (hR : ∀ m : ℤ, m ≠ 0 → ∀ a ∈ (SemifreeTuple.alg X).1.obj.deg m,
      (SemifreeTuple.alg X).1.obj.d a = 0 →
      ∃ b ∈ (SemifreeTuple.alg X).1.obj.deg (m + 1), (SemifreeTuple.alg X).1.obj.d b = a)
    (l : Fin (SemifreeTuple.index Y).card)
    (hl : (fibre (f.1.app (op ⦋0⦌)).indexHom l).Nonempty) :
    IsHomologyTensor (f.1.app (op ⦋0⦌)) l := by
  let X' : SemifreeTuple k := X
  let α : X'.index ⟶ FinPtd.of.{u} (SemifreeTuple.index Y).card := (f.1.app (op ⦋0⦌)).indexHom
  let F := toTransport X' (𝟙 X'.alg.1) α
  have hF₀ : edge F = tupleEdge ((tupleConstantForms k).map F) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hco : IsCoCartesianEdge (moduleFamilyProj k) (edge F) :=
    isCoCartesianEdge_edge_toTransport X' (𝟙 X'.alg.1) α
  have hp₁ : (moduleFamilyToAlgebra k).app (op ⦋1⦌) (edge F) =
      (moduleFamilyToAlgebra k).app (op ⦋1⦌) (tupleEdge f) := by
    rw [hA]
    exact moduleFamilyToAlgebra_edge_of_algHom (n := X'.index)
      (m := FinPtd.of.{u} (SemifreeTuple.index Y).card) F rfl
  have hp₂ : (moduleFamilyToNFin k).app (op ⦋1⦌) (edge F) =
      (moduleFamilyToNFin k).app (op ⦋1⦌) (tupleEdge f) := by
    refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k) 1
      (ComposableArrows.mk₁ F ⋙ tupleConstantForms k)).trans ?_
    refine Eq.trans ?_ (CoherentNerve.toNerveApp_ofOrderFunctor
      (isConstantOnEdges_moduleTuplesToFinPtd k) 1 (ComposableArrows.mk₁ f)).symm
    exact ComposableArrows.ext₁ rfl rfl
      ((tupleExtension_indexHom F.hom (op ⦋0⦌)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hp : (moduleFamilyProj k).app (op ⦋1⦌) (edge F) =
      (moduleFamilyProj k).app (op ⦋1⦌) (tupleEdge f) := Prod.ext hp₁ hp₂
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hinner : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have hsrc : (moduleFamily k).δ 1 (tupleEdge f) = (moduleFamily k).δ 1 (edge F) := by
    rw [hF₀]
    exact (δ_mk₁_moduleTuples f).1.trans (δ_mk₁_moduleTuples ((tupleConstantForms k).map F)).1.symm
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hco.exists_two_simplex (tupleEdge f) hsrc
    ((DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}).σ 1
      ((moduleFamilyProj k).app (op ⦋1⦌) (tupleEdge f)))
    ((SSet.δ_comp_σ_succ_apply 1 _).trans hp.symm) (SSet.δ_comp_σ_self_apply 1 _)
  let e₀ : SSet.Edge ((moduleFamily k).δ 1 (edge F)) ((moduleFamily k).δ 0 (edge F)) :=
    SSet.Edge.mk (edge F) rfl rfl
  let φ : SSet.Edge ((moduleFamily k).δ 1 (edge F)) ((moduleFamily k).δ 0 (tupleEdge f)) :=
    SSet.Edge.mk (tupleEdge f) hsrc rfl
  let r : SSet.Edge ((moduleFamily k).δ 0 (edge F)) ((moduleFamily k).δ 0 (tupleEdge f)) :=
    SSet.Edge.mk ((moduleFamily k).δ 0 σ)
      ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
        (congrArg ((moduleFamily k).δ 0) hσ₂))
      ((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
        (congrArg ((moduleFamily k).δ 0) hσ₁))
  let T : SSet.Edge.CompStruct e₀ r φ := SSet.Edge.CompStruct.mk σ hσ₂ rfl hσ₁
  have hr : (moduleFamily k).IsInvertibleEdge r.edge := by
    refine IsCoCartesianEdge.isInvertibleEdge_of_base hinner r
      (IsCoCartesianEdge.second_of_triangle hinner σ (hσ₂.symm ▸ hco) (hσ₁.symm ▸ hf)) ?_
    change SSet.IsInvertibleEdge _ ((moduleFamilyProj k).app _ ((moduleFamily k).δ 0 σ))
    rw [SSet.δ_naturality_apply, hσ]
    exact (congrArg (SSet.IsInvertibleEdge _) (SSet.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0)
      le_rfl _)).mpr ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨I₀⟩ := hr
  let I : r.InvStruct := I₀.ofEq rfl
  obtain ⟨pa, pb, h₀⟩ := exists_levelEdgeMap_eq e₀ ((tupleConstantForms k).map F) hF₀
  obtain ⟨qa, qb, h₁⟩ := exists_levelEdgeMap_eq φ f rfl
  have hI := levelEdgeMap_comp_indexHom T
  suffices H : ∀ l, (fibre (levelEdgeMap φ).indexHom l).Nonempty →
      IsHomologyTensor (levelEdgeMap φ) l by
    have hback : f.1.app (op ⦋0⦌) = eqToHom qa.symm ≫ levelEdgeMap φ ≫ eqToHom qb :=
      (eq_eqToHom_conj qa qb _).trans
        (congrArg (fun g => eqToHom qa.symm ≫ g ≫ eqToHom qb) h₁).symm
    rw [hback] at hl ⊢
    exact isHomologyTensor_conj qa.symm qb H l hl
  intro l hl
  obtain ⟨i, hi, hi'⟩ := exists_fibre_eq_singleton I l
  have h0 : IsHomologyTensor (levelEdgeMap e₀) i := by
    have hne : (fibre (levelEdgeMap e₀).indexHom i).Nonempty := by
      rwa [← fibre_comp_eq (levelEdgeMap r) l hi (levelEdgeMap e₀), hI]
    rw [h₀] at hne ⊢
    exact isHomologyTensor_conj pa pb.symm
      (fun j hj => isHomologyTensor_level_toTransport X' α hF hR j
        ((congrArg (fun β => (fibre β j).Nonempty) (tupleExtension_indexHom F.hom _)).mp hj)) i hne
  refine (h0.comp_unary (levelEdgeMap r) l hi fun n => ?_).of_homologous
    (isHomologousOnCycles_comp T) hI
  refine bijective_unaryClass (levelEdgeMap r) l hi (levelEdgeMap I.inv) hi' ?_ ?_ n
  · exact (congrArg (IsHomologousOnCycles _) (levelEdgeMap_id _)).mp
      (isHomologousOnCycles_comp I.homInvId)
  · exact (congrArg (IsHomologousOnCycles _) (levelEdgeMap_id _)).mp
      (isHomologousOnCycles_comp I.invHomId)

/-- **The Künneth formula for edges**: a coCartesian edge that does not move an algebra whose
homology is a field in degree zero and vanishes elsewhere is a tensor product on homology at
every position with an input. -/
theorem isHomologyTensor_levelEdgeMap {v w : (moduleFamily k) _⦋0⦌} (φ : SSet.Edge v w)
    (hφ : IsCoCartesianEdge (moduleFamilyProj k) φ.edge)
    (hA : (moduleFamilyToAlgebra k).app _ φ.edge =
      (DGAlgebra k).σ 0 (algebraVertex (tupleOf v).alg))
    (hF : IsField (tupleOf v).alg.1.zeroHomology)
    (hR : ∀ m : ℤ, m ≠ 0 → ∀ a ∈ (tupleOf v).alg.1.obj.deg m, (tupleOf v).alg.1.obj.d a = 0 →
      ∃ b ∈ (tupleOf v).alg.1.obj.deg (m + 1), (tupleOf v).alg.1.obj.d b = a)
    (l : Fin (vertexTuple w).index.card) (hl : (fibre (levelEdgeMap φ).indexHom l).Nonempty) :
    IsHomologyTensor (levelEdgeMap φ) l := by
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : (moduleTuples k).Obj) (f : X ⟶ Y), φ.edge = tupleEdge f :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj from φ.edge)⟩
  have hX : tupleOf v = X := by
    rw [← φ.src_eq, hf]
    exact (congrArg tupleOf (δ_mk₁_moduleTuples f).1).trans rfl
  obtain ⟨pa, pb, h⟩ := exists_levelEdgeMap_eq φ f hf
  rw [hX] at hA hF
  have hR' := fun m => (congrArg (fun Z : SemifreeTuple k =>
    m ≠ 0 → ∀ a ∈ Z.alg.1.obj.deg m, Z.alg.1.obj.d a = 0 →
      ∃ b ∈ Z.alg.1.obj.deg (m + 1), Z.alg.1.obj.d b = a) hX).mp (hR m)
  rw [hf] at hφ hA
  rw [h] at hl ⊢
  exact isHomologyTensor_conj pa pb.symm
    (fun j hj => isHomologyTensor_tupleEdge f hφ hA hF hR' j hj) l hl

end LanglandsTheory

end
