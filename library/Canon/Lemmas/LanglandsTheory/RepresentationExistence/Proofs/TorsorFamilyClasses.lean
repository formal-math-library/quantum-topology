import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassifyingPairs
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.Proofs.TorsorFamilyLoops
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.ActionMatrix
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.FrameEdgeClasses
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SingleClasses

/-!
# The classes of a representation in the family of free modules of torsors

Let a group `Spec K` have the points of `Gᵐ`, and let `Gᵐ` act on `V`.  In a basis of `V` the
trivial torsors of `Spec K` give free modules over resolutions, and their generators are classes
of `V`, moved by the changes of frames.

## Main results

* `LanglandsTheory.hasActionClasses_torsorFamily`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Frame LanglandsStatement
open scoped TensorProduct
open SSet.Truncated (mapHomotopyCategory)

namespace LanglandsTheory

variable (k : Type u) [CommRing k]

/-- The families of single modules with coCartesian maps, among the single modules. -/
def toSingleModules : singleModuleFamilies k ⟶ (singleModules k : SSet.{u + 1}) :=
  Subcomplex.lift (moduleValue k) (range_le_fibre _ _ _ moduleValue_toNFin)

variable {k}

/-- The scalars of the free module over the resolution of an algebra. -/
def resolvedScalars [Algebra ℚ k] (ι : Type u) (R : CommAlgCat.{u} k) :
    R →ₐ[k] (framePair ι (resolvedObj k R)).alg.1.zeroHomology :=
  (SemifreePair.levelRingEquiv (framePair ι (resolvedObj k R))).symm.toAlgHom.comp
    (zeroClassIso R).inv.hom

end LanglandsTheory

namespace LanglandsTheory

variable {k : Type u} [Field k] [Algebra ℚ k] {H K : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing K] [HopfAlgebra k K] {m : ℕ}

omit [Algebra ℚ k] in
/-- An extension of scalars commutes with constants. -/
theorem scalarExtension_smul {R A N W : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] [AddCommGroup N] [Module A N] [AddCommGroup W] [Module k W] (c : R →ₐ[k] A)
    (φ : W →+ N) (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v) (a : k) (t : R ⊗[k] W) :
    scalarExtension c φ hφ (a • t) = algebraMap k A a • scalarExtension c φ hφ t := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul r v =>
    rw [TensorProduct.smul_tmul']
    change c (a • r) • φ v = algebraMap k A a • c r • φ v
    rw [map_smul, Algebra.smul_def, mul_smul]

/-- **The free modules of the torsors have the classes of the representation.** -/
theorem hasActionClasses_torsorFamily (e : affineGroupFunctor k K ≅ powerGroup k H m)
    (V : PowerRepresentation k H m)
    (b : Module.Basis (Fin (Module.finrank k V.carrier)) k V.carrier)
    {L : nerve (TrivialTorsors k K) ⟶
      SimplicialNerve (resolvedFrames k (ULift.{u} (Fin (Module.finrank k V.carrier)))).Obj}
    (hL : L ≫ toResolvedArrows k _ = nerveMap (torsorMatrices (actionHom V b e.hom)
      (isNaturalAction_actionHom V b e.hom)))
    {F : nerve (TrivialTorsors k K) ⟶ singleModuleFamilies k}
    (hF : F ≫ moduleValue k =
      (L ≫ CoherentNerve.mapOfEnriched (resolvedInclusion k _)) ≫ toFamily k _) :
    HasActionClasses V ((ClassicalPrestack.classifyingHom e.inv).toFunctor ⋙ nerveToHo ⋙
      mapHomotopyCategory ((truncation 2).map (F ≫ toSingleModules k))) := by
  let d := Module.finrank k V.carrier
  let ι := ULift.{u} (Fin d)
  let ρ := actionHom V b e.hom
  have hρ : IsNaturalAction ρ := isNaturalAction_actionHom V b e.hom
  let P : PowerTorsor k H m ⥤ TrivialTorsors k K :=
    (ClassicalPrestack.classifyingHom e.inv).toFunctor
  let X : PowerTorsor k H m → SemifreePair k := fun o => framePair ι (resolvedObj k o.base)
  have hvert : ∀ o : PowerTorsor k H m, F.app (op ⦋0⦌) (nerveEquiv.symm (P.obj o)) =
      freeVertex (frameObj ι (resolvedObj k o.base)) := fun o =>
    app_torsor_eq_freeVertex ρ hρ hL hF (P.obj o)
  have hX : ∀ o, SemifreePair.ofVertex ((F ≫ toSingleModules k).app (op ⦋0⦌)
      (nerveEquiv.symm (P.obj o))) = X o := fun o => by
    refine Eq.trans (congrArg SemifreePair.ofVertex (Subtype.ext ?_))
      (SemifreePair.ofVertex_toSingle (X o))
    refine ((congrArg ((moduleValue k).app _) (hvert o)).trans (moduleValue_freeVertex _)).trans ?_
    exact (CoherentNerve.vertexOf_mapOfEnriched (inclusion k ι)
      (frameObj ι (resolvedObj k o.base))).trans (CoherentNerve.eq_vertexOf_obj
        (C := (moduleTuples k).Obj)
        ((SemifreePair.toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ (X o))).1).symm
  let γ : ∀ o, Fin d → (X o).module.toDGModule.homology 0 := fun o i =>
    QuotientAddGroup.mk (frameCycle (resolvedObj k o.base) ⟨i⟩)
  let θ : ∀ o : PowerTorsor k H m, o.base →ₐ[k] (X o).alg.1.zeroHomology := fun o =>
    resolvedScalars ι o.base
  let cls : ∀ o, V.carrier →+ (X o).module.toDGModule.homology 0 := fun o =>
    AddMonoidHom.mk' (fun v => ∑ i, algebraMap k (X o).alg.1.zeroHomology (b.repr v i) • γ o i)
      fun v w => by simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  have hcls : ∀ o (a : k) v,
      cls o (a • v) = algebraMap k (X o).alg.1.zeroHomology a • cls o v := fun o a v => by
    change ∑ i, algebraMap k (X o).alg.1.zeroHomology (b.repr (a • v) i) • γ o i =
      algebraMap k (X o).alg.1.zeroHomology a •
        ∑ i, algebraMap k (X o).alg.1.zeroHomology (b.repr v i) • γ o i
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  have hb : ∀ o l, cls o (b l) = γ o l := fun o l => by
    change ∑ i, algebraMap k (X o).alg.1.zeroHomology (b.repr (b l) i) • γ o i = γ o l
    rw [Finset.sum_eq_single l (fun i _ hi => by
      rw [b.repr_self, Finsupp.single_eq_of_ne hi, map_zero]
      exact zero_smul (X o).alg.1.zeroHomology (γ o i)) (fun h => absurd (Finset.mem_univ l) h), b.repr_self,
      Finsupp.single_eq_same, map_one]
    exact one_smul _ _
  refine hasActionClasses_of_pairs P (F ≫ toSingleModules k) hX θ cls hcls
    (fun o => ⟨b, fun i => frameCycle (resolvedObj k o.base) ⟨i⟩, fun i => (hb o i).symm,
      isFreelyGenerated_frameCycle _ d⟩) fun {o o'} f t ht => ?_
  let g := P.map f
  let e₁ : SSet.Edge (freeVertex (frameObj ι (resolvedObj k o.base)))
      (freeVertex (frameObj ι (resolvedObj k o'.base))) :=
    ((nerve.edgeMk g).map F).ofEq (hvert o) (hvert o')
  have he₁ : edgeMatrix e₁ = torsorMatrix ρ g :=
    edgeMatrix_torsorFamily ρ hρ hL hF g e₁ rfl
  obtain ⟨f₁, hf₁⟩ := exists_hom_of_edge e₁
  rw [edgeMatrix_eq e₁ f₁ hf₁] at he₁
  have htf : SemifreePair.edge t = (toFamily k ι).app _
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f₁)) := ht.trans hf₁
  let j : ∀ o, (X o).alg.1.zeroHomology ≃ₐ[k] ((X o).tuple.level (op ⦋0⦌)).alg.zeroHomology :=
    fun o => SemifreePair.levelRingEquiv (X o)
  refine ⟨fun r => (j o').injective ?_, fun v => ?_⟩
  · refine (SemifreePair.zeroHomologyMap_tupleExtension_levelRingEquiv t (θ o r)).symm.trans ?_
    rw [tupleExtension_eq_of_edge t htf]
    refine (congrArg (CommDGAlgCat.zeroHomologyMap _) ((j o).apply_symm_apply _)).trans ?_
    refine ((DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((algebraClass_eq f₁).symm.trans
      (congrArg MatrixAlgebra.Hom.base he₁))) ((zeroClassIso o.base).inv.hom r)).trans ?_).trans
        ((j o').apply_symm_apply _).symm
    exact congrArg (fun x => (zeroClassIso o'.base).inv.hom (f.base.hom x))
      (ConcreteCategory.congr_hom (zeroClassIso o.base).inv_hom_id r)
  · have key : ∀ l, pairPushClass t (γ o l) =
        scalarExtension (θ o') (cls o') (hcls o') (V.frameChange f (b l)) := fun l => by
      obtain ⟨c, hc, hc'⟩ := pushClass_frameCycle t htf ⟨l⟩
      rw [frameChange_basis V b f l, map_sum, hc]
      refine Fintype.sum_equiv Equiv.ulift _ _ fun i => ?_
      obtain ⟨i⟩ := i
      refine congrArg₂ (· • ·) ((j o').injective ?_) (hb o' i).symm
      refine ((hc' ⟨i⟩).trans ?_).trans ((j o').apply_symm_apply _).symm
      refine (congrArg (fun φ => MatrixAlgebra.Hom.entries φ ⟨i⟩ ⟨l⟩) he₁).trans ?_
      exact congrArg (fun x => (zeroClassIso o'.base).inv.hom (actionMatrix V b o'.base x ⟨i⟩ ⟨l⟩))
        (ConcreteCategory.congr_hom (e.inv_hom_id_app o'.base) f.elem)
    have hv : cls o v = ∑ l, algebraMap k (X o).alg.1.zeroHomology (b.repr v l) • γ o l := rfl
    have hv' : V.frameChange f v = ∑ l, b.repr v l • V.frameChange f (b l) := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul]
    rw [hv, hv', map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [scalarExtension_smul, ← key l]
    exact ((pairPushClass t).map_smulₛₗ _ _).trans
      (congrArg (· • _) (AlgHom.commutes _ _))

end LanglandsTheory

end
