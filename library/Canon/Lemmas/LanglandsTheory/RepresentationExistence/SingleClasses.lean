import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.TupleClasses
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.PairCycles

/-!
# Free classes of a representation in families of single modules

A functor from the trivial torsors of `Gᵐ` to the homotopy category of single modules has the
classes of a representation when it has at each torsor classes linear in the vector, with free
generators in a basis, that every map of torsors moves by the change of frames.  Such classes
pass to isomorphic functors.

## Main definitions and results

* `LanglandsTheory.HasFreeClasses`, kept by isomorphisms;
* `LanglandsTheory.HasActionClasses`, with `HasActionClasses.of_iso` and
  `hasActionClasses_of_pairs`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement
open scoped TensorProduct
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace LanglandsTheory

section Free

variable {k : Type u} [CommRing k]

/-- The single modules form a quasicategory. -/
theorem quasicategory_singleModules [Algebra ℚ k] :
    Quasicategory (singleModules k : SSet.{u + 1}) := by
  have := quasicategory_moduleFamily (k := k)
  have : InnerFibration (moduleFamilyToNFin k) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) (moduleFamilyToNFin k)
  exact quasicategory_fibre (moduleFamilyToNFin k) _

/-- Classes of degree zero at a single module are free if they are those of cycles that freely
generate it. -/
def HasFreeClasses {d : ℕ} (v : (singleModules k : SSet.{u + 1}) _⦋0⦌)
    (c : Fin d → (SemifreePair.ofVertex v).module.toDGModule.homology 0) : Prop :=
  ∃ w : Fin d → (SemifreePair.ofVertex v).module.toDGModule.cycles 0,
    (∀ i, QuotientAddGroup.mk (w i) = c i) ∧
      IsFreelyGenerated (R := (SemifreePair.ofVertex v).alg.1)
        (SemifreePair.ofVertex v).module.toDGModule w

variable [Algebra ℚ k]

/-- An isomorphism in the homotopy category takes free classes to free classes. -/
theorem HasFreeClasses.map_of_isIso {d : ℕ}
    {a b : ((truncation 2).obj (singleModules k : SSet.{u + 1})).HomotopyCategory}
    (φ : a ⟶ b) [IsIso φ] {c : Fin d → ((singleHomologyIn k 0).obj a).module}
    (h : HasFreeClasses a.as.as c) :
    HasFreeClasses b.as.as fun i => ((singleHomologyIn k 0).map φ).map (c i) := by
  have := quasicategory_singleModules (k := k)
  have := quasicategory_moduleFamily (k := k)
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective a
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective b
  change (singleModules k : SSet.{u + 1}) _⦋0⦌ at x y
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq φ
  have hi : SSet.IsInvertibleEdge (X := (singleModules k : SSet.{u + 1})) e.edge :=
    (isInvertibleEdge_iff_isIso_homMk e).2 (he ▸ ‹IsIso φ›)
  have hI := isIso_homMk_map (singleModules k).ι e
    (h := (isInvertibleEdge_iff_isIso_homMk e).1 hi)
  have hco : IsCoCartesianEdge (moduleFamilyProj k) (SemifreePair.edge (SemifreePair.edgeMap e)) := by
    have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
    have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
    exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (SemifreePair.edge_edgeMap e)).mpr
      (isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k)
        (e.map (singleModules k).ι) ((isInvertibleEdge_iff_isIso_homMk _).2 hI))
  obtain ⟨w, hw, hfree⟩ := h
  refine ⟨fun i => pairPushCycle (SemifreePair.edgeMap e) (w i), fun i => ?_,
    isFreelyGenerated_pushCycle ((SemifreePair.isCoCartesianEdge_edge_proj_iff _).1 hco) hfree⟩
  refine Eq.trans ?_ (congrArg₂ (fun ψ z => ((singleHomologyIn k 0).map ψ).map z) he (hw i))
  refine Eq.trans (pairPushClass_mk (SemifreePair.edgeMap e) (w i)).symm ?_
  exact congrArg (fun g => g.map (QuotientAddGroup.mk (w i)))
    (HomotopyCategory.lift_map_homMk (V := (truncation 2).obj (singleModules k : SSet.{u + 1}))
      (fun v => (SemifreePair.ofVertex v).ringHomologyIn 0)
      (fun e => SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
      (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
      (fun h => ringHomologyMap_edgeMap_comp (SSet.Edge.CompStruct.ofTruncated h))
      e.toTruncated).symm

end Free

/-- A semilinear map commutes with extensions of scalars. -/
theorem map_scalarExtension {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {M N : RingModule k} (f : M ⟶ N) {W : Type u} [AddCommGroup W] [Module k W]
    (c : R →ₐ[k] M.ring) (φ : W →+ M.module)
    (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k M.ring a • φ v)
    (hfφ : ∀ (a : k) v, f.map.comp φ (a • v) = algebraMap k N.ring a • f.map.comp φ v)
    (t : R ⊗[k] W) :
    f.map (scalarExtension c φ hφ t) =
      scalarExtension (f.ring.hom.comp c) (f.map.comp φ) hfφ t := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v => exact f.map_smul (c r) (φ v)

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {m : ℕ}

/-- A functor from the trivial torsors to the homotopy category of single modules has the classes
of `V`: scalars natural in the torsor and classes linear in the vector, with free generators in a
basis, moved by the changes of frames. -/
def HasActionClasses (V : PowerRepresentation k H m)
    (T : PowerTorsor k H m ⥤
      ((truncation 2).obj (singleModules k : SSet.{u + 1})).HomotopyCategory) : Prop :=
  ∃ (θ : ∀ o : PowerTorsor k H m, o.base ⟶ ((singleHomologyIn k 0).obj (T.obj o)).ring)
    (cls : ∀ o, V.carrier →+ ((singleHomologyIn k 0).obj (T.obj o)).module)
    (hcls : ∀ o (a : k) v, cls o (a • v) =
      algebraMap k ((singleHomologyIn k 0).obj (T.obj o)).ring a • cls o v),
    (∀ o, ∃ b : Module.Basis (Fin (Module.finrank k V.carrier)) k V.carrier,
      HasFreeClasses (T.obj o).as.as fun i => cls o (b i)) ∧
    ∀ {o o' : PowerTorsor k H m} (f : o ⟶ o'),
      θ o ≫ ((singleHomologyIn k 0).map (T.map f)).ring = f.base ≫ θ o' ∧
        ∀ v, ((singleHomologyIn k 0).map (T.map f)).map (cls o v) =
          scalarExtension (θ o').hom (cls o') (hcls o') (V.frameChange f v)

/-- The classes pass to an isomorphic functor. -/
theorem HasActionClasses.of_iso {V : PowerRepresentation k H m}
    {T T' : PowerTorsor k H m ⥤
      ((truncation 2).obj (singleModules k : SSet.{u + 1})).HomotopyCategory}
    (h : HasActionClasses V T) (α : T ≅ T') : HasActionClasses V T' := by
  obtain ⟨θ, cls, hcls, hfree, hnat⟩ := h
  let g : ∀ o, (singleHomologyIn k 0).obj (T.obj o) ⟶ (singleHomologyIn k 0).obj (T'.obj o) :=
    fun o => (singleHomologyIn k 0).map (α.hom.app o)
  have hg : ∀ o (a : k) v, (g o).map.comp (cls o) (a • v) =
      algebraMap k ((singleHomologyIn k 0).obj (T'.obj o)).ring a • (g o).map.comp (cls o) v :=
    fun o a v => (congrArg (g o).map (hcls o a v)).trans (((g o).map_smul _ _).trans
      (congrArg (· • _) ((g o).ring.hom.commutes a)))
  refine ⟨fun o => θ o ≫ (g o).ring, fun o => (g o).map.comp (cls o), hg, fun o => ?_,
    fun {o o'} f => ?_⟩
  · obtain ⟨b, hb⟩ := hfree o
    exact ⟨b, hb.map_of_isIso (α.hom.app o)⟩
  · obtain ⟨hθ, hv⟩ := hnat f
    have e : g o ≫ (singleHomologyIn k 0).map (T'.map f) =
        (singleHomologyIn k 0).map (T.map f) ≫ g o' := by
      rw [← Functor.map_comp, ← Functor.map_comp, α.hom.naturality]
    refine ⟨?_, fun v => ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (θ o ≫ ·) (congrArg RingModule.Hom.ring e)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (g o').ring) hθ).trans
          (Category.assoc _ _ _))))
    · exact (congrArg (fun φ => φ.map (cls o v)) e).trans ((congrArg (g o').map (hv v)).trans
        (map_scalarExtension (g o') _ _ (hcls o') (hg o') _))

/-- Classes of pairs at the values of a family, moved by the maps of pairs of its edges. -/
theorem hasActionClasses_of_pairs {V : PowerRepresentation k H m} {C : Type (u + 1)}
    [Category.{u} C] (P : PowerTorsor k H m ⥤ C)
    (σ : nerve C ⟶ (singleModules k : SSet.{u + 1}))
    {X : PowerTorsor k H m → SemifreePair k}
    (hX : ∀ o, SemifreePair.ofVertex (σ.app _ (nerveEquiv.symm (P.obj o))) = X o)
    (θ : ∀ o : PowerTorsor k H m, o.base →ₐ[k] (X o).alg.1.zeroHomology)
    (cls : ∀ o, V.carrier →+ (X o).module.toDGModule.homology 0)
    (hcls : ∀ o (a : k) v,
      cls o (a • v) = algebraMap k (X o).alg.1.zeroHomology a • cls o v)
    (hfree : ∀ o, ∃ (b : Module.Basis (Fin (Module.finrank k V.carrier)) k V.carrier)
      (w : Fin (Module.finrank k V.carrier) → (X o).module.toDGModule.cycles 0),
      (∀ i, QuotientAddGroup.mk (w i) = cls o (b i)) ∧
        IsFreelyGenerated (R := (X o).alg.1) (X o).module.toDGModule w)
    (hnat : ∀ {o o' : PowerTorsor k H m} (f : o ⟶ o') (t : X o ⟶ X o'),
      SemifreePair.edge t = (σ.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (P.map f))).1 →
      (∀ r, CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap t) (θ o r) = θ o' (f.base r)) ∧
        ∀ v, pairPushClass t (cls o v) =
          scalarExtension (θ o') (cls o') (hcls o') (V.frameChange f v)) :
    HasActionClasses V (P ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map σ)) := by
  obtain rfl : X = fun o => SemifreePair.ofVertex (σ.app _ (nerveEquiv.symm (P.obj o))) :=
    funext fun o => (hX o).symm
  refine ⟨fun o => CommAlgCat.ofHom (θ o), cls, hcls, hfree, fun {o o'} f => ?_⟩
  obtain ⟨h₁, h₂⟩ := hnat f (SemifreePair.edgeMap ((nerve.edgeMk (P.map f)).map σ))
    (SemifreePair.edge_edgeMap _)
  have e := HomotopyCategory.lift_map_homMk
    (V := (truncation 2).obj (singleModules k : SSet.{u + 1}))
    (fun v => (SemifreePair.ofVertex v).ringHomologyIn 0)
    (fun e => SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
    (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
    (fun h => ringHomologyMap_edgeMap_comp (SSet.Edge.CompStruct.ofTruncated h))
    ((nerve.edgeMk (P.map f)).map σ).toTruncated
  exact ⟨(congrArg (CommAlgCat.ofHom (θ o) ≫ ·) (congrArg RingModule.Hom.ring e)).trans
    (CommAlgCat.hom_ext (AlgHom.ext h₁)),
    fun v => (congrArg (fun φ => φ.map (cls o v)) e).trans (h₂ v)⟩

end LanglandsTheory

end
