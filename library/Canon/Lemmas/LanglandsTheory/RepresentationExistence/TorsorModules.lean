import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.DGPoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSections
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.NaturalEdges
import Canon.Lemmas.InfinityCat.NerveClassClosure
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.FrameModules
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.TorsorPairs

/-!
# A sheaf with the classes of a representation is its sheaf

The trivial torsors lift to points over the resolutions of their algebras.  Along such a lift a
sheaf with the classes of a representation `V` has the homology of the modules `R ⊗ V`, naturally,
and its values over fields are discrete.  So its pullback is naturally equivalent to the semifree
modules that resolve them.

## Main results

* `LanglandsTheory.isRepresentationSheaf_of_hasFrameClasses`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry CommDGAlgCat
  LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj} {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
  {V : PowerRepresentation k H n}

/-- Along every lift of the trivial torsors to points over the resolutions of their algebras, a
sheaf with the classes of a representation has the modules of the representation as values. -/
theorem areNaturallyEquivalentOver_resolvedPairs (hE : HasFrameClasses η V E)
    {S : nerve (PowerTorsor k H n) ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
    (hS : S ≫ Prestack.dgPoints.algebra Y =
      nerveMap (ActedFunctor.QuotientPoint.forget _) ≫ resolvedPoints k)
    (hη : AreNaturallyEquivalent η.left (S ≫ Prestack.dgPoints.point Y)) :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      ((nerveLiftHomsIso.{u + 1, u, u + 1} _).inv ≫ S ≫ Prestack.sectionMap Y E)
      (DGModulePair.sectionMap (V.resolvedPairs ULiftHom.down)) := by
  have : CharZero k := algebraRat.charZero k
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let I := ULiftHom.{u + 1} (PowerTorsor k H n)
  let Q : I ⥤ PowerTorsor k H n := ULiftHom.down
  let L := nerveLiftHomsIso.{u + 1, u, u + 1} (PowerTorsor k H n)
  let r := Q ⋙ ActedFunctor.QuotientPoint.forget _
  let d := L.inv ≫ S
  let D := resolutionDiagramRings r
  have hg : d ≫ Prestack.dgPoints.algebra Y = resolutionDiagram r :=
    (Category.assoc _ _ _).trans (congrArg (L.inv ≫ ·) hS)
  -- frames natural in the torsor, with invertible edges
  have hd : AreNaturallyEquivalent ((L.inv ≫ η.left : nerve I ⟶ Y.points))
      (d ≫ Prestack.dgPoints.point Y) := hη.comp_left L.inv
  obtain ⟨f, hfi, hf⟩ := exists_natural_edges hd
    (x := fun a => η.left.app _ (ComposableArrows.mk₀ (Q.obj a)))
    (fun a => congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    (fun θ => (nerve.edgeMk (Q.map θ)).map η.left)
    (fun θ => congrArg (η.left.app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  obtain ⟨c, T, hTs, hTb, hTn⟩ := exists_frameModules hE
  let y : I → (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌ := fun a => d.app _ (nerveEquiv.symm a)
  let e : ∀ a, TorsorFrame η (y a) := fun a => ⟨Q.obj a, f a⟩
  have hnat := fun {a b : I} (θ : a ⟶ b) =>
    hTn ((nerve.edgeMk θ).map d) (e a) (e b) (Q.map θ) (hf θ)
  -- the scalars of the frames are the algebras of the diagram
  have hX : ∀ a, (Prestack.sheafPair E (y a)).alg =
      algebraOf ((resolutionDiagram r).app _ (nerveEquiv.symm a)) := fun a =>
    (Prestack.alg_sheafPair E _).trans (congrArg algebraOf
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) (nerveEquiv.symm a)))
  have hε : ∀ {a b : I} (θ : a ⟶ b), (algebraEdge (SemifreePair.algMap
      (Prestack.sheafEdge E ((nerve.edgeMk θ).map d)))).edge =
        (resolutionDiagram r).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) := fun θ =>
    (Prestack.algebraEdge_sheafEdge E _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋1⦌)) (ComposableArrows.mk₁ θ))
  have hscal : ∀ a, c _ (e a) = (D.isoAt (hX a)).hom := fun a =>
    eq_of_natural (k := k) (H := H) (n := n)
      (B := fun o => CommAlgCat.of k
        (Prestack.sheafPair E (y (ULiftHom.objUp o))).alg.1.zeroHomology)
      (fun m => CommAlgCat.ofHom (zeroHomologyMap (SemifreePair.algMap
        (Prestack.sheafEdge E ((nerve.edgeMk (ULiftHom.up.map m)).map d)))))
      (x := fun o => c _ (e (ULiftHom.objUp o)))
      (fun o => D.isoAt (hX (ULiftHom.objUp o))) (fun m => (hnat (ULiftHom.up.map m)).1)
      (fun m => (D.isoAt_natural (ULiftHom.up.map m) _ (hX _) (hX _) (hε _)).symm) a.objDown
  -- the torsors over fields are flat roots
  let A : Set I := {a | IsField (Q.obj a).base}
  have hroot : ∀ a, ∃ a₀ ∈ A, Nonempty (a₀ ⟶ a) := fun a =>
    ⟨ULiftHom.objUp ⟨CommAlgCat.of k k, PUnit.unit⟩, Field.toIsField k,
      ⟨ULiftHom.up.map ⟨CommAlgCat.ofHom (Algebra.ofId k a.objDown.base), 1, rfl⟩⟩⟩
  have hR := flatRoots_resolutionDiagram (r := r) hroot fun _ h => h
  -- both homologies are `R ⊗ V`
  let G := V.indexedModules Q
  let π := resolutionModels r
  let X' : I → SemifreePair k := fun a => IndexedModule.resolved π (G.obj a)
  have hX' : ∀ a, (X' a).alg = algebraOf ((resolutionDiagram r).app _ (nerveEquiv.symm a)) :=
    fun _ => rfl
  let τ : ∀ a, (Q.obj a).base ⊗[k] V.carrier ≃+
      (Prestack.sheafPair E (y a)).module.toDGModule.homology 0 := fun a =>
    AddEquiv.ofBijective (T (y a) (e a)) (hTb (y a) (e a) (hfi a))
  let ρ : ∀ a, (X' a).module.toDGModule.homology 0 ≃+ (Q.obj a).base ⊗[k] V.carrier := fun a =>
    AddEquiv.ofBijective (IndexedModule.resolvedValue π (G.obj a))
      (IndexedModule.bijective_resolvedValue π (G.obj a)).1
  have hτ : ∀ a (x : (Q.obj a).base) m,
      (τ a).symm ((D.isoAt (hX a)).hom.hom x • m) = x • (τ a).symm m := fun a x m => by
    obtain ⟨t, rfl⟩ := (τ a).surjective m
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_eq, ← hscal]
    exact (hTs (y a) (e a) x t).symm
  have hρ : ∀ a (x : (Q.obj a).base) (m : (X' a).module.toDGModule.homology 0),
      ρ a ((D.isoAt (hX' a)).hom.hom x • m) = x • ρ a m := fun a x m =>
    (IndexedModule.resolvedValue_smul π (G.obj a) _ m).trans
      (congrArg (fun z : (Q.obj a).base => z • ρ a m)
        (modelRingHom_resolutionDiagramRings (G.obj a) (hX' a) x))
  have hτn : ∀ {a b : I} (θ : a ⟶ b) m,
      (τ b).symm (pairPushClass (Prestack.sheafEdge E ((nerve.edgeMk θ).map d)) m) =
        V.moduleMap (Q.map θ) ((τ a).symm m) := fun {a b} θ m => by
    obtain ⟨t, rfl⟩ := (τ a).surjective m
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_eq]
    exact ((hnat θ).2 t).symm
  rw [← Category.assoc]
  refine hR.areNaturallyEquivalentOver_of_homologyEquiv D ?_ (V.sectionMap_resolvedPairs_proj Q)
    (fun ε => Prestack.isCoCartesianEdge_sectionMap E (d.app _ ε))
    (V.isCoCartesianEdge_sectionMap_resolvedPairs hroot fun _ h => h) hX hX'
    (f := fun θ => Prestack.sheafEdge E ((nerve.edgeMk θ).map d))
    (fun θ => SemifreePair.edge_edgeMap (((nerve.edgeMk θ).map d).map (Prestack.sheafSingle E)))
    (f' := fun θ => IndexedModule.resolvedMap π (G.map θ)) (fun θ => ?_) (fun a ha q hq => ?_)
    (fun a _ => (IndexedModule.bijective_resolvedValue π (G.obj a)).2)
    (fun a => (τ a).symm.trans (ρ a).symm) (fun a x m => ?_) (fun {a b} θ m => ?_)
  · rw [Category.assoc, Prestack.sectionMap_proj, CartesianMonoidalCategory.comp_lift,
      SSet.comp_const]
    exact congrArg (CartesianMonoidalCategory.lift · _) hg
  · refine Eq.trans ?_ (DGModulePair.sectionMap_app_one (V.resolvedPairs Q)
      (ComposableArrows.mk₁ θ)).symm
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · have hvan : ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
        (_ : R = resolvedObj k (r.obj a)),
        ∀ x ∈ R.1.obj.deg q, R.1.obj.d x = 0 → ∃ b ∈ R.1.obj.deg (q + 1), R.1.obj.d b = x := by
      rintro _ rfl x hx hdx
      exact mem_homogeneousBoundaries_resolvedObj (r.obj a) hq ⟨x, hx, hdx⟩
    exact homologyVanishes_sheafPair hE (e a) q (hvan (hX a))
  · refine (ρ a).symm_apply_eq.2 ((hτ a x m).trans ((hρ a x _).trans ?_).symm)
    exact congrArg (fun t => (show (Q.obj a).base from x) • t) ((ρ a).apply_symm_apply _)
  · refine (ρ b).symm_apply_eq.2 (Eq.trans ?_ (IndexedModule.resolvedValue_map π (G.map θ) _).symm)
    exact (hτn θ m).trans
      (congrArg (V.moduleMap (Q.map θ)) ((ρ a).apply_symm_apply ((τ a).symm m)).symm)

/-- **A sheaf with the classes of a representation at frames is the sheaf of the
representation.** -/
theorem isRepresentationSheaf_of_hasFrameClasses (h : HasFrameClasses η V E) :
    IsRepresentationSheaf η V E := by
  have : Quasicategory (powerClassifying k H n).left :=
    inferInstanceAs (Quasicategory (nerve (PowerTorsor k H n)))
  obtain ⟨S, hS, hη⟩ := exists_dgPoints_of_discrete η.left
    (nerveMap (ActedFunctor.QuotientPoint.forget _)) (Over.w η)
  exact ⟨S, V.torsorPairs ⋙ DGModulePair.resolution k, V.torsorResolution, hη, fun o =>
    ⟨V.isHomologyBijective_torsorResolution o, V.quasiIsomorphisms_torsorResolution o⟩,
    CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveLiftHomsIso.{u + 1, u, u + 1} (PowerTorsor k H n)).hom
      (areNaturallyEquivalentOver_resolvedPairs h hS hη)⟩

end LanglandsTheory
