import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreLocalisation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.CotensorHomotopy
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.ScalarEnd
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.TuplesUnit

/-!
# Scalars in the homotopy category of modules over a simplicial algebra

Multiplication of the free module of rank one by a scalar depends, in the homotopy category of
modules over a simplicial algebra, only on the component of the scalar in the algebra; over a
constant algebra it is as nontrivial as the scalar.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.fibreHoMap`, with `fibreHoMap_comp`.
* `DerivedGeometry.SimplicialModuleTuple.fibreScalar`.
* `DerivedGeometry.SimplicialModuleTuple.fibreHoMap_fibreScalar_eq_of_homotopic`.
* `DerivedGeometry.SimplicialModuleTuple.algebraMap_eq_zero_of_fibreHoMap_fibreScalar_eq`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization SimplicialDifferential
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {B : SimplicialObject (CommAlgCat.{u} k)}

/-- The class of a map of tuples over an algebra in the homotopy category of its modules. -/
abbrev fibreHoMap {X Y : (base k).Fiber (B, FinPtd.of.{u + 1} 1)} (f : X ⟶ Y) :
    (fibreHo B).obj (HomotopyCategory.mk (nerveEquiv.symm X)) ⟶
      (fibreHo B).obj (HomotopyCategory.mk (nerveEquiv.symm Y)) :=
  (fibreHo B).map (HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)

/-- The class of a composite. -/
theorem fibreHoMap_comp {X Y Z : (base k).Fiber (B, FinPtd.of.{u + 1} 1)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fibreHoMap (f ≫ g) = fibreHoMap f ≫ fibreHoMap g :=
  ((congrArg (fibreHo B).map (HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff f g _).2 rfl).some.toTruncated).symm).trans
      ((fibreHo B).map_comp _ _))

/-- The class of an identity. -/
theorem fibreHoMap_id (X : (base k).Fiber (B, FinPtd.of.{u + 1} 1)) :
    fibreHoMap (𝟙 X) = 𝟙 _ := by
  refine (congrArg (fun e => (fibreHo B).map (HomotopyCategory.homMk e))
    (congrArg Edge.toTruncated (nerve.edgeMk_id X))).trans ?_
  exact (congrArg (fibreHo B).map (HomotopyCategory.homMk_id _)).trans ((fibreHo B).map_id _)

/-- The unit inverts the quasi-isomorphisms of the tuples over an algebra. -/
theorem isInvertibleEdge_fibreUnit {X Y : (base k).Fiber (B, FinPtd.of.{u + 1} 1)} (f : X ⟶ Y)
    (hf : verticalQuasiIso k f.1) :
    (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1}).IsInvertibleEdge
      ((fibreUnit B).app _ (nerve.edgeMk f).edge) :=
  (DerivedGeometry.FurtherTheory.isLocalizationAt_tuplesUnit B).1 (nerve.edgeMk f).edge hf

/-- Quasi-isomorphisms become invertible. -/
theorem isIso_fibreHoMap {X Y : (base k).Fiber (B, FinPtd.of.{u + 1} 1)} (f : X ⟶ Y)
    (hf : verticalQuasiIso k f.1) : IsIso (fibreHoMap f) := by
  have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have := quasicategory_of_iso (asIso (nerveBase k))
  have := quasicategory_fibre (simplicialModuleFamilyProj k) (fibreVertex B)
  exact (congrArg IsIso (Truncated.mapHomotopyCategory_homMk _ _)).mpr
    ((isInvertibleEdge_iff_isIso_homMk _).1 (isInvertibleEdge_fibreUnit f hf))

/-- Multiplication of a free module by a scalar, over an algebra. -/
def fibreScalar (σ : Type u) (B : SimplicialObject (CommAlgCat.{u} k)) (c : k) :
    freeObj σ B ⟶ freeObj σ B :=
  ⟨(scalarEnd (k := k) (fun _ : Fin 1 => σ) c).app B, by
    have := IsHomLift.map (base k) ((scalarEnd (k := k) (fun _ : Fin 1 => σ) c).app B)
    exact this⟩

/-- Multiplications compose by multiplying the scalars. -/
theorem fibreScalar_comp (σ : Type u) (c d : k) :
    fibreScalar σ B c ≫ fibreScalar σ B d = fibreScalar σ B (c * d) :=
  Subtype.ext (congrArg (fun τ => NatTrans.app τ B) (scalarEnd_comp (fun _ : Fin 1 => σ) c d))

/-- The complex of a multiplication multiplies by the scalar. -/
theorem fibreComplex_map_fibreScalar (σ : Type u) (c : k) (m : ℤ) (q : SimplexCategoryᵒᵖ)
    (x : (degreeTerm (freeObj σ B) m).obj q) :
    (((fibreComplex B).map (fibreScalar σ B c)).f m).app q x =
      (show (algebraRing B ⋙ forget₂ CommRingCat RingCat).obj q from algebraMap k (B.obj q) c) •
        x := by
  refine degreeValue_injective _ m q ?_
  refine (degreeValue_fibreTermMap (fibreScalar σ B c) m q x).trans ?_
  refine (extend_scalarHom (fun _ : Fin 1 => σ) c (B.obj q) _ _ _).trans ?_
  exact Finsupp.ext fun i => rfl

/-- **Homotopic scalars act in the same way.** -/
theorem fibreHoMap_fibreScalar_eq_of_homotopic (σ : Type u) {c d : k} (h : B.obj (op ⦋1⦌))
    (h₁ : (B.map (SimplexCategory.δ 1).op).hom h = algebraMap k _ c)
    (h₀ : (B.map (SimplexCategory.δ 0).op).hom h = algebraMap k _ d) :
    fibreHoMap (fibreScalar σ B c) = fibreHoMap (fibreScalar σ B d) := by
  let K := (fibreComplex B).obj (freeObj σ B)
  let G := fibreResolution B
  let H : K ⟶ (cotensorComplex ⦋1⦌).obj K := pathMulComplex (A := algebraRing B) h K
  have key : ∀ (v : ⦋0⦌ ⟶ ⦋1⦌) (d : k), (B.map v.op).hom h = algebraMap k _ d →
      H ≫ vertexEvalComplex v K = (fibreComplex B).map (fibreScalar σ B d) := fun v d hd => by
    refine HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun q =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (vertexEval_pathMulComplex (A := algebraRing B) h v K m q x).trans ?_
    refine Eq.trans ?_ (fibreComplex_map_fibreScalar σ d m q x).symm
    refine congrArg (fun s : (algebraRing B ⋙ forget₂ CommRingCat RingCat).obj q => s • x) ?_
    change (B.map (SimplexCategory.const q.unop ⦋0⦌ 0).op).hom ((B.map v.op).hom h) = _
    rw [hd]
    exact (B.map (SimplexCategory.const q.unop ⦋0⦌ 0).op).hom.commutes d
  -- the two evaluations invert the same class
  have hev : ∀ v : ⦋0⦌ ⟶ ⦋1⦌,
      fibreHoMap (G.map (constantsComplex ⦋1⦌ K)) ≫ fibreHoMap (G.map (vertexEvalComplex v K)) =
        𝟙 _ := fun v => by
    rw [← fibreHoMap_comp, ← G.map_comp, constantsComplex_comp_vertexEvalComplex, G.map_id,
      fibreHoMap_id]
  have := isIso_fibreHoMap (G.map (constantsComplex ⦋1⦌ K))
    (verticalQuasiIso_fibreResolution_map (totalQuasiIsos_constants ⦋1⦌ K))
  have hv : fibreHoMap (G.map (vertexEvalComplex (SimplexCategory.δ 1) K)) =
      fibreHoMap (G.map (vertexEvalComplex (SimplexCategory.δ 0) K)) :=
    (cancel_epi _).1 ((hev _).trans (hev _).symm)
  have hG : fibreHoMap (G.map ((fibreComplex B).map (fibreScalar σ B c))) =
      fibreHoMap (G.map ((fibreComplex B).map (fibreScalar σ B d))) := by
    rw [← key _ _ h₁, ← key _ _ h₀, G.map_comp, G.map_comp, fibreHoMap_comp, fibreHoMap_comp, hv]
  -- back along the resolution of the free module
  let ε := tupleCounit (freeObj σ B)
  have := isIso_fibreHoMap ε (by
    refine (verticalQuasiIso_iff_fibreComplex ε).2 ?_
    rw [fibreComplex_map_tupleCounit]
    exact quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _))
  refine (cancel_epi (fibreHoMap ε)).1 ?_
  rw [← fibreHoMap_comp, ← fibreHoMap_comp, ← tupleCounit_naturality, ← tupleCounit_naturality,
    fibreHoMap_comp, fibreHoMap_comp, hG]

/-- A map sends the class of a cycle to zero only if the image of the cycle is a boundary. -/
theorem exists_boundary_eq_image {X Y : SimplicialModuleTuple k}
    {a : Fin (X.obj.obj (op ⦋0⦌)).index.card} {b : Fin (Y.obj.obj (op ⦋0⦌)).index.card}
    (f : X ⟶ Y) (ha : Koszul.fibre (f.hom.app (op ⦋0⦌)).indexHom b = {a}) {n : ℤ}
    (x : X.TotalChain a n) (hx : ∀ p, x.boundary p = 0)
    (h : homologyHom f ha (QuotientAddGroup.mk (cycleOfChain x hx)) = 0) :
    ∃ w : Y.TotalChain b (n + 1), ∀ p, w.boundary p = x.image f b p := by
  obtain ⟨w, hw⟩ := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
  refine ⟨ofTotal (n + 1) w, fun p => ?_⟩
  rw [boundary_eq_totalMap, toTotal_ofTotal, image_eq_totalHom f ha]
  have e : totalPart Y b n (totalHom (X.moduleAt a) (homAt f ha) (toTotal x)) =
      totalHom (X.moduleAt a) (homAt f ha) (toTotal x) :=
    (totalPart_totalHom f ha n (toTotal x)).trans (congrArg _ (totalPart_toTotal x))
  exact congrArg (fun z : Y.Totalization b => z p)
    ((totalPart_totalMap n w).symm.trans ((congrArg _ hw).trans e))

variable {R : CommAlgCat.{u} k}

/-- **Over a constant algebra only zero acts as zero** on the free module of rank one. -/
theorem algebraMap_eq_zero_of_fibreHoMap_fibreScalar_eq {c : k}
    (h : fibreHoMap (fibreScalar PUnit.{u + 1} ((Functor.const SimplexCategoryᵒᵖ).obj R) c) =
      fibreHoMap (fibreScalar PUnit.{u + 1} ((Functor.const SimplexCategoryᵒᵖ).obj R) 0)) :
    algebraMap k R c = 0 := by
  let A : SimplicialObject (CommAlgCat.{u} k) := (Functor.const SimplexCategoryᵒᵖ).obj R
  let X := freeObj PUnit.{u + 1} A
  let F := fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1)
  obtain ⟨T, ⟨θ⟩⟩ := exists_fibreHomology_comparison (A := A)
  have hnat : ∀ f : X ⟶ X, T.map (fibreHoMap f) ≫ (comparisonApp θ X).hom =
      (comparisonApp θ X).hom ≫ F.map f := fun f =>
    (θ.hom.naturality (HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)).trans
      (congrArg (θ.hom.app _ ≫ ·) (indexFunctor_nerveMap_map F f))
  have hF : F.map (fibreScalar PUnit.{u + 1} A c) = F.map (fibreScalar PUnit.{u + 1} A 0) :=
    (cancel_epi (comparisonApp θ X).hom).1 ((hnat _).symm.trans
      ((congrArg (fun g => T.map g ≫ (comparisonApp θ X).hom) h).trans (hnat _)))
  let x := generatorChain R
  let z := cycleOfChain x (generatorChain_boundary R)
  have ha : ∀ d : k, Koszul.fibre ((fibreScalar PUnit.{u + 1} A d).1.hom.app (op ⦋0⦌)).indexHom
      (fibrePos X 0) = {fibrePos X 0} := fun d =>
    fibre_fibrePosition (A, FinPtd.of.{u + 1} 1) (0 : Fin 1) (fibreScalar PUnit.{u + 1} A d)
  have hval : ∀ (d : k) (p : ℕ),
      totalHom (X.1.moduleAt (fibrePos X 0)) (homAt (fibreScalar PUnit.{u + 1} A d).1 (ha d))
          (toTotal x) p = scalarCoefficient d R PUnit.{u + 1} (x.1 p) := by
    intro d p
    refine (totalHom_apply _ _ _ p).trans ?_
    refine (extend_scalarHom (fun _ : Fin 1 => PUnit.{u + 1}) d R _ _ _).trans ?_
    exact congrArg (scalarCoefficient d R PUnit.{u + 1}) (toTotal_apply x p)
  -- the multiple of the generator by zero is zero, so its multiple by the scalar is a boundary
  have himage : ∀ (d : k) (p : ℕ), x.image (fibreScalar PUnit.{u + 1} A d).1 (fibrePos X 0) p =
      scalarCoefficient d R PUnit.{u + 1} (x.1 p) := fun d p =>
    (image_eq_totalHom _ (ha d) x p).trans (hval d p)
  have h₀ : ∀ p, x.image (fibreScalar PUnit.{u + 1} A 0).1 (fibrePos X 0) p = 0 := fun p =>
    (himage 0 p).trans (Finsupp.ext fun i =>
      (congrArg (· * _) (map_zero (algebraMap k R))).trans (zero_mul _))
  have hmk : homologyHom (fibreScalar PUnit.{u + 1} A c).1 (ha c) (QuotientAddGroup.mk z) = 0 :=
    (ConcreteCategory.congr_hom hF (QuotientAddGroup.mk z)).trans
      (homologyHom_cycleOfChain_eq_zero _ (ha 0) x (generatorChain_boundary R) h₀)
  obtain ⟨w, hw⟩ := exists_boundary_eq_image _ (ha c) x (generatorChain_boundary R) hmk
  -- in level zero no boundary has a nonzero coefficient
  have hb : w.boundary 0 = 0 :=
    signed_sum_two (G := (freeModule R PUnit.{u + 1}).toDGModule.carrier) _ _ (w.1 1 :)
      (fun i => (single_freeModuleTuples (𝟙 R) PUnit.{u + 1} _ _ _ _).trans
        (Finsupp.ext fun _ => rfl))
      (freeModule_d R _)
  have e : scalarCoefficient c R PUnit.{u + 1} (x.1 0) = 0 :=
    (himage c 0).symm.trans ((hw 0).symm.trans hb)
  have e' : algebraMap k R c *
      (Finsupp.single PUnit.unit (1 : R) : PUnit.{u + 1} →₀ R) PUnit.unit = 0 :=
    congrArg (fun v : PUnit.{u + 1} →₀ R => v PUnit.unit) e
  rwa [Finsupp.single_eq_same, mul_one] at e'

end DerivedGeometry.SimplicialModuleTuple

end
