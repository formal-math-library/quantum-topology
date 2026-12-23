import Canon.Bridge.Proofs.DerivedGeometry.SimplicialModules.PointFibre
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PointSheaves
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.QCStable
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TotalStable
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.NilpotentEndomorphism
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.StructureSheafScalars
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.InvolutionColimit
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.IntegralTransform.TotalisationConservative

/-!
# The structure sheaf of a formal completion is not compact

On the completion of `Spec k` along `c = 0` multiplication by `c` is nilpotent on the structure
sheaf at every simplicial point.  Were the structure sheaf compact, one power would vanish on it,
and then `c ^ N` would be a multiple of `c ^ (N + 1)`.  So the completion is an example of a
prestack with affine diagonal whose unit is not compact.

## Main results

* `DerivedGeometry.FurtherTheory.isInvertibleEdge_qc_of_forall`: maps of sheaves are invertible
  when their values are.
* `DerivedGeometry.FurtherTheory.preservesSmallColimits_evalFibre`.
* `DerivedGeometry.FurtherTheory.not_isCardinalCompact_structureSheaf`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityCat.RelativeLocalization InfinityFoundations
  SimplicialDifferential
  DerivedGeometry.SimplicialModuleTuple
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped Cardinal

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The modules over a simplicial algebra form a stable infinity-category. -/
theorem isStableCategory_fibreVertex (B : SimplicialObject (CommAlgCat.{u} k)) :
    IsStableCategory (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1}) := by
  have := quasicategory_fibreVertex B
  exact SimplicialDifferential.isStableCategory_totalQuasiIsos_localisation
    (D := ⟨_, this⟩)
    (isLocalizationAt_nerveMap_fibreResolution_comp B (isLocalizationAt_fibreUnit B))

/-- Evaluation at a simplicial point preserves small colimits. -/
theorem preservesSmallColimits_evalFibre
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) :
    PreservesSmallColimits.{u} (evalFibre y hy) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨hst, -, hdet⟩ := Prestack.qc_stable_cocomplete hq Y
  have := hst.quasicategory
  have := quasicategory_fibreVertex B
  refine (preservesSmallColimits_iff _).2 fun K hK h x hh => ?_
  have key : ∀ (R : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
      (a : (Prestack.QC Y : SSet.{u + 1}) ⟶
        fibre (familyFibreProj (simplicialModuleFamilyProj k) R) (NFin.pt.{u + 1} 1)),
      R = nerveEquiv.symm B →
      a ≫ (fibre _ _).ι ≫ (fibre _ _).ι = evalFibre y hy ≫ (fibre _ _).ι →
      InfinityCat.IsColimitCocone (h ≫ a) (a.app _ x) →
      InfinityCat.IsColimitCocone (h ≫ evalFibre y hy) ((evalFibre y hy).app _ x) := by
    rintro R a rfl ha hcol
    let q := simplicialModuleFamilyProj k
    let j₁ := fibreFibreIso (q ≫ fst _ _) (q ≫ snd _ _) (nerveEquiv.symm B) (NFin.pt.{u + 1} 1)
    let j₂ := fibreIsoOfIsPullback (isPullback_familyAt q (NFin.pt.{u + 1} 1)) (nerveEquiv.symm B)
    have hs : (lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))).app (op ⦋0⦌) (nerveEquiv.symm B) =
        fibreVertex B := by
      refine Prod.ext (ComposableArrows.ext₀ rfl) ?_
      have hv : ∀ v : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌,
          (SSet.const (NFin.pt.{u + 1} 1) : nerve (SimplicialObject (CommAlgCat.{u} k)) ⟶
            NFin.{u + 1}).app (op ⦋0⦌) v = NFin.pt.{u + 1} 1 := fun v => SSet.const_app_vertex _ v
      exact (hv _).trans (ComposableArrows.ext₀ rfl)
    have key' : ∀ (s : (nerve (SimplicialObject (CommAlgCat.{u} k)) ⊗ NFin.{u + 1} :
          SSet.{u + 1}) _⦋0⦌)
        (e : (fibre (familyFibreProj q (nerveEquiv.symm B)) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶
          (fibre q s : SSet.{u + 1})) [IsIso e],
        s = fibreVertex B → e ≫ (fibre q s).ι = (fibre _ _).ι ≫ (fibre _ _).ι →
        InfinityCat.IsColimitCocone (h ≫ evalFibre y hy) ((evalFibre y hy).app _ x) := by
      rintro s e _ rfl he
      have hea : evalFibre y hy = a ≫ e := (cancel_mono (fibre _ _).ι).1 (by
        rw [Category.assoc, he, ha])
      rw [hea, ← Category.assoc]
      exact (isColimitCocone_comp_iso_iff e (h ≫ a) _).2 hcol
    refine key' _ (j₁.inv ≫ j₂.hom) hs ?_
    exact (Category.assoc _ _ _).trans ((congrArg (j₁.inv ≫ ·) (fibreIsoOfIsPullback_hom_ι
      (isPullback_familyAt q (NFin.pt.{u + 1} 1)) (nerveEquiv.symm B))).trans
        ((Iso.inv_comp_eq _).2 (fibreFibreIso_hom_ι _ _ _ _).symm))
  refine key _ _ hy ?_ ((hdet K hK h x hh.1).1 hh y)
  exact (Prestack.fibreMap_qcEvaluation_ι Y y).trans (Subcomplex.lift_ι _ _).symm

/-- A map of sheaves is invertible when its values are. -/
theorem isInvertibleEdge_qc_of_forall {a b : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌} (ε : Edge a b)
    (h : ∀ (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
      (B : SimplicialObject (CommAlgCat.{u} k))
      (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B),
      (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1}).IsInvertibleEdge
        ((evalFibre y hy).app _ ε.edge)) :
    IsIso (HomotopyCategory.homMk ε.toTruncated) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := (Prestack.qc_stable_cocomplete hq Y).1.quasicategory
  have := hq.1.1
  have := quasicategory_tensor_NFin (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hc : InnerFibration (Prestack.qcProj Y) :=
    (Prestack.isSymmetricMonoidal_qcProj hq Y).isCoCartesianFibration.1
  suffices he : (Prestack.QCTensor Y : SSet.{u + 1}).IsInvertibleEdge (ε.edge).1 by
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre ε
      (isCoCartesianEdge_of_isInvertibleEdge hc (SSet.Edge.mk' ε.edge.1) he)
    exact SSet.isIso_homMk_of_invStruct I
  refine isInvertibleEdge_coCartesianSections_of_forall (ε.map (Prestack.QC Y).ι)
    (z := NFin.pt.{u + 1} 1) ?_ fun y => ?_
  · exact (congrArg (fun φ : (Prestack.QC Y : SSet.{u + 1}) ⟶ NFin.{u + 1} => φ.app _ ε.edge)
      (InfinityCat.fibre_ι_comp (Prestack.qcProj Y) (NFin.pt.{u + 1} 1))).trans
        (SSet.const_app_one_eq_σ _ _)
  obtain ⟨B, hy⟩ : ∃ B, (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B :=
    ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
  obtain ⟨I⟩ := h y B hy
  exact ⟨(I.map (fibre _ _).ι).ofEq
    (congrArg (fun φ : (Prestack.QC Y : SSet.{u + 1}) ⟶ simplicialModuleFamily k => φ.app _ ε.edge)
      (Subcomplex.lift_ι _ _ : evalFibre y hy ≫ (fibre _ _).ι = _))⟩

/-- A power of the difference with the scalar zero. -/
theorem valueScalar_sub_pow
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    {B : SimplicialObject (CommAlgCat.{u} k)}
    [Preadditive ((truncation 2).obj
      (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1})).HomotopyCategory]
    (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B) (c : k) (n : ℕ) :
    ((valueScalar Y y hy c - valueScalar Y y hy 0) ^ (n + 1) :
        End ((evalHo Y y hy).obj (hoStructureSheaf Y))) =
      valueScalar Y y hy (c ^ (n + 1)) - valueScalar Y y hy 0 := by
  induction n with
  | zero => rw [zero_add, pow_one, pow_one]
  | succ n ih =>
    rw [pow_succ, ih]
    change (valueScalar Y y hy c - valueScalar Y y hy 0) ≫
      (valueScalar Y y hy (c ^ (n + 1)) - valueScalar Y y hy 0) = _
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, valueScalar_comp,
      valueScalar_comp, valueScalar_comp, valueScalar_comp, mul_zero, zero_mul, zero_mul,
      sub_self, sub_zero, ← pow_succ']

/-- **The structure sheaf of the completion along `c = 0` is not compact**, unless some power of
`c` is a multiple of the next. -/
theorem not_isCardinalCompact_structureSheaf (c : k)
    (hc : ∀ N : ℕ, c ^ N ∉ Ideal.span {c ^ (N + 1)}) :
    ¬ SSet.IsCardinalCompact.{u} ℵ₀ (freeSheaf PUnit.{u + 1} (nilpotentLocus c)) := by
  intro hO
  let Y := nilpotentLocus c
  obtain ⟨hst, hco, -⟩ :=
    Prestack.qc_stable_cocomplete (isCoCartesianFamily_simplicialModuleFamilyProj k) Y
  have := hst.quasicategory
  let _ : Preadditive ((truncation 2).obj (Prestack.QC Y : SSet.{u + 1})).HomotopyCategory :=
    hoPreadditive hst
  let _ : Preadditive (hoFunctor.obj (Prestack.QC Y : SSet.{u + 1})) := hoPreadditive hst
  have hco' : SSet.IsCocomplete.{u} (Prestack.QC Y : SSet.{u + 1}) := hco
  have : HasZeroObject ((truncation 2).obj (Prestack.QC Y : SSet.{u + 1})).HomotopyCategory :=
    hasZeroObject_hoFunctor hst.exists_zero
  let I := Σ' (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    (B : SimplicialObject (CommAlgCat.{u} k)),
      (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B
  let D : I → Type (u + 1) := fun i => ((truncation 2).obj
    (fibre (simplicialModuleFamilyProj k) (fibreVertex i.2.1) : SSet.{u + 1})).HomotopyCategory
  have hq : ∀ i : I, Quasicategory
      (fibre (simplicialModuleFamilyProj k) (fibreVertex i.2.1) : SSet.{u + 1}) :=
    fun i => quasicategory_fibreVertex i.2.1
  let _ : ∀ i, Preadditive (D i) := fun i => hoPreadditive (isStableCategory_fibreVertex i.2.1)
  let F : ∀ i, ((truncation 2).obj (Prestack.QC Y : SSet.{u + 1})).HomotopyCategory ⥤ D i :=
    fun i => evalHo Y i.1 i.2.2
  have hpres := fun i : I => preservesSmallColimits_evalFibre Y i.1 i.2.2
  have : ∀ i, (F i).Additive := fun i => by
    let _ : Preadditive (hoFunctor.obj
        (fibre (simplicialModuleFamilyProj k) (fibreVertex i.2.1) : SSet.{u + 1})) :=
      hoPreadditive (isStableCategory_fibreVertex i.2.1)
    exact additive_hoFunctor_map.{u} hst (isStableCategory_fibreVertex i.2.1) hco' (hpres i)
  have := DiscreteDiagram.hasCoproducts.{u, u + 1} hco'
  have : ∀ i, PreservesColimit (Discrete.functor fun _ : ULift.{u} ℕ => hoStructureSheaf Y) (F i) :=
    fun i => by
      have := DiscreteDiagram.preservesCoproducts (evalFibre i.1 i.2.2) hco'
        (fun S hS => (preservesSmallColimits_iff _).1 (hpres i) _ fun _ => hS) (ULift.{u} ℕ)
      infer_instance
  let t := scalarClass Y c - scalarClass Y 0
  have ht : ∀ i, (F i).mapEnd _ t =
      valueScalar Y i.1 i.2.2 c - valueScalar Y i.1 i.2.2 0 := fun i =>
    ((F i).map_sub).trans (congrArg₂ (· - ·) ((exists_scalarClass Y c).choose_spec i.1 _ i.2.2)
      ((exists_scalarClass Y 0).choose_spec i.1 _ i.2.2))
  obtain ⟨N, hN⟩ := CategoryTheory.Triangulated.CompactThick.exists_pow_eq_zero_of_locally_nilpotent
    (StableGeneration.factorsFiniteSums_of_isCardinalCompact hco' hO) F
    (fun {A A'} f hf => by
      obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective A
      obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective A'
      obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq f
      refine isInvertibleEdge_qc_of_forall Y ε fun y B hy => ?_
      have := hq ⟨y, B, hy⟩
      obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk (ε.map (evalFibre y hy))
        ((congrArg IsIso (Truncated.mapHomotopyCategory_homMk _ _)).mp (hf ⟨y, B, hy⟩))
      exact ⟨J.ofEq rfl⟩)
    t fun i => by
      obtain ⟨M, h, h₁, h₀⟩ := exists_pow_homotopic_zero c i.2.1 i.1 i.2.2
      refine ⟨M + 1, (congrArg (· ^ (M + 1)) (ht i)).trans ?_⟩
      rw [valueScalar_sub_pow, sub_eq_zero, pow_succ, ← valueScalar_comp]
      conv_rhs => rw [← zero_mul c, ← valueScalar_comp]
      refine congrArg (fun g => g ≫ valueScalar Y i.1 i.2.2 c) ?_
      exact congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _)
        (fibreHoMap_fibreScalar_eq_of_homotopic PUnit.{u + 1} h h₁ h₀)
  -- at the point over the quotient by the next power
  let R : CommAlgCat.{u} k := CommAlgCat.of k (k ⧸ Ideal.span {c ^ (N + 2)})
  have hR : ∀ a : k, algebraMap k R a = Ideal.Quotient.mk _ a := fun _ => rfl
  obtain ⟨y, hy⟩ := exists_simplicialPoint_nilpotentLocus c (R := R) ⟨N + 2, by
    rw [← map_pow, hR]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)⟩
  let i : I := ⟨y, _, hy⟩
  have h0 : ((F i).mapEnd _ t) ^ (N + 1) = 0 := by
    rw [← map_pow, pow_succ, hN, zero_mul]
    exact (F i).map_zero _ _
  rw [ht i, valueScalar_sub_pow, sub_eq_zero] at h0
  have h1 := algebraMap_eq_zero_of_fibreHoMap_fibreScalar_eq (R := R)
    ((cancel_mono _).1 ((cancel_epi _).1 h0))
  exact hc (N + 1) (Ideal.Quotient.eq_zero_iff_mem.1 ((hR _).symm.trans h1))

end DerivedGeometry.FurtherTheory

end
