import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.AffineGroup.AdjointDeterminant.Reductive
import Canon.Lemmas.LanglandsTheory.GraphUnion.Cofinal
import Canon.Lemmas.LanglandsSpectral.HK.BundleVolume
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.LanglandsSpectral.HK.Lattice.Stages

/-!
# The stages of the relative determinant of a run

For a connected reductive group in characteristic zero the adjoint sections on a disc without
punctures have a volume form, which restriction to the punctured disc respects.  So in the
relative determinant of two nodes either member of an agreeing pair determines the other, the
pairs with first member in a large power of the ideal of the graphs are stages, and these lie
below every stage.

## Main definitions

* `LanglandsSpectral.discVolume`: the volume form of adjoint sections on a disc.

## Main results

* `LanglandsSpectral.pullback_eq_comparisonHom`
* `LanglandsSpectral.isLatticeMap_pullback`
* `LanglandsSpectral.exists_isStage_agreeing`
* `LanglandsSpectral.exists_stage_le_agreeing`
* `LanglandsSpectral.powerStage_le_of_isStage`
-/

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra
open LanglandsStatement LanglandsStatement.RankedDet
open BeilinsonDrinfeldGrassmannian (IsBandIdeal)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}

section Disc

variable [IsProper X.hom] {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}

/-- A section on a disc as a global section of the associated bundle. -/
def toGlobal (s : DiscSections D P) : Γ(P.associatedBundle (adjointComodule k H), ⊤) := s

omit [Algebra.FiniteType k H] in
/-- The comparison to the whole inverse image is the inverse image of equivariant sections. -/
theorem comparisonHom_le_rfl {Y Y' : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor (hopfGroup k H) Y} {Q' : SchemeTorsor (hopfGroup k H) Y'} {g : Y' ⟶ Y}
    (m : MapOver g Q' Q) (V : FDComod.{u, u} k H) (U : Y.left.Opens)
    (s : Γ(Q.associatedBundle V, U)) :
    comparisonHom m V (le_refl (g.left ⁻¹ᵁ U)) s = equivariantPullback Y.hom Y'.hom Q.proj.left
      Q'.proj.left Q.schemeAct Q.schemeAct_proj Q'.schemeAct Q'.schemeAct_proj g.left (Over.w g)
      m.hom.left (congrArg CommaMorphism.left m.isPullback.w) (schemeAct_comp_mapOver m) V U s := by
  refine (ConcreteCategory.congr_hom ((congrArg (Q'.associatedBundle V).presheaf.map
    (Subsingleton.elim (homOfLE (le_refl (g.left ⁻¹ᵁ U))).op (𝟙 _))).trans
      ((Q'.associatedBundle V).presheaf.map_id _)) _).trans ?_
  rfl

/-- Restriction of sections of discs is the comparison of global sections. -/
theorem pullback_eq_comparisonHom {f : D ⟶ D'}
    (e : MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P) (s : DiscSections D P) :
    toGlobal (DiscSections.pullback f e s) =
      comparisonHom e (adjointComodule k H) (le_top : (⊤ : Scheme.Opens _) ≤ ⊤) (toGlobal s) :=
  (comparisonHom_le_rfl e (adjointComodule k H) ⊤ (toGlobal s)).symm

variable {n : ℕ} (b : Module.Basis (Fin n) k (adjointComodule k H))
  (hdet : (Matrix.of (FDComod.coeff (adjointComodule k H) b)).det = 1) (P)

/-- The functions on the disc as global functions, undone. -/
abbrev globalInv (D : PuncturedDiscData X) :
    Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤) →+*
      (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
  (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))).hom.hom

/-- Global functions are functions on the disc. -/
theorem globalInv_globalHom (c : PuncturedDiscData.functionsFunctor.obj D) :
    globalInv D (DiscSections.globalHom D c) = c :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))).inv_hom_id) c

/-- Functions on the disc are global functions. -/
theorem globalHom_globalInv
    (c : Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤)) :
    DiscSections.globalHom D (globalInv D c) = c :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))).hom_inv_id) c

/-- The global section of a sum. -/
theorem toGlobal_add (s t : DiscSections D P) : toGlobal (s + t) = toGlobal s + toGlobal t :=
  rfl

/-- The global section of a multiple. -/
theorem toGlobal_smul (c : PuncturedDiscData.functionsFunctor.obj D) (s : DiscSections D P) :
    toGlobal (c • s) = DiscSections.globalHom D c • toGlobal s :=
  rfl

/-- **The volume form of the adjoint sections on a disc.** -/
def discVolume : DiscSections D P [⋀^Fin n]→ₗ[(PuncturedDiscData.functionsFunctor.obj D : Type u)]
    (PuncturedDiscData.functionsFunctor.obj D : Type u) where
  toFun s := globalInv D (bundleVolume P b hdet ⊤ (toGlobal ∘ s))
  map_update_add' s l x y := by
    simp only [Function.comp_update, toGlobal_add, (bundleVolume P b hdet ⊤).map_update_add,
      map_add]
  map_update_smul' s l c x := by
    simp only [Function.comp_update, toGlobal_smul, (bundleVolume P b hdet ⊤).map_update_smul,
      smul_eq_mul, map_mul, globalInv_globalHom]
  map_eq_zero_of_eq' s l l' h hne := by
    exact (congrArg (globalInv D) ((bundleVolume P b hdet ⊤).map_eq_zero_of_eq (toGlobal ∘ s)
      (congrArg toGlobal h) hne)).trans (map_zero _)

/-- The volume of sections is the volume of their global sections. -/
theorem discVolume_apply (s : Fin n → DiscSections D P) :
    discVolume P b hdet s = globalInv D (bundleVolume P b hdet ⊤ (toGlobal ∘ s)) :=
  rfl

/-- The volumes on a disc generate the unit ideal. -/
theorem volumeIdeal_discVolume_eq_top : volumeIdeal (discVolume P b hdet) ⊤ = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  have h1 : (1 : Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤)) ∈
      volumeIdeal (bundleVolume P b hdet ⊤) ⊤ := by
    rw [volumeIdeal_bundleVolume_eq_top P b hdet (isAffineOpen_top _)]
    trivial
  have h2 : volumeIdeal (bundleVolume P b hdet ⊤) ⊤ ≤
      Ideal.comap (globalInv D) (volumeIdeal (discVolume P b hdet) ⊤) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨v, -, rfl⟩
    exact Ideal.subset_span ⟨v, fun _ => trivial, rfl⟩
  exact (map_one (globalInv D)) ▸ h2 h1

/-- Cramer's rule for the volume on a disc. -/
theorem discVolume_smul_mem_span (v : Fin n → DiscSections D P) (x : DiscSections D P) :
    discVolume P b hdet v • x ∈
      Submodule.span (PuncturedDiscData.functionsFunctor.obj D : Type u) (Set.range v) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (bundleVolume_smul_mem_span P b hdet (toGlobal ∘ v) (toGlobal x))
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun l => globalInv D (c l), ?_⟩
  have key : toGlobal (∑ l, globalInv D (c l) • v l) =
      toGlobal (discVolume P b hdet v • x) := by
    rw [toGlobal_smul, discVolume_apply, globalHom_globalInv, ← hc]
    let φ : DiscSections D P →+ Γ(P.associatedBundle (adjointComodule k H), ⊤) :=
      { toFun := toGlobal, map_zero' := rfl, map_add' := toGlobal_add P }
    refine (map_sum φ (fun l => globalInv D (c l) • v l) Finset.univ).trans ?_
    exact Finset.sum_congr rfl fun l _ => (toGlobal_smul P _ _).trans
      (congrArg (fun r => r • toGlobal (v l)) (globalHom_globalInv (c l)))
  exact key

/-- The volume on a disc generates the unit ideal and satisfies Cramer's rule. -/
theorem isVolumeForm_discVolume : IsVolumeForm (discVolume P b hdet) :=
  ⟨volumeIdeal_discVolume_eq_top P b hdet, discVolume_smul_mem_span P b hdet⟩

/-- Volumes commute with restriction of sections. -/
theorem discVolume_pullback {f : D ⟶ D'}
    (e : MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (v : Fin n → DiscSections D P) :
    discVolume P' b hdet (fun l => DiscSections.pullback f e (v l)) =
      (PuncturedDiscData.functionsFunctor.map f).hom (discVolume P b hdet v) := by
  rw [discVolume_apply, discVolume_apply,
    show toGlobal ∘ (fun l => DiscSections.pullback f e (v l)) = fun l =>
      comparisonHom e (adjointComodule k H) (le_top : (⊤ : Scheme.Opens _) ≤ ⊤)
        ((toGlobal ∘ v) l) from funext fun l => pullback_eq_comparisonHom e (v l),
    bundleVolume_comparisonHom]
  have h : (testHom (PuncturedDiscData.functionsFunctor.map f)).left.appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D'))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))).hom ≫
        CommRingCat.ofHom (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom := by
    refine Eq.trans ?_ (Scheme.ΓSpecIso_naturality _)
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h)
    (bundleVolume P b hdet ⊤ (toGlobal ∘ v))

/-- Restriction to a punctured disc is a lattice map. -/
theorem isLatticeMap_pullback {f : D ⟶ D'}
    (e : MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P) :
    letI := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
    IsLatticeMap (discVolume P b hdet) (discVolume P' b hdet)
      (DiscSections.pullback f e : DiscSections D P →ₛₗ[algebraMap
        (PuncturedDiscData.functionsFunctor.obj D : Type u)
        (PuncturedDiscData.functionsFunctor.obj D' : Type u)] DiscSections D' P') :=
  letI := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  ⟨isVolumeForm_discVolume P b hdet, (isVolumeForm_discVolume P' b hdet).smul_mem_span,
    discVolume_pullback P b hdet e⟩

end Disc

section Chain

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (A : ChainPoint.{u, w} X (hopfGroup k H)) {L : Set (FactorisationOperation.Label A.operation)}
  {m m' : ChainNode A.operation} (h : ChainNode.AgreesOff m m' L)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [Algebra.FiniteType k H] in
/-- The disc around some labels has no punctures. -/
theorem discOn_punctured : (A.discOn L).punctured = ∅ :=
  Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi

include hH

/-- Either member of an agreeing pair of adjoint sections determines the other. -/
theorem eq_zero_of_mem_agreeing :
    (∀ p ∈ A.agreeing h, p.1 = 0 → p = 0) ∧ ∀ p ∈ A.agreeing h, p.2 = 0 → p = 0 := by
  let b := Module.finBasis k (adjointComodule k H)
  let hdet := hH.det_coeff_adjointComodule b
  let f := ChainNode.discHom A.disjoint (m'.around_le_offPoints L)
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  have hI := isBandIdeal_graphs (D := A.discOn L) (discOn_punctured A) f rfl
  have hr := isLatticeMap_pullback _ b hdet (f := f) (A.restrict h.around_le)
  have hr₁ := isLatticeMap_pullback _ b hdet (f := f) (A.restrict (m'.around_le_offPoints L))
  exact ⟨eq_zero_of_fst_eq_zero (fun _ => Iff.rfl) hr₁ hI,
    eq_zero_of_snd_eq_zero (fun _ => Iff.rfl) hr hI⟩

/-- **The stages by powers of the ideal of the graphs.** From some exponent on the agreeing pairs
with first member in the power are a stage, of rank the dimension of the group times the exponent
and the number of the points, and their first members are all of the power. -/
theorem exists_isStage_agreeing :
    ∃ e₀, ∀ e, e₀ ≤ e →
      IsStage A.algebra (A.graphsSumIdeal L) (A.agreeing h)
          (powerStage (A.graphsSumIdeal L) (A.agreeing h) e)
          (Module.finrank k (adjointComodule k H) * (e * (A.discOn L).points.card)) ∧
        (powerStage (A.graphsSumIdeal L) (A.agreeing h) e).map (LinearMap.fst _ _ _) =
          (A.graphsSumIdeal L) ^ e • ⊤ := by
  let b := Module.finBasis k (adjointComodule k H)
  let hdet := hH.det_coeff_adjointComodule b
  let f := ChainNode.discHom A.disjoint (m'.around_le_offPoints L)
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  have hI := isBandIdeal_graphs (D := A.discOn L) (discOn_punctured A) f rfl
  have hr := isLatticeMap_pullback _ b hdet (f := f) (A.restrict h.around_le)
  have hr₁ := isLatticeMap_pullback _ b hdet (f := f) (A.restrict (m'.around_le_offPoints L))
  exact exists_forall_isStage_powerStage (Γ := A.agreeing h) (fun _ => Iff.rfl) hr hr₁ hI
    (isMonogenicOfDegree_graphs (D := A.discOn L) (discOn_punctured A))

/-- Every stage contains the agreeing pairs over all large powers of the ideal of the graphs. -/
theorem powerStage_le_of_isStage (s : Stage A.algebra (A.graphsSumIdeal L) (A.agreeing h)) :
    ∃ e₁, ∀ e, e₁ ≤ e → powerStage (A.graphsSumIdeal L) (A.agreeing h) e ≤ s.1.1 := by
  let b := Module.finBasis k (adjointComodule k H)
  let hdet := hH.det_coeff_adjointComodule b
  let f := ChainNode.discHom A.disjoint (m'.around_le_offPoints L)
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  have hI := isBandIdeal_graphs (D := A.discOn L) (discOn_punctured A) f rfl
  have hr₁ := isLatticeMap_pullback _ b hdet (f := f) (A.restrict (m'.around_le_offPoints L))
  obtain ⟨e₁, he₁, -⟩ := s.2.2.2.2
  exact ⟨e₁, fun e he => exists_powerStage_le (Γ := A.agreeing h)
    (r := DiscSections.pullback f (A.restrict h.around_le)) (fun _ => Iff.rfl) hr₁ hI s.2.1 he₁ he⟩

/-- **The stages are directed downwards.** -/
theorem exists_stage_le_agreeing
    (s t : Stage A.algebra (A.graphsSumIdeal L) (A.agreeing h)) :
    ∃ v : Stage A.algebra (A.graphsSumIdeal L) (A.agreeing h),
      v.1.1 ≤ s.1.1 ∧ v.1.1 ≤ t.1.1 := by
  obtain ⟨e₀, he₀⟩ := exists_isStage_agreeing hH A h
  obtain ⟨es, hes⟩ := powerStage_le_of_isStage hH A h s
  obtain ⟨et, het⟩ := powerStage_le_of_isStage hH A h t
  exact ⟨⟨(_, _), (he₀ (e₀ + es + et) (by omega)).1⟩, hes _ (by omega), het _ (by omega)⟩

end Chain

end LanglandsSpectral

end
