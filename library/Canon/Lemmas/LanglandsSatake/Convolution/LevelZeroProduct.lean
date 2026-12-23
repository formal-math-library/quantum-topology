import Canon.LanglandsSatake.ExternalProduct
import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDelta
import Canon.Lemmas.LanglandsSatake.DirectImageComposition
import Canon.Lemmas.LanglandsSatake.Exact.PairDegreeZero
import Canon.Lemmas.LanglandsSatake.ExternalProduct.StructureUnit

/-!
# The product with a module of level zero

The window of level zero is a point, so at level zero the pair of windows of a graph is the
diagonal after the lattice of the graph, and descending the product of a lifted module with the
functions gives the module back on the diagonal.

## Main results

* `LanglandsSatake.graphPair_zero`: the pair at level zero.
* `LanglandsSatake.nonempty_pairImage_zero_iso`, `LanglandsSatake.nonempty_sndImage_zero_iso`: the
  descended module and its image under the second projection.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement TopologicalSpace DerivedCategory

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

attribute [local instance] smooth_prod

section Iso

variable {k : Type u} [Field k] [CharZero k] {Z Y : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth Y.hom] (f : Z ⟶ Y) [IsIso f]

/-- Along an isomorphism the pushforward of the inverse image is the identity. -/
theorem nonempty_pushforward_pullback_iso
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    Nonempty ((pushforwardDModule f).obj ((modulePullback f).obj M) ≅ M) := by
  have : IsIso f.left := inferInstanceAs (IsIso ((Over.forget _).map f))
  have : IsOpenImmersion f.left := inferInstance
  have hr : Set.range f.left.base = Set.univ :=
    Set.range_eq_univ.2 f.left.homeomorph.surjective
  exact ⟨(pushforwardDModule f).mapIso ((sheafTensorTransferIso f).app M) ≪≫
    (pushforwardDModuleOpenIso f).app _ ≪≫
    ((@asIso _ _ _ _ (restrictDModulesAdjunction f).unit
      (isIso_unit_restrictDModulesAdjunction f (Scheme.Hom.opensRange_of_isIso _))).app M).symm⟩

end Iso

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The window of level zero is a point. -/
theorem hom_latticeAmbient_zero_subsingleton {T : Over (Spec (CommRingCat.of k))}
    (f g : T ⟶ ρ.latticeAmbient 0 k) : f = g := by
  refine Pi.hom_ext _ _ fun j => ?_
  have : IsEmpty (ρ.Slots j 0) := ⟨fun p => Fin.elim0 p.down.2⟩
  exact latticeFactor_hom_subsingleton _ _

/-- From level zero the action is the lattice of a graph. -/
theorem graphAct_zero (b : ℕ) : graphAct ρ 0 b = prod.fst ≫ graphLattice ρ 0 b := by
  rw [graphLattice, ← Category.assoc, prod.comp_lift, Category.comp_id,
    hom_latticeAmbient_zero_subsingleton ρ (prod.fst ≫ originMap ρ _ 0) prod.snd, prod.lift_fst_snd,
    Category.id_comp]

/-- From level zero the graph ambient times the window of level zero is the graph ambient. -/
theorem isIso_fst_zero (b : ℕ) :
    IsIso (prod.fst : graphAmbient ρ 0 b ⨯ ρ.latticeAmbient 0 k ⟶ graphAmbient ρ 0 b) :=
  ⟨prod.lift (𝟙 _) (originMap ρ _ 0),
    prod.hom_ext (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
      (hom_latticeAmbient_zero_subsingleton ρ _ _), prod.lift_fst _ _⟩

/-- From level zero the pair of windows is the lattice of a graph, twice. -/
theorem graphPair_zero (b : ℕ) :
    graphPair ρ 0 b = (prod.fst ≫ graphLattice ρ 0 b) ≫ prod.lift (𝟙 _) (𝟙 _) := by
  rw [graphPair, graphAct_zero, prod.comp_lift, Category.comp_id]

/-- The pair at level zero is a closed immersion. -/
theorem isClosedImmersion_graphPair_zero (b : ℕ) :
    IsClosedImmersion (graphPair ρ 0 b).left := by
  have := isIso_graphLattice_zero ρ b
  have := isIso_fst_zero ρ b
  let s : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k ⟶ _ := prod.snd
  have hps : graphPair ρ 0 b ≫ s = prod.fst ≫ graphLattice ρ 0 b := by
    rw [graphPair_zero, Category.assoc, prod.lift_snd, Category.comp_id]
  have : IsIso (graphPair ρ 0 b ≫ s) := hps ▸ inferInstance
  have : IsIso (graphPair ρ 0 b ≫ s).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (graphPair ρ 0 b ≫ s)))
  have : IsSeparated s.left := by
    have := isProper_ambientPair ρ b b
    have : IsSeparated (s.left ≫ (ρ.latticeAmbient b k).hom) := by rw [Over.w]; infer_instance
    exact IsSeparated.of_comp s.left (ρ.latticeAmbient b k).hom
  have : IsClosedImmersion ((graphPair ρ 0 b).left ≫ s.left) :=
    inferInstanceAs (IsClosedImmersion (graphPair ρ 0 b ≫ s).left)
  exact IsClosedImmersion.of_comp (graphPair ρ 0 b).left s.left

variable [CharZero k]

/-- The descent of the inverse image at level zero is the pushforward along the pair. -/
theorem nonempty_pairImage_zero_iso (b : ℕ)
    (N : SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ 0 b ⨯ ρ.latticeAmbient 0 k))) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b ⨯ ρ.latticeAmbient 0 k)))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k)))
    Nonempty ((homologyFunctor _ (-(jetsDimension k H (2 * 0) : ℤ))).obj
        ((directImage (graphPair ρ 0 b)).obj ((singleFunctor _ 0).obj N)) ≅
      (pushforwardDModule (graphPair ρ 0 b)).obj N) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have := isClosedImmersion_graphPair_zero ρ b
  have hd : -(jetsDimension k H (2 * 0) : ℤ) = 0 := by simp [jetsDimension]
  obtain ⟨eπ⟩ := nonempty_directImage_single_iso (graphPair ρ 0 b)
  exact ⟨(eqToIso (congrArg (homologyFunctor _) hd)).app _ ≪≫
    (homologyFunctor _ 0).mapIso (eπ.app N) ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _⟩

/-- The second projection of the descended module is the direct image along the lattice. -/
theorem nonempty_sndImage_zero_iso (b : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k)))
    Nonempty ((directImage (prod.snd : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k ⟶ _)).obj
        ((singleFunctor _ 0).obj ((pushforwardDModule (graphPair ρ 0 b)).obj
          ((modulePullback prod.fst).obj ((modulePullback (graphLattice ρ 0 b)).obj M)))) ≅
      (singleFunctor _ 0).obj M) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  let π := graphPair ρ 0 b
  let s : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k ⟶ _ := prod.snd
  let p : graphAmbient ρ 0 b ⨯ ρ.latticeAmbient 0 k ⟶ _ := prod.fst
  let q := graphLattice ρ 0 b
  let N := (modulePullback p).obj ((modulePullback q).obj M)
  have := isIso_graphLattice_zero ρ b
  have := isIso_fst_zero ρ b
  have : IsIso (p ≫ q) := inferInstance
  have hps : π ≫ s = p ≫ q := by
    rw [show π = _ from graphPair_zero ρ b, Category.assoc, prod.lift_snd, Category.comp_id]
  have : IsIso (π ≫ s) := hps ▸ inferInstance
  have : IsIso (π ≫ s).left := inferInstanceAs (IsIso ((Over.forget _).map (π ≫ s)))
  have : IsClosedImmersion π.left := isClosedImmersion_graphPair_zero ρ b
  have : IsIso p.left := inferInstanceAs (IsIso ((Over.forget _).map p))
  have : IsIso q.left := inferInstanceAs (IsIso ((Over.forget _).map q))
  obtain ⟨eπ⟩ := nonempty_directImage_single_iso π
  obtain ⟨eh⟩ := nonempty_directImage_single_iso (π ≫ s)
  obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso p q
  obtain ⟨ip⟩ := nonempty_pushforward_pullback_iso p ((modulePullback q).obj M)
  obtain ⟨iq⟩ := nonempty_pushforward_pullback_iso q M
  let cc := (nonempty_directImage_comp_iso π s).some
  have e : (pushforwardDModule (π ≫ s)).obj N ≅ M :=
    eqToIso (congrArg (fun f => (pushforwardDModule f).obj N) hps) ≪≫
      (c.app N).symm ≪≫ (pushforwardDModule q).mapIso ip ≪≫ iq
  have a' : (directImage s).obj ((directImage π).obj ((singleFunctor _ 0).obj N)) ≅
      (directImage (π ≫ s)).obj ((singleFunctor _ 0).obj N) :=
    cc.app ⟨_, ⟨0, inferInstanceAs (((singleFunctor _ 0).obj N).IsLE 0)⟩⟩
  have a'' : (directImage (π ≫ s)).obj ((singleFunctor _ 0).obj N) ≅
      (singleFunctor _ 0).obj ((pushforwardDModule (π ≫ s)).obj N) := eh.app N
  exact ⟨(directImage s).mapIso (eπ.app N).symm ≪≫ a' ≪≫ a'' ≪≫ (singleFunctor _ 0).mapIso e⟩

end LanglandsSatake

end
