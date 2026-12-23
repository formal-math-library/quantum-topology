import Canon.LanglandsSatake.DeltaSystem
import Canon.Lemmas.ClassicalLanglands.DModule.StructureSimple
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.CentralLines
import Canon.Lemmas.LanglandsSatake.Graph.LoopRelations
import Canon.Lemmas.LanglandsSatake.Fibre.UnitClasses
import Canon.Lemmas.LanglandsSatake.Semisimple.SystemWeights
import Canon.Lemmas.LanglandsSatake.Semisimple.WeightGrading
import Canon.Lemmas.LanglandsStatement.Satake.SimpleObjects

/-!
# The delta object at the base point is `IC_0`

A direct image of a simple module along a closed immersion is simple.  So the members of the delta
object at the base point are simple Satake modules living at that point, hence `IC_0`, and the
cohomology of the object, a line, is of weight and degree zero.

## Main results

* `ClassicalLanglands.isSimpleDModule_pushforwardDModule`: simple direct images.
* `LanglandsSatake.isIntersectionCohomologySystem_of_isDeltaAtBasePoint`: delta is `IC_0`.
* `LanglandsSatake.closureWeightPart_zero_of_isDeltaAtBasePoint`,
  `LanglandsSatake.cohomologyGrading_zero_of_isDeltaAtBasePoint`: weight and degree zero.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry TopologicalSpace
  Opposite

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- The direct image of any module along a closed immersion vanishes off the image. -/
theorem isZeroOn_pushforwardDModule_compl_range
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsZeroOn ((pushforwardDModule g).obj M)
      ⟨(Set.range g.left)ᶜ, g.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩ :=
  (isZeroOn_pushforwardDModule_iff g M).2 fun U hU =>
    subsingleton_of_forall_eq (0 : DSections M U) fun _ =>
      dSections_ext_nhds fun z hz => (hU hz ⟨z, rfl⟩).elim

/-- The direct image of a simple module along a closed immersion is simple, when quasi-coherent. -/
theorem isSimpleDModule_pushforwardDModule {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsSimpleDModule M)
    (hq' : isQuasicoherentDModule Y ((pushforwardDModule g).obj M)) :
    IsSimpleDModule ((pushforwardDModule g).obj M) := by
  obtain ⟨hq, hs⟩ := hM
  let G := pushforwardDModule g
  have : G.Faithful := ⟨fun {A B} => (bijective_map_pushforwardDModule g A B).1⟩
  refine ⟨hq', ⟨fun {A} f _ => ⟨fun hi h => ?_, fun hne => ?_⟩⟩⟩
  · have h0 : 𝟙 (G.obj M) = 0 := congrArg (fun g => g.hom) ((IsIso.inv_hom_id f).symm.trans
      ((congrArg (inv f ≫ ·) h).trans comp_zero))
    have h1 : 𝟙 M = 0 := G.map_injective (by
      rw [Functor.map_zero, CategoryTheory.Functor.map_id]; exact h0)
    exact Simple.not_isZero (⟨M, hq⟩ : DModule X)
      ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ h1))
  · have : Mono f.hom := inferInstanceAs (Mono ((isQuasicoherentDModule Y).ι.map f))
    have h0 : IsZeroOn A.obj
        ⟨(Set.range g.left)ᶜ, g.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩ := fun V hV => by
      have : Subsingleton (((pushforwardDModule g).obj M).val.obj (op V)) :=
        isZeroOn_pushforwardDModule_compl_range g M V hV
      exact (app_injective_of_mono f.hom V).subsingleton
    obtain ⟨N, hN, ⟨e⟩⟩ := exists_iso_pushforwardDModule_of_isZeroOn g A.property h0
    obtain ⟨a, ha⟩ := (bijective_map_pushforwardDModule g N M).2 (e.hom ≫ f.hom)
    have : Mono (G.map a) := by rw [show G.map a = e.hom ≫ f.hom from ha]; infer_instance
    have : Mono a := G.mono_of_mono_map this
    let a' : (⟨N, hN⟩ : DModule X) ⟶ ⟨M, hq⟩ := ObjectProperty.homMk a
    have : Mono a'.hom := inferInstanceAs (Mono a)
    have : Mono a' := (isQuasicoherentDModule X).ι.mono_of_mono_map this
    have hne' : a' ≠ 0 := fun h => hne (ObjectProperty.hom_ext _ ((cancel_epi e.hom).1 (by
      rw [← ha, show a = 0 from congrArg (fun φ => φ.hom) h, Functor.map_zero]
      exact comp_zero.symm)))
    have : IsIso a' := (hs.mono_isIso_iff_nonzero a').2 hne'
    have : IsIso a := inferInstanceAs (IsIso ((isQuasicoherentDModule X).ι.map a'))
    have : IsIso (e.hom ≫ f.hom) := ha ▸ (inferInstance : IsIso (G.map a))
    have : IsIso f.hom := IsIso.of_isIso_comp_left e.hom f.hom
    have : IsIso ((isQuasicoherentDModule Y).ι.map f) := this
    exact isIso_of_reflects_iso f (isQuasicoherentDModule Y).ι

end ClassicalLanglands

namespace LanglandsSatake

open ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient
  smooth_rationalPoint

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG in
/-- **The delta object at the base point is `IC_0`.** -/
theorem isIntersectionCohomologySystem_of_isDeltaAtBasePoint {A : ρ.SatakeCategory P}
    (hA : IsDeltaAtBasePoint ρ P A) : ρ.IsIntersectionCohomologySystem P 0 A := by
  obtain ⟨n₀, h⟩ := hA
  obtain ⟨m, hm⟩ := A.property
  refine ⟨max n₀ m, fun n hn => ?_⟩
  obtain ⟨e⟩ := h n ((le_max_left _ _).trans hn)
  have hsat := hm n ((le_max_right _ _).trans hn)
  let pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  have : IsClosedImmersion (ρ.loopPoint (K := k) n 1).left := isClosedImmersion_rationalPoint _
  let p := ρ.loopPoint (K := k) n 1
  have : IrreducibleSpace pt.left := inferInstanceAs (IrreducibleSpace (Spec (CommRingCat.of k)))
  obtain ⟨ν, hν, hIC⟩ := ρ.exists_isIntersectionCohomology_of_mono hG P e.inv hsat
    (isSimpleDModule_pushforwardDModule p (isSimpleDModule_structureModule pt)
      ((isQuasicoherentDModule _).prop_of_iso e hsat.1.1.1))
  have hsub : ρ.schubertCell P n ν ⊆ Set.range p.left :=
    hIC.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P ν)
      (ρ.isIrreducible_schubertCell hG P hν hIC.1) p.left.isClosedEmbedding.isClosed_range
      (isZeroOn_pushforwardDModule_compl_range p _)
  have hcell : ρ.loopClosedPoint n (P.loopPoint ν) ∈ ρ.schubertCell P n ν :=
    ((ρ.schubertCell_inter_closedPoints hG P hν).superset
      ⟨_, ⟨hIC.1, 1, by simp⟩, rfl⟩).1
  obtain ⟨z, hz⟩ := hsub hcell
  have hbase : ρ.loopClosedPoint n (P.loopPoint ν) = ρ.loopClosedPoint n 1 :=
    hz.symm.trans (congrArg p.left.base (Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _))
  have hclass := (ρ.loopClosedPoint_eq_iff_class hG P hIC.1 (isBounded_one ρ n)).1 hbase
  have hone : P.loopPoint 0 = 1 := mul_left_cancel (a := P.loopPoint 0)
    (by rw [← HopfAlgebra.BorelTorus.loopPoint_add, zero_add, mul_one])
  have h0 : ν = 0 := (P.existsUnique_mem_arcOrbit hG
    (loopQuotientPoint k H (CommAlgCat.of k k) 1)).unique
      ⟨hν, hclass ▸ ⟨1, by simp⟩⟩
      ⟨fun α _ => le_rfl, ⟨1, by simp [hone]⟩⟩
  exact h0 ▸ ⟨hIC.1, hIC.2.of_iso e.symm⟩

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj
      (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ in
/-- The cohomology of the delta object is of weight zero. -/
theorem closureWeightPart_zero_of_isDeltaAtBasePoint {A : ρ.SatakeCategory P}
    (hA : IsDeltaAtBasePoint ρ P A) : ρ.closureWeightPart P γ A 0 = ⊤ := by
  have hIC := isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ hA
  refine eq_top_iff.2 (((weightGrading ρ P γ hG hγ).iSup_eq_top A).ge.trans (iSup_le fun l => ?_))
  by_cases hl : ρ.closureWeightPart P γ A l = ⊥
  · exact hl.le.trans bot_le
  · rw [eq_of_grassmannianPoint_mem_central hG P ρ (fun _ _ => rfl)
      (mem_closure_of_closureWeightPart_ne_bot hG P ρ γ hγ (fun _ _ => le_rfl) hIC hl)]
    exact le_rfl

include hG hγ in
/-- The cohomology of the delta object is in degree zero. -/
theorem cohomologyGrading_zero_of_isDeltaAtBasePoint {A : ρ.SatakeCategory P}
    (hA : IsDeltaAtBasePoint ρ P A) : (ρ.cohomologyGrading P γ).part A 0 = ⊤ := by
  rw [← biSup_closureWeightPart_eq ρ P γ hG hγ A 0, eq_top_iff,
    ← closureWeightPart_zero_of_isDeltaAtBasePoint hG P ρ γ hγ hA]
  exact le_iSup₂_of_le 0 rfl le_rfl

end LanglandsSatake

end
