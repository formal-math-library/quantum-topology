import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.InitialHorn

/-!
# Extension along monomorphic quasi-isomorphisms into fibrant complexes

Morphisms of every degree into a fibrant complex extend along a monomorphism of complexes, and the
morphisms that vanish on the source of a monomorphic quasi-isomorphism form an acyclic complex.

## Main results

* `InfinityCat.isExtensionEdge_of_mono_quasiIso`
-/

universe v u

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

noncomputable section

namespace InfinityCat

open EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {T R V : ChainComplex A ℤ}

/-- A monomorphic quasi-isomorphism is an edge of extension into every fibrant complex. -/
theorem isExtensionEdge_of_mono_quasiIso (i : T ⟶ R) [Mono i] [QuasiIso i]
    (hV : IsFibrantComplex A V) :
    DGNerve.IsExtensionEdge (k := ℤ) (C := ChainComplex A ℤ) (((chainMapCycles A).map i).1) V := by
  obtain ⟨hK, hI⟩ := (isFibrantComplex_iff_isKInjective V).1 hV
  let e := ChainComplex.cochainComplexEquivalence A
  let φ : reindexUp A T ⟶ reindexUp A R := e.functor.map i
  have : Mono φ := inferInstanceAs (Mono (e.functor.map i))
  have : QuasiIso φ := (quasiIso_cochainComplexEquivalence_functor_map_iff i).2 inferInstance
  refine ⟨fun q y => ?_, fun q q' q'' hq _ z hz hdz => ?_⟩
  · let y' : Cochain (reindexUp A T) (reindexUp A V) (-q) := y
    let x : Cochain (reindexUp A R) (reindexUp A V) (-q) :=
      Cochain.mk fun p r h => @Injective.factorThru _ _ _ _ _ (hI r) (y'.v p r h) (φ.f p) _
    refine ⟨x, ?_⟩
    show (Cochain.ofHom φ).comp x (zero_add (-q)) = y'
    ext p r h
    rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
    exact @Injective.comp_factorThru _ _ _ _ _ (hI r) (y'.v p r h) (φ.f p) _
  · let z' : Cochain (reindexUp A R) (reindexUp A V) (-q') := z
    have hz' : (Cochain.ofHom φ).comp z' (zero_add (-q')) = 0 := hz
    let S := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
    have hS : ∀ p, (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) p)).Exact := fun p =>
      (S.exact_of_g_is_cokernel (cokernelIsCokernel φ)).map _
    have : ∀ p, Epi (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) p)).g := fun p =>
      inferInstanceAs (Epi ((cokernel.π φ).f p))
    have hzero : ∀ p r h, φ.f p ≫ z'.v p r h = 0 := fun p r h => by
      simpa using congrArg (fun c : Cochain _ _ (-q') => c.v p r h) hz'
    let d : Cochain (cokernel φ) (reindexUp A V) (-q') := Cochain.mk fun p r h =>
      (hS p).desc (z'.v p r h) (hzero p r h)
    have hd : (Cochain.ofHom (cokernel.π φ)).comp d (zero_add (-q')) = z' := by
      ext p r h
      rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
      exact (hS p).g_desc _ _
    have hδ : δ (-q') (-q'') d = 0 := by
      have h0 : δ (-q') (-q'') z' = 0 := hdz
      rw [← hd, δ_ofHom_comp] at h0
      ext p r h
      have h1 := congrArg (fun c : Cochain _ _ (-q'') => c.v p r h) h0
      simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.zero_v] at h1
      rw [Cochain.zero_v]
      exact (cancel_epi ((cokernel.π φ).f p)).1 (h1.trans comp_zero.symm)
    obtain ⟨α, hα⟩ := CochainComplex.IsKInjective.eq_δ_of_cocycle
      (L := reindexUp A V) (Cocycle.mk d (-q'') (by omega) hδ)
      ((CochainComplex.quasiIso_iff_acyclic_cokernel φ).1 inferInstance) (-q) (by omega)
    refine ⟨(Cochain.ofHom (cokernel.π φ)).comp α (zero_add _), ?_, ?_⟩
    · show (Cochain.ofHom φ).comp ((Cochain.ofHom (cokernel.π φ)).comp α (zero_add (-q)))
        (zero_add (-q)) = 0
      ext p r h
      simp [← HomologicalComplex.comp_f_assoc]
    · show δ (-q) (-q') ((Cochain.ofHom (cokernel.π φ)).comp α (zero_add (-q))) = z'
      rw [δ_ofHom_comp, hα]
      exact hd

end InfinityCat
