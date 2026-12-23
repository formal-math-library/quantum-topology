import Canon.Other.Proofs.Lemmas.Algebra.Homology.FreeComplexDual
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Elementwise complexes as chain complexes

Some proofs calculate with chain complexes of abelian groups that are given by their elements.  They
are chain complexes in the category of abelian groups, and the elementwise isomorphisms on homology
are the quasi-isomorphisms.

## Main results

* `Published3.Links.ElementComplexes.chainComplex`: the chain complex of an elementwise complex.
* `Published3.Links.ElementComplexes.quasiIso_map_iff`: elementwise isomorphisms on homology.
* `Published3.Links.ElementComplexes.exists_chainComplex_eq`: every chain complex is one of these.
-/

open CategoryTheory HomologicalComplex

namespace Published3.Links.ElementComplexes

open Canon (ElementComplex)

/-- The chain complex of an elementwise complex. -/
def chainComplex (C : ElementComplex) : ChainComplex (ModuleCat.{0} ℤ) ℕ where
  X i := ModuleCat.of ℤ (C.X i)
  d i j := ModuleCat.ofHom (C.d i j).toIntLinearMap
  shape i j h := by rw [C.shape i j h]; rfl
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => C.d_d i j k x)

/-- The chain map of a map of elementwise complexes. -/
def map {S C : ElementComplex} (Φ : ElementComplex.Hom S C) : chainComplex S ⟶ chainComplex C where
  f i := ModuleCat.ofHom (Φ.f i).toIntLinearMap
  comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => (Φ.comm i j x).symm)

/-- A cycle of an elementwise complex in the sense of the neighbouring differential. -/
theorem isCycle_of_next {C : ElementComplex} {i : ℕ} {x : C.X i}
    (h : C.d i ((ComplexShape.down ℕ).next i) x = 0) : C.IsCycle x := fun j => by
  by_cases hj : j + 1 = i
  · rwa [(ComplexShape.down ℕ).next_eq' hj] at h
  · rw [C.shape i j hj, AddMonoidHom.zero_apply]

/-- **Isomorphisms on homology** of elementwise complexes are the quasi-isomorphisms. -/
theorem quasiIso_map_iff {S C : ElementComplex} {Φ : ElementComplex.Hom S C} :
    QuasiIso (map Φ) ↔ Φ.IsHomologyIso := by
  have key : ∀ i, QuasiIsoAt (map Φ) i ↔
      (∀ z : C.X i, C.IsCycle z → ∃ s, S.IsCycle s ∧ C.IsBoundary (z - Φ.f i s)) ∧
        ∀ s : S.X i, S.IsCycle s → C.IsBoundary (Φ.f i s) → S.IsBoundary s := fun i => by
    let k := (ComplexShape.down ℕ).next i
    let φ := (shortComplexFunctor' (ModuleCat.{0} ℤ) _ (i + 1) i k).map (map Φ)
    let ψ : ShortComplex.LeftHomologyMapData φ (ShortComplex.moduleCatLeftHomologyData _)
      (ShortComplex.moduleCatLeftHomologyData _) := default
    have hφ : ∀ x, (ψ.φK x).1 = Φ.f i x.1 := fun x =>
      ConcreteCategory.congr_hom ψ.commi x
    have hπ : ∀ x, ψ.φH (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ψ.φK x) := fun x =>
      ConcreteCategory.congr_hom ψ.commπ x
    rw [quasiIsoAt_iff' _ (i + 1) i k (by simp) rfl, ψ.quasiIso_iff,
      ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun h => ⟨fun z hz => ?_, fun s hs ⟨b, hb⟩ => ?_⟩, fun h =>
      ⟨(injective_iff_map_eq_zero ψ.φH.hom).2 fun c hc => ?_, fun c => ?_⟩⟩
    · obtain ⟨c, hc⟩ := h.2 (Submodule.Quotient.mk ⟨z, hz k⟩)
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨b, hb⟩ := (Submodule.Quotient.eq _).1 (hc.symm.trans (hπ s))
      exact ⟨s.1, isCycle_of_next s.2, b, (congrArg Subtype.val hb).trans
        (congrArg (z - ·) (hφ s))⟩
    · have h0 : ψ.φH (Submodule.Quotient.mk ⟨s, hs k⟩) = ψ.φH 0 := by
        rw [hπ, map_zero]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨b, Subtype.ext (hb.trans (hφ ⟨s, hs k⟩).symm)⟩
      obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).1 (h.1 h0)
      exact ⟨t, congrArg Subtype.val ht⟩
    · obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 ((hπ s).symm.trans hc)
      obtain ⟨t, ht⟩ := h.2 s.1 (isCycle_of_next s.2) ⟨b, (congrArg Subtype.val hb).trans (hφ s)⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨t, Subtype.ext ht⟩
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨s, hs, b, hb⟩ := h.1 z.1 (isCycle_of_next z.2)
      refine ⟨Submodule.Quotient.mk ⟨s, hs _⟩, (hπ _).trans (Eq.symm ?_)⟩
      exact (Submodule.Quotient.eq _).2
        ⟨b, Subtype.ext (hb.trans (congrArg (z.1 - ·) (hφ ⟨s, hs _⟩).symm))⟩
  exact ⟨fun h => ⟨fun {i} z => ((key i).1 (h.1 i)).1 z, fun {i} s => ((key i).1 (h.1 i)).2 s⟩,
    fun h => ⟨fun i => (key i).2 ⟨fun z => h.surj z, fun s => h.inj s⟩⟩⟩

/-- An additive equivalence of modules over the integers is an isomorphism. -/
private def isoOfAddEquiv {A B : ModuleCat.{0} ℤ} (e : A ≃+ B) : A ≅ B :=
  LinearEquiv.toModuleIso { e with
    map_smul' := fun n x => (congrArg e (int_smul_eq_zsmul _ n x)).trans
      ((map_zsmul e n x).trans (int_smul_eq_zsmul _ n (e x)).symm) }

/-- Every chain complex of abelian groups is that of an elementwise complex. -/
theorem exists_chainComplex_eq (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    ∃ C : ElementComplex, Nonempty (chainComplex C ≅ K) :=
  ⟨{  X i := K.X i
      d i j := (K.d i j).hom.toAddMonoidHom
      shape i j h := by rw [K.shape i j h]; rfl
      d_d i j k x := ConcreteCategory.congr_hom (K.d_comp_d i j k) x },
    ⟨HomologicalComplex.Hom.isoOfComponents (fun i => isoOfAddEquiv (AddEquiv.refl (K.X i)))
      fun _ _ _ => rfl⟩⟩

end Published3.Links.ElementComplexes
