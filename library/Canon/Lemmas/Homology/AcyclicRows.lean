/-
Cohomology through a resolution by acyclic complexes.
-/
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence

/-!
# Cohomology through a resolution by acyclic complexes

Let `E` be a complex of cochain complexes, exact in positive degrees, each term of which has no
cohomology in positive degree. Then the cohomology of the cycles in degree zero, of which `E` is a
resolution, is that of the complex `j ↦ H⁰(E j)`. This replaces the spectral sequence of the
bicomplex.

## Main results

* `CochainComplex.nonempty_iso_homology_cycles`
-/

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {V : Type u} [Category.{v} V] [Abelian V] {E : CochainComplex (CochainComplex V ℕ) ℕ}

/-- The complex of zeroth cohomologies. -/
noncomputable abbrev rowsH₀ (E : CochainComplex (CochainComplex V ℕ) ℕ) : CochainComplex V ℕ :=
  ((HomologicalComplex.homologyFunctor V (ComplexShape.up ℕ) 0).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj E

variable (E) in
private lemma iCycles_comp_toCycles (j : ℕ) : E.iCycles j ≫ E.toCycles j (j + 1) = 0 := by
  rw [← cancel_mono (E.iCycles (j + 1)), Category.assoc, HomologicalComplex.toCycles_i,
    HomologicalComplex.iCycles_d, zero_comp]

private lemma shortExact_step (hex : ∀ j, E.ExactAt (j + 1)) (j : ℕ) :
    (ShortComplex.mk (E.iCycles j) (E.toCycles j (j + 1))
      (iCycles_comp_toCycles E j)).ShortExact where
  mono_f := inferInstanceAs (Mono (E.iCycles j))
  exact := by
    let S := ShortComplex.mk (E.iCycles j) (E.d j (j + 1)) (E.iCycles_d j (j + 1))
    have hS : S.Exact := S.exact_of_f_is_kernel
      (E.cyclesIsKernel j (j + 1) (CochainComplex.next ℕ j))
    let φ : ShortComplex.mk (E.iCycles j) (E.toCycles j (j + 1)) (iCycles_comp_toCycles E j) ⟶ S :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := E.iCycles (j + 1)
        comm₁₂ := by simp [S]
        comm₂₃ := by simp [S] }
    have : Mono φ.τ₃ := inferInstanceAs (Mono (E.iCycles (j + 1)))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hS
  epi_g := by
    have h : E.homologyπ (j + 1) = 0 :=
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hex j)).eq_of_tgt _ _
    have hS : (ShortComplex.mk (E.toCycles j (j + 1)) (E.homologyπ (j + 1)) (by simp)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _
        (E.homologyIsCokernel j (j + 1) (CochainComplex.prev_nat_succ j))
    exact hS.epi_f h

variable (hex : ∀ j, E.ExactAt (j + 1)) (hacyc : ∀ j i, IsZero ((E.X j).homology (i + 1)))

include hex hacyc in
/-- Shifting the degree along the syzygies. -/
private lemma nonempty_iso_shift (i j : ℕ) :
    Nonempty ((E.cycles (j + i)).homology 1 ≅ (E.cycles j).homology (i + 1)) := by
  induction i generalizing j with
  | zero => exact ⟨Iso.refl _⟩
  | succ i ih =>
    obtain ⟨e⟩ := ih (j + 1)
    exact ⟨eqToIso (by rw [Nat.add_right_comm, Nat.add_assoc j i 1]) ≪≫ e ≪≫
      (shortExact_step hex j).δIso (i + 1) (i + 1 + 1) rfl (hacyc j i) (hacyc j (i + 1))⟩

variable (E) in
private lemma homologyMap_iCycles_d (j : ℕ) :
    HomologicalComplex.homologyMap (E.iCycles j) 0 ≫ (rowsH₀ E).d j (j + 1) = 0 := by
  change _ ≫ HomologicalComplex.homologyMap (E.d j (j + 1)) 0 = 0
  rw [← HomologicalComplex.homologyMap_comp, E.iCycles_d, HomologicalComplex.homologyMap_zero]

include hex in
/-- The zeroth cohomology of the cycles is the kernel of the complex of zeroth cohomologies. -/
private lemma exact_homologyMap_iCycles (j : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (E.iCycles j) 0) ((rowsH₀ E).d j (j + 1))
      (homologyMap_iCycles_d E j)).Exact := by
  let S := ShortComplex.mk (HomologicalComplex.homologyMap (E.iCycles j) 0)
    (HomologicalComplex.homologyMap (E.toCycles j (j + 1)) 0) (by
      rw [← HomologicalComplex.homologyMap_comp, iCycles_comp_toCycles,
        HomologicalComplex.homologyMap_zero])
  have hS : S.Exact := (shortExact_step hex j).homology_exact₂ 0
  have hd : (rowsH₀ E).d j (j + 1) = HomologicalComplex.homologyMap (E.toCycles j (j + 1)) 0 ≫
      HomologicalComplex.homologyMap (E.iCycles (j + 1)) 0 := by
    rw [← HomologicalComplex.homologyMap_comp, HomologicalComplex.toCycles_i]
    rfl
  have := HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (E.iCycles (j + 1)) 0
    (fun i hi => by simp at hi)
  let φ : S ⟶ ShortComplex.mk (HomologicalComplex.homologyMap (E.iCycles j) 0)
      ((rowsH₀ E).d j (j + 1)) (homologyMap_iCycles_d E j) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := HomologicalComplex.homologyMap (E.iCycles (j + 1)) 0
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans hd }
  have : Mono φ.τ₃ := this
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 hS

include hex hacyc in
/-- **Cohomology through a resolution by acyclic complexes.** If `E` is exact in positive degrees
and its terms have no cohomology in positive degree, its cycles in degree zero have the cohomology
of the complex of zeroth cohomologies. -/
theorem nonempty_iso_homology_cycles (i : ℕ) :
    Nonempty ((E.cycles 0).homology i ≅ (rowsH₀ E).homology i) := by
  have hmono : ∀ j, Mono (HomologicalComplex.homologyMap (E.iCycles j) 0) := fun j =>
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (E.iCycles j) 0
      (fun i hi => by simp at hi)
  have hker := fun j => (exact_homologyMap_iCycles hex j).fIsKernel
  cases i with
  | zero =>
    have hd : (rowsH₀ E).d 0 0 = 0 := (rowsH₀ E).shape _ _ (by simp)
    exact ⟨(hker 0).conePointUniqueUpToIso
      ((rowsH₀ E).cyclesIsKernel 0 (0 + 1) (CochainComplex.next ℕ 0)) ≪≫
      asIso ((rowsH₀ E).homologyπ 0)⟩
  | succ i =>
    obtain ⟨e⟩ := nonempty_iso_shift hex hacyc i 0
    rw [Nat.zero_add] at e
    let S := (rowsH₀ E).sc' i (i + 1) (i + 1 + 1)
    have hf' : (hker (i + 1)).lift (KernelFork.ofι S.f S.zero) =
        HomologicalComplex.homologyMap (E.toCycles i (i + 1)) 0 := by
      refine Fork.IsLimit.hom_ext (hker (i + 1)) ?_
      refine (Fork.IsLimit.lift_ι' (hker (i + 1)) _ _).trans (Eq.symm ?_)
      change HomologicalComplex.homologyMap (E.toCycles i (i + 1)) 0 ≫
        HomologicalComplex.homologyMap (E.iCycles (i + 1)) 0 = _
      rw [← HomologicalComplex.homologyMap_comp, HomologicalComplex.toCycles_i]
      rfl
    have hse := shortExact_step hex i
    have hepi : Epi (hse.δ 0 1 rfl) := hse.epi_δ 0 1 rfl (hacyc i 0)
    let h : S.LeftHomologyData :=
      { K := (E.cycles (i + 1)).homology 0
        H := (E.cycles i).homology 1
        i := HomologicalComplex.homologyMap (E.iCycles (i + 1)) 0
        π := hse.δ 0 1 rfl
        wi := homologyMap_iCycles_d E (i + 1)
        hi := hker (i + 1)
        wπ := hf' ▸ hse.comp_δ 0 1 rfl
        hπ := CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
          ⟨(hse.homology_exact₃ 0 1 rfl).gIsCokernel.desc (CokernelCofork.ofπ k ((congrArg (· ≫ k) hf').symm.trans hk)),
            (hse.homology_exact₃ 0 1 rfl).gIsCokernel.fac _ WalkingParallelPair.one⟩ }
    exact ⟨e.symm ≪≫ h.homologyIso.symm ≪≫
      (ShortComplex.homologyMapIso ((rowsH₀ E).isoSc' i (i + 1) (i + 1 + 1)
        (CochainComplex.prev_nat_succ i) (CochainComplex.next ℕ (i + 1)))).symm⟩

end CochainComplex
