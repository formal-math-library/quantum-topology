import Canon.Lemmas.CobordismProgram.LoopLevelEquivalence
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.CobordismProgram.SpectrumRealisation.Adjunction
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.SingularWeakEquivalence
import Canon.Lemmas.Topology.WeakHomotopyEquivHomeomorph

/-!
# The loop maps of a realised Ω-spectrum of simplicial sets

In the realisation of a spectrum of Kan complexes whose adjoint structure maps are weak
equivalences a point of a space goes to the loop that its structure map describes, and this is a
weak homotopy equivalence to the loop space of the next space.

## Main definitions

* `FoundationalLemmas.OmegaExamples.toLoops E n`: the map `E_n → Ω E_{n+1}` of a spectrum of spaces.

## Main results

* `FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_toLoops`: for the realisation of an
  Ω-spectrum of Kan complexes the maps to the loops are weak homotopy equivalences.
-/

noncomputable section

open CategoryTheory Simplicial Opposite CobordismProgram HigherCat
open scoped unitInterval Topology Topology.Homotopy

namespace FoundationalLemmas.OmegaExamples

variable {Y : Type} [TopologicalSpace Y] {y : Y}

/-- The space of one-dimensional generalised loops is the loop space. -/
def genLoopHomeo : Ω^ (Fin 1) Y y ≃ₜ Ω Y y where
  toEquiv := genLoopEquivOfUnique (Fin 1)
  continuous_toFun := continuous_induced_rng.2
    ((ContinuousMap.continuous_precomp (⟨fun t _ => t, by fun_prop⟩ : C(I, Fin 1 → I))).comp
      continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk
    ((ContinuousMap.continuous_precomp
      (⟨fun c => c default, by fun_prop⟩ : C(Fin 1 → I, I))).comp continuous_induced_dom) _

/-- The map from a space of a spectrum to the loops in the next one, adjoint to the structure
map. -/
def toLoops (E : SequentialSpectrum.{0}) (n : ℕ) :
    C(E.space n, Ω (E.space (n + 1)) (E.base (n + 1))) where
  toFun x :=
    { toFun := fun t => E.structMap n (t, x)
      continuous_toFun := (E.structMap n).continuous.comp (continuous_id.prodMk continuous_const)
      source' := E.structMap_zero n x
      target' := E.structMap_one n x }
  continuous_toFun := continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _
    ((E.structMap n).continuous.comp (continuous_snd.prodMk continuous_fst)))

/-- The base point goes to the constant loop. -/
theorem toLoops_base (E : SequentialSpectrum.{0}) (n : ℕ) :
    toLoops E n (E.base n) = Path.refl (E.base (n + 1)) :=
  Path.ext (funext fun t => E.structMap_base n t)

/-- If the adjoint structure map of the singular complex of a spectrum of spaces is a weak
equivalence, the map to the loops is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_toLoops_of_singular (E : SequentialSpectrum.{0}) (n : ℕ)
    (h : IsWeakEquivalence ((singularSpectrum.obj E).adjointStructureMap n)) :
    (toLoops E n).IsWeakHomotopyEquiv := by
  have hsusp : IsWeakEquivalence (TopCat.toSSet.map (loopStageSucc (spectrumShift E n) 0)) := by
    have := stabilisationBridge.isIso_stageHom E 0 n
    have := stabilisationBridge.isIso_stageHom E 1 n
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_of_isIso (stabilisationBridge.stageHom E 1 n).1) ?_
    rw [← stabilisationBridge.stageHom_step E 0 n]
    exact (isWeakEquivalence_of_isIso (stabilisationBridge.stageHom E 0 n).1).comp h
  let e : E.space n ≃ₜ loopStage (spectrumShift E n) 0 :=
    { toFun := fun x => ⟨⟨fun _ => x, continuous_const⟩, fun v ⟨i, _⟩ => i.elim0⟩
      invFun := fun γ => γ.1 Fin.elim0
      left_inv := fun _ => rfl
      right_inv := fun γ => GenLoop.ext _ _ fun v =>
        congrArg (DFunLike.coe γ.1) (Subsingleton.elim Fin.elim0 v)
      continuous_toFun := Continuous.subtype_mk ContinuousMap.continuous_const' _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  let g : loopStage (spectrumShift E n) 1 ≃ₜ Ω (E.space (n + 1)) (E.base (n + 1)) := genLoopHomeo
  have hcomp : toLoops E n =
      (g : C(_, _)).comp ((loopStageSucc (spectrumShift E n) 0).hom.comp (e : C(_, _))) :=
    ContinuousMap.ext fun _ => Path.ext (funext fun _ => rfl)
  rw [hcomp]
  exact DeltaGeneratedQuillen.isPiBijective_comp
    (DeltaGeneratedQuillen.isPiBijective_comp (Homeomorph.isWeakHomotopyEquiv e)
      (isWeakHomotopyEquiv_of_singular _ hsusp))
    (Homeomorph.isWeakHomotopyEquiv g)

variable (X : SSet.Spectrum.{0})

/-- The realisation of a spectrum of Kan complexes with weak equivalences as adjoint structure
maps has weak homotopy equivalences to the loops. -/
theorem isWeakHomotopyEquiv_toLoops (hK : ∀ m, SSet.KanComplex (X.X m))
    (hX : ∀ m, IsWeakEquivalence (X.adjointStructureMap m)) (n : ℕ) :
    (toLoops (spectrumRealisation.obj X) n).IsWeakHomotopyEquiv := by
  refine isWeakHomotopyEquiv_toLoops_of_singular _ n ?_
  let Z := singularSpectrum.obj (spectrumRealisation.obj X)
  let f : X ⟶ Z := realisationUnit.app X
  have : ∀ m, SSet.KanComplex (Z.X m) := fun m => TopCat.kanComplex_toSSet_obj _
  have hf : ∀ m, IsWeakEquivalence (f.app m) := fun m =>
    Realization.isWeakEquivalence_unit_of_kanComplex (X.X m)
  refine IsWeakEquivalence.of_comp_left (hf n) ?_
  rw [SimplicialStabilisation.adjointStructureMap_naturality f n]
  exact (hX n).comp (LoopLevel.isWeakEquivalence_map _ (f.base (n + 1)) (hf (n + 1)))

end FoundationalLemmas.OmegaExamples
