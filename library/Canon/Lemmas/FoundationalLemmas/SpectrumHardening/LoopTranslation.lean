import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.OmegaStages
import Canon.Lemmas.Topology.LoopSpaceComponents
import Canon.Topology.OmegaSpectrum.CW
import Mathlib.Topology.Homotopy.HSpaces

/-!
# Translations of a loop space

Following every loop by a given loop is a homotopy equivalence of the loop space with itself, so
that the homotopy groups of a loop space are the same at every base point. In an Ω-spectrum of CW
complexes it follows that `π_m` of `K_n` at any point corresponds to `π_{m+1}` of `K_{n+1}` at its
base point: here the maps must be weak homotopy equivalences at all base points.

## Main results

* `FoundationalLemmas.SpectrumHardening.nonempty_homotopyGroup_loopSpace_equiv`
* `FoundationalLemmas.SpectrumHardening.nonempty_homotopyGroup_equiv_of_point`
-/

noncomputable section

open scoped unitInterval Topology Topology.Homotopy ContinuousMap
open Topology

namespace FoundationalLemmas.SpectrumHardening

variable {X : Type} [TopologicalSpace X] {x : X}

/-- The map that follows every loop by the loop `ω`. -/
def appendLoop (ω : Path x x) : C(Path x x, Path x x) :=
  ⟨fun p => p.trans ω, Path.continuous_trans.comp (continuous_id.prodMk continuous_const)⟩

/-- Following by two loops whose composite is null homotopic is homotopic to the identity. -/
theorem appendLoop_comp_homotopic_id (ω ω' : Path x x)
    (h : (ω.trans ω').Homotopic (Path.refl x)) :
    ((appendLoop ω').comp (appendLoop ω)).Homotopic (ContinuousMap.id _) := by
  obtain ⟨Γ⟩ := (Path.joined_iff_homotopic _ _).2 h
  let φ : C(I, I) := ⟨fun s => ⟨Path.Homotopy.transAssocReparamAux s,
    Path.Homotopy.transAssocReparamAux_mem_I s⟩, by fun_prop⟩
  let mix : C(I × I, I) := ⟨fun q => ⟨(1 - (q.1 : ℝ)) * φ q.2 + q.1 * q.2,
    convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 (φ q.2).2 q.2.2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)⟩,
    by fun_prop⟩
  have hm : ∀ t : I, mix (t, 0) = 0 ∧ mix (t, 1) = 1 := fun t =>
    ⟨Subtype.ext (by simp [mix, φ, Path.Homotopy.transAssocReparamAux_zero]),
      Subtype.ext (by simp [mix, φ, Path.Homotopy.transAssocReparamAux_one])⟩
  let R : I × Path x x → Path x x := fun q =>
    (q.2.trans (ω.trans ω')).reparam (fun s => mix (q.1, s))
      (mix.continuous.comp (continuous_const.prodMk continuous_id)) (hm q.1).1 (hm q.1).2
  have hR : Continuous R := by
    refine Path.continuous_uncurry_iff.1 ?_
    exact continuous_eval.comp (((Path.continuous_trans.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_const))).prodMk
      (mix.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have first : ((appendLoop ω').comp (appendLoop ω)).Homotopic (appendLoop (ω.trans ω')) :=
    ⟨{ toFun := R
       continuous_toFun := hR
       map_zero_left := fun p => by
         refine Eq.trans ?_ (Path.Homotopy.trans_assoc_reparam p ω ω').symm
         exact Path.ext (funext fun s => congrArg (p.trans (ω.trans ω')) (Subtype.ext
           (show (1 - ((0 : I) : ℝ)) * (φ s : ℝ) + ((0 : I) : ℝ) * s = φ s by simp)))
       map_one_left := fun p =>
         Path.ext (funext fun s => congrArg (p.trans (ω.trans ω')) (Subtype.ext
           (show (1 - ((1 : I) : ℝ)) * (φ s : ℝ) + ((1 : I) : ℝ) * s = s by simp))) }⟩
  have second : (appendLoop (ω.trans ω')).Homotopic (appendLoop (Path.refl x)) :=
    ⟨{ toFun := fun q => q.2.trans (Γ q.1)
       continuous_toFun :=
         Path.continuous_trans.comp (continuous_snd.prodMk (Γ.continuous.comp continuous_fst))
       map_zero_left := fun p => by simp [appendLoop]
       map_one_left := fun p => by simp [appendLoop] }⟩
  have third : (appendLoop (Path.refl x)).Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun q => Path.delayReflRight q.1 q.2
       continuous_toFun := Path.continuous_delayReflRight
       map_zero_left := fun p => Path.delayReflRight_zero p
       map_one_left := fun p => Path.delayReflRight_one p }⟩
  exact first.trans (second.trans third)

/-- The homotopy groups of a loop space are the same at every loop. -/
theorem nonempty_homotopyGroup_loopSpace_equiv (ω : Path x x) (m : ℕ) :
    Nonempty (π_ m (Path x x) ω ≃ π_ m (Path x x) (Path.refl x)) := by
  have hw := Export.isWeakHomotopyEquiv_of_homotopic (appendLoop ω.symm) (appendLoop ω)
    (appendLoop_comp_homotopic_id ω.symm ω (Path.Homotopic.symm_trans ω))
    (appendLoop_comp_homotopic_id ω ω.symm (Path.Homotopic.trans_symm ω))
  obtain ⟨γ⟩ : Joined (appendLoop ω.symm ω) (Path.refl x) :=
    (Path.joined_iff_homotopic _ _).2 (Path.Homotopic.trans_symm ω)
  exact ⟨(Equiv.ofBijective _ (hw.2 m ω)).trans
    (DeltaGeneratedQuillen.transportEquiv γ.symm m)⟩

/-- In an Ω-spectrum of CW complexes `π_m` of `K_n` at any point corresponds to `π_{m+1}` of
`K_{n+1}` at its base point. -/
theorem nonempty_homotopyGroup_equiv_of_point (X : CWOmegaSpectrum.{0}) (n : ℕ+) (m : ℕ)
    (a : X.space n) :
    Nonempty (π_ m (X.space n) a ≃ π_ (m + 1) (X.space (n + 1)) (X.base (n + 1))) := by
  obtain ⟨e⟩ := nonempty_homotopyGroup_loopSpace_equiv (X.map n a) m
  exact ⟨((Equiv.ofBijective _ ((X.isWeakHomotopyEquiv_map n).2 m a)).trans e).trans
    (EilenbergMacLaneSpectrum.cubesOfLoops _ m)⟩

end FoundationalLemmas.SpectrumHardening
