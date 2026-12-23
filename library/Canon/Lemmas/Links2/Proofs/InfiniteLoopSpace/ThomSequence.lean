/-
The sequences of loop spaces of Thom spaces in the proofs are the official sequences of spectra.
-/
import Canon.CobordismProgram.Theta.Proofs.StableThom
import Canon.Published2.InfiniteLoopStage.Sequence

/-!
# The sequences of loop spaces of Thom spaces

The sequence of the loop spaces of the Madsen-Tillmann spectrum in the proofs is the official
sequence of the loop spaces of that spectrum. The loop spaces of the Thom spaces of the normal
planes, given in the proofs by families of loops, form the official sequence of another spectrum,
whose spaces are these Thom spaces; the infinite loop spaces of both spectra are weakly
equivalent.

## Main definitions

* `Published2.Links.InfiniteLoopSpace.normalPlaneSpectrum θ`: the spectrum of the Thom spaces of
  the normal planes.

## Main results

* `Published2.Links.InfiniteLoopSpace.spectrumSeq_eq`: the sequence of the Madsen-Tillmann
  spectrum.
* `Published2.Links.InfiniteLoopSpace.sequenceIsoThomSeq`: the sequence of the normal planes.
* `Published2.Links.InfiniteLoopSpace.isWeakEquivalence_infiniteLoop_normalPlaneSpectrum`: the
  infinite loop spaces of both are weakly equivalent.
-/

open CategoryTheory Limits CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Stages
open scoped unitInterval Topology.Homotopy
open Canon (TopologicalSimplex)

noncomputable section

namespace Published2.Links.InfiniteLoopSpace

variable {T : Type} [TopologicalSpace T]

/-- The simplices of the singular set of a loop space are the continuous families of loops over the
topological simplices. -/
def singularLoopsEquiv (q : ℕ) (t₀ : T) (L : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (TopCat.of (Ω^ (Fin q) T t₀))).obj L ≃
      (((continuousClass T).loops q t₀).space).obj L where
  toFun x := ((continuousClass T).singularLoopsHom q id rfl fun f ↦ f.continuous).app L x
  invFun v :=
    have hv : Continuous fun p : TopologicalSimplex L.unop.len × (Fin q → I) ↦ v.1 p.1 p.2 := v.2.1
    ((TopCat.of (Ω^ (Fin q) T t₀)).toSSetObjEquiv L).symm
      ⟨fun s ↦ ⟨⟨v.1 s, hv.comp (Continuous.prodMk_right s)⟩, v.2.2 s⟩,
        Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ hv) _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The singular set of a loop space is the space of continuous families of loops. -/
def singularLoopsIso (q : ℕ) (t₀ : T) :
    TopCat.toSSet.obj (TopCat.of (Ω^ (Fin q) T t₀)) ≅ ((continuousClass T).loops q t₀).space :=
  NatIso.ofComponents (fun L ↦ (singularLoopsEquiv q t₀ L).toIso) fun _ ↦ rfl

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The sequence of the stages of the infinite loop space of the Madsen-Tillmann spectrum in the
proofs is the official sequence of the loop spaces of its suspension. -/
theorem spectrumSeq_eq :
    spectrumSeq θ = InfiniteLoopStage.sequence (spectrumShift (madsenTillmann θ) 1) :=
  rfl

/-- The spectrum of the Thom spaces of the normal planes in the spaces `ℝ^(q+1)`, with the
suspensions of these Thom spaces as structure maps. -/
def normalPlaneSpectrum : SequentialSpectrum.{0} where
  space q := ThomPlanes (euclideanPlaneMap θ (q + 1))
  base q := thomBase (euclideanPlaneMap θ (q + 1))
  structMap q := ⟨thomRaise θ (q + 1), continuous_thomRaise θ (q + 1)⟩
  structMap_zero q := thomRaise_of_end θ (q + 1) (.inl rfl)
  structMap_one q := thomRaise_of_end θ (q + 1) (.inr rfl)
  structMap_base q := thomRaise_base θ (q + 1)

/-- The sequence of the loops of the Thom spaces of the normal planes in the proofs is isomorphic to
the official sequence of the loop spaces of the spectrum of these Thom spaces. -/
def sequenceIsoThomSeq : InfiniteLoopStage.sequence (normalPlaneSpectrum θ) ≅ thomSeq θ :=
  let φ : InfiniteLoopStage.sequence (normalPlaneSpectrum θ) ⟶ thomSeq θ :=
    NatTrans.ofSequence (fun q ↦ (singularLoopsIso q (thomBase (euclideanPlaneMap θ (q + 1)))).hom)
      fun q ↦ by
        simp only [InfiniteLoopStage.sequence, loopSystem, thomSeq]
        rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
        rfl
  have (q : ℕ) : IsIso (φ.app q) :=
    (singularLoopsIso q (thomBase (euclideanPlaneMap θ (q + 1)))).isIso_hom
  have := NatIso.isIso_of_isIso_app φ
  asIso φ

/-- The map of the suspension of the Madsen-Tillmann spectrum to the spectrum of the Thom spaces
of the normal planes. -/
def toNormalPlaneSpectrum : spectrumShift (madsenTillmann θ) 1 ⟶ normalPlaneSpectrum θ where
  app q := stageThomShift θ q
  app_base := stageThomShift_base θ
  app_structMap q t x := by
    show stageThom θ (q + 1 + 1) (thomCast θ (Nat.add_comm 1 (q + 1))
        (MadsenTillmann.structFun θ (t, x))) =
      thomRaise θ (q + 1) (t, stageThom θ (q + 1) (thomCast θ _ x))
    rw [← stageThom_structFun]
    exact congrArg _ (structFun_thomCast θ (Nat.add_comm 1 q) _ _ _).symm

/-- The map of sequences from the Madsen-Tillmann spectrum to the Thom spaces of the normal planes
in the proofs is the map of the official sequences that the map of spectra gives. -/
theorem loopSystemMap_toNormalPlaneSpectrum :
    loopSystemMap (toNormalPlaneSpectrum θ) ≫ (sequenceIsoThomSeq θ).hom = stageToThom θ :=
  NatTrans.ext (funext fun _ ↦ rfl)

/-- The infinite loop space of the suspension of the Madsen-Tillmann spectrum is weakly equivalent
to that of the spectrum of the Thom spaces of the normal planes. -/
theorem isWeakEquivalence_infiniteLoop_normalPlaneSpectrum :
    HigherCat.IsWeakEquivalence (infiniteLoop.map (toNormalPlaneSpectrum θ)) := by
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (colimMap (sequenceIsoThomSeq θ).hom)) ?_
  have h : infiniteLoop.map (toNormalPlaneSpectrum θ) ≫ colimMap (sequenceIsoThomSeq θ).hom =
      colimMap (stageToThom θ) := by
    rw [← loopSystemMap_toNormalPlaneSpectrum]
    exact (colim.map_comp _ _).symm
  exact h ▸ isWeakEquivalence_colimMap_stageToThom θ

end Published2.Links.InfiniteLoopSpace
