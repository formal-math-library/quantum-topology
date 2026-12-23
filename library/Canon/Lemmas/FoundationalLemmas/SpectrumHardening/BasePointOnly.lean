import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.Sum
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.ZModTwo
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents

/-!
# Bijections at the base point do not suffice

A point and a circle side by side map to the loops of the first level of the Eilenberg–MacLane
spectrum of `ℤ/2`, each to one component, bijectively on path components and on all homotopy
groups at the point, although the fundamental group of the circle is not trivial while `π_2` of
that level is. So the maps of an Ω-spectrum of CW complexes have to be weak homotopy equivalences
at every base point.

## Main results

* `FoundationalLemmas.SpectrumHardening.exists_bijective_at_base_only`
* `FoundationalLemmas.SpectrumHardening.not_nonempty_homotopyGroup_inr_equiv`
-/

noncomputable section

open scoped unitInterval Topology Topology.Homotopy
open Topology

namespace FoundationalLemmas.SpectrumHardening

open EilenbergMacLaneSpectrum OmegaExamples

/-- A point and a circle, side by side. -/
abbrev PointAndCircle : Type :=
  PUnit.{1} ⊕ UnitAddCircle

/-- The point. -/
abbrev PointAndCircle.point : PointAndCircle :=
  Sum.inl PUnit.unit

/-- The zeroth homotopy data of a cube with values in a discrete space: it is constant. -/
theorem subsingleton_homotopyGroup_of_discrete {D : Type} [TopologicalSpace D]
    [DiscreteTopology D] (m : ℕ) [Nonempty (Fin m)] (d : D) : Subsingleton (π_ m D d) :=
  ⟨fun a b => by
    induction a using Quotient.inductionOn with | _ γ => ?_
    induction b using Quotient.inductionOn with | _ δ => ?_
    refine congrArg _ (GenLoop.ext _ _ fun z => ?_)
    have h : (fun _ => (0 : I)) ∈ Cube.boundary (Fin m) := ⟨Classical.arbitrary _, Or.inl rfl⟩
    have key : ∀ ε : Ω^ (Fin m) D d, ε z = d := fun ε =>
      (PreconnectedSpace.constant inferInstance ε.1.continuous (x := z) (y := fun _ => 0)).trans
        (ε.2 _ h)
    rw [key γ, key δ]⟩

/-- The homotopy groups of the point and the circle at the point are trivial. -/
theorem subsingleton_homotopyGroup_point (m : ℕ) [Nonempty (Fin m)] :
    Subsingleton (π_ m PointAndCircle PointAndCircle.point) := by
  let side : C(PointAndCircle, Bool) := ⟨Sum.elim (fun _ => false) fun _ => true,
    continuous_const.sumElim continuous_const⟩
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | _ γ => ?_
  induction b using Quotient.inductionOn with | _ δ => ?_
  refine congrArg _ (GenLoop.ext _ _ fun z => ?_)
  have h : (fun _ => (0 : I)) ∈ Cube.boundary (Fin m) := ⟨Classical.arbitrary _, Or.inl rfl⟩
  have key : ∀ ε : Ω^ (Fin m) PointAndCircle PointAndCircle.point,
      ε z = PointAndCircle.point := fun ε => by
    have hs : side (ε z) = false := by
      refine (PreconnectedSpace.constant inferInstance (side.comp ε.1).continuous
        (x := z) (y := fun _ => 0)).trans ?_
      show side (ε.1 fun _ => 0) = false
      rw [ε.2 _ h]
      rfl
    rcases he : ε z with p | c
    · rfl
    · rw [he] at hs
      exact Bool.noConfusion hs
  rw [key γ, key δ]

/-- `π_1` at a point of the circle and `π_2` of the first Eilenberg–MacLane level do not
correspond. -/
theorem not_nonempty_homotopyGroup_inr_equiv :
    ¬Nonempty (π_ 1 PointAndCircle (Sum.inr 0) ≃
      π_ 2 ((spectrumOf (ZMod 2)).space 1) ((spectrumOf (ZMod 2)).base 1)) := by
  rintro ⟨e⟩
  have : DiscreteTopology ((spectrumOf (ZMod 2)).space 0) := discreteTopology_zero _
  have := subsingleton_homotopyGroup_of_discrete 1 ((spectrumOf (ZMod 2)).base 0)
  obtain ⟨f⟩ := nonempty_stageEquiv (spectrumOf (ZMod 2))
    (EilenbergMacLaneSpectrum.isWeakHomotopyEquiv_toLoops _ 0) 1
  have h : Subsingleton (π_ 1 PointAndCircle (Sum.inr 0)) := (e.trans f).subsingleton
  let r : C(PointAndCircle, UnitAddCircle) :=
    ⟨Sum.elim (fun _ => 0) id, continuous_const.sumElim continuous_id⟩
  have h' : Subsingleton (π_ 1 UnitAddCircle 0) := by
    refine Function.Surjective.subsingleton (f := r.onHomotopyGroup (Fin 1) (Sum.inr 0)) ?_
    intro c
    induction c using Quotient.inductionOn with | _ γ => ?_
    exact ⟨Quotient.mk' ⟨(⟨Sum.inr, continuous_inr⟩ : C(UnitAddCircle, PointAndCircle)).comp γ.1,
      fun t ht => congrArg Sum.inr (γ.2 t ht)⟩, congrArg _ (GenLoop.ext _ _ fun _ => rfl)⟩
  have h'' : Subsingleton (Multiplicative ℤ) :=
    ((AddCircle.fundamentalGroupEquiv (p := (1 : ℝ)) (0 : UnitAddCircle)).toEquiv.symm.trans
      HomotopyGroup.pi1EquivFundamentalGroup.symm).subsingleton
  exact absurd (@Subsingleton.elim _ h'' (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0))
    (by decide)

/-- A map of the point and the circle to the loops of the first Eilenberg–MacLane level that is
bijective on path components and on all homotopy groups at the point, which it sends to the
constant loop. -/
theorem exists_bijective_at_base_only :
    ∃ f : C(PointAndCircle, Ω ((spectrumOf (ZMod 2)).space 1) ((spectrumOf (ZMod 2)).base 1)),
      f PointAndCircle.point = Path.refl _ ∧ Function.Bijective f.onPathComponents ∧
        ∀ m, Function.Bijective (f.onHomotopyGroup (Fin m) PointAndCircle.point) := by
  obtain ⟨e⟩ := nonempty_equiv_zero (ZMod 2)
  have : DiscreteTopology ((spectrumOf (ZMod 2)).space 0) := discreteTopology_zero _
  obtain ⟨a, ha⟩ : ∃ a, a ≠ (spectrumOf (ZMod 2)).base 0 :=
    haveI : Nontrivial ((spectrumOf (ZMod 2)).space 0) := e.symm.nontrivial
    exists_ne _
  have htwo : ∀ c, c = (spectrumOf (ZMod 2)).base 0 ∨ c = a := fun c => by
    have : ∀ u v w : ZMod 2, v ≠ w → u = w ∨ u = v := by decide
    simpa using this (e.symm c) (e.symm a) (e.symm ((spectrumOf (ZMod 2)).base 0))
      (e.symm.injective.ne ha)
  let g : C(PointAndCircle, (spectrumOf (ZMod 2)).space 0) :=
    ⟨Sum.elim (fun _ => (spectrumOf (ZMod 2)).base 0) fun _ => a,
      continuous_const.sumElim continuous_const⟩
  have hw := EilenbergMacLaneSpectrum.isWeakHomotopyEquiv_toLoops (ZMod 2) 0
  have hpath : Function.Bijective ((toLoops (spectrumOf (ZMod 2)) 0).comp g).onPathComponents := by
    have hg : Function.Bijective g.onPathComponents := by
      refine ⟨fun p q => ?_, fun q => ?_⟩
      · induction p using ZerothHomotopy.rec with | mk p => ?_
        induction q using ZerothHomotopy.rec with | mk q => ?_
        intro h
        have h' : g p = g q := Joined.eq_in_totallyDisconnectedSpace (Quotient.exact h)
        rcases p with p | p <;> rcases q with q | q
        · rfl
        · exact absurd h'.symm ha
        · exact absurd h' ha
        · exact Quotient.sound ((PathConnectedSpace.joined p q).map continuous_inr)
      · induction q using ZerothHomotopy.rec with | mk c => ?_
        rcases htwo c with rfl | rfl
        exacts [⟨ZerothHomotopy.mk PointAndCircle.point, rfl⟩,
          ⟨ZerothHomotopy.mk (Sum.inr 0), rfl⟩]
    convert hw.1.comp hg using 1
    funext p
    induction p using ZerothHomotopy.rec with | mk p => rfl
  refine ⟨(toLoops _ 0).comp g, toLoops_base _ 0, hpath, fun m => ?_⟩
  rcases m with _ | m
  · let F := (toLoops _ 0).comp g
    have hnat : F.onHomotopyGroup (Fin 0) PointAndCircle.point =
        HomotopyGroup.pi0EquivZerothHomotopy.symm ∘ F.onPathComponents ∘
          HomotopyGroup.pi0EquivZerothHomotopy := funext fun p => by
      rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
      induction p using Quotient.inductionOn with | _ γ => rfl
    rw [hnat]
    exact (Equiv.bijective _).comp (hpath.comp (Equiv.bijective _))
  · have := subsingleton_homotopyGroup_point (m + 1)
    have := subsingleton_homotopyGroup_of_discrete (m + 1) ((spectrumOf (ZMod 2)).base 0)
    have : Subsingleton (π_ (m + 1) (Ω ((spectrumOf (ZMod 2)).space 1)
        ((spectrumOf (ZMod 2)).base 1)) ((toLoops _ 0).comp g PointAndCircle.point)) :=
      (hw.2 (m + 1) ((spectrumOf (ZMod 2)).base 0)).2.subsingleton
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun q => ⟨default, Subsingleton.elim _ q⟩⟩

end FoundationalLemmas.SpectrumHardening
