/-
Colourings of a bordism and the matrix entries of the finite homotopy theories.
-/
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Other.Proofs.Lemmas.TQFT.Colouring.Basic
import Canon.Published2.FiniteHomotopyTheory.MatrixEntry

/-!
# Colourings of bordisms

`Canon.Colouring.count W a b` is the number of colourings of a bordism `W` by `n` colours with given
colours on the two ends.  Officially this is a matrix entry of the finite homotopy theory of a
target space, for the discrete target with `n` points.

## Main results

* `Published2.Links.FiniteHomotopyTheory.matrixEntry_eq_count`: the two numbers agree.
-/

open Topology

namespace Published2.Links.FiniteHomotopyTheory

variable {W X M : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace M]

/-- The space of maps from a compact space to a discrete one is discrete: a map is determined by the
compact sets on which it takes its finitely many values. -/
theorem discreteTopology_continuousMap [CompactSpace W] [DiscreteTopology X] :
    DiscreteTopology C(W, X) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun f => ?_
  have hf : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  have ho := hf.isOpen_biInter (f := fun x => {g : C(W, X) | Set.MapsTo g (f ⁻¹' {x}) {x}})
    fun x _ => ContinuousMap.isOpen_setOfPred_mapsTo
      ((isClosed_discrete {x}).preimage f.continuous).isCompact (isOpen_discrete {x})
  convert ho using 1
  refine Set.Subset.antisymm (by rintro _ rfl; simp [Set.MapsTo]) fun g hg => ?_
  exact ContinuousMap.ext fun w => Set.mem_iInter₂.1 hg (f w) ⟨w, rfl⟩ rfl

/-- Homotopic maps to a discrete space are equal. -/
theorem eq_of_homotopic [DiscreteTopology X] {f g : C(M, X)} (h : f.Homotopic g) : f = g := by
  obtain ⟨H⟩ := h
  refine ContinuousMap.ext fun x => ?_
  rw [← H.apply_zero, ← H.apply_one]
  exact PreconnectedSpace.constant (f := fun t : unitInterval => H (t, x)) inferInstance
    (by fun_prop)

/-- The homotopy cardinality of a finite discrete space is its number of points. -/
theorem homotopyCardinality_of_discrete [DiscreteTopology X] [Finite X] :
    homotopyCardinality X = Nat.card X := by
  have hw : ∀ x : X, homotopyWeight X x = 1 := fun x => finprod_eq_one_of_forall_eq_one fun i => by
    have : Subsingleton (π_ (i + 1) X x) := HomotopyGroup.subsingleton_of_totallyDisconnected x
    rw [Nat.card_eq_one_iff_unique.2 ⟨this, ⟨1⟩⟩, Nat.cast_one, one_zpow]
  have hb : Function.Bijective (ZerothHomotopy.mk (X := X)) :=
    ⟨ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace, Quotient.mk_surjective⟩
  have := Finite.of_surjective _ hb.2
  have := Fintype.ofFinite (ZerothHomotopy X)
  rw [homotopyCardinality, finsum_eq_sum_of_fintype, Nat.card_eq_of_bijective _ hb,
    Nat.card_eq_fintype_card]
  simp [hw]

/-- **The number of colourings of a bordism with given colours on both ends is the official matrix
entry of that bordism for the discrete space of colours**, for every bordism, every number of
colours and all colourings of the ends. -/
theorem matrixEntry_eq_count {d n : ℕ} {X Y : Canon.ClosedOrientedManifold d}
    (W : Canon.Bordism X Y) (a : LocallyConstant X.carrier (Fin n))
    (b : LocallyConstant Y.carrier (Fin n)) :
    Published2.FiniteHomotopyTheory.matrixEntry (Canon.FiniteGauge.inInclusion W)
      (Canon.FiniteGauge.outInclusion W) (a : C(X.carrier, Fin n)) (b : C(Y.carrier, Fin n)) =
        Canon.Colouring.count W a b := by
  have := discreteTopology_continuousMap (W := W.carrier) (X := Fin n)
  let e : {Φ : C(W.carrier, Fin n) //
      (Φ.comp (Canon.FiniteGauge.inInclusion W)).Homotopic (a : C(X.carrier, Fin n)) ∧
        Φ.comp (Canon.FiniteGauge.outInclusion W) = b} ≃ Canon.Colouring.Extension W a b :=
    { toFun := fun Φ => ⟨⟨Φ.1, (IsLocallyConstant.iff_continuous _).2 Φ.1.continuous⟩,
        LocallyConstant.ext fun x => DFunLike.congr_fun (eq_of_homotopic Φ.2.1) x,
        LocallyConstant.ext fun y => DFunLike.congr_fun Φ.2.2 y⟩
      invFun := fun ⟨c, hc⟩ => ⟨c, hc.1 ▸ ContinuousMap.Homotopic.refl _, hc.2 ▸ rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := Finite.of_equiv _ e.symm
  rw [Published2.FiniteHomotopyTheory.matrixEntry, homotopyCardinality_of_discrete,
    Nat.card_congr e]
  rfl

end Published2.Links.FiniteHomotopyTheory
