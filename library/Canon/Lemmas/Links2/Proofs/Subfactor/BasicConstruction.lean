import Canon.Lemmas.Links2.Proofs.Subfactor.TraceProjection
import Canon.Lemmas.Links2.Proofs.Subfactor.VectorBasicConstruction
import Canon.Other.Proofs.Subfactor.Tower

/-!
# The basic construction of a subfactor

For a subfactor `N` of a II₁ factor `M` the basic construction `⟨M, e_N⟩` of the proofs is the
official one for the trace of `M`, up to the isomorphism of the two Hilbert spaces `L²(M)`.  So an
algebra is a model of the basic construction in the sense of the proofs if it is isomorphic to the
official one, with the left multiplications and the Jones projection.

## Main results

* `Published2.Links.Subfactor.conj_mem_basicConstruction_iff`: the von Neumann algebras.
* `Published2.Links.Subfactor.isBasicConstruction_iff`: the models.
-/

open Canon FiniteVonNeumannAlgebra

universe u v

namespace Published2.Links.Subfactor

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  (N : Canon.Subfactor M)

omit [IIOneFactor M] in
/-- The isomorphism of the Hilbert spaces carries left multiplications to left multiplications. -/
theorem conj_leftMul (x : M) :
    (l2Equiv M).conjStarAlgEquiv (leftMul x) = (traceState M).leftMul x :=
  ContinuousLinearMap.ext fun ξ => by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, l2Equiv_leftMul,
      LinearIsometryEquiv.apply_symm_apply]

/-- The isomorphism of the Hilbert spaces carries the Jones projection to the Jones projection. -/
theorem conj_jonesProjection :
    (l2Equiv M).conjStarAlgEquiv N.jonesProjection =
      (traceState M).jonesProjection N.toStarSubalgebra :=
  ContinuousLinearMap.ext fun ξ => by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, l2Equiv_jonesProjection,
      LinearIsometryEquiv.apply_symm_apply]

/-- **The basic constructions agree**, as von Neumann algebras on `L²(M)`. -/
theorem conj_mem_basicConstruction_iff {T : L2 M →L[ℂ] L2 M} :
    (l2Equiv M).conjStarAlgEquiv T ∈ (traceState M).basicConstruction N.toStarSubalgebra ↔
      T ∈ N.basicConstruction := by
  refine TracialVector.map_mem_centralizer_iff _ (TracialVector.map_mem_centralizer_iff _ ?_) T
  refine fun S => or_congr ?_ ?_
  · refine exists_congr fun x => ?_
    rw [← conj_leftMul, (EquivLike.injective _).eq_iff]
  · rw [Set.mem_singleton_iff, Set.mem_singleton_iff, ← conj_jonesProjection,
      (EquivLike.injective _).eq_iff]

/-- **The models of the basic construction**: an algebra `P` with a map from `M` and an element `e`
is a basic construction in the sense of the proofs exactly if it is isomorphic to the official basic
construction, where `M` acts by left multiplication and `e` is the Jones projection. -/
theorem isBasicConstruction_iff {P : Type v} [CStarAlgebra P] (ι : M →⋆ₐ[ℂ] P) (e : P) :
    N.IsBasicConstruction ι e ↔
      ∃ φ : P →⋆ₐ[ℂ] ((traceState M).L2 →L[ℂ] (traceState M).L2), Function.Injective φ ∧
        Set.range φ = (traceState M).basicConstruction N.toStarSubalgebra ∧
        (∀ x, φ (ι x) = (traceState M).leftMul x) ∧
        φ e = (traceState M).jonesProjection N.toStarSubalgebra := by
  have hF (S : L2 M →L[ℂ] L2 M) := conj_mem_basicConstruction_iff N (T := S)
  set F := (l2Equiv M).conjStarAlgEquiv
  constructor
  · rintro ⟨φ, hi, hr, hl, he⟩
    refine ⟨F.toStarAlgHom.comp φ, (EquivLike.injective F).comp hi, ?_, fun x => ?_, ?_⟩
    · refine (Set.range_comp F φ).trans ?_
      rw [hr]
      ext T
      exact ⟨fun ⟨S, hS, h⟩ => h ▸ (hF S).2 hS, fun hT => ⟨F.symm T, (hF _).1
        (by rwa [F.apply_symm_apply]), F.apply_symm_apply T⟩⟩
    · exact (congrArg F (hl x)).trans (conj_leftMul x)
    · exact (congrArg F he).trans (conj_jonesProjection N)
  · rintro ⟨φ, hi, hr, hl, he⟩
    refine ⟨F.symm.toStarAlgHom.comp φ, (EquivLike.injective F.symm).comp hi, ?_, fun x => ?_, ?_⟩
    · refine (Set.range_comp F.symm φ).trans ?_
      rw [hr]
      ext T
      exact ⟨fun ⟨S, hS, h⟩ => h ▸ (hF _).1 (by rwa [F.apply_symm_apply]),
        fun hT => ⟨F T, (hF T).2 hT, F.symm_apply_apply T⟩⟩
    · exact (congrArg F.symm (hl x)).trans (F.symm_apply_eq.2 (conj_leftMul x).symm)
    · exact (congrArg F.symm he).trans (F.symm_apply_eq.2 (conj_jonesProjection N).symm)

end Published2.Links.Subfactor
