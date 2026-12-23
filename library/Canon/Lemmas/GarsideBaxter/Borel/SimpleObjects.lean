/-
Highest ℓ-weight vectors in simple objects of category O.
-/
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.Lemmas.GarsideBaxter.QChar.LWeight

/-!
# Every simple object of category `O` is a highest ℓ-weight module

A maximal weight of an object of category `O` carries a common eigenvector of the `φ⁺_{i,n}`,
which the modes `x⁺_{i,r}` kill; in a simple object it generates.

## Main statements

* `GarsideBaxter.Borel.exists_common_eigenvector`.
* `GarsideBaxter.Borel.exists_maximal_weight`.
* `GarsideBaxter.Borel.exists_isSimpleOfLWeight_of_isSimpleModule`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Borel

/-- A commuting family on a nonzero finite-dimensional space over an algebraically closed field has
a common eigenvector. -/
theorem exists_common_eigenvector {K A X : Type*} [Field K] [IsAlgClosed K] [AddCommGroup A]
    [Module K A] {f : X → End K A} (hf : ∀ x y, Commute (f x) (f y)) (U : Submodule K A)
    [FiniteDimensional K U] (hU : ∀ x, ∀ v ∈ U, f x v ∈ U) (hne : U ≠ ⊥) :
    ∃ (c : X → K) (v : A), v ∈ U ∧ v ≠ 0 ∧ ∀ x, f x v = c x • v := by
  induction hn : finrank K U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hscal : ∀ x, ∃ c : K, ∀ v ∈ U, f x v = c • v
    · choose c hc using hscal
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨c, v, hv, hv0, fun x => hc x v hv⟩
    push Not at hscal
    obtain ⟨x, hx⟩ := hscal
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hne
    obtain ⟨c, hc⟩ := End.exists_eigenvalue ((f x).restrict (hU x))
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    obtain ⟨w, hw, hwc⟩ := hx c
    have hlt : U ⊓ End.eigenspace (f x) c < U := by
      refine inf_le_left.lt_of_ne fun h => hwc ?_
      rw [← h] at hw
      exact End.mem_eigenspace_iff.1 hw.2
    have hne' : U ⊓ End.eigenspace (f x) c ≠ ⊥ := fun h => hv.2 <| Subtype.ext <|
      (Submodule.eq_bot_iff _).1 h v ⟨v.2, End.mem_eigenspace_iff.2
        (congrArg Subtype.val (End.mem_eigenspace_iff.1 hv.1) :)⟩
    have : FiniteDimensional K ↥(U ⊓ End.eigenspace (f x) c) :=
      Submodule.finiteDimensional_of_le inf_le_left
    obtain ⟨d, u, hu, hu0, hd⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt)
      (U ⊓ End.eigenspace (f x) c)
      (fun y u hu => ⟨hU y u hu.1, End.mem_eigenspace_iff.2 <| by
        rw [← End.mul_apply, (hf x y).eq, End.mul_apply, End.mem_eigenspace_iff.1 hu.2,
          map_smul]⟩) hne' rfl
    exact ⟨d, u, hu.1, hu0, hd⟩

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- An object of category `O` that is not zero has a weight whose translates by the simple roots
are not weights. -/
theorem exists_maximal_weight (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hV : QuantumAffine.Borel.IsCategoryO C q V) [Nontrivial V] :
    ∃ ω, QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ ∧
      ∀ i, QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q (Pi.single i 1)) = ⊥ := by
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ := by
    by_contra h
    push Not at h
    exact (top_ne_bot (α := Submodule ℂ V)) (hV.1 ▸ by simp [h])
  -- induction on the number of weights above
  induction hn : (finite_setOf_below hC hq hV ω₀).toFinset.card using Nat.strong_induction_on
    generalizing ω₀ with
  | _ n ih =>
    by_cases hmax : ∀ i, QuantumAffine.Borel.weightSpace C q V
        (ω₀ * rootWeight C q (Pi.single i 1)) = ⊥
    · exact ⟨ω₀, hω₀, hmax⟩
    push Not at hmax
    obtain ⟨i, hi⟩ := hmax
    refine ih _ (hn ▸ Finset.card_lt_card ?_) _ hi rfl
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun h => ?_⟩
    · exact Set.Finite.toFinset_subset_toFinset.2 fun ν hν =>
        ⟨(below_mul_rootWeight_single ω₀ i).trans hν.1, hν.2⟩
    · have hmem : ω₀ ∈ (finite_setOf_below hC hq hV ω₀).toFinset :=
        (Set.Finite.mem_toFinset _).2 ⟨Below.refl ω₀, hω₀⟩
      rw [← h, Set.Finite.mem_toFinset] at hmem
      have heq := (below_mul_rootWeight_single ω₀ i).antisymm hC hq hmem.1
      rw [left_eq_mul, ← rootWeight_zero (C := C) (q := q)] at heq
      simpa using congrFun (rootWeight_injective hC hq heq) i

variable (V) in
/-- **Every simple object of category `O` is some `L(Ψ)`.** -/
theorem exists_isSimpleOfLWeight_of_isSimpleModule (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
    (hV : QuantumAffine.Borel.IsCategoryO C q V) (hs : IsSimpleModule (borel C q) V) :
    ∃ Ψ, QuantumAffine.Borel.IsSimpleOfLWeight C q V Ψ := by
  have := IsSimpleModule.nontrivial (borel C q) V
  obtain ⟨ω, hω, hmax⟩ := exists_maximal_weight hC hq hV
  have hφ : ∀ (i : I) (n : ℕ), toLoop C q (phi C q 1 i n) ∈ borel C q :=
    fun i n => phi_mem_borel hC hind hq i n
  have : FiniteDimensional ℂ (QuantumAffine.Borel.weightSpace C q V ω) := hV.2.1 ω
  obtain ⟨c, v, hv, hv0, hc⟩ := exists_common_eigenvector (K := ℂ)
    (f := fun x : I × ℕ => phiPlus C q V x.1 x.2) (QChar.commute_phiPlus hφ)
    (QuantumAffine.Borel.weightSpace C q V ω)
    (fun x u hu => QChar.phiPlus_mem_weightSpace hφ x hu) hω
  refine ⟨fun i => PowerSeries.mk fun n => c (i, n), hs, (isHighestLWeight_iff hφ).2
    ⟨v, hv0, ?_, fun i => ?_, fun i n => ?_⟩⟩
  · refine (eq_bot_or_eq_top (Submodule.span (borel C q) {v})).resolve_left ?_
    rwa [Submodule.span_singleton_eq_bot]
  · have h := xPlus_apply_mem_weightSpace (j := i) (r := 0)
      (xPlus_mem_borel hC hind hq i le_rfl) hv
    rwa [hmax i, Submodule.mem_bot] at h
  · rw [PowerSeries.coeff_mk]
    exact hc (i, n)

end GarsideBaxter.Borel
