import Canon.Khovanov.QuantumFiltration
import Canon.Lemmas.Khovanov.BatsonSeedDeformed
import Canon.Lemmas.Khovanov.DeformedFirstPage
import Canon.Lemmas.Khovanov.DeformedInvariance

/-!
# The deformation of Batson and Seed for codes with labelled components

The deformed Khovanov complex is defined in the library for a diagram with weights on its
components (`KhovanovB.batsonSeedDifferential`) and for a code whose components carry labels, with
weights on the labels (`KhovanovB.labelledDifferential`). The chains are functions on the enhanced
states in the first case and functions on pairs of a state and a labelling of its circles in the
second. The two versions agree.

## Main results

* `Published.Links.Khovanov.labelledWeight_eq`: the coefficients of the crossings are the same.
* `Published.Links.Khovanov.conj_labelledDifferential`: the differentials are the same for planar
  codes.
* `Published.Links.Khovanov.mem_batsonSeedFiltration_iff`,
  `Published.Links.Khovanov.mem_labelledFiltration_iff`: the filtrations have the same steps for
  planar codes, and differ only in the numbering.
* `Published.Links.Khovanov.isCompl_quantumFiltration`: the steps of
  `KhovanovB.labelledFiltration` are complements of the steps of the quantum filtration of Lee's
  complex, which runs in the other direction.
-/

namespace Published.Links.Khovanov

open Diagram Diagram.PD KhovanovB FilteredComplex

variable {ι R : Type*} [CommRing R] (X : LabelledCode ι)

variable (R) in
/-- The chains on the pairs of a state and a labelling of its circles are the chains on the enhanced
states. -/
def chainEquiv (D : PD) :
    ((Σ t : D.State, D.Circle t → Bool) → R) ≃ₗ[R] (EnhancedState D → R) :=
  LinearEquiv.funCongrLeft R R (EnhancedState.equivSigma D)

/-- **`KhovanovB.labelledWeight` agrees with `KhovanovB.batsonSeedWeight`**, for the weights that
the components of the code take from their labels. -/
theorem labelledWeight_eq (w : ι → R) (s : X.code.Crossing → ℤˣ) :
    labelledWeight X w s = batsonSeedWeight s fun a => w (X.label a) :=
  rfl

/-- **`KhovanovB.labelledDifferential` agrees with `KhovanovB.batsonSeedDifferential`** for planar
codes, which are the codes of link diagrams: the identification of the chains carries one to the
other, for the weights that the components of the code take from their labels. -/
theorem conj_labelledDifferential (hX : X.code.IsPlanar) (w : ι → R) (s : X.code.Crossing → ℤˣ) :
    (chainEquiv R X.code).conj (labelledDifferential X w s) =
      batsonSeedDifferential R X.code s fun a => w (X.label a) := by
  rw [batsonSeedDifferential_eq_deformedMatrix hX]
  refine LinearMap.ext fun f => funext fun y => ?_
  exact (Fintype.sum_equiv (EnhancedState.equivSigma X.code) _ _ fun _ => rfl).symm

/-- A chain lies in the step `n` of `KhovanovB.labelledFiltration` exactly when the quantum degrees
of its generators are at most `-n`. -/
theorem mem_labelledFiltration_iff_forall {n : ℤ}
    {f : (Σ t : X.code.State, X.code.Circle t → Bool) → R} :
    f ∈ labelledFiltration R X n ↔
      ∀ x, chainEquiv R X.code f x ≠ 0 → x.quantumDegree X.orient ≤ -n := by
  rw [labelledFiltration, mem_degreeFiltration_basisFun_iff,
    ← (EnhancedState.equivSigma X.code).forall_congr_right]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [quantumDegree_eq_qDegree]
  omega

/-- **`KhovanovB.labelledFiltration` agrees with `KhovanovB.batsonSeedFiltration`**: for a code with
`m` components the step `p` of the second is the step `-(2 p + m)` of the first. -/
theorem mem_batsonSeedFiltration_iff {p : ℤ}
    {f : (Σ t : X.code.State, X.code.Circle t → Bool) → R} :
    chainEquiv R X.code f ∈ batsonSeedFiltration R X.code X.orient p ↔
      f ∈ labelledFiltration R X (-(2 * p + Fintype.card X.code.Component)) := by
  rw [mem_labelledFiltration_iff_forall, batsonSeedFiltration, mem_iSup_quantumGrading_iff X.orient
    (P := fun j => j - (Fintype.card X.code.Component : ℤ) ≤ 2 * p)]
  exact forall_congr' fun x => imp_congr_right fun _ => by omega

/-- Every step of `KhovanovB.labelledFiltration` is a step of `KhovanovB.batsonSeedFiltration` when
the code is planar: the quantum degrees then have the parity of the number `m` of components, and
the step `n` of the first is the step `(-n - m) / 2`, rounded down, of the second. -/
theorem mem_labelledFiltration_iff (hX : X.code.IsPlanar) {n : ℤ}
    {f : (Σ t : X.code.State, X.code.Circle t → Bool) → R} :
    f ∈ labelledFiltration R X n ↔ chainEquiv R X.code f ∈
      batsonSeedFiltration R X.code X.orient ((-n - Fintype.card X.code.Component) / 2) := by
  rw [mem_batsonSeedFiltration_iff, mem_labelledFiltration_iff_forall,
    mem_labelledFiltration_iff_forall]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  obtain ⟨k, hk⟩ := even_quantumDegree_sub_card hX X.orient x
  omega

/-- Over the rational numbers the chains are the direct sum of a step of
`KhovanovB.labelledFiltration` and a step of `KhovanovB.quantumFiltration`, the filtration of Lee's
complex: the first consists of the chains of quantum degree at most `-n`, the second of those of
quantum degree at least `1 - n`. -/
theorem isCompl_quantumFiltration (n : ℤ) :
    IsCompl ((labelledFiltration ℚ X n).comap (chainEquiv ℚ X.code).symm.toLinearMap)
      (quantumFiltration X.code X.orient (1 - n)) := by
  have h1 : ∀ f, f ∈ (labelledFiltration ℚ X n).comap (chainEquiv ℚ X.code).symm.toLinearMap ↔
      ∀ x, f x ≠ 0 → x.quantumDegree X.orient ≤ -n := fun f => by
    rw [Submodule.mem_comap, mem_labelledFiltration_iff_forall, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  have h2 : ∀ f, f ∈ quantumFiltration X.code X.orient (1 - n) ↔
      ∀ x, f x ≠ 0 → 1 - n ≤ x.quantumDegree X.orient := fun f => by
    rw [← mem_iSup_quantumGrading_iff X.orient (P := fun j => 1 - n ≤ j), quantumFiltration]
    refine iff_of_eq (congrArg (f ∈ ·) (le_antisymm (Submodule.span_le.2 ?_) ?_))
    · rintro v ⟨j, hj, hv⟩
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hv)
    · exact iSup₂_le fun j hj v hv => Submodule.subset_span ⟨j, hj, hv⟩
  refine ⟨Submodule.disjoint_def.2 fun f hf hf' => funext fun x => ?_, codisjoint_iff.2 ?_⟩
  · by_contra hx
    have := (h1 f).1 hf x hx
    have := (h2 f).1 hf' x hx
    omega
  · refine eq_top_iff.2 fun f _ => Submodule.mem_sup.2
      ⟨fun x => if x.quantumDegree X.orient ≤ -n then f x else 0, (h1 _).2 fun x hx => ?_,
        fun x => if x.quantumDegree X.orient ≤ -n then 0 else f x, (h2 _).2 fun x hx => ?_,
        funext fun x => ?_⟩
    · exact of_not_not fun h => hx (if_neg h)
    · have := mt (fun h => if_pos h) hx
      omega
    · simp only [Pi.add_apply]
      split_ifs <;> simp

end Published.Links.Khovanov
