/-
Values of cocycles modulo two on the cycles modulo two.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.ModTwoPairing
import Canon.Lemmas.TopManifold.ModTwoFundamental.ChainClass

/-!
# Values of cocycles modulo two on the cycles modulo two

A cycle modulo two is an integral chain with even boundary.  The value of a cocycle modulo two on it
depends only on the two classes, and homotopic maps give the same values.

## Main results

* `InstantonFloer.Admissible.linearCombination_eq_zero_of_mem_singularCoboundariesB`
* `InstantonFloer.Admissible.linearCombination_eq_of_singularChainBoundary_eq`
* `InstantonFloer.Admissible.linearCombination_singularChainPush_eq_of_homotopic`
* `InstantonFloer.Admissible.map_mk_eq_map_mk_iff`: the values on the cycles determine the class.
-/

open AlgebraicTopology Set

noncomputable section

namespace InstantonFloer.Admissible

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- The empty set carries no chain but zero. -/
theorem eq_zero_of_mem_singularChainsIn_univ_compl {s : singularChain X n}
    (hs : s ∈ singularChainsIn X univᶜ n) : s = 0 := by
  rw [mem_singularChainsIn_iff] at hs
  exact Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ =>
    hs σ hσ (Classical.arbitrary _) (mem_univ _))

/-- The cycles modulo two of a space are the chains with even boundary. -/
theorem isModTwoCycle_univ_compl_iff {c : singularChain X (n + 1)} :
    IsModTwoCycle (univᶜ : Set X) c ↔
      ∃ e : singularChain X n, singularChainBoundary X (n + 1) c = (2 : ℤ) • e := by
  refine ⟨fun ⟨e, s, hs, h⟩ => ⟨e, ?_⟩, fun ⟨e, h⟩ => ⟨e, 0, zero_mem _, by rw [h, add_zero]⟩⟩
  rw [h, eq_zero_of_mem_singularChainsIn_univ_compl hs, add_zero]

/-- A cochain modulo two vanishes on the even chains. -/
theorem linearCombination_two_smul (φ : singularCochain X (ZMod 2) n) (d : singularChain X n) :
    Finsupp.linearCombination ℤ φ ((2 : ℤ) • d) = 0 := by
  rw [map_smul, two_zsmul, ← two_nsmul, ZModModule.char_nsmul_eq_zero]

/-- A coboundary modulo two vanishes on the cycles modulo two. -/
theorem linearCombination_eq_zero_of_mem_singularCoboundariesB
    {φ : singularCochain X (ZMod 2) (n + 1)}
    (hφ : φ ∈ singularCoboundariesB (ZMod 2) X (ZMod 2) (n + 1)) {c : singularChain X (n + 1)}
    (hc : IsModTwoCycle (univᶜ : Set X) c) : Finsupp.linearCombination ℤ φ c = 0 := by
  obtain ⟨η, rfl⟩ := hφ
  obtain ⟨e, h⟩ := isModTwoCycle_univ_compl_iff.1 hc
  rw [linearCombination_singularCoboundary_eq, h, linearCombination_two_smul]

/-- A cocycle modulo two has the same value on two chains that differ by a boundary and an even
chain. -/
theorem linearCombination_eq_of_singularChainBoundary_eq {φ : singularCochain X (ZMod 2) n}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) X (ZMod 2) n) {c c' d : singularChain X n}
    {w : singularChain X (n + 1)}
    (h : singularChainBoundary X (n + 1) w = c - c' - (2 : ℤ) • d) :
    Finsupp.linearCombination ℤ φ c = Finsupp.linearCombination ℤ φ c' := by
  have h1 : Finsupp.linearCombination ℤ φ (singularChainBoundary X (n + 1) w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ZMod 2),
      show singularCoboundary (ZMod 2) X (ZMod 2) n φ = 0 from hφ]
    simp
  rwa [h, map_sub, map_sub, linearCombination_two_smul, sub_zero, sub_eq_zero] at h1

/-- The image of a cycle modulo two is a cycle modulo two. -/
theorem isModTwoCycle_singularChainPush {c : singularChain X (n + 1)}
    (hc : IsModTwoCycle (univᶜ : Set X) c) (f : C(X, Z)) :
    IsModTwoCycle (univᶜ : Set Z) (singularChainPush (n + 1) f c) := by
  obtain ⟨e, h⟩ := isModTwoCycle_univ_compl_iff.1 hc
  exact isModTwoCycle_univ_compl_iff.2 ⟨singularChainPush n f e, by
    rw [singularChainBoundary_singularChainPush, h]; exact map_smul _ _ _⟩

/-- A cocycle modulo two has the same value on the images of a cycle modulo two under homotopic
maps. -/
theorem linearCombination_singularChainPush_eq_of_homotopic
    {φ : singularCochain Z (ZMod 2) (n + 1)}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) Z (ZMod 2) (n + 1)) {f g : C(X, Z)} (h : f.Homotopic g)
    {c : singularChain X (n + 1)} (hc : IsModTwoCycle (univᶜ : Set X) c) :
    Finsupp.linearCombination ℤ φ (singularChainPush (n + 1) f c) =
      Finsupp.linearCombination ℤ φ (singularChainPush (n + 1) g c) := by
  obtain ⟨H⟩ := h
  have h1 := linearCombination_eq_zero_of_mem_singularCoboundariesB
    (singularCochainMap_sub_mem_singularCoboundaries (ZMod 2) (ZMod 2) (n + 1) H ⟨φ, hφ⟩) hc
  rw [linearCombination_sub_cochain, sub_eq_zero] at h1
  rw [linearCombination_singularChainPush, linearCombination_singularChainPush]
  exact h1

/-- Two classes modulo two pull back to the same class exactly when their cocycles have the same
values on the images of the cycles modulo two. -/
theorem map_mk_eq_map_mk_iff {α : singularCocyclesB ℤ Y (ZMod 2) (n + 1)}
    {β : singularCocyclesB ℤ Z (ZMod 2) (n + 1)} {u : C(X, Y)} {v : C(X, Z)} :
    singularCohomologyB.map ℤ (ZMod 2) (n + 1) u (Submodule.Quotient.mk α) =
      singularCohomologyB.map ℤ (ZMod 2) (n + 1) v (Submodule.Quotient.mk β) ↔
      ∀ c : singularChain X (n + 1), IsModTwoCycle (univᶜ : Set X) c →
        Finsupp.linearCombination ℤ (α : singularCochain Y (ZMod 2) (n + 1))
            (singularChainPush (n + 1) u c) =
          Finsupp.linearCombination ℤ (β : singularCochain Z (ZMod 2) (n + 1))
            (singularChainPush (n + 1) v c) := by
  have h (c : singularChain X (n + 1)) :
      Finsupp.linearCombination ℤ (α : singularCochain Y (ZMod 2) (n + 1))
          (singularChainPush (n + 1) u c) -
        Finsupp.linearCombination ℤ (β : singularCochain Z (ZMod 2) (n + 1))
          (singularChainPush (n + 1) v c) =
        Finsupp.linearCombination ℤ (singularCochainMap ℤ (ZMod 2) (n + 1) u α -
          singularCochainMap ℤ (ZMod 2) (n + 1) v β) c := by
    rw [linearCombination_singularChainPush, linearCombination_singularChainPush,
      linearCombination_sub_cochain]
    rfl
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff]
  constructor
  · intro h1 c hc
    rw [← sub_eq_zero, h]
    exact linearCombination_eq_zero_of_mem_singularCoboundariesB h1 hc
  · intro h1
    refine mem_singularCoboundaries_of_forall_linearCombination_eq_zero fun c e hc => ?_
    have h2 := h1 c (isModTwoCycle_univ_compl_iff.2 ⟨e, hc⟩)
    rw [← sub_eq_zero, h] at h2
    exact h2

end InstantonFloer.Admissible
