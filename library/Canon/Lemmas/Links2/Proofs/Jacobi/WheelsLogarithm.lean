/-
The operator of the logarithm of the wheels element.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Wheeling
import Canon.Published2.WheelsLogarithm

/-!
# The operator of the logarithm of the wheels element

The wheeling map is the exponential of the operator `∑ b_n ∂_{w_n}`, where `w_n` is the wheel with
`n` spokes and `b_n` are the modified Bernoulli numbers. On diagrams without a skeleton, with legs
of any colours, the operator of the proofs is the official one.

## Main statements

* `Published2.Links.Jacobi.tangleSpaceEquiv_wheelsLogOperator_eq`: the operators agree.
* `Published2.Links.Jacobi.openSpaceEquiv_wheelsLogOperator`: the case of open diagrams with one
  colour.
-/

noncomputable section

open Function Jacobi Jacobi.TangleSpace Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {k : Type*} [Field k] [CharZero k]

section

variable {S : Type} {κ : S → SiteKind} {y : S} (hy : κ y = .asterisk ∨ κ y = .circledAsterisk)
  {N : ℕ}

/-- The official operator is the sum over the wheels that have no more spokes than there are
legs. -/
theorem operator_eq_wheelsSum {x : TangleSpace k κ} (hx : x ∈ legsLE k κ y N) :
    WheelsLogarithm.operator k y hy x = wheelsSum k hy N x := by
  rw [wheelsSum_apply]
  refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
  by_contra h
  have hb : Jacobi.wheel k m ∈ OpenSpace.balancedPart k m :=
    Submodule.subset_span ⟨wheelDiagram m, Fintype.card_fin m, Fintype.card_fin m, rfl⟩
  refine hm ?_
  dsimp only
  rw [diffOp_apply_eq_zero_of_mem_legsLE k y hy hb hx (by simpa using h), smul_zero]

/-- The official operator does not depend on the names of the sites. -/
theorem embedSites_operator {T : Type} {κT : T → SiteKind} {e : T → S} {r : S → Option T}
    (h : IsPartialInv e r) (hκ : ∀ t, κ (e t) = κT t) (t : T) (ht) (ht') (x : TangleSpace k κT) :
    embedSites k κT κ h hκ (WheelsLogarithm.operator k t ht x) =
      WheelsLogarithm.operator k (e t) ht' (embedSites k κT κ h hκ x) := by
  obtain ⟨N, hN⟩ := exists_mem_legsLE k κT t x
  obtain ⟨M, hM⟩ := exists_mem_legsLE k κ (e t) (embedSites k κT κ h hκ x)
  rw [operator_eq_wheelsSum ht (legsLE_mono k κT t (le_max_left N M) hN),
    operator_eq_wheelsSum ht' (legsLE_mono k κ (e t) (le_max_right N M) hM), wheelsSum_apply,
    wheelsSum_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [map_smul, embedSites_diffOp k κT κ h hκ t ht ht']

end

variable {C : Type} [DecidableEq C] {y : C}

/-- **The operators `∑ b_n ∂_{w_n}` agree** on all diagrams without a skeleton, with legs of any
colours, over any field of characteristic zero. -/
theorem tangleSpaceEquiv_wheelsLogOperator_eq (hy) (x : OpenJacobiSpace k C) :
    tangleSpaceEquiv k (Skeleton.circles 0) C (wheelsLogOperator k y x) =
      WheelsLogarithm.operator k (.inr y) hy (tangleSpaceEquiv k (Skeleton.circles 0) C x) := by
  obtain ⟨N, hN⟩ := exists_mem_legsLE k _ (.inr y) (tangleSpaceEquiv k (Skeleton.circles 0) C x)
  rw [tangleSpaceEquiv_wheelsLogOperator hy hN, operator_eq_wheelsSum hy hN]

variable {S : Type} {κ : S → SiteKind} {e : S ≃ (Skeleton.circles 0).Component ⊕ C}
  (hκ : ∀ s, kinds (Skeleton.circles 0) C false (e s) = κ s)

/-- The operators agree for any names of the sites. -/
theorem spaceEquiv_wheelsLogOperator {s : S} (hs : e s = .inr y) (h) (x : OpenJacobiSpace k C) :
    spaceEquiv k e hκ (wheelsLogOperator k y x) =
      WheelsLogarithm.operator k s h (spaceEquiv k e hκ x) := by
  have key : ∀ t h', t = .inr y →
      WheelsLogarithm.operator k t h' (tangleSpaceEquiv k (Skeleton.circles 0) C x) =
        tangleSpaceEquiv k (Skeleton.circles 0) C (wheelsLogOperator k y x) := by
    rintro _ h' rfl
    exact (tangleSpaceEquiv_wheelsLogOperator_eq h' x).symm
  have h' := (congrArg (fun κ : SiteKind => κ = .asterisk ∨ κ = .circledAsterisk) (hκ s)).mpr h
  refine (embedSites_bijective k κ _ hκ (isPartialInv_equiv e) e.surjective).1 ?_
  rw [embedSites_operator _ hκ s h h', embedSites_spaceEquiv, embedSites_spaceEquiv]
  exact (key _ h' hs).symm

/-- The operators agree on the open diagrams with one colour. -/
theorem openSpaceEquiv_wheelsLogOperator (x : OpenJacobiSpace k Unit) :
    openSpaceEquiv k (wheelsLogOperator k () x) =
      WheelsLogarithm.operator k () (.inl rfl) (openSpaceEquiv k x) :=
  spaceEquiv_wheelsLogOperator _ rfl _ x

end Published2.Links.Jacobi
