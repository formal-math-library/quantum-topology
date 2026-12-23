/-
The basis of an exterior algebra indexed by the labellings of a finite basis.
-/
import Canon.Lemmas.Khovanov.Odd.WedgeBasis
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# Wedges indexed by labellings

An enhanced state labels every circle by `false` (the unit) or `true` (the generator `x`).  For
a module with a finite basis `b`, such a labelling `l` names the wedge of the basis vectors
labelled `true`, taken in a fixed order.  These wedges form a basis of the exterior algebra,
graded by the number of labels `true`, and when `2 = 0` they multiply like the monomials of
`R[a_z] / (a_z ^ 2)`, the algebra of the even theory.
-/

namespace KhovanovOdd

open Module ExteriorAlgebra

variable {R M Z : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype Z] [DecidableEq Z]

/-- Subsets of a finite type as labellings: the label is `true` on the elements of the set. -/
def finsetLabelEquiv (Z : Type*) [Fintype Z] [DecidableEq Z] : Finset Z ≃ (Z → Bool) where
  toFun s z := decide (z ∈ s)
  invFun l := Finset.univ.filter fun z => l z = true
  left_inv s := by ext z; simp
  right_inv l := by funext z; simp

/-- A linear order on a finite type, used only to order the factors of a wedge. -/
noncomputable abbrev chosenOrder (Z : Type*) [Fintype Z] : LinearOrder Z :=
  LinearOrder.lift' (Fintype.equivFin Z) (Fintype.equivFin Z).injective

/-- The basis of the exterior algebra indexed by labellings: a labelling gives the wedge of the
basis vectors labelled `true`. -/
noncomputable def labelBasis (b : Basis Z R M) : Basis (Z → Bool) R (ExteriorAlgebra R M) :=
  (letI := chosenOrder Z; b.ExteriorAlgebra).reindex (finsetLabelEquiv Z)

variable (b : Basis Z R M)

/-- The wedge of a labelling, as the wedge of the set of basis vectors labelled `true`. -/
theorem labelBasis_apply (l : Z → Bool) :
    labelBasis b l = (letI := chosenOrder Z; b.ExteriorAlgebra)
      (Finset.univ.filter fun z => l z = true) :=
  Basis.reindex_apply _ _ _

/-- The labelling with one label `true` gives that basis vector. -/
theorem labelBasis_single (z : Z) :
    labelBasis b (fun z' => decide (z' = z)) = ι R (b z) := by
  let := chosenOrder Z
  rw [labelBasis_apply]
  simp only [decide_eq_true_eq, Finset.filter_eq', Finset.mem_univ, if_true]
  exact basis_wedge_singleton b z

/-- The wedge of a labelling has as degree the number of labels `true`. -/
theorem labelBasis_mem (l : Z → Bool) :
    labelBasis b l ∈ ⋀[R]^(Finset.univ.filter fun z => l z = true).card M := by
  let := chosenOrder Z
  rw [labelBasis_apply]
  exact basis_wedge_mem b _

/-- An element has degree `k` exactly when its coordinates live on labellings with `k` labels
`true`. -/
theorem mem_exteriorPower_iff_labelBasis (k : ℕ) (x : ExteriorAlgebra R M) :
    x ∈ ⋀[R]^k M ↔
      ∀ l, (labelBasis b).repr x l ≠ 0 → (Finset.univ.filter fun z => l z = true).card = k := by
  let := chosenOrder Z
  rw [mem_exteriorPower_iff_repr b]
  unfold labelBasis
  constructor
  · intro h l hl
    rw [Basis.repr_reindex_apply] at hl
    exact h _ hl
  · intro h s hs
    have h' := h (finsetLabelEquiv Z s)
      (by rw [Basis.repr_reindex_apply, Equiv.symm_apply_apply]; exact hs)
    have e : (Finset.univ.filter fun z => finsetLabelEquiv Z s z = true) = s :=
      (finsetLabelEquiv Z).left_inv s
    rwa [e] at h'

/-- A sum of graded parts is spanned by the labelled wedges of these degrees. -/
theorem mem_iSup_exteriorPower_iff (P : ℕ → Prop) (x : ExteriorAlgebra R M) :
    (x ∈ ⨆ (k : ℕ) (_ : P k), ⋀[R]^k M) ↔
      ∀ l, (labelBasis b).repr x l ≠ 0 → P (Finset.univ.filter fun z => l z = true).card := by
  have heq : (⨆ (k : ℕ) (_ : P k), ⋀[R]^k M) = Submodule.span R
      (labelBasis b '' {l | P (Finset.univ.filter fun z => l z = true).card}) := by
    refine le_antisymm (iSup₂_le fun k hk y hy => ?_) (Submodule.span_le.2 ?_)
    · rw [(labelBasis b).mem_span_image]
      intro l hl
      have h := (mem_exteriorPower_iff_labelBasis b k y).1 hy l (Finsupp.mem_support_iff.1 hl)
      show P _
      exact h.symm ▸ hk
    · rintro _ ⟨l, hl, rfl⟩
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hl (labelBasis_mem b l))
  rw [heq, (labelBasis b).mem_span_image]
  exact ⟨fun h l hl => h (Finsupp.mem_support_iff.2 hl),
    fun h l hl => h l (Finsupp.mem_support_iff.1 hl)⟩

section CharTwo

variable (h2 : (2 : R) = 0)

include h2 in
/-- Over a ring with `2 = 0`, two labelled wedges multiply to `0` if they share a factor and to
the wedge of the union of the labels otherwise. -/
theorem labelBasis_mul (l l' : Z → Bool) :
    labelBasis b l * labelBasis b l' =
      if ∀ z, ¬ (l z = true ∧ l' z = true) then labelBasis b (fun z => l z || l' z) else 0 := by
  let := chosenOrder Z
  simp only [labelBasis_apply]
  rw [basis_wedge_mul b h2]
  have h : Disjoint (Finset.univ.filter fun z => l z = true)
      (Finset.univ.filter fun z => l' z = true) ↔ ∀ z, ¬ (l z = true ∧ l' z = true) := by
    simp [Finset.disjoint_left]
  by_cases hd : ∀ z, ¬ (l z = true ∧ l' z = true)
  · rw [if_pos hd, if_pos (h.2 hd)]
    congr 1
    ext z
    simp
  · rw [if_neg hd, if_neg (fun hc => hd (h.1 hc))]

include h2 in
/-- Over a ring with `2 = 0`, multiplying by a basis vector sets its label to `true`, and kills
a wedge in which it has this label already. -/
theorem ι_mul_labelBasis (z : Z) (l : Z → Bool) :
    ι R (b z) * labelBasis b l =
      if l z = true then 0 else labelBasis b (Function.update l z true) := by
  rw [← labelBasis_single b z, labelBasis_mul b h2]
  by_cases hz : l z = true
  · rw [if_pos hz, if_neg]
    exact fun h => h z ⟨decide_eq_true rfl, hz⟩
  · rw [if_neg hz, if_pos]
    · congr 1
      funext z'
      by_cases h : z' = z
      · subst h; simp
      · simp [h]
    · rintro z' ⟨h1, h2⟩
      exact hz (of_decide_eq_true h1 ▸ h2)

variable {M' Z' : Type*} [AddCommGroup M'] [Module R M'] [Fintype Z'] [DecidableEq Z']
  (b' : Basis Z' R M')

include h2 in
/-- Over a ring with `2 = 0`, an algebra map sending basis vectors to basis vectors by `f` sends
the wedge of `l` to the wedge labelled `true` on the image of the labels `true`, if `f` is
injective on them, and to `0` otherwise. -/
theorem algHom_labelBasis (F : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M') (f : Z → Z')
    (hF : ∀ z, F (ι R (b z)) = ι R (b' (f z))) (l : Z → Bool) :
    (Set.InjOn f {z | l z = true} →
        F (labelBasis b l) = labelBasis b' (fun z' => decide (∃ z, l z = true ∧ f z = z'))) ∧
      (¬ Set.InjOn f {z | l z = true} → F (labelBasis b l) = 0) := by
  let := chosenOrder Z
  let := chosenOrder Z'
  simp only [labelBasis_apply]
  have key := algHom_basis_wedge b h2 b' F f hF (Finset.univ.filter fun z => l z = true)
  have e : ((Finset.univ.filter fun z => l z = true : Finset Z) : Set Z) = {z | l z = true} := by
    ext z
    simp
  rw [e] at key
  refine ⟨fun h => (key.1 h).trans ?_, key.2⟩
  congr 1
  ext z'
  simp

end CharTwo

end KhovanovOdd
