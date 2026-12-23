/-
Parts of bordisms over orbifolds with odd indices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Composite
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parity

/-!
# Odd parts of bordisms over orbifolds

Two parts `L` and `L'` fill the same neck of isomorphic parts `R` and `R'`.  The parity of `L` is
determined by those of `L'` and of the two composites.  So it is known if there are solutions on the
second composite and if the generators of each slice have the same degree.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsComposite.exists_isCount_ne_zero`: solutions on the parts.
* `FurtherProofs.Orbifold.Bordism.IsComposite.hasParity_add_one`: **odd parts**.
-/

open Function
open scoped Manifold

noncomputable section

namespace FurtherProofs.Orbifold

/-- The differential is zero if all generators have the same degree. -/
private theorem FloerSlice.differential_eq_zero {N : FloerSlice}
    (h : ∀ s t, N.degree s = N.degree t) : N.differential = 0 := by
  ext s t
  by_contra h0
  have h1 := N.degree_of_differential_ne_zero h0
  rw [h t s] at h1
  simp at h1

namespace Bordism

/-- Without differentials homotopic numbers are the same, up to a sign. -/
private theorem Entries.IsHomotopic.exists_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {N : ι → FloerSlice} {N' : κ → FloerSlice} {r : ι → ℕ} {r' : κ → ℕ}
    {c c' : Entries N N'} (h : Entries.IsHomotopic r r' c c')
    (hN : ∀ i s t, (N i).degree s = (N i).degree t)
    (hN' : ∀ k s t, (N' k).degree s = (N' k).degree t) : ∃ e : ℤˣ, c' = e • c := by
  obtain ⟨e, b, hb⟩ := h
  refine ⟨e, sub_eq_zero.1 (hb.symm.trans ?_)⟩
  funext x y
  simp [Entries.boundary, Entries.differentialRight, Entries.differentialLeft, signedSum,
    FloerSlice.differential_eq_zero (hN _), FloerSlice.differential_eq_zero (hN' _)]

/-- An order of a sum with the first summand before the second. -/
private def sumOrder (α β : Type) [Fintype α] [Fintype β] (x : α ⊕ β) : ℕ :=
  finSumFinEquiv (Sum.map (Fintype.equivFin α) (Fintype.equivFin β) x)

private theorem injective_sumOrder (α β : Type) [Fintype α] [Fintype β] :
    Injective (sumOrder α β) :=
  Fin.val_injective.comp (finSumFinEquiv.injective.comp
    ((Equiv.injective _).sumMap (Equiv.injective _)))

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [Fintype η]
  [Fintype η'] [IsEmpty η'] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice} {N₁' : κ₁ → FloerSlice}
  {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X X' : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
  {L L' : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R R' : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {left right e e' left' right' f f'}
  [Nonempty L.Space] [Nonempty L'.Space] [Nonempty R.Space] [Nonempty R'.Space]

/-- **The parts of a composite** have solutions if the composite has, and if the generators of each
slice have the same degree. -/
theorem IsComposite.exists_isCount_ne_zero (h : X.IsComposite L R left right e e')
    (hN : ∀ i s t, (Sum.elim N₁ N₂ i).degree s = (Sum.elim N₁ N₂ i).degree t)
    (hN' : ∀ k s t, (Sum.elim N₁' N₂' k).degree s = (Sum.elim N₁' N₂' k).degree t)
    {r r' a} (ha : IsCount X r r' a) {x y} (hxy : a x y ≠ 0) :
    ∃ q q' b u v, IsCount L q q' b ∧ b u v ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := L.exists_isCount (injective_sumOrder _ _) (injective_sumOrder _ _)
  obtain ⟨c, hc⟩ := R.exists_isCount (injective_sumOrder _ _) (injective_sumOrder _ _)
  obtain ⟨n, σ, -, -, hX⟩ := h.exists_isCount ha.1 ha.2.1 (fun k j => by simp [sumOrder]; omega)
    (fun i j => by simp [sumOrder]; omega) (fun j j' => by simp [sumOrder]) hb hc
  obtain ⟨ε, hε⟩ := Entries.IsHomotopic.exists_eq (X.isIsomorphism_refl.isHomotopic hX ha) hN hN'
  by_contra! h0
  refine hxy ?_
  rw [hε]
  simp [fun u v => h0 _ _ b u v hb]

/-- **Odd parts.**  If there are solutions on a composite, and another filling of the same neck
changes the parity of the composite, then the linearised equations on this filling have odd indices.
The generators of each slice have the same degree. -/
theorem IsComposite.hasParity_add_one [IsEmpty ι₁] [IsEmpty κ₁]
    (h : X.IsComposite L R left right e e') (h' : X'.IsComposite L' R' left' right' f f')
    (hR : ∀ ⦃c⦄, R.HasParity c → R'.HasParity c)
    (hN : ∀ i s t, (Sum.elim N₁ N₂ i).degree s = (Sum.elim N₁ N₂ i).degree t)
    (hN' : ∀ k s t, (Sum.elim N₁' N₂' k).degree s = (Sum.elim N₁' N₂' k).degree t)
    (hK : ∀ k s t, (K k).degree s = (K k).degree t) {r r' a} (ha : IsCount X' r r' a) {x y}
    (h0 : a x y ≠ 0) (hX : X.HasParity (∑ i, degrees x i + ∑ k, degrees y k + 1))
    (s : ∀ k, (K k).Generator) : L.HasParity (∑ k, (K k).degree (s k) + 1) := by
  have hs (k) : Nonempty (K k).Generator := ⟨s k⟩
  obtain ⟨c, hL⟩ := L.exists_hasParity
  obtain ⟨c', hL'⟩ := L'.exists_hasParity
  obtain ⟨d, hd⟩ := R.exists_hasParity
  obtain ⟨q, q', b, u, v, hb, h1⟩ := h'.exists_isCount_ne_zero hN hN' ha h0
  have h2 := hb.sum_degrees_eq hL' h1
  have h3 := ha.sum_degrees_eq (h'.hasParity hL' (hR hd) hs) h0
  have h4 := (h.hasParity hL hd hs).eq hX (fun i => ⟨x i⟩) fun k => ⟨y k⟩
  have hu : ∑ i, degrees u i = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_empty, Fintype.sum_empty, zero_add]
  have hv : ∑ k, degrees v k = ∑ k, (K k).degree (s k) := by
    rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
    exact Finset.sum_congr rfl fun k _ => hK k _ _
  rw [hu, hv, zero_add] at h2
  rw [h2]
  convert hL using 1
  linear_combination -h4 - h3

end Bordism

end FurtherProofs.Orbifold
