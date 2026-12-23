import Canon.Lemmas.Jacobi.SymmetrizationAll

/-!
# Sums over the reorderings of a diagram with a coefficient

The sum of the classes of the reorderings of a Jacobi diagram along a list of distinct free
colours, the colours becoming strands, is a multiple of the value of the composite of the
symmetrization maps at these colours. The diagrams of one relation of the space of diagrams have
the same numbers of legs of every colour of the list. So the sum over the reorderings,
multiplied by any function of the list of these numbers, takes equal values on identified
diagrams and respects the AS, IHX, STU and link relations: these are the conditions under which
`Jacobi.TangleSpace.lift` gives a linear map. The coefficient need not be a product over the
colours; for the product of a function of the single numbers these are the statements
`Jacobi.TangleSpace.reorderingSum_iso` and the ones after it.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {S : Type} [DecidableEq S] {k : Type*} [Field k] [CharZero k] {κ κ' : S → SiteKind}
  {l : List S}

omit [CharZero k] in
/-- The sum over the reorderings with the coefficient `1` at every colour is the plain sum of
the classes of the reorderings. -/
theorem reorderingSum_one (κ' : S → SiteKind) (l : List S) (D : TangleDiagram S) :
    reorderingSum κ' l (fun _ => (1 : k)) D = ((D.reorderings l).map fun E => of k κ' E).sum := by
  unfold reorderingSum
  rw [List.map_const', List.prod_replicate, one_pow, one_smul]

variable (hl : l.Nodup) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ l → κ' t = κ t) (g : List ℕ → k)

include hl h hκ

/-- The sum over the reorderings, with a coefficient that is a function of the numbers of legs of
the colours of the list, takes the same value on identified diagrams. -/
theorem smul_sum_reorderings_iso (D E : TangleDiagram S) (hi : TangleDiagram.Iso κ D E) :
    g (l.map E.numLegs) • ((E.reorderings l).map fun F => of k κ' F).sum =
      g (l.map D.numLegs) • ((D.reorderings l).map fun F => of k κ' F).sum := by
  have h1 := reorderingSum_iso hl h hκ (fun _ => (1 : k)) D E hi
  have hn : ∀ s ∈ l, E.numLegs s = D.numLegs s := by
    obtain ⟨f, e, -, he⟩ := hi
    intro s _
    have hp : (κ s).SameLegs (E.legs s) ((D.legs s).map e) := he s
    exact hp.perm.length_eq.trans (List.length_map _)
  rw [reorderingSum_one, reorderingSum_one] at h1
  rw [List.map_congr_left hn, h1]

/-- The sum over the reorderings, with a coefficient that is a function of the numbers of legs of
the colours of the list, changes sign when the cyclic order at a vertex is reversed. -/
theorem smul_sum_reorderings_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3)
    (hij : i ≠ j) :
    g (l.map (D.swapSlots v i j).numLegs) •
        (((D.swapSlots v i j).reorderings l).map fun F => of k κ' F).sum =
      -(g (l.map D.numLegs) • ((D.reorderings l).map fun F => of k κ' F).sum) := by
  have h1 := reorderingSum_swapSlots hl h hκ (fun _ => (1 : k)) D v i j hij
  have hn : (D.swapSlots v i j).numLegs = D.numLegs := rfl
  rw [reorderingSum_one, reorderingSum_one] at h1
  rw [hn, h1, smul_neg]

/-- The sum over the reorderings, with a coefficient that is a function of the numbers of legs of
the colours of the list, respects the IHX relation. -/
theorem smul_sum_reorderings_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    g (l.map D.numLegs) • ((D.reorderings l).map fun F => of k κ' F).sum =
      g (l.map (D.ihxSwap v w 1 hD (by decide)).numLegs) •
          (((D.ihxSwap v w 1 hD (by decide)).reorderings l).map fun F => of k κ' F).sum +
        g (l.map (D.ihxSwap v w 2 hD (by decide)).numLegs) •
          (((D.ihxSwap v w 2 hD (by decide)).reorderings l).map fun F => of k κ' F).sum := by
  have h1 := reorderingSum_ihx hl h hκ (fun _ => (1 : k)) D v w hD hvw
  have hn₁ : (D.ihxSwap v w 1 hD (by decide)).numLegs = D.numLegs := rfl
  have hn₂ : (D.ihxSwap v w 2 hD (by decide)).numLegs = D.numLegs := rfl
  rw [reorderingSum_one, reorderingSum_one, reorderingSum_one] at h1
  rw [hn₁, hn₂, h1, smul_add]

/-- The sum over the reorderings, with a coefficient that is a function of the numbers of legs of
the colours of the list, respects the STU relations at the components of the skeleton that are
there from the start. -/
theorem smul_sum_reorderings_stu (D : TangleDiagram S) (t : S) (l₁ l₂ : List D.L) (p q : D.L)
    (hpq : p ≠ q) (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hD : D.legs t = l₁ ++ p :: q :: l₂) :
    g (l.map (D.fuse p q hpq).numLegs) •
        (((D.fuse p q hpq).reorderings l).map fun F => of k κ' F).sum =
      g (l.map D.numLegs) • ((D.reorderings l).map fun F => of k κ' F).sum -
        g (l.map (D.permLegs (Equiv.swap p q)).numLegs) •
          (((D.permLegs (Equiv.swap p q)).reorderings l).map fun F => of k κ' F).sum := by
  have h1 := reorderingSum_stu hl h hκ (fun _ => (1 : k)) D t l₁ l₂ p q hpq ht hD
  have hq : q ∈ D.legs t := by
    rw [hD]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hn₁ : ∀ s ∈ l, (D.fuse p q hpq).numLegs s = D.numLegs s := by
    intro s hs
    have hst : s ≠ t := by
      rintro rfl
      rw [(h s hs).1] at ht
      rcases ht with ht | ht <;> cases ht
    exact numLegs_fuse_of_notMem D hpq fun hqs => D.legs_disjoint s t hst hqs hq
  have hn₂ : ∀ s ∈ l, (D.permLegs (Equiv.swap p q)).numLegs s = D.numLegs s :=
    fun s _ => List.length_map _
  rw [reorderingSum_one, reorderingSum_one, reorderingSum_one] at h1
  rw [List.map_congr_left hn₁, List.map_congr_left hn₂, h1, smul_sub]

/-- The sum over the reorderings, with a coefficient that is a function of the numbers of legs of
the colours of the list, respects the link relations at the colours that carry them. -/
theorem smul_sum_reorderings_link (D : TangleDiagram S) (t : S) (ℓ : D.L)
    (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t) :
    ∑ v : {v : D.L // v ≠ ℓ},
      (if v.1 ∈ D.legs t then
        g (l.map (D.fuse v.1 ℓ v.2).numLegs) •
          (((D.fuse v.1 ℓ v.2).reorderings l).map fun F => of k κ' F).sum
      else 0) = 0 := by
  have h1 := reorderingSum_link hl h hκ (fun _ => (1 : k)) D t ℓ ht hℓ
  have hn : ∀ (v : {v : D.L // v ≠ ℓ}), ∀ s ∈ l,
      (D.fuse v.1 ℓ v.2).numLegs s = D.numLegs s := by
    intro v s hs
    have hst : s ≠ t := by
      rintro rfl
      rw [(h s hs).1] at ht
      cases ht
    exact numLegs_fuse_of_notMem D v.2 fun hqs => D.legs_disjoint s t hst hqs hℓ
  have h2 := congrArg (fun x => g (l.map D.numLegs) • x) h1
  simp only [Finset.smul_sum, smul_zero] at h2
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h2
  split_ifs
  · rw [List.map_congr_left (hn v), reorderingSum_one]
  · rw [smul_zero]

end TangleSpace

end Jacobi

end
