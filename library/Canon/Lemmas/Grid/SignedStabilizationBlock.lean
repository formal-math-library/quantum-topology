/-
The signed rectangle-counting operators of a stabilized grid diagram and the states through the
central point of the block.
-/
import Canon.Lemmas.Grid.SignedColumnExpansion
import Canon.Lemmas.Grid.StabilizationBlock

/-!
# Stabilization: signed counts of rectangles and the central point of the block

The statements of `Canon.Lemmas.Grid.StabilizationBlock` about the operators counting empty
rectangles hold for the operators counting them with signs (`Grid.Diagram.signedCountOp` and
`Grid.Diagram.signedCountOpThrough`), for every function giving a sign to every empty rectangle:
whether an operator maps the span of the generators through the central point of the block, or
the span of the other generators, into one of these spans, or vanishes on it, depends only on
the rectangles that are counted.

As there, `u₀ + 1 = v₀` and `g₀ + 1 = h₀`, the block consists of the four cells around the point
`(v₀, h₀)`, and a state `x` passes through the central point when `x v₀ = h₀`.
-/

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n) {k : Type*} [CommRing k] (S : EmptyRectB n → ℤˣ)

/-- If every empty rectangle counted by `signedCountOp k S Z v` that starts at a state of `A`
ends at a state of `B`, then the operator maps the combinations of generators with state in `A`
to combinations of generators with state in `B`. -/
theorem signedCountOp_mem_supported (Z : Finset (Fin n)) (v : Fin n → ℤ)
    {A B : Set (Equiv.Perm (Fin n))}
    (h : ∀ r : EmptyRectB n, G.ChainCond Z v r.rect.chain → r.src ∈ A → r.tgt ∈ B)
    {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ A}) :
    G.signedCountOp k S Z v z ∈
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ B} := by
  unfold signedCountOp
  rw [Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => ?_)
  split_ifs with hcond
  · have hsrc : r.src = g.1 := (Finset.mem_filter.1 hr).2
    exact Finsupp.single_mem_supported k _ (h r hcond (hsrc ▸ hz hg))
  · exact zero_mem _

/-- If no empty rectangle counted by `signedCountOp k S Z v` starts at a state of `A`, then the
operator vanishes on the combinations of generators with state in `A`. -/
theorem signedCountOp_eq_zero_of_supported (Z : Finset (Fin n)) (v : Fin n → ℤ)
    {A : Set (Equiv.Perm (Fin n))}
    (h : ∀ r : EmptyRectB n, G.ChainCond Z v r.rect.chain → r.src ∉ A)
    {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ A}) :
    G.signedCountOp k S Z v z = 0 := by
  unfold signedCountOp
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  beta_reduce
  rw [Finset.sum_eq_zero, smul_zero]
  intro r hr
  have hsrc : r.src = g.1 := (Finset.mem_filter.1 hr).2
  rw [if_neg]
  exact fun hcond => h r hcond (hsrc ▸ hz hg)

/-- If every empty rectangle counted by `signedCountOpThrough k S p v` that starts at a state of
`A` ends at a state of `B`, then the operator maps the combinations of generators with state in
`A` to combinations of generators with state in `B`. -/
theorem signedCountOpThrough_mem_supported (p : Fin n) (v : Fin n → ℤ)
    {A B : Set (Equiv.Perm (Fin n))}
    (h : ∀ r : EmptyRectB n, G.ThroughCond p v r.rect.chain → r.src ∈ A → r.tgt ∈ B)
    {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ A}) :
    G.signedCountOpThrough k S p v z ∈
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ B} := by
  unfold signedCountOpThrough
  rw [Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => ?_)
  split_ifs with hcond
  · have hsrc : r.src = g.1 := (Finset.mem_filter.1 hr).2
    exact Finsupp.single_mem_supported k _ (h r hcond (hsrc ▸ hz hg))
  · exact zero_mem _

/-- If no empty rectangle counted by `signedCountOpThrough k S p v` starts at a state of `A`,
then the operator vanishes on the combinations of generators with state in `A`. -/
theorem signedCountOpThrough_eq_zero_of_supported (p : Fin n) (v : Fin n → ℤ)
    {A : Set (Equiv.Perm (Fin n))}
    (h : ∀ r : EmptyRectB n, G.ThroughCond p v r.rect.chain → r.src ∉ A)
    {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ A}) :
    G.signedCountOpThrough k S p v z = 0 := by
  unfold signedCountOpThrough
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  beta_reduce
  rw [Finset.sum_eq_zero, smul_zero]
  intro r hr
  have hsrc : r.src = g.1 := (Finset.mem_filter.1 hr).2
  rw [if_neg]
  exact fun hcond => h r hcond (hsrc ▸ hz hg)

section Block

variable {G} {u₀ v₀ g₀ h₀ p : Fin n} {Z : Finset (Fin n)}
  {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}

/-- `X`s at the north-west and south-east cells: the signed count of the rectangles without `X`
maps the span of the generators off the central point to itself. -/
theorem signedCountOp_zero_mem_supported_ne (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hNW : G.X u₀ = h₀) (hSE : G.X v₀ = g₀)
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ ≠ h₀}) :
    G.signedCountOp k S Z 0 z ∈
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ ≠ h₀} :=
  G.signedCountOp_mem_supported S Z 0 (A := {x | x v₀ ≠ h₀}) (B := {x | x v₀ ≠ h₀})
    (fun _ h hs ht => hs (src_apply_eq_of_chainCond_zero hu hg hNW hSE h ht)) hz

/-- `X`s at the north-west and south-east cells, one of them the `X` of the column `p`: the
signed count of the rectangles whose only `X` is that of the column `p` vanishes on the span of
the generators through the central point. -/
theorem signedCountOp_single_eq_zero_of_supported_eq (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hNW : G.X u₀ = h₀) (hSE : G.X v₀ = g₀) (hp : p = u₀ ∨ p = v₀)
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ = h₀}) :
    G.signedCountOp k S Z (Pi.single p 1) z = 0 :=
  G.signedCountOp_eq_zero_of_supported S Z (Pi.single p 1) (A := {x | x v₀ = h₀})
    (fun _ h => src_apply_ne_of_chainCond_single hu hg hNW hSE hp h) hz

/-- `X`s at the south-west and north-east cells: the signed count of the rectangles without `X`
maps the span of the generators through the central point to itself. -/
theorem signedCountOp_zero_mem_supported_eq (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hSW : G.X u₀ = g₀) (hNE : G.X v₀ = h₀)
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ = h₀}) :
    G.signedCountOp k S Z 0 z ∈
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ = h₀} :=
  G.signedCountOp_mem_supported S Z 0 (A := {x | x v₀ = h₀}) (B := {x | x v₀ = h₀})
    (fun _ h hs => tgt_apply_eq_of_chainCond_zero hu hg hSW hNE h hs) hz

/-- `X`s at the south-west and north-east cells, one of them the `X` of the column `p`: the
signed count of the rectangles whose only `X` is that of the column `p` takes its values in the
span of the generators off the central point. -/
theorem signedCountOp_single_mem_supported_ne (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hSW : G.X u₀ = g₀) (hNE : G.X v₀ = h₀) (hp : p = u₀ ∨ p = v₀)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G.signedCountOp k S Z (Pi.single p 1) z ∈
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ ≠ h₀} :=
  G.signedCountOp_mem_supported S Z (Pi.single p 1) (A := Set.univ) (B := {x | x v₀ ≠ h₀})
    (fun _ h _ => tgt_apply_ne_of_chainCond_single hu hg hSW hNE hp h)
    (fun _ _ => Set.mem_univ _)

/-- `X`s at the north-west and south-east cells, the `O` of the column `p` at the north-east or
the south-west cell: the signed count of the rectangles without `X` through that `O` vanishes on
the span of the generators off the central point. -/
theorem signedCountOpThrough_zero_eq_zero_of_supported_ne (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hNW : G.X u₀ = h₀) (hSE : G.X v₀ = g₀)
    (hp : (p = v₀ ∧ G.O v₀ = h₀) ∨ (p = u₀ ∧ G.O u₀ = g₀))
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ ≠ h₀}) :
    G.signedCountOpThrough k S p 0 z = 0 :=
  G.signedCountOpThrough_eq_zero_of_supported S p 0 (A := {x | x v₀ ≠ h₀})
    (fun _ h hs =>
      hs (src_apply_eq_and_tgt_apply_ne_of_throughCond_zero hu hg hNW hSE hp h).1) hz

/-- `X`s at the north-west and south-east cells, the `O` of the column `p` at the north-east or
the south-west cell: the signed count of the rectangles without `X` through that `O` takes its
values in the span of the generators off the central point. -/
theorem signedCountOpThrough_zero_mem_supported_ne (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hNW : G.X u₀ = h₀) (hSE : G.X v₀ = g₀)
    (hp : (p = v₀ ∧ G.O v₀ = h₀) ∨ (p = u₀ ∧ G.O u₀ = g₀))
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G.signedCountOpThrough k S p 0 z ∈
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ ≠ h₀} :=
  G.signedCountOpThrough_mem_supported S p 0 (A := Set.univ) (B := {x | x v₀ ≠ h₀})
    (fun _ h _ => (src_apply_eq_and_tgt_apply_ne_of_throughCond_zero hu hg hNW hSE hp h).2)
    (fun _ _ => Set.mem_univ _)

/-- `X`s at the south-west and north-east cells, the `O` of the column `p` at the north-west or
the south-east cell: the signed count of the rectangles without `X` through that `O` vanishes on
the span of the generators through the central point. -/
theorem signedCountOpThrough_zero_eq_zero_of_supported_eq (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hSW : G.X u₀ = g₀) (hNE : G.X v₀ = h₀)
    (hp : (p = u₀ ∧ G.O u₀ = h₀) ∨ (p = v₀ ∧ G.O v₀ = g₀))
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ = h₀}) :
    G.signedCountOpThrough k S p 0 z = 0 :=
  G.signedCountOpThrough_eq_zero_of_supported S p 0 (A := {x | x v₀ = h₀})
    (fun _ h => (tgt_apply_eq_and_src_apply_ne_of_throughCond_zero hu hg hSW hNE hp h).2) hz

/-- `X`s at the south-west and north-east cells, the `O` of the column `p` at the north-west or
the south-east cell: the signed count of the rectangles without `X` through that `O` takes its
values in the span of the generators through the central point. -/
theorem signedCountOpThrough_zero_mem_supported_eq (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hSW : G.X u₀ = g₀) (hNE : G.X v₀ = h₀)
    (hp : (p = u₀ ∧ G.O u₀ = h₀) ∨ (p = v₀ ∧ G.O v₀ = g₀))
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G.signedCountOpThrough k S p 0 z ∈
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ = h₀} :=
  G.signedCountOpThrough_mem_supported S p 0 (A := Set.univ) (B := {x | x v₀ = h₀})
    (fun _ h _ => (tgt_apply_eq_and_src_apply_ne_of_throughCond_zero hu hg hSW hNE hp h).1)
    (fun _ _ => Set.mem_univ _)

/-- The column `p` of the block has its `X` and its `O` in the two rows of the block: the signed
count of the rectangles through that `O` whose only `X` is that of the column `p` vanishes on
the span of the generators through the central point. -/
theorem signedCountOpThrough_single_eq_zero_of_supported_eq (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hp : p = u₀ ∨ p = v₀)
    (hXO : (G.X p = g₀ ∧ G.O p = h₀) ∨ (G.X p = h₀ ∧ G.O p = g₀))
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ = h₀}) :
    G.signedCountOpThrough k S p (Pi.single p 1) z = 0 :=
  G.signedCountOpThrough_eq_zero_of_supported S p (Pi.single p 1) (A := {x | x v₀ = h₀})
    (fun _ h => (src_apply_ne_and_tgt_apply_ne_of_throughCond_single hu hg hp hXO h).1) hz

/-- The column `p` of the block has its `X` and its `O` in the two rows of the block: the signed
count of the rectangles through that `O` whose only `X` is that of the column `p` takes its
values in the span of the generators off the central point. -/
theorem signedCountOpThrough_single_mem_supported_ne (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hp : p = u₀ ∨ p = v₀)
    (hXO : (G.X p = g₀ ∧ G.O p = h₀) ∨ (G.X p = h₀ ∧ G.O p = g₀))
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G.signedCountOpThrough k S p (Pi.single p 1) z ∈
      Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 v₀ ≠ h₀} :=
  G.signedCountOpThrough_mem_supported S p (Pi.single p 1) (A := Set.univ)
    (B := {x | x v₀ ≠ h₀})
    (fun _ h _ => (src_apply_ne_and_tgt_apply_ne_of_throughCond_single hu hg hp hXO h).2)
    (fun _ _ => Set.mem_univ _)

end Block

end Diagram

end Grid
