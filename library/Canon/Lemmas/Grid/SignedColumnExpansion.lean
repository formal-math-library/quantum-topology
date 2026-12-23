/-
The signed rectangle-counting operators of a grid diagram, expanded in the variable of one column.
-/
import Canon.Lemmas.Grid.ColumnExpansion
import Canon.Lemmas.Grid.SignedCountOp

/-!
# Expanding the signed counting operators in the variable of one column

Let `G` be a grid diagram, `p` one of its columns and `S` a function giving a sign to every empty
rectangle.  Every operator `Grid.Diagram.signedCountOp` counting empty rectangles with signs is
the sum of the operator counting the rectangles without the `O` of the column `p` and of the
variable `U_p` times the operator `Grid.Diagram.signedCountOpThrough` counting the rectangles
through that `O`, with `U_p` left out of their weight (`Grid.Diagram.signedCountOp_empty_eq_add`).

Let `∂₀`, `H₀` count the rectangles without `X`, respectively through the `X` of the column `p`
only, that avoid the `O` of `p`, and `∂₁`, `H₁` those through that `O`; let `q` be the column of
the `O` in the row of the `X` of `p`.  For signs that can serve over the ring of coefficients
(`Grid.IsSignFunction`: those of a sign assignment, or any signs when `2 = 0`), the coefficient
of `U_p` in `∂ ∘ ∂ = 0` and the coefficients of `1` and of `U_p` in
`∂ ∘ H + H ∘ ∂ = U_q - U_p` are:

* `Grid.Diagram.signedCountOp_comp_signedCountOpThrough_add`: `∂₀ ∘ ∂₁ + ∂₁ ∘ ∂₀ = 0`;
* `Grid.Diagram.signedCountOp_singleton_homotopy`: `∂₀ ∘ H₀ + H₀ ∘ ∂₀ = U_q`;
* `Grid.Diagram.signedCountOpThrough_homotopy`: `∂₀ ∘ H₁ + H₁ ∘ ∂₀ + ∂₁ ∘ H₀ + H₀ ∘ ∂₁ = -1`.

With all signs equal to `1`, in characteristic two, these are the identities of
`Canon.Lemmas.Grid.ColumnExpansion`.  They are the identities behind the invariance of grid
homology with integer coefficients under stabilization, where `p` is the new column.
-/

open Finset

namespace Grid

variable {n : ℕ}

section RectOp

variable (k : Type*) [CommRing k]

open Classical in
/-- The operator sending the generator `U^m x` to the sum of `S r · U^(m + ε(r)) y` over the
empty rectangles `r` from `x` to `y` whose 2-chain satisfies `P`. -/
private noncomputable def signedRectOp (S : EmptyRectB n → ℤˣ) (P : (Fin n × Fin n → ℤ) → Prop)
    (ε : (Fin n × Fin n → ℤ) → Fin n → ℕ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.linearCombination k fun g =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1),
      if P r.rect.chain then
        Finsupp.single (r.tgt, g.2 + ε r.rect.chain) (((S r : ℤˣ) : ℤ) : k)
      else 0

variable {k}

open Classical in
private theorem signedRectOp_single (S : EmptyRectB n → ℤˣ) (P : (Fin n × Fin n → ℤ) → Prop)
    (ε : (Fin n × Fin n → ℤ) → Fin n → ℕ) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (c : k) :
    signedRectOp k S P ε (Finsupp.single g c) =
      c • ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1),
        if P r.rect.chain then
          Finsupp.single (r.tgt, g.2 + ε r.rect.chain) (((S r : ℤˣ) : ℤ) : k)
        else 0 := by
  rw [signedRectOp, Finsupp.linearCombination_single]

open Classical in
private theorem signedRectOp_signedRectOp_single (S : EmptyRectB n → ℤˣ)
    (P₁ P₂ : (Fin n × Fin n → ℤ) → Prop) (ε₁ ε₂ : (Fin n × Fin n → ℤ) → Fin n → ℕ)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    signedRectOp k S P₂ ε₂ (signedRectOp k S P₁ ε₁ (Finsupp.single (x, m) 1)) =
      ∑ r₁ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          ((S r₁ * S r₂ : ℤˣ) : ℤ) •
            (if P₁ r₁.rect.chain ∧ P₂ r₂.rect.chain then
              (Finsupp.single (r₂.tgt, m + ε₁ r₁.rect.chain + ε₂ r₂.rect.chain) (1 : k) :
                (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
            else 0) := by
  rw [signedRectOp_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  by_cases h1 : P₁ r₁.rect.chain
  · rw [if_pos h1, signedRectOp_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    by_cases h2 : P₂ r₂.rect.chain
    · rw [if_pos h2, if_pos ⟨h1, h2⟩, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
        zsmul_eq_mul, mul_one]
      push_cast
      rfl
    · rw [if_neg h2, if_neg fun h => h2 h.2, smul_zero, smul_zero]
  · rw [if_neg h1, map_zero]
    symm
    refine Finset.sum_eq_zero fun r₂ _ => ?_
    rw [if_neg fun h => h1 h.1, smul_zero]

open Classical in
/-- A sum of composites of two signed counting operators, such that the pairs of rectangles
counted are exactly the decompositions of the domains satisfying `R`, each counted once, reduces
to the thin annuli satisfying `R`: the horizontal ones with the sign `+`, the vertical ones with
the sign `-`. -/
private theorem sum_signedRectOp_comp_single {S : EmptyRectB n → ℤˣ}
    (hS : (∀ m : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k, m + m = 0) ∨
      ∃ T : SignAssignment n, T.sign = S)
    {ι : Type*} (s : Finset ι)
    (P₁ P₂ : ι → (Fin n × Fin n → ℤ) → Prop) (R : (Fin n × Fin n → ℤ) → Prop)
    (ε : (Fin n × Fin n → ℤ) → Fin n → ℕ)
    (hε : ∀ ch₁ ch₂ : Fin n × Fin n → ℤ, (∀ q, ch₁ q = 0 ∨ ch₁ q = 1) →
      (∀ q, ch₂ q = 0 ∨ ch₂ q = 1) → ε (ch₁ + ch₂) = ε ch₁ + ε ch₂)
    (hR : ∀ ch₁ ch₂ : Fin n × Fin n → ℤ, (∀ q, ch₁ q = 0 ∨ ch₁ q = 1) →
      (∀ q, ch₂ q = 0 ∨ ch₂ q = 1) → (R (ch₁ + ch₂) ↔ ∃ i ∈ s, P₁ i ch₁ ∧ P₂ i ch₂))
    (hu : ∀ ch : Fin n × Fin n → ℤ, ∀ i ∈ s, ∀ j ∈ s, P₁ i ch → P₁ j ch → i = j)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    ∑ i ∈ s, signedRectOp k S (P₂ i) ε (signedRectOp k S (P₁ i) ε (Finsupp.single (x, m) 1)) =
      ∑ i : Fin n,
        ((if R (hAnnulus i (finRotate n i)) then
            Finsupp.single (x, m + ε (hAnnulus i (finRotate n i))) (1 : k) else 0) -
          (if R (vAnnulus i (finRotate n i)) then
            Finsupp.single (x, m + ε (vAnnulus i (finRotate n i))) (1 : k) else 0)) := by
  have key := sum_juxt_of_add_self_or_signAssignment S hS
    (fun ch z => if R ch then Finsupp.single (z, m + ε ch) (1 : k) else 0) x
  rw [← key]
  simp only [signedRectOp_signedRectOp_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  have h1 := RectB.chain_eq_zero_or_eq_one r₁.rect
  have h2 := RectB.chain_eq_zero_or_eq_one r₂.rect
  change _ = if R (r₁.rect.chain + r₂.rect.chain) then
    Finsupp.single (r₂.tgt, m + ε (r₁.rect.chain + r₂.rect.chain)) (1 : k) else 0
  rw [hε _ _ h1 h2, add_assoc]
  by_cases hR' : R (r₁.rect.chain + r₂.rect.chain)
  · obtain ⟨i, hi, hP⟩ := (hR _ _ h1 h2).1 hR'
    rw [if_pos hR', Finset.sum_eq_single_of_mem i hi, if_pos hP]
    intro j hj hji
    rw [if_neg]
    intro hP'
    exact hji (hu _ j hj i hi hP'.1 hP.1)
  · rw [if_neg hR']
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_neg]
    intro hP
    exact hR' ((hR _ _ h1 h2).2 ⟨i, hi, hP⟩)

end RectOp

namespace Diagram

variable (G : Diagram n) (k : Type*) [CommRing k]

/-- The operator sending the generator `U^m x` to the sum of `S r · U^(m + O(r) - e_p) y` over
the empty rectangles `r` from `x` to `y` that have multiplicities `v` at the `X`s and contain the
`O` of the column `p`: the rectangles through that `O` are counted with their signs and without
its variable. -/
noncomputable def signedCountOpThrough (S : EmptyRectB n → ℤˣ) (p : Fin n) (v : Fin n → ℤ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.linearCombination k fun g =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1),
      if G.ThroughCond p v r.rect.chain then
        Finsupp.single (r.tgt, g.2 + G.reducedExponent p r.rect.chain) (((S r : ℤˣ) : ℤ) : k)
      else 0

variable {k}

/-- The value of `signedCountOpThrough` on a generator. -/
theorem signedCountOpThrough_single (S : EmptyRectB n → ℤˣ) (p : Fin n) (v : Fin n → ℤ)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (a : k) :
    G.signedCountOpThrough k S p v (Finsupp.single g a) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1),
        if G.ThroughCond p v r.rect.chain then
          Finsupp.single (r.tgt, g.2 + G.reducedExponent p r.rect.chain)
            (a * (((S r : ℤˣ) : ℤ) : k))
        else 0 := by
  rw [signedCountOpThrough, Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [Finsupp.smul_single, smul_eq_mul]
  · rw [smul_zero]

/-- **Expansion in the variable of a column.**  The operator counting with signs the rectangles
with multiplicities `v` at the `X`s is the operator counting those without the `O` of the column
`p` plus `U_p` times the operator counting those through that `O`. -/
theorem signedCountOp_empty_eq_add (S : EmptyRectB n → ℤˣ) (p : Fin n) (v : Fin n → ℤ) :
    G.signedCountOp k S ∅ v =
      G.signedCountOp k S {p} v +
        MonomialGenerators.mulVar k (Equiv.Perm (Fin n)) p ∘ₗ G.signedCountOpThrough k S p v := by
  apply Finsupp.lhom_ext
  intro g c
  rw [LinearMap.add_apply, LinearMap.comp_apply, signedCountOp_single, signedCountOp_single,
    signedCountOpThrough_single, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hX : (fun i => r.rect.chain (i, G.X i)) = v
  · rcases r.rect.chain_eq_zero_or_eq_one (p, G.O p) with h0 | h1
    · have hc : G.ChainCond {p} v r.rect.chain :=
        ⟨hX, fun i hi => by rw [Finset.mem_singleton.1 hi]; exact h0⟩
      have ht : ¬ G.ThroughCond p v r.rect.chain := fun h => by
        rw [h.2] at h0
        exact one_ne_zero h0
      rw [if_pos ⟨hX, fun i hi => absurd hi (Finset.notMem_empty i)⟩, if_pos hc, if_neg ht,
        map_zero, add_zero]
    · have hc : ¬ G.ChainCond {p} v r.rect.chain := fun h => by
        rw [h.2 p (Finset.mem_singleton_self p)] at h1
        exact zero_ne_one h1
      have ht : G.ThroughCond p v r.rect.chain := ⟨hX, h1⟩
      rw [if_pos ⟨hX, fun i hi => absurd hi (Finset.notMem_empty i)⟩, if_neg hc, if_pos ht,
        zero_add, MonomialGenerators.mulVar_single, chainExponent_eq_reducedExponent_add ht,
        add_assoc]
  · rw [if_neg fun h => hX h.1, if_neg fun h => hX h.1, if_neg fun h => hX h.1, map_zero,
      add_zero]

/-- The operators counting with signs the rectangles through the `O` of a column commute with
multiplication by the variables. -/
theorem mulVar_comp_signedCountOpThrough (S : EmptyRectB n → ℤˣ) (p : Fin n) (v : Fin n → ℤ)
    (j : Fin n) :
    MonomialGenerators.mulVar k (Equiv.Perm (Fin n)) j ∘ₗ G.signedCountOpThrough k S p v =
      G.signedCountOpThrough k S p v ∘ₗ MonomialGenerators.mulVar k (Equiv.Perm (Fin n)) j := by
  apply Finsupp.lhom_ext
  intro g c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MonomialGenerators.mulVar_single,
    signedCountOpThrough_single, signedCountOpThrough_single, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [MonomialGenerators.mulVar_single, add_right_comm]
  · rw [map_zero]

/-- The operators counting with signs the rectangles through the `O` of the column `p` are
homogeneous: the rectangles with multiplicities `v` at the `X`s, counted without the variable of
`p`, raise the Maslov grading by one and change the Alexander grading of a component by minus the
sum of `v` over its columns, plus one for the component of `p`. -/
theorem signedCountOpThrough_mem_piece (S : EmptyRectB n → ℤˣ) (p : Fin n) (v : Fin n → ℤ)
    (g : ℤ × (G.Component → ℚ)) (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (hc : c ∈ MonomialGenerators.piece k G.generatorDegree ∅ g) :
    G.signedCountOpThrough k S p v c ∈ MonomialGenerators.piece k G.generatorDegree ∅
      (g + (1, fun comp => -∑ i ∈ G.columns comp, (v i : ℚ)) + (0, Pi.single (G.comp p) 1)) := by
  unfold signedCountOpThrough
  rw [Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => ?_)
  split_ifs with hcond
  · obtain ⟨-, hqdeg⟩ := hc hq
    have hsrc : r.src = q.1 := (Finset.mem_filter.1 hr).2
    have he := G.coe_chainExponent_chain r.rect
    refine Finsupp.single_mem_supported k _ ⟨fun i hi => absurd hi (Finset.notMem_empty i), ?_⟩
    have h1 := G.generatorDegree_add_single p (r.tgt, q.2 + G.reducedExponent p r.rect.chain)
    have h2 : G.generatorDegree (r.tgt, q.2 + G.chainExponent r.rect.chain) =
        g + (-1, fun comp => -∑ i ∈ G.columns comp, (v i : ℚ)) := by
      rw [← hqdeg]
      unfold generatorDegree
      refine Prod.ext ?_ (funext fun comp => ?_)
      · have hM := G.maslov_src r
        rw [hsrc] at hM
        simp only [Prod.fst_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, he]
        linarith
      · have hA := G.alexander_src_sub_tgt r comp
        rw [hsrc] at hA
        have hX : ∀ i, r.rect.chain (i, G.X i) = v i := fun i => congrFun hcond.1 i
        have he' : ∀ i, ((G.chainExponent r.rect.chain i : ℕ) : ℚ) =
            ((r.rect.chain (i, G.O i) : ℤ) : ℚ) := fun i => by rw [← he i]; rfl
        simp only [Prod.snd_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, he']
        simp only [hX, Int.cast_sum, Int.cast_sub, Finset.sum_sub_distrib] at hA
        linarith
    rw [add_assoc, ← chainExponent_eq_reducedExponent_add hcond, h2] at h1
    have h3 : G.generatorDegree (r.tgt, q.2 + G.reducedExponent p r.rect.chain) =
        g + (-1, fun comp => -∑ i ∈ G.columns comp, (v i : ℚ)) -
          (-2, -Pi.single (G.comp p) 1) := eq_sub_of_add_eq h1.symm
    change G.generatorDegree (r.tgt, q.2 + G.reducedExponent p r.rect.chain) = _
    rw [h3]
    refine Prod.ext ?_ (funext fun comp => ?_)
    · simp only [Prod.fst_add, Prod.fst_sub]
      ring
    · simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
  · exact zero_mem _

open Classical in
private theorem signedCountOp_singleton_eq_signedRectOp (S : EmptyRectB n → ℤˣ) (p : Fin n)
    (v : Fin n → ℤ) :
    G.signedCountOp k S {p} v = signedRectOp k S (G.ChainCond {p} v) (G.reducedExponent p) := by
  apply Finsupp.lhom_ext
  intro g c
  rw [signedCountOp_single, signedRectOp_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : G.ChainCond {p} v r.rect.chain
  · rw [if_pos h, if_pos h, chainExponent_eq_reducedExponent h, Finsupp.smul_single, smul_eq_mul]
  · rw [if_neg h, if_neg h, smul_zero]

open Classical in
private theorem signedCountOpThrough_eq_signedRectOp (S : EmptyRectB n → ℤˣ) (p : Fin n)
    (v : Fin n → ℤ) :
    G.signedCountOpThrough k S p v =
      signedRectOp k S (G.ThroughCond p v) (G.reducedExponent p) := by
  apply Finsupp.lhom_ext
  intro g c
  rw [signedCountOpThrough_single, signedRectOp_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : G.ThroughCond p v r.rect.chain
  · rw [if_pos h, if_pos h, Finsupp.smul_single, smul_eq_mul]
  · rw [if_neg h, if_neg h, smul_zero]

variable {S : EmptyRectB n → ℤˣ}

/-- Signs that can serve over `k` are those of a sign assignment, or the chains over `k` are
their own opposites. -/
private theorem add_self_or_signAssignment (hS : IsSignFunction k S) :
    (∀ m : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k, m + m = 0) ∨
      ∃ T : SignAssignment n, T.sign = S := by
  rcases hS with h2 | hT
  · exact Or.inl fun m => by rw [← two_smul k m, h2, zero_smul]
  · exact Or.inr hT

/-- **The coefficient of `U_p` in `∂ ∘ ∂ = 0`.**  For signs that can serve over `k`, the part of
the differential of the associated graded complex that avoids the `O` of the column `p`
anticommutes with the part through that `O`. -/
theorem signedCountOp_comp_signedCountOpThrough_add (hS : IsSignFunction k S) (p : Fin n) :
    G.signedCountOp k S {p} 0 ∘ₗ G.signedCountOpThrough k S p 0
        + G.signedCountOpThrough k S p 0 ∘ₗ G.signedCountOp k S {p} 0 = 0 := by
  classical
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ a
  rw [single_eq_smul_single_one, map_smul, LinearMap.zero_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, signedCountOp_singleton_eq_signedRectOp,
    signedCountOpThrough_eq_signedRectOp]
  have key := sum_signedRectOp_comp_single (k := k) (add_self_or_signAssignment hS)
    (Finset.univ : Finset Bool)
    (fun b => if b then G.ThroughCond p 0 else G.ChainCond {p} 0)
    (fun b => if b then G.ChainCond {p} 0 else G.ThroughCond p 0)
    (G.ThroughCond p 0) (G.reducedExponent p) (fun _ _ h₁ h₂ => reducedExponent_add h₁ h₂)
    (fun ch₁ ch₂ h₁ h₂ => by
      rw [G.throughCond_add_zero h₁ h₂]
      simp only [Finset.mem_univ, true_and, Bool.exists_bool, Bool.false_eq_true, if_false,
        if_true]
      exact or_comm)
    (fun ch i _ j _ hi hj => by
      cases i <;> cases j <;> simp only [Bool.false_eq_true, if_false, if_true] at hi hj
      · rfl
      · exact absurd hi (G.not_chainCond_of_throughCond hj)
      · exact absurd hj (G.not_chainCond_of_throughCond hi)
      · rfl) x m
  rw [Fintype.sum_bool] at key
  simp only [Bool.false_eq_true, if_false, if_true] at key
  rw [key, Finset.sum_eq_zero, smul_zero]
  intro i _
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact absurd (G.two_le_of_column i) (not_le.2 hn)
  · rw [if_neg, if_neg, sub_zero]
    · rw [G.throughCond_vAnnulus hn]
      rintro ⟨h, -⟩
      have h1 := congrFun h i
      rw [Pi.zero_apply, Pi.single_eq_same] at h1
      exact zero_ne_one h1
    · rw [G.throughCond_hAnnulus hn]
      rintro ⟨h, -⟩
      have h1 := congrFun h (G.X.symm i)
      rw [Pi.zero_apply, Pi.single_eq_same] at h1
      exact zero_ne_one h1

/-- **The coefficient of `U_p` in the homotopy formula.**  For signs that can serve over `k`,
let `∂₀`, `H₀` count the empty rectangles without `X`, respectively through the `X` of the column
`p` only, that avoid the `O` of the column `p`, and `∂₁`, `H₁` those that contain that `O`,
counted without its variable.  Then `∂₀ ∘ H₁ + H₁ ∘ ∂₀ + ∂₁ ∘ H₀ + H₀ ∘ ∂₁` is minus the
identity: the only annulus counted is the column `p`, a vertical one. -/
theorem signedCountOpThrough_homotopy (hS : IsSignFunction k S) (p : Fin n) :
    G.signedCountOp k S {p} 0 ∘ₗ G.signedCountOpThrough k S p (Pi.single p 1)
        + G.signedCountOpThrough k S p (Pi.single p 1) ∘ₗ G.signedCountOp k S {p} 0
        + G.signedCountOpThrough k S p 0 ∘ₗ G.signedCountOp k S {p} (Pi.single p 1)
        + G.signedCountOp k S {p} (Pi.single p 1) ∘ₗ G.signedCountOpThrough k S p 0 =
      -LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ a
  rw [single_eq_smul_single_one, map_smul, map_smul]
  congr 1
  simp only [LinearMap.add_apply, LinearMap.comp_apply, signedCountOp_singleton_eq_signedRectOp,
    signedCountOpThrough_eq_signedRectOp, LinearMap.neg_apply, LinearMap.id_apply]
  have key := sum_signedRectOp_comp_single (k := k) (add_self_or_signAssignment hS)
    (Finset.univ : Finset (Bool × Bool))
    (fun b => if b.1 then (if b.2 then G.ThroughCond p (Pi.single p 1) else G.ChainCond {p} 0)
      else (if b.2 then G.ChainCond {p} (Pi.single p 1) else G.ThroughCond p 0))
    (fun b => if b.1 then (if b.2 then G.ChainCond {p} 0 else G.ThroughCond p (Pi.single p 1))
      else (if b.2 then G.ThroughCond p 0 else G.ChainCond {p} (Pi.single p 1)))
    (G.ThroughCond p (Pi.single p 1)) (G.reducedExponent p)
    (fun _ _ h₁ h₂ => reducedExponent_add h₁ h₂)
    (fun ch₁ ch₂ h₁ h₂ => by
      rw [G.throughCond_add_single h₁ h₂]
      simp only [Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool, Bool.false_eq_true,
        if_false, if_true]
      tauto)
    (fun ch i _ j _ hi hj => by
      have hne : (Pi.single p 1 : Fin n → ℤ) ≠ 0 := fun h => by
        have h1 := congrFun h p
        rw [Pi.single_eq_same, Pi.zero_apply] at h1
        exact one_ne_zero h1
      obtain ⟨i1, i2⟩ := i
      obtain ⟨j1, j2⟩ := j
      cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
        simp only [Bool.false_eq_true, if_false, if_true] at hi hj <;>
        first
          | rfl
          | exact absurd hi (G.not_chainCond_of_throughCond hj)
          | exact absurd hj (G.not_chainCond_of_throughCond hi)
          | exact absurd (hi.1.symm.trans hj.1) hne
          | exact absurd (hj.1.symm.trans hi.1) hne) x m
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at key
  simp only [Bool.false_eq_true, if_false, if_true] at key
  have hn := G.two_le_of_column p
  refine Eq.trans ?_ (key.trans ?_)
  · abel
  · rw [Fintype.sum_eq_single p]
    · rw [if_neg, zero_sub, if_pos ((G.throughCond_vAnnulus hn p _ p).2 ⟨rfl, rfl⟩)]
      · congr 3
        funext i
        unfold reducedExponent
        by_cases hi : i = p
        · subst hi
          rw [Pi.add_apply, Function.update_self, add_zero]
        · rw [Pi.add_apply, Function.update_of_ne hi, G.chainExponent_vAnnulus hn,
            Pi.single_eq_of_ne hi, add_zero]
      · rw [G.throughCond_hAnnulus hn]
        rintro ⟨h1, h2⟩
        have h3 := (single_one_eq_single_one_iff p (G.X.symm p)).1 h1
        rw [Equiv.eq_symm_apply] at h3
        exact G.O_ne_X p (h2.trans h3.symm)
    · intro i hi
      rw [if_neg, if_neg, sub_zero]
      · rw [G.throughCond_vAnnulus hn]
        rintro ⟨-, h⟩
        exact hi h.symm
      · rw [G.throughCond_hAnnulus hn]
        rintro ⟨h1, h2⟩
        have h3 := (single_one_eq_single_one_iff p (G.X.symm i)).1 h1
        rw [Equiv.eq_symm_apply] at h3
        exact G.O_ne_X p (h2.trans h3.symm)

/-- **The homotopy formula without the `O` of the column.**  For signs that can serve over `k`,
on the complex in which the variable of the column `p` is set to zero, the operator counting the
rectangles through the `X` of the column `p` is a null-homotopy of the variable of the `O` in the
row of that `X`. -/
theorem signedCountOp_singleton_homotopy (hS : IsSignFunction k S) (p : Fin n) :
    G.signedCountOp k S {p} 0 ∘ₗ G.signedCountOp k S {p} (Pi.single p 1)
        + G.signedCountOp k S {p} (Pi.single p 1) ∘ₗ G.signedCountOp k S {p} 0 =
      MonomialGenerators.mulVar k (Equiv.Perm (Fin n)) (G.O.symm (G.X p)) := by
  have hne : G.O.symm (G.X p) ∉ ({p} : Finset (Fin n)) := fun h => by
    rw [Finset.mem_singleton, Equiv.symm_apply_eq] at h
    exact G.O_ne_X p h.symm
  rw [signedCountOp_homotopy G hS]
  unfold blockedMulVar
  rw [if_neg hne, if_pos (Finset.mem_singleton_self p)]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sub_apply, LinearMap.zero_apply, sub_zero]

end Diagram

end Grid
