/-
Operators on the associated graded grid complex counting empty rectangles with prescribed
2-chains and coefficients.
-/
import Canon.Lemmas.Grid.CommutationBridge

/-!
# Counting empty rectangles with prescribed 2-chains and coefficients

The operator `Grid.Diagram.weightedChainOp` counts empty rectangles with a coefficient `w r`
for every empty rectangle `r`, a 2-chain attached to it, and a set `B` of columns whose `X` may
not lie in the 2-chain of a counted rectangle: it sends the generator `U^m x` to the sum, over the
empty rectangles `r` from `x` to `y` that satisfy a condition and whose attached 2-chain `C`
contains no `X` of a column of `B`, of `w r • U^(m + O(C)) y`, where `O(C)` is the vector of the
multiplicities of `C` at the `O`s.

With the signs of a sign assignment and the 2-chains of the rectangles this is the operator
`Grid.Diagram.rectOp`: for `B` the set of all columns the differential of the associated graded
complex over any ring (`Grid.Diagram.blockedBoundary_empty_eq_rectOp`), and for `B` empty the
count of all empty rectangles.  With the 2-chains of pentagons and hexagons and suitable signs
it gives the maps of a commutation.

## Main results

* `Grid.Diagram.weightedChainOp_weightedChainOp_single`: the composite of two such operators as
  a sum over the juxtapositions of two empty rectangles; the coefficients multiply.
* `Grid.Diagram.mulVar_comp_weightedChainOp`: they commute with the variables.
* `Grid.Diagram.weightedChainOp_of_mul`: the operators of a diagram with permuted columns.
* `Grid.Diagram.lhom_ext_single_one`: two linear maps on the generators `U^m x` agree if they
  agree on the generators with coefficient one.
-/

namespace Grid

namespace Diagram

open MonomialGenerators

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-- The generator `U^(m + O(C)) z` if the 2-chain `C` contains no `X` of a column of `B`, and
zero otherwise; `O(C)` is the vector of the multiplicities of `C` at the `O`s. -/
noncomputable def chainTermOn (B : Finset (Fin n)) (m : Fin n → ℕ) (C : Fin n × Fin n → ℤ)
    (z : Equiv.Perm (Fin n)) : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k :=
  if ∀ c ∈ B, C (c, G.X c) = 0 then Finsupp.single (z, m + G.chainExponent C) 1 else 0

/-- The operator sending the generator `U^m x` to the sum of `w r • U^(m + O(ch r)) y` over the
empty rectangles `r` from `x` to `y` that satisfy `cond` and whose 2-chain `ch r` contains no
`X` of a column of `B`. -/
noncomputable def weightedChainOp (B : Finset (Fin n)) (w : EmptyRectB n → k)
    (cond : RectB n → Prop) [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.linearCombination k fun g =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1),
      if cond r.rect then w r • G.chainTermOn k B g.2 (ch r.rect) r.tgt else 0

/-- The signed count of the empty rectangles that contain no `X` of a column of `B`, on the free
module on the generators `U^m x`: for `B` the set of all columns the differential of the
associated graded complex, for `B` empty the count of all empty rectangles. -/
noncomputable def rectOp (S : EmptyRectB n → ℤˣ) (B : Finset (Fin n)) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  G.weightedChainOp k B (fun r => (((S r : ℤˣ) : ℤ) : k)) (fun _ => True) RectB.chain

variable {k}

/-- The value of `weightedChainOp` on a generator. -/
theorem weightedChainOp_single (B : Finset (Fin n)) (w : EmptyRectB n → k) (cond : RectB n → Prop)
    [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ) (x : Equiv.Perm (Fin n))
    (m : Fin n → ℕ) :
    G.weightedChainOp k B w cond ch (Finsupp.single (x, m) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if cond r.rect then w r • G.chainTermOn k B m (ch r.rect) r.tgt else 0 := by
  rw [weightedChainOp, Finsupp.linearCombination_single, one_smul]

/-- The signed count of rectangles of the associated graded complex is the signed count of the
empty rectangles that contain no `X` at all. -/
theorem blockedBoundary_empty_eq_rectOp (S : EmptyRectB n → ℤˣ) :
    G.blockedBoundary k S ∅ = G.rectOp k S Finset.univ := by
  unfold blockedBoundary rectOp weightedChainOp
  congr 1
  funext g
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold chainTermOn
  by_cases h1 : r.src = g.1
  · by_cases h2 : ∀ i, r.rect.chain (i, G.X i) = 0
    · rw [if_pos ⟨h1, h2, fun i hi => absurd hi (Finset.notMem_empty i)⟩, if_pos h1,
        if_pos trivial, if_pos fun c _ => h2 c, Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl
    · rw [if_neg fun h => h2 h.2.1, if_pos h1, if_pos trivial,
        if_neg fun h => h2 fun c => h c (Finset.mem_univ c), smul_zero]
  · rw [if_neg fun h => h1 h.1, if_neg h1]

/-- Opposite coefficients give the opposite operator. -/
theorem weightedChainOp_neg (B : Finset (Fin n)) (w : EmptyRectB n → k) (cond : RectB n → Prop)
    [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ) :
    G.weightedChainOp k B (fun r => -w r) cond ch = -G.weightedChainOp k B w cond ch := by
  apply Finsupp.lhom_ext
  intro g c
  have hc : (Finsupp.single g c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) =
      c • Finsupp.single (g.1, g.2) 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hc, map_smul, map_smul, LinearMap.neg_apply, weightedChainOp_single,
    weightedChainOp_single, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : cond r.rect
  · rw [if_pos h, if_pos h, neg_smul]
  · rw [if_neg h, if_neg h, neg_zero]

/-- The operators `weightedChainOp` commute with multiplication by the variables. -/
theorem mulVar_comp_weightedChainOp (B : Finset (Fin n)) (w : EmptyRectB n → k)
    (cond : RectB n → Prop) [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ) (l : Fin n) :
    mulVar k (Equiv.Perm (Fin n)) l ∘ₗ G.weightedChainOp k B w cond ch =
      G.weightedChainOp k B w cond ch ∘ₗ mulVar k (Equiv.Perm (Fin n)) l := by
  apply Finsupp.lhom_ext
  intro g c
  obtain ⟨x, m⟩ := g
  have hc : ∀ m' : Fin n → ℕ, (Finsupp.single (x, m') c :
      (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) = c • Finsupp.single (x, m') 1 := fun m' => by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single, hc, hc, map_smul, map_smul,
    map_smul, weightedChainOp_single, weightedChainOp_single, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : cond r.rect
  · rw [if_pos h, if_pos h, map_smul]
    congr 1
    unfold chainTermOn
    by_cases h0 : ∀ c ∈ B, ch r.rect (c, G.X c) = 0
    · rw [if_pos h0, if_pos h0, mulVar_single, add_right_comm]
    · rw [if_neg h0, if_neg h0, map_zero]
  · rw [if_neg h, if_neg h, map_zero]

/-- The term of a sum of two 2-chains without negative multiplicities: the sum contains no `X`
of a column of `B` exactly when neither chain does, and the exponents add up. -/
theorem chainTermOn_add (B : Finset (Fin n)) {C₁ C₂ : Fin n × Fin n → ℤ} (h₁ : ∀ p, 0 ≤ C₁ p)
    (h₂ : ∀ p, 0 ≤ C₂ p) (m : Fin n → ℕ) (z : Equiv.Perm (Fin n)) :
    G.chainTermOn k B m (C₁ + C₂) z =
      if ∀ c ∈ B, C₁ (c, G.X c) = 0 then G.chainTermOn k B (m + G.chainExponent C₁) C₂ z
      else 0 := by
  have he : G.chainExponent (C₁ + C₂) = G.chainExponent C₁ + G.chainExponent C₂ := by
    funext c
    simp only [chainExponent, Pi.add_apply]
    exact Int.toNat_add (h₁ _) (h₂ _)
  unfold chainTermOn
  by_cases hX1 : ∀ c ∈ B, C₁ (c, G.X c) = 0
  · rw [if_pos hX1]
    by_cases hX2 : ∀ c ∈ B, C₂ (c, G.X c) = 0
    · rw [if_pos hX2, if_pos fun c hc => by rw [Pi.add_apply, hX1 c hc, hX2 c hc, add_zero], he,
        add_assoc]
    · rw [if_neg hX2, if_neg fun h => hX2 fun c hc => by
        have := h c hc
        rw [Pi.add_apply, hX1 c hc, zero_add] at this
        exact this]
  · rw [if_neg hX1, if_neg fun h => hX1 fun c hc => by
      have := h c hc
      have := h₁ (c, G.X c)
      have := h₂ (c, G.X c)
      rw [Pi.add_apply] at *
      omega]

/-- The composite of two operators `weightedChainOp` on a generator, as a sum over the pairs of
empty rectangles that can be juxtaposed, when the 2-chains of the counted rectangles have no
negative multiplicities: the coefficients multiply. -/
theorem weightedChainOp_weightedChainOp_single (B : Finset (Fin n)) (w₁ w₂ : EmptyRectB n → k)
    (cond₁ cond₂ : RectB n → Prop) [DecidablePred cond₁] [DecidablePred cond₂]
    (ch₁ ch₂ : RectB n → Fin n × Fin n → ℤ)
    (h₁ : ∀ r, cond₁ r → ∀ p, 0 ≤ ch₁ r p) (h₂ : ∀ r, cond₂ r → ∀ p, 0 ≤ ch₂ r p)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.weightedChainOp k B w₂ cond₂ ch₂
        (G.weightedChainOp k B w₁ cond₁ ch₁ (Finsupp.single (x, m) 1)) =
      ∑ r₁ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          if cond₁ r₁.rect ∧ cond₂ r₂.rect then
            (w₁ r₁ * w₂ r₂) • G.chainTermOn k B m (ch₁ r₁.rect + ch₂ r₂.rect) r₂.tgt
          else 0 := by
  rw [weightedChainOp_single, map_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  by_cases h1 : cond₁ r₁.rect
  · rw [if_pos h1, map_smul]
    by_cases hX1 : ∀ c ∈ B, ch₁ r₁.rect (c, G.X c) = 0
    · rw [chainTermOn, if_pos hX1, weightedChainOp_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      by_cases h2 : cond₂ r₂.rect
      · rw [if_pos h2, if_pos ⟨h1, h2⟩, G.chainTermOn_add B (h₁ _ h1) (h₂ _ h2), if_pos hX1,
          smul_smul]
      · rw [if_neg h2, if_neg fun h => h2 h.2, smul_zero]
    · rw [chainTermOn, if_neg hX1, map_zero, smul_zero]
      refine (Finset.sum_eq_zero fun r₂ _ => ?_).symm
      by_cases h2 : cond₂ r₂.rect
      · rw [if_pos ⟨h1, h2⟩, G.chainTermOn_add B (h₁ _ h1) (h₂ _ h2), if_neg hX1, smul_zero]
      · rw [if_neg fun h => h2 h.2]
  · rw [if_neg h1, map_zero]
    exact (Finset.sum_eq_zero fun r₂ _ => if_neg fun h => h1 h.1).symm

/-! ### Diagrams with permuted columns -/

variable {G} {G' : Diagram n} {σ : Equiv.Perm (Fin n)}

/-- The term of a 2-chain on the diagram with columns permuted by `σ` is the relabelling of the
term, on the original diagram, of the 2-chain written on the cells of the original diagram; the
column `c` of the permuted diagram is the column `σ c` of the original one. -/
theorem chainTermOn_of_mul (hO : G'.O = G.O * σ) (hX : G'.X = G.X * σ) (B : Finset (Fin n))
    (m : Fin n → ℕ) (C : Fin n × Fin n → ℤ) (z : Equiv.Perm (Fin n)) :
    G'.chainTermOn k B m C z =
      relabelVar k σ (G.chainTermOn k (B.map σ.toEmbedding) (m ∘ ⇑σ⁻¹)
        (fun p => C (σ⁻¹ p.1, p.2)) z) := by
  have hB : (∀ c ∈ B, C (c, G'.X c) = 0) ↔
      ∀ c ∈ B.map σ.toEmbedding, C (σ⁻¹ c, G.X c) = 0 := by
    constructor
    · intro h c hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hc
      have h1 := h b hb
      rw [hX, Equiv.Perm.mul_apply] at h1
      rwa [Equiv.coe_toEmbedding, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    · intro h c hc
      have h1 := h (σ c) (Finset.mem_map_of_mem _ hc)
      rwa [Equiv.Perm.inv_def, Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply, ← hX] at h1
  unfold chainTermOn
  dsimp only
  by_cases h : ∀ c ∈ B, C (c, G'.X c) = 0
  · rw [if_pos h, if_pos (hB.1 h), relabelVar_single, chainExponent_of_mul hO]
    congr 2
    funext a
    simp
  · rw [if_neg h, if_neg (fun h' => h (hB.2 h')), map_zero]

/-- **The weighted counting operators of a diagram with permuted columns.**  If the column `c` of
`G'` carries the decorations of the column `σ c` of `G`, the operator of `G'` counting the empty
rectangles `r` that satisfy `cond` with the 2-chains `ch r` and the coefficients `w r` is the
operator of `G` counting the same rectangles with the same coefficients and the 2-chains `ch r`
written on the cells of `G`, conjugated by the relabelling of the variables along `σ`. -/
theorem weightedChainOp_of_mul (hO : G'.O = G.O * σ) (hX : G'.X = G.X * σ) (B : Finset (Fin n))
    (w : EmptyRectB n → k) (cond : RectB n → Prop) [DecidablePred cond]
    (ch : RectB n → Fin n × Fin n → ℤ) :
    G'.weightedChainOp k B w cond ch =
      relabelVar k σ ∘ₗ
        G.weightedChainOp k (B.map σ.toEmbedding) w cond (fun r p => ch r (σ⁻¹ p.1, p.2)) ∘ₗ
          relabelVar k σ⁻¹ := by
  apply Finsupp.lhom_ext
  intro g c
  have hc : (Finsupp.single g c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) =
      c • Finsupp.single (g.1, g.2) 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hc, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, relabelVar_single,
    weightedChainOp_single, weightedChainOp_single, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : cond r.rect
  · rw [if_pos h, if_pos h, chainTermOn_of_mul hO hX, map_smul]
  · rw [if_neg h, if_neg h, map_zero]

/-- Two linear maps on the free module on the generators agree if they agree on the generators
with coefficient one. -/
theorem lhom_ext_single_one
    {f g : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)}
    (h : ∀ (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ),
      f (Finsupp.single (x, m) 1) = g (Finsupp.single (x, m) 1)) : f = g := by
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ c
  have hc : (Finsupp.single (x, m) c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) =
      c • Finsupp.single (x, m) 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hc, map_smul, map_smul, h]

end Diagram

end Grid
