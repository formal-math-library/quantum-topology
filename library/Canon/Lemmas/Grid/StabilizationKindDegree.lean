/-
The bidegrees of the generators counted by the operators that sort the empty rectangles by their
multiplicities at a block of four cells, and the nilpotency of composites that lower a weight of
the states.
-/
import Canon.Lemmas.Grid.FilteredMonomial
import Canon.Lemmas.Grid.StabilizationKinds

/-!
# Degrees of the counts of rectangles by their multiplicities at four cells

The operator `Grid.Diagram.stabOp` counts the empty rectangles with prescribed multiplicities
`(o, xp, xq, e)` at four cells: the `O` and the `X` of a column `p`, and the cells of a column
`q` in the rows of that `O` and of that `X`; the variable of `p` is not recorded.

## Main results

* `Grid.Diagram.generatorDegree_tgt_update`: the bidegree of the generator at the end of an
  empty rectangle when the variable of one column is not recorded.
* `Grid.Diagram.stabOp_single_mem_supported`: the operator carries a generator into generators
  whose Maslov grading is changed by `2 * o - 1` and whose Alexander multi-grading is lowered by
  the `X`s of the rectangles and raised, at the component of `p`, by `o`.
* `Grid.Diagram.stabOp_single_mem_supported_lt`: if the rectangles contain an `X` of the four
  cells, the operator strictly lowers the weight `2 * (A_1 + ⋯ + A_l) - M`, which depends on the
  state of a generator only.
* `Grid.Diagram.exists_pow_comp_stabOp_eq_zero`: the composite of two such operators is
  nilpotent.
* `Grid.exists_pow_eq_zero_of_single_mem_supported`: an endomorphism of a free module that
  carries every basis vector into basis vectors with a strictly smaller value of a function
  factoring through a finite type is nilpotent.
-/

namespace Grid

/-- An endomorphism of the free module on a type `γ` is nilpotent, if it carries every basis
vector into the span of the basis vectors at which a rational function `f` on `γ`, which factors
through a finite type, takes a strictly smaller value. -/
theorem exists_pow_eq_zero_of_single_mem_supported {k γ σ : Type*} [CommRing k] [Finite σ]
    (T : (γ →₀ k) →ₗ[k] (γ →₀ k)) (st : γ → σ) (f : γ → ℚ)
    (hf : ∀ g g', st g = st g' → f g = f g')
    (h : ∀ g, T (Finsupp.single g 1) ∈ Finsupp.supported k k {g' | f g' < f g}) :
    ∃ m : ℕ, T ^ m = 0 := by
  classical
  have _ := Fintype.ofFinite σ
  obtain ⟨F, hF⟩ : ∃ F : σ → ℚ, ∀ g, f g = F (st g) := by
    refine ⟨fun s => if hs : ∃ g, st g = s then f hs.choose else 0, fun g => ?_⟩
    have hs : ∃ g', st g' = st g := ⟨g, rfl⟩
    simp only [dif_pos hs]
    exact hf _ _ hs.choose_spec.symm
  -- the number of the states of smaller weight
  set ρ : γ → ℕ := fun g => (Finset.univ.filter fun s : σ => F s < f g).card with hρ
  have hρlt : ∀ g g', f g' < f g → ρ g' < ρ g := by
    intro g g' hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨st g', ?_, ?_⟩)
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.trans hlt⟩
    · rw [Finset.mem_filter, ← hF]
      exact ⟨Finset.mem_univ _, hlt⟩
    · rw [Finset.mem_filter, ← hF]
      exact fun h' => lt_irrefl _ h'.2
  have hρle : ∀ g, ρ g ≤ Fintype.card σ := fun g => Finset.card_le_univ _
  -- one application lowers the bound by one
  have hstep : ∀ (d : ℕ) (v : γ →₀ k), v ∈ Finsupp.supported k k {g | ρ g < d} →
      T v ∈ Finsupp.supported k k {g | ρ g + 1 < d} := by
    intro d v hv
    have hv' : T v = v.sum fun g a => a • T (Finsupp.single g 1) := by
      conv_lhs => rw [← Finsupp.sum_single v]
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun g _ => ?_
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hv']
    refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
    refine Finsupp.supported_mono ?_ (h g)
    intro g' hg'
    have h1 : ρ g < d := (Finsupp.mem_supported k v).1 hv hg
    have h2 := hρlt g g' hg'
    show ρ g' + 1 < d
    omega
  have hpow : ∀ (m : ℕ) (v : γ →₀ k),
      (T ^ m) v ∈ Finsupp.supported k k {g | ρ g + m < Fintype.card σ + 1} := by
    intro m
    induction m with
    | zero =>
      intro v
      rw [pow_zero, Module.End.one_apply, Finsupp.mem_supported]
      intro g _
      have := hρle g
      show ρ g + 0 < Fintype.card σ + 1
      omega
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply]
      have h1 := hstep (Fintype.card σ + 1 - m) ((T ^ m) v)
        (Finsupp.supported_mono (fun g hg => by
          have : ρ g + m < Fintype.card σ + 1 := hg
          show ρ g < Fintype.card σ + 1 - m
          omega) (ih v))
      refine Finsupp.supported_mono (fun g hg => ?_) h1
      have : ρ g + 1 < Fintype.card σ + 1 - m := hg
      show ρ g + (m + 1) < Fintype.card σ + 1
      omega
  refine ⟨Fintype.card σ + 1, LinearMap.ext fun v => ?_⟩
  have h1 := hpow (Fintype.card σ + 1) v
  have h2 : {g : γ | ρ g + (Fintype.card σ + 1) < Fintype.card σ + 1} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    omega
  rw [h2, Finsupp.supported_empty, Submodule.mem_bot] at h1
  rw [h1, LinearMap.zero_apply]

namespace Diagram

variable {n : ℕ} (G : Diagram n) {k : Type*} [CommRing k]

/-- The generator at the end of an empty rectangle `r` from `x`, with the exponents `m` raised
by the `O`s of `r` other than the `O` of the column `p`: its Maslov grading is that of `U^m x`
minus one, plus two if `r` contains the `O` of `p`, and its Alexander grading at a component is
that of `U^m x` minus the number of `X`s of the component in `r`, plus one at the component of
`p` if `r` contains the `O` of `p`. -/
theorem generatorDegree_tgt_update (r : EmptyRectB n) (m : Fin n → ℕ) (p : Fin n) :
    G.generatorDegree
        (r.tgt, m + G.chainExponent (Function.update r.rect.chain (p, G.O p) 0)) =
      ((G.generatorDegree (r.src, m)).1 - 1 + 2 * r.rect.chain (p, G.O p),
        fun comp => (G.generatorDegree (r.src, m)).2 comp -
          ∑ i ∈ G.columns comp, ((r.rect.chain (i, G.X i) : ℤ) : ℚ) +
            (Pi.single (G.comp p) ((r.rect.chain (p, G.O p) : ℤ) : ℚ) : G.Component → ℚ) comp) := by
  have h0 := G.generatorDegree_tgt_sub r m
  rcases r.rect.chain_eq_zero_or_eq_one (p, G.O p) with h | h
  · have hu : Function.update r.rect.chain (p, G.O p) 0 = r.rect.chain :=
      Function.update_eq_self_iff.2 h.symm
    rw [hu, h0, h]
    refine Prod.ext (by simp) (funext fun comp => ?_)
    simp
  · have hE : G.chainExponent r.rect.chain =
        G.chainExponent (Function.update r.rect.chain (p, G.O p) 0) + Pi.single p 1 := by
      funext i
      unfold chainExponent
      by_cases hi : i = p
      · subst hi
        simp [h]
      · have hne : (i, G.O i) ≠ (p, G.O p) := fun h' => hi (congrArg Prod.fst h')
        simp [Function.update_of_ne hne, Pi.single_eq_of_ne hi]
    have h1 := G.generatorDegree_add_single p
      (r.tgt, m + G.chainExponent (Function.update r.rect.chain (p, G.O p) 0))
    rw [add_assoc, ← hE, h0] at h1
    have h2 : G.generatorDegree
        (r.tgt, m + G.chainExponent (Function.update r.rect.chain (p, G.O p) 0)) =
        ((G.generatorDegree (r.src, m)).1 - 1, fun comp => (G.generatorDegree (r.src, m)).2 comp -
          ∑ i ∈ G.columns comp, ((r.rect.chain (i, G.X i) : ℤ) : ℚ)) -
            (-2, -Pi.single (G.comp p) 1) := by
      rw [h1]
      abel
    rw [h2, h]
    refine Prod.ext ?_ (funext fun comp => ?_)
    · simp only [Prod.fst_sub]
      ring
    · simp only [Prod.snd_sub, Pi.sub_apply, Pi.neg_apply, Int.cast_one]
      ring

/-- The `X`s of two distinct columns in a rectangle are among the `X`s of their components in
the rectangle. -/
theorem single_add_single_le_sum_chain (r : RectB n) {p q : Fin n} (hpq : p ≠ q)
    (comp : G.Component) :
    (Pi.single (G.comp p) ((r.chain (p, G.X p) : ℤ) : ℚ) : G.Component → ℚ) comp +
        (Pi.single (G.comp q) ((r.chain (q, G.X q) : ℤ) : ℚ) : G.Component → ℚ) comp ≤
      ∑ i ∈ G.columns comp, ((r.chain (i, G.X i) : ℤ) : ℚ) := by
  have hnn : ∀ i ∈ G.columns comp, (0 : ℚ) ≤ ((r.chain (i, G.X i) : ℤ) : ℚ) := by
    intro i _
    rcases r.chain_eq_zero_or_eq_one (i, G.X i) with h' | h' <;> rw [h'] <;> simp
  have hsub : ∑ i ∈ (G.columns comp).filter (fun i => i = p ∨ i = q),
      ((r.chain (i, G.X i) : ℤ) : ℚ) ≤ ∑ i ∈ G.columns comp, ((r.chain (i, G.X i) : ℤ) : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hnn i hi
  refine le_trans (le_of_eq ?_) hsub
  rw [Finset.filter_or, Finset.sum_union (by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hpq (h1.symm.trans h2)), Finset.filter_eq', Finset.filter_eq']
  have hp : (p ∈ G.columns comp) ↔ G.comp p = comp := by simp [columns]
  have hq' : (q ∈ G.columns comp) ↔ G.comp q = comp := by simp [columns]
  by_cases h1 : G.comp p = comp <;> by_cases h2 : G.comp q = comp <;>
    simp [h1, h2, hp, hq']

/-- The count of the empty rectangles with the multiplicities `(o, xp, xq, e)` at the four
cells carries a generator into generators whose Maslov grading is changed by `2 * o - 1` and
whose Alexander multi-grading is at most that of the generator, changed by `o - xp` at the
component of `p` and by `-xq` at the component of `q`; here the cell of `q` in the row of the
`O` of `p` is assumed to carry the `X` of `q`. -/
theorem stabOp_single_mem_supported (S : EmptyRectB n → ℤˣ) {p q : Fin n} (hpq : p ≠ q)
    (hq : G.X q = G.O p) (o xp xq e : ℤ) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.stabOp k S p q (o, xp, xq, e) (Finsupp.single g 1) ∈ Finsupp.supported k k
      {g' | (G.generatorDegree g').1 = (G.generatorDegree g).1 - 1 + 2 * o ∧
        (G.generatorDegree g').2 ≤ (G.generatorDegree g).2 +
          Pi.single (G.comp p) ((o : ℚ) - xp) - Pi.single (G.comp q) (xq : ℚ)} := by
  obtain ⟨x, m⟩ := g
  rw [G.stabOp_single]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hsrc : r.src = x := (Finset.mem_filter.1 hr).2
  split_ifs with hkind
  · refine Finsupp.single_mem_supported k _ ?_
    simp only [kindOf, Prod.mk.injEq] at hkind
    obtain ⟨ho, hxp, hxq, -⟩ := hkind
    have h := G.generatorDegree_tgt_update r m p
    rw [hsrc, ho] at h
    refine ⟨congrArg Prod.fst h, fun comp => ?_⟩
    rw [h]
    -- the `X`s of the component in the rectangle: at least those of the four cells
    have hX := G.single_add_single_le_sum_chain r.rect hpq comp
    rw [hxp, hq, hxq] at hX
    simp only [Pi.add_apply, Pi.sub_apply]
    have hsingle : (Pi.single (G.comp p) ((o : ℚ) - xp) : G.Component → ℚ) comp =
        (Pi.single (G.comp p) (o : ℚ) : G.Component → ℚ) comp -
          (Pi.single (G.comp p) (xp : ℚ) : G.Component → ℚ) comp := by
      rw [← Pi.sub_apply, ← Pi.single_sub]
    rw [hsingle]
    linarith
  · exact zero_mem _

/-- Twice the sum of the Alexander gradings of a generator minus its Maslov grading depends on
the state of the generator only. -/
theorem two_mul_sum_generatorDegree_sub (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    2 * ∑ c, (G.generatorDegree g).2 c - ((G.generatorDegree g).1 : ℚ) =
      2 * ∑ c, G.alexander g.1 c - (G.maslov g.1 : ℚ) := by
  have h : ∑ c, ∑ i ∈ G.columns c, (g.2 i : ℚ) = ∑ i, (g.2 i : ℚ) :=
    Finset.sum_fiberwise Finset.univ G.comp fun i => (g.2 i : ℚ)
  simp only [generatorDegree, Finset.sum_sub_distrib, h]
  push_cast
  ring

/-- If the rectangles with the multiplicities `(o, xp, xq, e)` at the four cells contain one of
the two `X`s of these cells, their count carries a generator into generators with a strictly
smaller value of twice the sum of the Alexander gradings minus the Maslov grading of the
state. -/
theorem stabOp_single_mem_supported_lt (S : EmptyRectB n → ℤˣ) {p q : Fin n} (hpq : p ≠ q)
    (hq : G.X q = G.O p) {o xp xq e : ℤ} (hx : 1 ≤ xp + xq)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.stabOp k S p q (o, xp, xq, e) (Finsupp.single g 1) ∈ Finsupp.supported k k
      {g' | 2 * ∑ c, G.alexander g'.1 c - (G.maslov g'.1 : ℚ) <
        2 * ∑ c, G.alexander g.1 c - (G.maslov g.1 : ℚ)} := by
  refine Finsupp.supported_mono ?_ (G.stabOp_single_mem_supported S hpq hq o xp xq e g)
  rintro g' ⟨h1, h2⟩
  show 2 * ∑ c, G.alexander g'.1 c - (G.maslov g'.1 : ℚ) <
    2 * ∑ c, G.alexander g.1 c - (G.maslov g.1 : ℚ)
  rw [← G.two_mul_sum_generatorDegree_sub g', ← G.two_mul_sum_generatorDegree_sub g, h1]
  have h3 : ∑ c, (G.generatorDegree g').2 c ≤ ∑ c, ((G.generatorDegree g).2 +
      Pi.single (G.comp p) ((o : ℚ) - xp) - Pi.single (G.comp q) (xq : ℚ) :
        G.Component → ℚ) c :=
    Finset.sum_le_sum fun c _ => h2 c
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_pi_single', Finset.mem_univ, if_true] at h3
  have h4 : (1 : ℚ) ≤ xp + xq := by exact_mod_cast hx
  push_cast
  linarith

/-- The composite of two counts of empty rectangles with prescribed multiplicities at the four
cells, each containing one of the two `X`s of these cells, is nilpotent. -/
theorem exists_pow_comp_stabOp_eq_zero (S : EmptyRectB n → ℤˣ) {p q : Fin n} (hpq : p ≠ q)
    (hq : G.X q = G.O p) {o xp xq e o' xp' xq' e' : ℤ} (hx : 1 ≤ xp + xq)
    (hx' : 1 ≤ xp' + xq') :
    ∃ m : ℕ, (G.stabOp k S p q (o', xp', xq', e') ∘ₗ G.stabOp k S p q (o, xp, xq, e)) ^ m = 0 := by
  refine exists_pow_eq_zero_of_single_mem_supported _ Prod.fst
    (fun g => 2 * ∑ c, G.alexander g.1 c - (G.maslov g.1 : ℚ)) (fun g g' h => by rw [h])
    fun g => ?_
  rw [LinearMap.comp_apply]
  refine map_mem_supported_of_forall_single _ (fun g₁ hg₁ => ?_)
    (G.stabOp_single_mem_supported_lt S hpq hq hx g)
  refine Finsupp.supported_mono (fun g' hg' => ?_)
    (G.stabOp_single_mem_supported_lt S hpq hq hx' g₁)
  have h1 : 2 * ∑ c, G.alexander g₁.1 c - (G.maslov g₁.1 : ℚ) <
      2 * ∑ c, G.alexander g.1 c - (G.maslov g.1 : ℚ) := hg₁
  have h2 : 2 * ∑ c, G.alexander g'.1 c - (G.maslov g'.1 : ℚ) <
      2 * ∑ c, G.alexander g₁.1 c - (G.maslov g₁.1 : ℚ) := hg'
  exact lt_trans h2 h1

end Diagram

end Grid
