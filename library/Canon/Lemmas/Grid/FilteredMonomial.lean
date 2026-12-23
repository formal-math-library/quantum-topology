/-
The grid complex with its filtration, on the free module on the generators `U^m x`.
-/
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.MinusHatEquivCore
import Canon.Lemmas.Grid.VariableHomotopy
import Canon.Lemmas.Grid.WeightedChainOp

/-!
# The filtered grid complex on the generators `U^m x`

The identification `Grid.monomialEquiv` of the free `k`-module on the generators `U^m x` with
the grid complex over the polynomial ring carries

* the count `Grid.Diagram.rectOp k S ∅` of all empty rectangles to the differential of the grid
  complex (`Grid.Diagram.monomialEquiv_rectOp`);
* the span of the generators of Maslov grading `d` to the summand of that grading
  (`Grid.Diagram.monomialEquiv_mem_maslovPiece_iff`);
* the span of the generators of Alexander multi-grading at most `s` to the level `s` of the
  Alexander filtration (`Grid.Diagram.monomialEquiv_mem_alexanderFiltration_iff`).

The count of all empty rectangles is the differential of the associated graded complex plus an
operator that strictly lowers the Alexander multi-grading
(`Grid.Diagram.rectOp_sub_blockedBoundary_single_mem`), and each Maslov grading contains
finitely many generators (`Grid.Diagram.finite_setOf_generatorDegree_fst_eq`).
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n l : ℕ} (G : Diagram n) {k : Type*} [CommRing k]

/-- The count of all empty rectangles on a generator. -/
theorem rectOp_empty_single (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ)
    (a : k) :
    G.rectOp k S ∅ (Finsupp.single (x, m) a) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain)
          (a * (((S r : ℤˣ) : ℤ) : k)) := by
  unfold rectOp weightedChainOp
  rw [Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold chainTermOn
  rw [if_pos trivial, if_pos fun c hc => absurd hc (Finset.notMem_empty c), Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one]

/-- The identification of the free module on the generators `U^m x` with the grid complex
carries the count of all empty rectangles to the differential of the grid complex. -/
theorem monomialEquiv_rectOp (S : EmptyRectB n → ℤˣ)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (G.rectOp k S ∅ v) = G.differential k S (monomialEquiv n k v) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single g a =>
    obtain ⟨x, m⟩ := g
    have h1 : Finsupp.single x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) a) =
        (MvPolynomial.C a : MvPolynomial (Fin n) k) •
          Finsupp.single x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) (1 : k)) := by
      rw [Finsupp.smul_single, smul_eq_mul, MvPolynomial.C_mul_monomial, mul_one]
    rw [rectOp_empty_single, map_sum, monomialEquiv_single, h1, map_smul,
      G.differential_single_monomial k S, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hexp : (Finsupp.equivFunOnFinite.symm (m + G.chainExponent r.rect.chain) : Fin n →₀ ℕ) =
        Finsupp.equivFunOnFinite.symm m + G.oExponent r.rect := by
      ext i
      rw [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.add_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply, Pi.add_apply]
      rfl
    rw [monomialEquiv_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.C_mul_monomial, hexp]

/-- The coefficients of the image, in the grid complex, of a combination of the generators
`U^m x`: the coefficient of `U^m` at the state `x` is the coefficient of the generator `U^m x`. -/
theorem coeff_monomialEquiv (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) :
    MvPolynomial.coeff m (monomialEquiv n k v x) = v (x, ⇑m) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, MvPolynomial.coeff_add, ha, hb,
      Finsupp.add_apply]
  | single g a =>
    obtain ⟨y, m'⟩ := g
    rw [monomialEquiv_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hy : y = x
    · subst hy
      rw [if_pos rfl, MvPolynomial.coeff_monomial]
      by_cases hm : Finsupp.equivFunOnFinite.symm m' = m
      · subst hm
        rw [if_pos rfl, if_pos]
        rfl
      · rw [if_neg hm, if_neg]
        intro h
        have h2 : m' = ⇑m := (Prod.ext_iff.1 h).2
        exact hm (by rw [h2]; ext i; rfl)
    · rw [if_neg hy, if_neg fun h => hy (Prod.ext_iff.1 h).1, MvPolynomial.coeff_zero]

/-- A combination of the generators `U^m x` involves only generators of Alexander multi-grading
at most `s` exactly when its image in the grid complex lies in the level `s` of the Alexander
filtration. -/
theorem monomialEquiv_mem_alexanderFiltration_iff (s : G.Component → ℚ)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k v ∈ G.alexanderFiltration k s ↔
      v ∈ Finsupp.supported k k {g | (G.generatorDegree g).2 ≤ s} := by
  rw [G.mem_alexanderFiltration_iff k, Finsupp.mem_supported]
  constructor
  · intro h g hg
    obtain ⟨x, m⟩ := g
    have hm : Finsupp.equivFunOnFinite.symm m ∈ (monomialEquiv n k v x).support := by
      rw [MvPolynomial.mem_support_iff, coeff_monomialEquiv]
      exact Finsupp.mem_support_iff.1 hg
    exact fun comp => h x _ hm comp
  · intro h x m hm comp
    have hg : (x, ⇑m) ∈ v.support := by
      rw [Finsupp.mem_support_iff, ← coeff_monomialEquiv]
      exact MvPolynomial.mem_support_iff.1 hm
    exact h hg comp

/-- The identification of the free module on the generators `U^m x` with the grid complex
carries the span of the generators of Maslov grading `d` onto the summand of Maslov grading `d`
of the grid complex. -/
theorem map_monomialEquiv_supported_maslov (d : ℤ) :
    (Finsupp.supported k k {g | (G.generatorDegree g).1 = d}).map
      (monomialEquiv n k).toLinearMap = G.maslovPiece k d := by
  unfold maslovPiece
  rw [Finsupp.supported_eq_span_single, Submodule.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g.1, Finsupp.equivFunOnFinite.symm g.2, hg, monomialEquiv_single n k g.1 g.2 1⟩
  · rintro ⟨x, m, hdeg, rfl⟩
    refine ⟨_, ⟨(x, fun i => m i), hdeg, rfl⟩, ?_⟩
    have h := monomialEquiv_single n k x (fun i => m i) 1
    rw [show (Finsupp.equivFunOnFinite.symm (fun i => m i) : Fin n →₀ ℕ) = m from
      Finsupp.equivFunOnFinite.symm_apply_apply m] at h
    exact h

/-- A combination of the generators `U^m x` involves only generators of Maslov grading `d`
exactly when its image in the grid complex lies in the summand of Maslov grading `d`. -/
theorem monomialEquiv_mem_maslovPiece_iff (d : ℤ)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k v ∈ G.maslovPiece k d ↔
      v ∈ Finsupp.supported k k {g | (G.generatorDegree g).1 = d} := by
  rw [← map_monomialEquiv_supported_maslov]
  constructor
  · rintro ⟨v', hv', h⟩
    rwa [← (monomialEquiv n k).injective h]
  · exact fun h => Submodule.mem_map_of_mem h

/-! ### Degrees -/

omit G in
/-- A linear map of the free module on the generators `U^m x` that carries every generator of a
set `T` into the span of the generators of a set `T'` carries the span of `T` into the span of
`T'`. -/
theorem map_mem_supported_of_forall_single {n' : ℕ} {T : Set (Equiv.Perm (Fin n) × (Fin n → ℕ))}
    {T' : Set (Equiv.Perm (Fin n') × (Fin n' → ℕ))}
    (H : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k))
    (h : ∀ g ∈ T, H (Finsupp.single g 1) ∈ Finsupp.supported k k T')
    {v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k} (hv : v ∈ Finsupp.supported k k T) :
    H v ∈ Finsupp.supported k k T' := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun g hg => ?_
  rw [← mul_one (v g), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  exact Submodule.smul_mem _ _ (h g (hv (Finset.mem_coe.2 hg)))

/-- The generator at the end of an empty rectangle `r` from `x`, with the exponents `m` raised by
the `O`s of `r`: its Maslov grading is one less than that of `U^m x`, and its Alexander grading
at a component is that of `U^m x` minus the number of `X`s of the component in `r`. -/
theorem generatorDegree_tgt_sub (r : EmptyRectB n) (m : Fin n → ℕ) :
    G.generatorDegree (r.tgt, m + G.chainExponent r.rect.chain) =
      ((G.generatorDegree (r.src, m)).1 - 1, fun comp => (G.generatorDegree (r.src, m)).2 comp -
        ∑ i ∈ G.columns comp, ((r.rect.chain (i, G.X i) : ℤ) : ℚ)) := by
  have he := G.coe_chainExponent_chain r.rect
  unfold generatorDegree
  refine Prod.ext ?_ (funext fun comp => ?_)
  · have hM := G.maslov_src r
    simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, he]
    linarith
  · have hA := G.alexander_src_sub_tgt r comp
    have he' : ∀ i, ((G.chainExponent r.rect.chain i : ℕ) : ℚ) =
        ((r.rect.chain (i, G.O i) : ℤ) : ℚ) := fun i => by rw [← he i]; rfl
    simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, he']
    simp only [Int.cast_sum, Int.cast_sub, Finset.sum_sub_distrib] at hA
    linarith

/-- The differential of the associated graded complex carries a generator into generators of
Maslov grading one less and of the same labelled Alexander multi-grading. -/
theorem blockedBoundary_single_mem_supported (e : G.Component ≃ Fin l) (S : EmptyRectB n → ℤˣ)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.blockedBoundary k S ∅ (Finsupp.single g 1) ∈
      Finsupp.supported k k {g₁ | (G.labelledDegree e g₁).1 = (G.labelledDegree e g).1 - 1 ∧
        (G.labelledDegree e g₁).2 = (G.labelledDegree e g).2} := by
  obtain ⟨x, m⟩ := g
  rw [G.blockedBoundary_single]
  refine Submodule.sum_mem _ fun r hr => Finsupp.single_mem_supported k _ ?_
  obtain ⟨hsrc, hX, -⟩ := (Finset.mem_filter.1 hr).2
  have h := G.generatorDegree_tgt_sub r m
  rw [hsrc] at h
  refine ⟨congrArg Prod.fst h, funext fun i => ?_⟩
  have h2 := congrFun (congrArg Prod.snd h) (e.symm i)
  simp only [hX, Int.cast_zero, Finset.sum_const_zero, sub_zero] at h2
  exact h2

/-- The count of all empty rectangles minus the differential of the associated graded complex
carries a generator into generators of Maslov grading one less and of strictly smaller labelled
Alexander multi-grading. -/
theorem rectOp_sub_blockedBoundary_single_mem (e : G.Component ≃ Fin l) (S : EmptyRectB n → ℤˣ)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    (G.rectOp k S ∅ - G.blockedBoundary k S ∅) (Finsupp.single g 1) ∈
      Finsupp.supported k k {g₁ | (G.labelledDegree e g₁).1 = (G.labelledDegree e g).1 - 1 ∧
        (G.labelledDegree e g₁).2 < (G.labelledDegree e g).2} := by
  classical
  obtain ⟨x, m⟩ := g
  have h1 : (G.rectOp k S ∅ - G.blockedBoundary k S ∅) (Finsupp.single (x, m) 1) =
      ∑ r : EmptyRectB n, if r.src = x ∧ ¬ ∀ i, r.rect.chain (i, G.X i) = 0 then
        (Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain)
          ((1 : k) * (((S r : ℤˣ) : ℤ) : k)) : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
      else 0 := by
    rw [LinearMap.sub_apply, rectOp_empty_single, G.blockedBoundary_single, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hs : r.src = x
    · by_cases hX : ∀ i, r.rect.chain (i, G.X i) = 0
      · rw [if_pos hs, if_pos ⟨hs, hX, fun i hi => absurd hi (Finset.notMem_empty i)⟩,
          if_neg fun h => h.2 hX]
        exact sub_self _
      · rw [if_pos hs, if_neg fun h => hX h.2.1, if_pos ⟨hs, hX⟩, sub_zero]
    · rw [if_neg hs, if_neg fun h => hs h.1, if_neg fun h => hs h.1, sub_zero]
  rw [h1]
  refine Submodule.sum_mem _ fun r _ => ?_
  split_ifs with hr
  swap
  · exact zero_mem _
  refine Finsupp.single_mem_supported k _ ?_
  obtain ⟨hsrc, hX⟩ := hr
  have h := G.generatorDegree_tgt_sub r m
  rw [hsrc] at h
  have hnn : ∀ comp : G.Component,
      0 ≤ ∑ i ∈ G.columns comp, ((r.rect.chain (i, G.X i) : ℤ) : ℚ) := fun comp =>
    Finset.sum_nonneg fun i _ => by exact_mod_cast r.rect.chain_nonneg _
  refine ⟨congrArg Prod.fst h, ?_⟩
  rw [Pi.lt_def]
  refine ⟨fun i => ?_, ?_⟩
  · have h2 := congrFun (congrArg Prod.snd h) (e.symm i)
    have h3 := hnn (e.symm i)
    change (G.generatorDegree _).2 (e.symm i) ≤ (G.generatorDegree _).2 (e.symm i)
    rw [h2]
    linarith
  · obtain ⟨i₀, hi₀⟩ := not_forall.1 hX
    refine ⟨e (G.comp i₀), ?_⟩
    have h2 := congrFun (congrArg Prod.snd h) (e.symm (e (G.comp i₀)))
    change (G.generatorDegree _).2 (e.symm (e (G.comp i₀))) <
      (G.generatorDegree _).2 (e.symm (e (G.comp i₀)))
    rw [h2, e.symm_apply_apply]
    have h3 : (0 : ℚ) < ∑ i ∈ G.columns (G.comp i₀), ((r.rect.chain (i, G.X i) : ℤ) : ℚ) := by
      refine Finset.sum_pos' (fun i _ => by exact_mod_cast r.rect.chain_nonneg _)
        ⟨i₀, G.mem_columns.2 rfl, ?_⟩
      have := lt_of_le_of_ne (r.rect.chain_nonneg (i₀, G.X i₀)) (Ne.symm hi₀)
      exact_mod_cast this
    linarith

/-- Each Maslov grading contains finitely many generators `U^m x`. -/
theorem finite_setOf_generatorDegree_fst_eq (d : ℤ) :
    {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | (G.generatorDegree g).1 = d}.Finite := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ x : Equiv.Perm (Fin n), G.maslov x - d ≤ N :=
    ⟨Finset.univ.sup' Finset.univ_nonempty fun x : Equiv.Perm (Fin n) => G.maslov x - d,
      fun x => Finset.le_sup' (fun x : Equiv.Perm (Fin n) => G.maslov x - d) (Finset.mem_univ x)⟩
  refine Set.Finite.subset (Set.Finite.prod (Set.finite_univ (α := Equiv.Perm (Fin n)))
    (Set.Finite.pi' (fun _ : Fin n => Set.finite_Iic N.toNat))) ?_
  rintro ⟨x, m⟩ hg
  refine ⟨Set.mem_univ _, fun i => ?_⟩
  have hg' : G.maslov x - 2 * ∑ i, (m i : ℤ) = d := hg
  have h1 : (m i : ℤ) ≤ ∑ j, (m j : ℤ) :=
    Finset.single_le_sum (f := fun j => (m j : ℤ)) (fun j _ => Int.natCast_nonneg _)
      (Finset.mem_univ i)
  have h2 := hN x
  have h3 : (0 : ℤ) ≤ m i := Int.natCast_nonneg _
  change m i ≤ N.toNat
  omega

/-- The generators of labelled Alexander multi-grading at most `s` are those of Alexander
multi-grading at most `s ∘ e`. -/
theorem setOf_labelledDegree_snd_le (e : G.Component ≃ Fin l) (s : Fin l → ℚ) :
    {g | (G.labelledDegree e g).2 ≤ s} = {g | (G.generatorDegree g).2 ≤ fun c => s (e c)} := by
  ext g
  constructor
  · intro h c
    have := h (e c)
    unfold labelledDegree at this
    simpa using this
  · intro h i
    have := h (e.symm i)
    simp only [e.apply_symm_apply] at this
    exact this

/-- The differential of the grid complex squares to zero when `2 = 0` in the coefficients or
the signs are those of a sign assignment. -/
theorem differential_comp_differential_of_isSignFunction {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) : G.differential k S ∘ₗ G.differential k S = 0 := by
  rcases hS with h2 | ⟨T, rfl⟩
  · exact G.differential_comp_differential_of_two_eq_zero k h2 S
  · exact G.differential_comp_differential k T

/-- The count of all empty rectangles squares to zero when `2 = 0` in the coefficients or the
signs are those of a sign assignment. -/
theorem rectOp_comp_rectOp_of_isSignFunction {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    G.rectOp k S ∅ ∘ₗ G.rectOp k S ∅ = 0 := by
  refine LinearMap.ext fun v => (monomialEquiv n k).injective ?_
  rw [LinearMap.comp_apply, monomialEquiv_rectOp, monomialEquiv_rectOp, LinearMap.zero_apply,
    map_zero]
  exact LinearMap.congr_fun (G.differential_comp_differential_of_isSignFunction hS) _

end Diagram

end Grid
