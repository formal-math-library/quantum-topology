/-
The orthoscheme complex of the lattice of subsets is a cube.
-/
import Canon.Lemmas.Geometry.OrthoschemeComplex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The lattice of subsets gives the cube

A point of the complex of chains of subsets of `ι` goes to the vector whose coordinate at `j` is
the sum of its weights at the sets containing `j`. If segments in simplices keep their lengths
under this map `f`, then `f` is an isometry onto the unit cube: a straight segment of the cube is
cut where two coordinates cross, and each piece lies in one simplex.
-/

open scoped ENNReal

namespace Geometry.OrthoschemeComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : AbstractSimplicialComplex (Finset ι)} {rank : Finset ι → ℤ}
  {f : OrthoschemeComplex K rank → EuclideanSpace ℝ ι}

omit [Fintype ι] in
/-- A vector with values in `[0, s]` comes from a chain of subsets of a set carrying it, with
weights of sum `s`. -/
theorem exists_chain_weight (T : Finset ι) (x : ι → ℝ) (s : ℝ) (hs : 0 ≤ s) (h0 : ∀ j, 0 ≤ x j)
    (hx : ∀ j, x j ≤ s) (hT : ∀ j ∉ T, x j = 0) :
    ∃ w : Finset ι →₀ ℝ, (∀ S, 0 ≤ w S) ∧ (w.sum fun _ r => r) = s ∧
      (∀ S ∈ w.support, S ⊆ T) ∧ (∀ S ∈ w.support, ∀ S' ∈ w.support, S ⊆ S' ∨ S' ⊆ S) ∧
      ∀ j, (w.sum fun S r => if j ∈ S then r else 0) = x j := by
  induction T using Finset.strongInduction generalizing x s with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · refine ⟨Finsupp.single ∅ s, fun S => ?_, by simp, fun S hS => ?_, fun S hS S' hS' => ?_,
        fun j => by simp [hT j (Finset.notMem_empty j)]⟩
      · rw [Finsupp.single_apply]
        split_ifs <;> linarith
      · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset hS)]
      · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset hS)]
    obtain ⟨i, hi, hmin⟩ := T.exists_min_image x hne
    obtain ⟨w, hw0, hws, hwT, hwc, hwx⟩ := ih (T.erase i) (Finset.erase_ssubset hi)
      (fun j => if j ∈ T then x j - x i else 0) (s - x i) (by linarith [hx i])
      (fun j => by
        split_ifs with hj
        · linarith [hmin j hj]
        · rfl)
      (fun j => by
        split_ifs
        · linarith [hx j]
        · linarith [hx i])
      (fun j hj => by
        split_ifs with h
        · have : j = i := by
            by_contra hne'
            exact hj (Finset.mem_erase.2 ⟨hne', h⟩)
          rw [this, sub_self]
        · rfl)
    have hsupp : ∀ S ∈ (w + Finsupp.single T (x i)).support, S ∈ w.support ∨ S = T := by
      intro S hS
      rcases Finset.mem_union.1 (Finsupp.support_add hS) with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
    have hsub : ∀ S ∈ w.support, S ⊆ T := fun S hS => (hwT S hS).trans (T.erase_subset i)
    refine ⟨w + Finsupp.single T (x i), fun S => ?_, ?_, fun S hS => ?_,
      fun S hS S' hS' => ?_, fun j => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> linarith [hw0 S, h0 i]
    · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, hws,
        Finsupp.sum_single_index rfl]
      ring
    · rcases hsupp S hS with h | rfl
      exacts [hsub S h, subset_rfl]
    · rcases hsupp S hS with h | rfl <;> rcases hsupp S' hS' with h' | rfl
      exacts [hwc S h S' h', Or.inl (hsub S h), Or.inr (hsub S' h'), Or.inl subset_rfl]
    · rw [Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp,
        hwx, Finsupp.sum_single_index (by simp)]
      split_ifs with hj
      · ring
      · rw [hT j hj, zero_add]

variable (hK : ∀ t, t ∈ K.faces ↔ t.Nonempty ∧ ∀ S ∈ t, ∀ S' ∈ t, S ⊆ S' ∨ S' ⊆ S)
  (hf : ∀ p j, f p j = p.weight.sum fun S r => if j ∈ S then r else 0)

omit [Fintype ι] in
include hK hf in
/-- Inside a set of the chain the coordinates are larger than outside. -/
theorem apply_lt_apply {p : OrthoschemeComplex K rank} {S : Finset ι}
    (hS : S ∈ p.weight.support) {i j : ι} (hi : i ∈ S) (hj : j ∉ S) : f p j < f p i := by
  rw [hf, hf]
  refine Finset.sum_lt_sum (fun T hT => ?_) ⟨S, hS, ?_⟩
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · rcases ((hK _).1 p.support_mem).2 S hS T hT with h | h
      exacts [absurd (h hi) h2, absurd (h h1) hj]
    · exact p.weight_nonneg T
    · exact le_rfl
  · dsimp only
    rw [if_neg hj, if_pos hi]
    exact lt_of_le_of_ne (p.weight_nonneg S) (Finsupp.mem_support_iff.1 hS).symm

omit [Fintype ι] in
include hK hf in
/-- Two points whose coordinates nowhere stand in opposite orders lie in one simplex. -/
theorem exists_face_of_comonotone {p q : OrthoschemeComplex K rank}
    (h : ∀ i j, f p i < f p j → ¬ f q j < f q i) :
    ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t := by
  obtain ⟨hne, hp⟩ := (hK _).1 p.support_mem
  obtain ⟨-, hq⟩ := (hK _).1 q.support_mem
  have hpq : ∀ S ∈ p.weight.support, ∀ S' ∈ q.weight.support, S ⊆ S' ∨ S' ⊆ S := by
    intro S hS S' hS'
    by_contra hc
    obtain ⟨h1, h2⟩ := not_or.1 hc
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 h1
    obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 h2
    exact h j i (apply_lt_apply hK hf hS hi hj') (apply_lt_apply hK hf hS' hj hi')
  refine ⟨p.weight.support ∪ q.weight.support, (hK _).2 ⟨hne.mono Finset.subset_union_left, ?_⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩
  intro S hS S' hS'
  rcases Finset.mem_union.1 hS with h1 | h1 <;> rcases Finset.mem_union.1 hS' with h2 | h2
  exacts [hp S h1 S' h2, hpq S h1 S' h2, (hpq S' h2 S h1).symm, hq S h1 S' h2]

include hK hf in
/-- The map to the cube is injective. -/
theorem injective_of_subsetChains : Function.Injective f := by
  intro p q hpq
  obtain ⟨t, ht, hp, hq⟩ := exists_face_of_comonotone hK hf (p := p) (q := q)
    fun i j h => by rw [hpq] at h; exact h.le.not_gt
  let a : Finset ι → ℝ := fun S => p.weight S - q.weight S
  have hsum : ∀ g : Finset ι → ℝ → ℝ, (∀ S, g S 0 = 0) →
      p.weight.sum g - q.weight.sum g = ∑ S ∈ t, (g S (p.weight S) - g S (q.weight S)) := by
    intro g hg
    rw [Finsupp.sum_of_support_subset _ hp g fun S _ => hg S,
      Finsupp.sum_of_support_subset _ hq g fun S _ => hg S, Finset.sum_sub_distrib]
  have hA : ∑ S ∈ t, a S = 0 := by
    rw [← hsum (fun _ r => r) fun _ => rfl, p.sum_weight, q.sum_weight, sub_self]
  have hB : ∀ j, ∑ S ∈ t, (if j ∈ S then a S else 0) = 0 := fun j => by
    have h := hsum (fun S r => if j ∈ S then r else 0) fun _ => by simp
    rw [← hf, ← hf, hpq, sub_self] at h
    refine Eq.trans ?_ h.symm
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp [a]
  by_contra hne
  obtain ⟨S₀, hS₀⟩ : ∃ S, a S ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (OrthoschemeComplex.Point.ext (Finsupp.ext fun S => sub_eq_zero.1 (hall S)))
  have hS₀t : S₀ ∈ t := by
    by_contra h
    exact hS₀ (by simp [a, Finsupp.notMem_support_iff.1 (mt (@hp S₀) h),
      Finsupp.notMem_support_iff.1 (mt (@hq S₀) h)])
  obtain ⟨S, hS, hmax⟩ := (t.filter fun T => a T ≠ 0).exists_max_image Finset.card
    ⟨S₀, Finset.mem_filter.2 ⟨hS₀t, hS₀⟩⟩
  obtain ⟨hSt, haS⟩ := Finset.mem_filter.1 hS
  have hchain := ((hK t).1 ht).2
  have hbelow : ∀ T ∈ t, a T ≠ 0 → T ⊆ S := fun T hT haT => by
    rcases hchain T hT S hSt with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmax T (Finset.mem_filter.2 ⟨hT, haT⟩))).ge
  set U := (t.filter fun T => a T ≠ 0).erase S with hU
  have hUS : ∀ T ∈ U, T ⊂ S := fun T hT => by
    obtain ⟨hne', hT'⟩ := Finset.mem_erase.1 hT
    exact (hbelow T (Finset.mem_filter.1 hT').1 (Finset.mem_filter.1 hT').2).lt_of_ne hne'
  have hzero : ∀ T ∈ t, T ≠ S → T ∉ U → a T = 0 := fun T hT hne' hTU => by
    by_contra h
    exact hTU (Finset.mem_erase.2 ⟨hne', Finset.mem_filter.2 ⟨hT, h⟩⟩)
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine haS ?_
    rwa [Finset.sum_eq_single_of_mem ∅ hSt fun T hT hne' => hzero T hT hne' fun hTU =>
      Finset.not_ssubset_empty T (hUS T hTU)] at hA
  obtain ⟨j, hjS, hjU⟩ : ∃ j ∈ S, ∀ T ∈ U, j ∉ T := by
    rcases U.eq_empty_or_nonempty with hUe | hUne
    · obtain ⟨j, hj⟩ := hSne
      exact ⟨j, hj, fun T hT => absurd hT (hUe ▸ Finset.notMem_empty T)⟩
    obtain ⟨T₁, hT₁, hmax₁⟩ := U.exists_max_image Finset.card hUne
    obtain ⟨j, hj, hj'⟩ := Finset.exists_of_ssubset (hUS T₁ hT₁)
    refine ⟨j, hj, fun T hT hjT => hj' ?_⟩
    have hmem : ∀ {T}, T ∈ U → T ∈ t := fun hT =>
      (Finset.mem_filter.1 (Finset.mem_erase.1 hT).2).1
    rcases hchain T (hmem hT) T₁ (hmem hT₁) with h | h
    · exact h hjT
    · exact (Finset.eq_of_subset_of_card_le h (hmax₁ T hT)).ge hjT
  refine haS ?_
  have h := hB j
  rw [Finset.sum_eq_single_of_mem S hSt fun T hT hne' => ?_, if_pos hjS] at h
  · exact h
  by_cases hTU : T ∈ U
  · exact if_neg (hjU T hTU)
  · simp [hzero T hT hne' hTU]

include hK hf in
/-- The image is the unit cube. -/
theorem range_of_subsetChains :
    Set.range f = {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩ j
    rw [hf, Finsupp.sum]
    refine ⟨Finset.sum_nonneg fun S _ => ?_, ?_⟩
    · split_ifs
      exacts [p.weight_nonneg S, le_rfl]
    · refine le_of_le_of_eq (Finset.sum_le_sum fun S _ => ?_) p.sum_weight
      split_ifs
      exacts [le_rfl, p.weight_nonneg S]
  · intro hx
    obtain ⟨w, hw0, hws, -, hwc, hwx⟩ := exists_chain_weight Finset.univ (fun j => x j) 1
      zero_le_one (fun j => (hx j).1) (fun j => (hx j).2) fun j hj => absurd (Finset.mem_univ j) hj
    have hne : w.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => by simp [h] at hws
    refine ⟨⟨w, hw0, hws, (hK _).2 ⟨hne, hwc⟩⟩, ?_⟩
    ext j
    rw [hf]
    exact hwx j

include hK hf in
/-- If segments in simplices keep their lengths, the distance is the straight one of the cube. -/
theorem edist_eq_of_subsetChains
    (hseg : ∀ p q (t : Finset (Finset ι)), t ∈ K.faces → p.weight.support ⊆ t →
      q.weight.support ⊆ t → dist (f p) (f q) = coordDist p q)
    (p q : OrthoschemeComplex K rank) : edist p q = ENNReal.ofReal (dist (f p) (f q)) := by
  refine le_antisymm ?_ (le_edist_of_forall_segment (fun p q => dist (f p) (f q))
    (fun _ _ _ => dist_triangle _ _ _) (fun a b t ht ha hb => (hseg a b t ht ha hb).le) p q)
  -- cut where the first pair of coordinates changes its order, and induct on the number of pairs
  suffices h : ∀ (D : Finset (ι × ι)) (p q : OrthoschemeComplex K rank),
      (∀ i j, f p i < f p j → f q j < f q i → (i, j) ∈ D) →
        edist p q ≤ ENNReal.ofReal (dist (f p) (f q)) from
    h Finset.univ p q fun _ _ _ _ => Finset.mem_univ _
  intro D
  induction D using Finset.strongInduction with
  | H D ih =>
    intro p q hD
    classical
    let E := D.filter fun ij => f p ij.1 < f p ij.2 ∧ f q ij.2 < f q ij.1
    rcases E.eq_empty_or_nonempty with hE | hE
    · obtain ⟨t, ht, hp, hq⟩ := exists_face_of_comonotone hK hf (p := p) (q := q) fun i j h1 h2 =>
        Finset.notMem_empty (i, j) (hE ▸ (Finset.mem_filter.2 ⟨hD i j h1 h2, h1, h2⟩ : (i, j) ∈ E))
      exact hseg p q t ht hp hq ▸ edist_le_coordDist ht hp hq
    let τf : ι × ι → ℝ := fun ij =>
      (f p ij.2 - f p ij.1) / ((f p ij.2 - f p ij.1) + (f q ij.1 - f q ij.2))
    obtain ⟨⟨i, j⟩, hij, hmin⟩ := E.exists_min_image τf hE
    obtain ⟨hijD, hp1, hq1⟩ := Finset.mem_filter.1 hij
    dsimp only at hp1 hq1
    have hτ0 : 0 < τf (i, j) := by
      simp only [τf]
      exact div_pos (by linarith) (by linarith)
    have hτ1 : τf (i, j) < 1 := by
      simp only [τf]
      rw [div_lt_one (by linarith)]
      linarith
    set τ := τf (i, j)
    have hz : f p + τ • (f q - f p) ∈ Set.range f := by
      have hp' := (range_of_subsetChains hK hf).subset ⟨p, rfl⟩
      have hq' := (range_of_subsetChains hK hf).subset ⟨q, rfl⟩
      rw [range_of_subsetChains hK hf]
      intro k
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Set.mem_Icc]
      constructor <;> nlinarith [(hp' k).1, (hp' k).2, (hq' k).1, (hq' k).2]
    obtain ⟨r, hr⟩ := hz
    have hrk : ∀ k, f r k = f p k + τ * (f q k - f p k) := fun k => by simp [hr]
    -- the first piece lies in one simplex
    have h1 : edist p r ≤ ENNReal.ofReal (dist (f p) (f r)) := by
      obtain ⟨t, ht, hp, hq⟩ := exists_face_of_comonotone hK hf (p := p) (q := r) fun a b ha hb => by
        rw [hrk, hrk] at hb
        have hab : f q b < f q a := by nlinarith
        have hle := hmin (a, b) (Finset.mem_filter.2 ⟨hD a b ha hab, ha, hab⟩)
        simp only [τf] at hle
        rw [le_div_iff₀ (by linarith)] at hle
        nlinarith
      exact hseg p r t ht hp hq ▸ edist_le_coordDist ht hp hq
    -- the second has fewer crossings
    have h2 : edist r q ≤ ENNReal.ofReal (dist (f r) (f q)) := by
      refine ih (D.erase (i, j)) (Finset.erase_ssubset hijD) r q fun a b ha hb => ?_
      rw [hrk, hrk] at ha
      refine Finset.mem_erase.2 ⟨?_, hD a b (by nlinarith) hb⟩
      rintro ⟨⟩
      have hd : τ * ((f p j - f p i) + (f q i - f q j)) = f p j - f p i := by
        simp only [τ, τf]
        rw [div_mul_cancel₀ _ (by linarith)]
      nlinarith
    refine (edist_triangle p r q).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    congr 1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hr,
      show f p - (f p + τ • (f q - f p)) = τ • (f p - f q) by module,
      show f p + τ • (f q - f p) - f q = (1 - τ) • (f p - f q) by module,
      norm_smul, norm_smul, Real.norm_of_nonneg hτ0.le, Real.norm_of_nonneg (by linarith)]
    ring

end Geometry.OrthoschemeComplex
