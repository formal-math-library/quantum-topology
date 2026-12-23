import Canon.Lemmas.InfinityCat.DerivedRectification.Components
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The totalisation of a simplex of complexes

A simplex of the differential graded nerve of chain complexes in an abelian category has a
universal cone: the complex whose component at a strictly increasing sequence of `k + 1` vertices
is the complex at its last vertex shifted by `k`, with the differential that makes the projections
to the components a simplex with one more initial vertex.  This is its homotopy limit.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace InfinityCat.DerivedRectification

open DGNerve

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {n : ℕ}

/-- The sequence is strictly increasing up to its `k`-th entry. -/
def IsStrictUpTo (c : ℕ → Fin (n + 1)) (k : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ k → c i < c j

/-- A strictly increasing sequence is increasing. -/
theorem IsStrictUpTo.isMonotoneUpTo {c : ℕ → Fin (n + 1)} {k : ℕ} (h : IsStrictUpTo c k) :
    IsMonotoneUpTo c k := fun i j hij hj => by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (h i j hlt hj).le

/-- An increasing sequence that is not strictly increasing has two equal neighbours. -/
theorem IsMonotoneUpTo.exists_eq_succ {c : ℕ → Fin (n + 1)} {k : ℕ} (h : IsMonotoneUpTo c k)
    (hs : ¬ IsStrictUpTo c k) : ∃ i < k, c i = c (i + 1) := by
  by_contra hne
  refine hs fun i j hij hj => ?_
  refine lt_of_lt_of_le ?_ (h (i + 1) j hij hj)
  exact lt_of_le_of_ne (h i (i + 1) (Nat.le_succ i) (by omega))
    fun he => hne ⟨i, by omega, he⟩

/-- A sequence with two equal neighbours is not strictly increasing. -/
theorem not_isStrictUpTo_of_eq {c : ℕ → Fin (n + 1)} {k i : ℕ} (hi : i < k)
    (heq : c i = c (i + 1)) : ¬ IsStrictUpTo c k := fun h =>
  (h i (i + 1) (Nat.lt_succ_self i) hi).ne heq

/-- The strictly increasing sequences of vertices. -/
abbrev Strand (n : ℕ) : Type :=
  Σ k : Fin (n + 1), {c : Fin (k + 1) → Fin (n + 1) // StrictMono c}

/-- A strictly increasing sequence of vertices, continued by its last entry. -/
def Strand.seq (i : Strand n) (j : ℕ) : Fin (n + 1) :=
  i.2.1 ⟨min j i.1, by omega⟩

/-- The sequence of a strand is strictly increasing. -/
theorem Strand.isStrictUpTo_seq (i : Strand n) : IsStrictUpTo i.seq i.1 := fun a b hab hb =>
  i.2.2 (Fin.mk_lt_mk.2 (by omega))

/-- A strictly increasing sequence is shorter than the number of vertices. -/
theorem IsStrictUpTo.le_card {c : ℕ → Fin (n + 1)} {k : ℕ} (h : IsStrictUpTo c k) : k ≤ n := by
  have hi : Function.Injective fun i : Fin (k + 1) => c i := fun a b hab => by
    rcases lt_trichotomy (a : ℕ) b with hlt | heq | hgt
    · exact absurd hab (h _ _ hlt (by omega)).ne
    · exact Fin.ext heq
    · exact absurd hab.symm (h _ _ hgt (by omega)).ne
  have := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fin] at this
  omega

/-- The strand of a strictly increasing sequence. -/
def IsStrictUpTo.strand {c : ℕ → Fin (n + 1)} {k : ℕ} (h : IsStrictUpTo c k) : Strand n :=
  ⟨⟨k, Nat.lt_succ_of_le h.le_card⟩, ⟨fun i => c i, fun a b hab => h a b hab (by
    have := b.isLt
    simp only at this
    omega)⟩⟩

/-- The sum over a triangle, by rows and by columns. -/
theorem sum_range_triangle {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → ℕ → M) :
    ∑ t ∈ Finset.range k, ∑ s ∈ Finset.range (k - t), f t (t + s) =
      ∑ u ∈ Finset.range k, ∑ t ∈ Finset.range (u + 1), f t u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun u => ∑ t ∈ Finset.range (u + 1), f t u), ← ih,
      Finset.sum_range_succ _ k, Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.add_zero,
      Finset.sum_range_succ (fun t => f t k), ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htk := Finset.mem_range.1 ht
    rw [show k + 1 - t = k - t + 1 by omega, Finset.sum_range_succ,
      show t + (k - t) = k by omega]

variable {A : Type u} [Category.{v} A] [Abelian A] (σ : Simplex ℤ (ChainComplex A ℤ) n)

/-- The terms of the totalisation. -/
noncomputable abbrev totalX (p : ℤ) : A :=
  ⨁ fun i : Strand n => (vertexComplex σ (i.seq i.1)).X (p - (i.1 : ℕ))

open scoped Classical in
/-- The projection of the totalisation to the component of a sequence `c 0, …, c k`: it is zero
unless the sequence is strictly increasing, the vertex is `c k` and the degrees differ by `k`. -/
noncomputable def component (k : ℕ) (c : ℕ → Fin (n + 1)) (b : Fin (n + 1)) (p q : ℤ) :
    totalX σ p ⟶ (vertexComplex σ b).X q :=
  if h : IsStrictUpTo c k ∧ b = c k ∧ q + k = p then
    biproduct.π (fun i : Strand n => (vertexComplex σ (i.seq i.1)).X (p - (i.1 : ℕ))) h.1.strand ≫
      eqToHom (congrArg₂ (fun a x => (vertexComplex σ a).X x)
        (by simp [Strand.seq, IsStrictUpTo.strand, h.2.1])
        (by simp [IsStrictUpTo.strand]; omega))
  else 0

/-- The component of a sequence with two equal neighbours is zero. -/
theorem component_eq_zero_of_eq {k i : ℕ} {c : ℕ → Fin (n + 1)} (hi : i < k)
    (heq : c i = c (i + 1)) (b : Fin (n + 1)) (p q : ℤ) : component σ k c b p q = 0 :=
  dif_neg fun h => not_isStrictUpTo_of_eq hi heq h.1

/-- The component lowers the degree by the length of the sequence. -/
theorem component_eq_zero_of_degree {k : ℕ} {c : ℕ → Fin (n + 1)} {b : Fin (n + 1)} {p q : ℤ}
    (h : q + k ≠ p) : component σ k c b p q = 0 :=
  dif_neg fun h' => h h'.2.2

/-- Projections to equal strands agree. -/
theorem biproduct_π_congr {J : Type} [Finite J] (f : J → A) {i j : J} (h : i = j) :
    biproduct.π f i ≫ eqToHom (congrArg f h) = biproduct.π f j := by
  subst h
  simp

/-- A component depends on the first entries of the sequence alone. -/
theorem component_congr {k : ℕ} {c c' : ℕ → Fin (n + 1)} (h : ∀ i ≤ k, c i = c' i)
    (b : Fin (n + 1)) (p q : ℤ) : component σ k c b p q = component σ k c' b p q := by
  unfold component
  have hs : IsStrictUpTo c k ↔ IsStrictUpTo c' k := by
    constructor <;> intro H i j hij hj <;> have := H i j hij hj
    · rwa [h i (by omega), h j hj] at this
    · rwa [← h i (by omega), ← h j hj] at this
  split_ifs with h₁ h₂ h₂
  · have he : h₁.1.strand = h₂.1.strand :=
      Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => h i (by
        have := i.isLt
        simp only [IsStrictUpTo.strand] at this
        omega))))
    rw [← biproduct_π_congr _ he, Category.assoc, eqToHom_trans]
  · exact absurd ⟨hs.1 h₁.1, h k le_rfl ▸ h₁.2.1, h₁.2.2⟩ h₂
  · exact absurd ⟨hs.2 h₂.1, (h k le_rfl).symm ▸ h₂.2.1, h₂.2.2⟩ h₁
  · rfl

/-- Two maps to the totalisation are equal when their components are. -/
theorem totalX_ext {W : A} {p : ℤ} {f g : W ⟶ totalX σ p}
    (h : ∀ k c, IsStrictUpTo c k → ∀ q : ℤ, q + k = p →
      f ≫ component σ k c (c k) p q = g ≫ component σ k c (c k) p q) : f = g := by
  refine biproduct.hom_ext _ _ fun i => ?_
  have := h i.1 i.seq i.isStrictUpTo_seq (p - (i.1 : ℕ)) (sub_add_cancel _ _)
  simp only [component, dif_pos (show IsStrictUpTo i.seq i.1 ∧ i.seq i.1 = i.seq i.1 ∧
    p - ((i.1 : ℕ) : ℤ) + (i.1 : ℕ) = p from
      ⟨i.isStrictUpTo_seq, rfl, sub_add_cancel _ _⟩)] at this
  have he : i.isStrictUpTo_seq.strand = i := by
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j => ?_)))
    simp only [IsStrictUpTo.strand, Strand.seq]
    exact congrArg i.2.1 (Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt)))
  simp only [← Category.assoc, cancel_mono] at this
  rwa [← biproduct_π_congr _ he, ← Category.assoc, ← Category.assoc, cancel_mono]

/-- The map to the totalisation with given components. -/
noncomputable def liftTotal {W : A} (p : ℤ)
    (α : ∀ (_ : ℕ) (_ : ℕ → Fin (n + 1)) (b : Fin (n + 1)) (q : ℤ),
      W ⟶ (vertexComplex σ b).X q) : W ⟶ totalX σ p :=
  biproduct.lift fun i => α i.1 i.seq (i.seq i.1) (p - (i.1 : ℕ))

/-- The components of the map with given components. -/
theorem liftTotal_component {W : A} {p : ℤ}
    (α : ∀ (_ : ℕ) (_ : ℕ → Fin (n + 1)) (b : Fin (n + 1)) (q : ℤ),
      W ⟶ (vertexComplex σ b).X q)
    {k : ℕ} {c : ℕ → Fin (n + 1)} (hc : IsStrictUpTo c k) {b : Fin (n + 1)} (hb : b = c k)
    {q : ℤ} (hq : q + k = p)
    (hα : ∀ c' : ℕ → Fin (n + 1), (∀ i ≤ k, c' i = c i) → α k c' b q = α k c b q) :
    liftTotal σ p α ≫ component σ k c b p q = α k c b q := by
  rw [component, dif_pos ⟨hc, hb, hq⟩, liftTotal, biproduct.lift_π_assoc]
  have key : ∀ (b' : Fin (n + 1)) (q' : ℤ) (hb' : b' = b) (hq' : q' = q) (c' : ℕ → Fin (n + 1))
      (he : (vertexComplex σ b').X q' = (vertexComplex σ b).X q), (∀ i ≤ k, c' i = c i) →
      α k c' b' q' ≫ eqToHom he = α k c b q := by
    rintro _ _ rfl rfl c' he hc'
    rw [eqToHom_refl, Category.comp_id, hα c' hc']
  have hval : (hc.strand.1 : ℕ) = k := rfl
  refine key _ _ ?_ ?_ _ _ ?_
  · simp [Strand.seq, IsStrictUpTo.strand, hb]
  · simp [IsStrictUpTo.strand]
    omega
  · intro i hi
    simp [Strand.seq, IsStrictUpTo.strand, min_eq_left hi]

/-- The formula for the components of the differential of the totalisation: the sequences with
one entry before the last deleted, minus the composites at all the entries. -/
noncomputable def differentialComponent (p : ℤ) (k : ℕ) (c : ℕ → Fin (n + 1)) (b : Fin (n + 1))
    (q : ℤ) : totalX σ p ⟶ (vertexComplex σ b).X q :=
  sign (k + 1) • (∑ t ∈ Finset.range k, sign (k - t) • component σ (k - 1) (c ∘ skip t) b p q -
    ∑ t ∈ Finset.range (k + 1), sign (k - t) •
      (component σ t c (c t) p (p - (t : ℤ)) ≫
        entry σ (k - t) (shiftBy c t) (c t) b (p - (t : ℤ)) q))

/-- The differential of the totalisation. -/
noncomputable def totalD (p p' : ℤ) : totalX σ p ⟶ totalX σ p' :=
  liftTotal σ p' (differentialComponent σ p)

/-- The formula of the differential depends on the first entries of the sequence alone. -/
theorem differentialComponent_congr {k : ℕ} {c c' : ℕ → Fin (n + 1)}
    (h : ∀ i ≤ k, c i = c' i) (b : Fin (n + 1)) (p q : ℤ) :
    differentialComponent σ p k c b q = differentialComponent σ p k c' b q := by
  simp only [differentialComponent]
  congr 2
  · refine Finset.sum_congr rfl fun t ht => ?_
    have htk := Finset.mem_range.1 ht
    rw [component_congr σ (c := c ∘ skip t) (c' := c' ∘ skip t)
      (fun i hi => h _ (by unfold skip; split_ifs <;> omega))]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have htk := Finset.mem_range.1 ht
    rw [h t (by omega), component_congr σ (c := c) (c' := c') (fun i hi => h i (by omega)),
      entry_congr σ (c := shiftBy c t) (c' := shiftBy c' t) (fun i hi => h _ (by omega))]

/-- Deleting an entry keeps an equality of neighbours that it does not touch. -/
theorem comp_skip_eq_succ {c : ℕ → Fin (n + 1)} {i t : ℕ} (heq : c i = c (i + 1)) (h₁ : t ≠ i)
    (h₂ : t ≠ i + 1) (k : ℕ) (hi : i < k) (ht : t < k) :
    ∃ j < k - 1, (c ∘ skip t) j = (c ∘ skip t) (j + 1) := by
  rcases Nat.lt_or_ge t i with hlt | hge
  · refine ⟨i - 1, by omega, ?_⟩
    simp only [Function.comp_apply, skip]
    rw [if_neg (by omega), if_neg (by omega), Nat.sub_add_cancel (by omega : 1 ≤ i), heq]
  · refine ⟨i, by omega, ?_⟩
    simp only [Function.comp_apply, skip]
    rw [if_pos (by omega), if_pos (by omega), heq]

/-- The formula of the differential vanishes on a sequence with two equal neighbours. -/
theorem differentialComponent_eq_zero {k i : ℕ} {c : ℕ → Fin (n + 1)} (hi : i < k)
    (heq : c i = c (i + 1)) {b : Fin (n + 1)} (hb : b = c k) (p q : ℤ) :
    differentialComponent σ p k c b q = 0 := by
  rw [differentialComponent]
  refine smul_eq_zero_of_right _ ?_
  rw [sub_eq_zero]
  have herase : ∀ t ∈ Finset.range k, t ≠ i → t ≠ i + 1 →
      sign (k - t) • component σ (k - 1) (c ∘ skip t) b p q = 0 := by
    intro t ht h₁ h₂
    obtain ⟨j, hj, he⟩ := comp_skip_eq_succ heq h₁ h₂ k hi (Finset.mem_range.1 ht)
    rw [component_eq_zero_of_eq σ hj he, smul_zero]
  have hcut : ∀ t ∈ Finset.range (k + 1), ¬ (t = i ∧ i + 1 = k) → sign (k - t) •
      (component σ t c (c t) p (p - (t : ℤ)) ≫
        entry σ (k - t) (shiftBy c t) (c t) b (p - (t : ℤ)) q) = 0 := by
    intro t ht hne
    have htk := Finset.mem_range.1 ht
    rcases Nat.lt_or_ge i t with hlt | hge
    · rw [component_eq_zero_of_eq σ hlt heq, zero_comp, smul_zero]
    · rw [entry_eq_zero_of_eq σ (i := i - t) (by omega) (by omega)
        (by simp only [shiftBy]; rw [show t + (i - t) = i by omega,
          show t + (i - t + 1) = i + 1 by omega, heq]), comp_zero, smul_zero]
  have hskip : ∀ j ≤ k - 1, (c ∘ skip i) j = (c ∘ skip (i + 1)) j := by
    intro j hj
    rcases lt_trichotomy j i with h | rfl | h
    · simp [skip, h, Nat.lt_succ_of_lt h]
    · simp [skip, heq]
    · simp [skip, Nat.not_lt.2 h.le, Nat.not_lt.2 (Nat.succ_le_of_lt h)]
  by_cases hk : i + 1 = k
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun t ht h =>
        herase t ht h (by have := Finset.mem_range.1 ht; omega),
      Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega)) fun t ht h =>
        hcut t ht fun h' => h h'.1]
    subst hk
    rw [Nat.add_sub_cancel, show i + 1 - i = 1 by omega]
    by_cases hq : q = p - (i : ℤ)
    · obtain rfl := hq
      obtain rfl : b = c i := hb.trans heq.symm
      rw [entry_one_self σ (c i) (by simp [shiftBy]) (by simp [shiftBy, heq]), Category.comp_id,
        component_congr σ (c := c ∘ skip i) (c' := c) (fun j hj => ?_)]
      rcases eq_or_lt_of_le hj with rfl | hj'
      · simp [skip, heq]
      · simp [skip, hj']
    · rw [component_eq_zero_of_degree σ (by omega), entry_eq_zero_of_degree σ (by omega),
        comp_zero]
  · rw [Finset.sum_eq_zero fun t ht => hcut t ht fun h' => hk h'.2,
      ← Finset.sum_subset (s₁ := {i, i + 1}) (fun t ht => ?_) fun t ht h => ?_,
      Finset.sum_pair (by omega), component_congr σ hskip, show k - i = k - (i + 1) + 1 by omega,
      sign_succ, neg_smul, neg_add_cancel]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      exact Finset.mem_range.2 (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact herase t ht h.1 h.2

/-- The components of the differential, at every increasing sequence. -/
theorem totalD_component {k : ℕ} {c : ℕ → Fin (n + 1)} (hc : IsMonotoneUpTo c k)
    {b : Fin (n + 1)} (hb : b = c k) {p p' q : ℤ} (hq : q + k = p') :
    totalD σ p p' ≫ component σ k c b p' q = differentialComponent σ p k c b q := by
  by_cases hs : IsStrictUpTo c k
  · exact liftTotal_component σ _ hs hb hq fun c' hc' => differentialComponent_congr σ hc' b p q
  · obtain ⟨i, hi, heq⟩ := hc.exists_eq_succ hs
    rw [component_eq_zero_of_eq σ hi heq, comp_zero,
      differentialComponent_eq_zero σ hi heq hb]

/-- The differential raises the degree by one. -/
theorem totalD_shape {p p' : ℤ} (h : p + 1 ≠ p') : totalD σ p p' = 0 := by
  refine totalX_ext σ fun k c hc q hq => ?_
  rw [totalD_component σ hc.isMonotoneUpTo rfl hq, zero_comp, differentialComponent]
  refine smul_eq_zero_of_right _ ?_
  rw [Finset.sum_eq_zero fun t ht => ?_, Finset.sum_eq_zero fun t ht => ?_, sub_zero]
  · have htk := Finset.mem_range.1 ht
    rw [entry_eq_zero_of_degree σ (by omega), comp_zero, smul_zero]
  · have htk := Finset.mem_range.1 ht
    rw [component_eq_zero_of_degree σ (by omega), smul_zero]

/-- Deleting two entries in either order. -/
theorem skip_skip {t u : ℕ} (h : t ≤ u) (j : ℕ) : skip t (skip u j) = skip (u + 1) (skip t j) := by
  unfold skip
  split_ifs <;> omega

/-- Deleting twice and summing with signs gives zero. -/
theorem sum_skip_skip (k : ℕ) (c : ℕ → Fin (n + 1)) (b : Fin (n + 1)) (p q : ℤ) :
    ∑ t ∈ Finset.range k, ∑ u ∈ Finset.range (k - 1),
      (sign (k - t) * sign (k - 1 - u)) •
        component σ (k - 1 - 1) ((c ∘ skip t) ∘ skip u) b p q = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    let g : ℕ → ℕ → (totalX σ p ⟶ (vertexComplex σ b).X q) := fun t u =>
      (sign (m + 1 - t) * sign (m - u)) • component σ (m - 1) ((c ∘ skip t) ∘ skip u) b p q
    show ∑ t ∈ Finset.range (m + 1), ∑ u ∈ Finset.range m, g t u = 0
    have hsplit : ∀ t ∈ Finset.range (m + 1), ∑ u ∈ Finset.range m, g t u =
        ∑ u ∈ Finset.range t, g t u + ∑ s ∈ Finset.range (m - t), g t (t + s) := by
      intro t ht
      have htk := Finset.mem_range.1 ht
      rw [← Finset.sum_range_add, show t + (m - t) = m by omega]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ',
      Finset.range_zero, Finset.sum_empty, add_zero, Finset.sum_range_succ _ m, Nat.sub_self,
      Finset.range_zero, Finset.sum_empty, add_zero, sum_range_triangle m g,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hu' := Finset.mem_range.1 hu
    have ht' := Finset.mem_range.1 ht
    simp only [g]
    rw [show (c ∘ skip t) ∘ skip u = (c ∘ skip (u + 1)) ∘ skip t from
        funext fun j => congrArg c (skip_skip (by omega) j), ← add_smul]
    refine (congrArg (· • _) ?_).trans (zero_smul _ _)
    rw [show m + 1 - (u + 1) = m - u by omega, show m + 1 - t = m - t + 1 by omega, sign_succ]
    ring

/-- The differential squares to zero. -/
theorem totalD_comp_totalD (p p' p'' : ℤ) : totalD σ p p' ≫ totalD σ p' p'' = 0 := by
  by_cases h : p + 1 = p'
  swap
  · rw [totalD_shape σ h, zero_comp]
  refine totalX_ext σ fun k c hc q hq => ?_
  have hm := hc.isMonotoneUpTo
  rw [Category.assoc, totalD_component σ hm rfl hq, zero_comp]
  by_cases h' : p' + 1 = p''
  swap
  · rw [← totalD_component σ hm rfl hq, totalD_shape σ h', zero_comp, comp_zero]
  subst h h' 
  obtain rfl : q = p + 1 + 1 - (k : ℤ) := by omega
  let E : ℕ → ℕ → (totalX σ p ⟶ (vertexComplex σ (c k)).X (p + 1 + 1 - (k : ℤ))) := fun v t =>
    component σ (t - 1) (c ∘ skip v) (c t) p (p + 1 - (t : ℤ)) ≫
      entry σ (k - t) (shiftBy c t) (c t) (c k) (p + 1 - (t : ℤ)) (p + 1 + 1 - (k : ℤ))
  let F : ℕ → ℕ → (totalX σ p ⟶ (vertexComplex σ (c k)).X (p + 1 + 1 - (k : ℤ))) := fun u s =>
    component σ u c (c u) p (p - (u : ℤ)) ≫
      entry σ (k - u - 1) (shiftBy c u ∘ skip (s + 1)) (c u) (c k) (p - (u : ℤ))
        (p + 1 + 1 - (k : ℤ))
  -- the composites at the entries
  have hcut : ∀ t ∈ Finset.range (k + 1), totalD σ p (p + 1) ≫
      component σ t c (c t) (p + 1) (p + 1 - (t : ℤ)) ≫
        entry σ (k - t) (shiftBy c t) (c t) (c k) (p + 1 - (t : ℤ)) (p + 1 + 1 - (k : ℤ)) =
      sign (t + 1) • (∑ v ∈ Finset.range t, sign (t - v) • E v t -
        ∑ u ∈ Finset.range (t + 1), sign (t - u) •
          (component σ u c (c u) p (p - (u : ℤ)) ≫
            entry σ (t - u) (shiftBy c u) (c u) (c t) (p - (u : ℤ)) (p + 1 - (t : ℤ)) ≫
            entry σ (k - t) (shiftBy c t) (c t) (c k) (p + 1 - (t : ℤ))
              (p + 1 + 1 - (k : ℤ)))) := by
    intro t ht
    have htk := Finset.mem_range.1 ht
    rw [reassoc_of% totalD_component σ (hm.mono (show t ≤ k by omega)) rfl
      (show p + 1 - (t : ℤ) + t = p + 1 by omega)] 
    simp only [differentialComponent, Preadditive.zsmul_comp, Preadditive.sub_comp,
      Preadditive.sum_comp, Category.assoc, E]
  have hinner : ∀ u ∈ Finset.range (k + 1),
      ∑ s ∈ Finset.range (k + 1 - u), sign (k - u - s) •
        (component σ u c (c u) p (p - (u : ℤ)) ≫
          entry σ s (shiftBy c u) (c u) (c (u + s)) (p - (u : ℤ)) (p + 1 - ((u + s : ℕ) : ℤ)) ≫
          entry σ (k - (u + s)) (shiftBy c (u + s)) (c (u + s)) (c k)
            (p + 1 - ((u + s : ℕ) : ℤ)) (p + 1 + 1 - (k : ℤ))) =
      ∑ s ∈ Finset.range (k - u - 1), sign (k - u - 1 - s) • F u s := by
    intro u hu
    have huk := Finset.mem_range.1 hu
    have := congrArg (fun f => component σ u c (c u) p (p - (u : ℤ)) ≫ f)
      (sum_cutEntry_of_eq σ (hm.shiftBy (t := u) (l := k - u) (by omega)) (a := c u) (b := c k)
        (congrArg c (Nat.add_zero u).symm) (congrArg c (by omega)) (p - (u : ℤ))
        (p + 1 + 1 - (k : ℤ)))
    simp only [Preadditive.comp_sum, Preadditive.comp_zsmul] at this
    refine Eq.trans ?_ (this.trans rfl)
    rw [show k + 1 - u = k - u + 1 by omega]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [shiftBy, Nat.sub_sub]
    rw [show p + 1 - ((u + s : ℕ) : ℤ) = p - (u : ℤ) + 1 - (s : ℤ) by omega]
    congr 3
    exact entry_congr σ (fun i _ => congrArg c (Nat.add_assoc u s i)) _ _ _ _
  -- the deletions
  have herase : ∀ t ∈ Finset.range k, totalD σ p (p + 1) ≫
      component σ (k - 1) (c ∘ skip t) (c k) (p + 1) (p + 1 + 1 - (k : ℤ)) =
      sign k • (∑ u ∈ Finset.range (k - 1), sign (k - 1 - u) •
          component σ (k - 1 - 1) ((c ∘ skip t) ∘ skip u) (c k) p (p + 1 + 1 - (k : ℤ)) -
        (∑ u ∈ Finset.range t, sign (k - 1 - u) • F u (t - u - 1) +
          ∑ s ∈ Finset.range (k - t), sign (k - 1 - (t + s)) • E t (t + s + 1))) := by
    intro t ht
    have htk := Finset.mem_range.1 ht
    rw [totalD_component σ (k := k - 1) (hc := (by exact (show IsMonotoneUpTo c (k - 1 + 1) by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact hm).comp_skip t)) (show c k = (c ∘ skip t) (k - 1) by simp [skip, show ¬ k - 1 < t by omega, show k - 1 + 1 = k by omega]) (show p + 1 + 1 - (k : ℤ) + ((k - 1 : ℕ) : ℤ) = p + 1 by omega), differentialComponent,
      show k - 1 + 1 = k by omega]
    congr 2
    rw [show Finset.range k = Finset.range (t + (k - t)) by rw [Nat.add_sub_cancel' htk.le],
      Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hut := Finset.mem_range.1 hu
      have hu' : (c ∘ skip t) u = c u := by simp [skip, hut]
      simp only [F]
      congr 1
      rw [hu', component_congr σ (c := c ∘ skip t) (c' := c)
        (fun i hi => by simp [skip, show i < t by omega]), show k - 1 - u = k - u - 1 by omega]
      congr 1
      refine entry_congr σ (fun i _ => ?_) _ _ _ _
      simp only [shiftBy, Function.comp_apply, skip]
      congr 1
      split_ifs <;> omega
    · refine Finset.sum_congr rfl fun s hs => ?_
      simp only [E, Nat.add_sub_cancel]
      congr 1
      have hsk : (c ∘ skip t) (t + s) = c (t + s + 1) := by simp [skip]
      rw [hsk, show k - 1 - (t + s) = k - (t + s + 1) by omega,
        show p - ((t + s : ℕ) : ℤ) = p + 1 - ((t + s + 1 : ℕ) : ℤ) by omega]
      congr 1
      refine entry_congr σ (fun i _ => ?_) _ _ _ _
      simp only [shiftBy, Function.comp_apply, skip]
      congr 1
      rw [if_neg (by omega)]
      omega
  have hA : ∑ t ∈ Finset.range k, ∑ s ∈ Finset.range (k - t),
      (sign (k - t) * sign (k - 1 - (t + s))) • E t (t + s + 1) =
        ∑ t ∈ Finset.range (k + 1), ∑ v ∈ Finset.range t, sign (t - v) • E v t := by
    rw [sum_range_triangle k (fun t u => (sign (k - t) * sign (k - 1 - u)) • E t (u + 1)),
      Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun t ht => ?_
    have hu' := Finset.mem_range.1 hu
    have ht' := Finset.mem_range.1 ht
    rw [show k - t = u + 1 - t + (k - 1 - u) by omega, sign_add, mul_assoc, sign_mul_self, mul_one]
  have hB : ∑ t ∈ Finset.range k, ∑ u ∈ Finset.range t,
        (sign (k - t) * sign (k - 1 - u)) • F u (t - u - 1) +
      ∑ t ∈ Finset.range (k + 1), ∑ u ∈ Finset.range (t + 1), sign (t - u) •
        (component σ u c (c u) p (p - (u : ℤ)) ≫
          entry σ (t - u) (shiftBy c u) (c u) (c t) (p - (u : ℤ)) (p + 1 - (t : ℤ)) ≫
          entry σ (k - t) (shiftBy c t) (c t) (c k) (p + 1 - (t : ℤ)) (p + 1 + 1 - (k : ℤ))) =
      0 := by
    rw [← sum_range_triangle (k + 1) (fun u t => sign (t - u) •
      (component σ u c (c u) p (p - (u : ℤ)) ≫
        entry σ (t - u) (shiftBy c u) (c u) (c t) (p - (u : ℤ)) (p + 1 - (t : ℤ)) ≫
        entry σ (k - t) (shiftBy c t) (c t) (c k) (p + 1 - (t : ℤ)) (p + 1 + 1 - (k : ℤ))))]
    have h2 : ∀ u ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - u), sign (u + s - u) •
        (component σ u c (c u) p (p - (u : ℤ)) ≫
          entry σ (u + s - u) (shiftBy c u) (c u) (c (u + s)) (p - (u : ℤ))
            (p + 1 - ((u + s : ℕ) : ℤ)) ≫
          entry σ (k - (u + s)) (shiftBy c (u + s)) (c (u + s)) (c k)
            (p + 1 - ((u + s : ℕ) : ℤ)) (p + 1 + 1 - (k : ℤ))) =
        sign (k - u) • ∑ s ∈ Finset.range (k - u - 1), sign (k - u - 1 - s) • F u s := by
      intro u hu
      rw [← hinner u hu, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.1 hs
      have hu' := Finset.mem_range.1 hu
      rw [Nat.add_sub_cancel_left, smul_smul, show k - u = s + (k - u - s) by omega, sign_add,
        show s + (k - u - s) - s = k - u - s by omega, mul_assoc, sign_mul_self, mul_one]
    rw [Finset.sum_congr rfl h2]
    cases k with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, add_zero,
        Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ m, Nat.sub_self, Nat.zero_sub,
        Nat.add_sub_cancel_left, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
        Finset.sum_empty, smul_zero, smul_zero, add_zero, add_zero,
        ← sum_range_triangle m (fun u t => (sign (m + 1 - (t + 1)) * sign (m + 1 - 1 - u)) •
          F u (t + 1 - u - 1)), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hu' := Finset.mem_range.1 hu
      rw [show m + 1 - u - 1 = m - u by omega, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [show u + s + 1 - u - 1 = s by omega, show m + 1 - 1 - u = m - u by omega,
        show m + 1 - (u + s + 1) = m - u - s by omega, show m + 1 - u = m - u + 1 by omega,
        sign_succ, smul_smul, ← add_smul]
      refine (congrArg (· • _) ?_).trans (zero_smul _ _)
      ring
  have hsign : ∀ t ∈ Finset.range (k + 1), sign (k - t) * sign (t + 1) = -sign k := fun t ht => by
    have := Finset.mem_range.1 ht
    rw [← sign_add, show k - t + (t + 1) = k + 1 by omega, sign_succ]
  rw [differentialComponent, Preadditive.comp_zsmul, Preadditive.comp_sub, Preadditive.comp_sum,
    Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul]
  rw [Finset.sum_congr rfl (fun t ht => congrArg (sign (k - t) • ·) (herase t ht)),
    Finset.sum_congr rfl (fun t ht => (congrArg (sign (k - t) • ·) (hcut t ht)).trans
      ((smul_smul _ _ _).trans (congrArg (· • _) (hsign t ht))))]
  simp only [smul_comm (sign (k - _)) (sign k), ← Finset.smul_sum, neg_smul, Finset.sum_neg_distrib,
    smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_smul, sub_neg_eq_add]
  simp only [Finset.smul_sum, smul_smul] at hA hB ⊢
  have hS := sum_skip_skip σ k c (c k) p (p + 1 + 1 - (k : ℤ))
  simp only [sign_succ, smul_neg, Finset.smul_sum, smul_smul, neg_mul, ← mul_assoc, sign_mul_self,
    one_mul, neg_smul, Finset.sum_neg_distrib, neg_neg]
  rw [hS, hA, eq_neg_of_add_eq_zero_left hB]
  abel

end InfinityCat.DerivedRectification
