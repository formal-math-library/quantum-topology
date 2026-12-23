import Canon.FusionTheory.Basic
import Canon.Other.Proofs.Category.FusionSymbols

/-!
# 6j-symbols and fusion theories

Some proofs use the multiplicity-free 6j-symbols `Canon.FusionSymbols k L`: scalars in a commutative
ring `k`, on any set `L` of labels, with invertible associativity matrices. The official fusion
theories `FusionTheory M` allow multiplicities, but their scalars are complex, the set `M` of labels
is finite, the associativity matrices are unitary and every label has a dual. So neither notion
contains the other, and the two agree where both apply.

## Main results

* `Published3.Links.FusionSymbols.Corresponds`: a fusion theory and 6j-symbols have the same vacuum,
  the same fusion rule and the same F-symbols.
* `Published3.Links.FusionSymbols.exists_corresponds_iff_subsingleton`: a fusion theory corresponds
  to 6j-symbols exactly when it has no multiplicities. These are then unique, by
  `Published3.Links.FusionSymbols.Corresponds.eq`.
* `Published3.Links.FusionSymbols.exists_corresponds_iff`: complex 6j-symbols on a finite set of
  labels correspond to a fusion theory exactly when their matrices are unitary and every label has a
  dual.
-/

namespace Published3.Links.FusionSymbols

/-- A sum over at most one index. -/
private theorem sum_const {W : Type} [Fintype W] [Subsingleton W] {c : ℂ}
    (hc : c ≠ 0 → Nonempty W) : ∑ _ : W, c = c := by
  cases isEmpty_or_nonempty W with
  | inl h => simpa using (not_imp_comm.1 hc (not_nonempty_iff.2 h)).symm
  | inr h => exact Fintype.sum_subsingleton _ h.some

/-- A sum over pairs whose second entry is determined by the first, if it exists. -/
private theorem sum_sigma_fst {M : Type*} [Fintype M] {W : M → Type} [∀ m, Fintype (W m)]
    [∀ m, Subsingleton (W m)] (g : M → ℂ) (hg : ∀ m, g m ≠ 0 → Nonempty (W m)) :
    ∑ r : Σ m, W m, g r.1 = ∑ m, g m := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun m _ => sum_const (hg m)

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- A fusion theory and complex 6j-symbols on the same labels correspond to one another if their
vacuum labels agree, if `c` is a summand of the product of `a` and `b` exactly when it can be split
into `a` and `b`, and if the F-symbol of two trees depends only on their inner labels and is the
6j-symbol of these. -/
structure Corresponds (T : FusionTheory M) (S : Canon.FusionSymbols ℂ M) : Prop where
  unit_eq : S.unit = T.one
  mem_fusion_iff : ∀ a b c, c ∈ S.fusion a b ↔ Nonempty (T.V a b c)
  F_eq : ∀ a b c u l r, S.F a b c u l.1 r.1 = T.F a b c u l r

/-- The associativity matrices of complex 6j-symbols are unitary: their rows are orthonormal. -/
def IsUnitary (S : Canon.FusionSymbols ℂ M) : Prop :=
  ∀ x y z w, ∀ p ∈ S.fusion x y, ∀ p' ∈ S.fusion x y, w ∈ S.fusion p z → w ∈ S.fusion p' z →
    ∑ q ∈ S.fusion y z, S.F x y z w p q * star (S.F x y z w p' q) = if p = p' then 1 else 0

section OfTheory

variable (T : FusionTheory M)

open scoped Classical in
/-- The F-symbols of a fusion theory without multiplicities, as a function of the inner labels. -/
private noncomputable def symbol (x y z w p q : M) : ℂ :=
  if h : Nonempty ((T.V x y p × T.V p z w) × T.V x q w × T.V y z q) then
    T.F x y z w ⟨p, h.some.1⟩ ⟨q, h.some.2⟩
  else 0

variable {T}

private theorem nonempty_of_symbol_ne_zero {x y z w p q : M} (h : symbol T x y z w p q ≠ 0) :
    Nonempty ((T.V x y p × T.V p z w) × T.V x q w × T.V y z q) := by
  by_contra h'
  exact h (dif_neg h')

variable [∀ a b c, Subsingleton (T.V a b c)]

private theorem symbol_eq (x y z w : M) (l : Σ e, T.V x y e × T.V e z w)
    (r : Σ f, T.V x f w × T.V y z f) : symbol T x y z w l.1 r.1 = T.F x y z w l r := by
  have h : Nonempty ((T.V x y l.1 × T.V l.1 z w) × T.V x r.1 w × T.V y z r.1) := ⟨l.2, r.2⟩
  rw [symbol, dif_pos h, Subsingleton.elim h.some.1 l.2, Subsingleton.elim h.some.2 r.2]

open scoped Classical in
private theorem sum_symbol_mul_star {x y z w p p' : M} (l : T.V x y p × T.V p z w)
    (l' : T.V x y p' × T.V p' z w) :
    ∑ q with Nonempty (T.V y z q), symbol T x y z w p q * star (symbol T x y z w p' q) =
      if p = p' then 1 else 0 := by
  have h := T.F_mul_star x y z w ⟨p, l⟩ ⟨p', l'⟩
  simp only [← symbol_eq] at h
  rw [sum_sigma_fst (W := fun f => T.V x f w × T.V y z f)
    fun q => symbol T x y z w p q * star (symbol T x y z w p' q)] at h
  · rw [Finset.sum_filter_of_ne, h]
    · congr 1
      exact propext ⟨fun h => congrArg Sigma.fst h,
        fun h => Sigma.ext h (by subst h; exact heq_of_eq (Subsingleton.elim _ _))⟩
    · exact fun q _ hq => (nonempty_of_symbol_ne_zero (left_ne_zero_of_mul hq)).map (·.2.2)
  · exact fun q hq => (nonempty_of_symbol_ne_zero (left_ne_zero_of_mul hq)).map (·.2)

open scoped Classical in
private theorem sum_star_mul_symbol {x y z w q q' : M} (r : T.V x q w × T.V y z q)
    (r' : T.V x q' w × T.V y z q') :
    ∑ p with Nonempty (T.V x y p), star (symbol T x y z w p q) * symbol T x y z w p q' =
      if q = q' then 1 else 0 := by
  have h := T.star_F_mul x y z w ⟨q, r⟩ ⟨q', r'⟩
  simp only [← symbol_eq] at h
  rw [sum_sigma_fst (W := fun e => T.V x y e × T.V e z w)
    fun p => star (symbol T x y z w p q) * symbol T x y z w p q'] at h
  · rw [Finset.sum_filter_of_ne, h]
    · congr 1
      exact propext ⟨fun h => congrArg Sigma.fst h,
        fun h => Sigma.ext h (by subst h; exact heq_of_eq (Subsingleton.elim _ _))⟩
    · exact fun q _ hq => (nonempty_of_symbol_ne_zero (right_ne_zero_of_mul hq)).map (·.1.1)
  · exact fun q hq => (nonempty_of_symbol_ne_zero (right_ne_zero_of_mul hq)).map (·.1)

open scoped Classical in
/-- The 6j-symbols of a fusion theory without multiplicities. -/
private noncomputable def ofTheory (T : FusionTheory M) [∀ a b c, Subsingleton (T.V a b c)] :
    Canon.FusionSymbols ℂ M where
  unit := T.one
  fusion a b := {c | Nonempty (T.V a b c)}
  unit_fusion x := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨v⟩ => (T.vacuum_left _ _ v).symm, by rintro rfl; exact ⟨T.unitR _⟩⟩
  fusion_unit x := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨v⟩ => (T.vacuum_right _ _ v).symm, by rintro rfl; exact ⟨T.unitL _⟩⟩
  F := symbol T
  F_eq_zero x y z w p q h := by
    by_contra h'
    obtain ⟨⟨a, b⟩, c, d⟩ := nonempty_of_symbol_ne_zero h'
    exact h (by simpa using ⟨⟨a⟩, ⟨b⟩, ⟨d⟩, ⟨c⟩⟩)
  F_unit x z w h := by
    obtain ⟨v⟩ : Nonempty (T.V x z w) := by simpa using h
    exact (symbol_eq x T.one z w ⟨x, T.unitL x, v⟩ ⟨z, v, T.unitR z⟩).trans (T.triangle x z w v)
  exists_inverse x y z w := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun q p => star (symbol T x y z w p q),
      fun p p' ⟨a⟩ ⟨b⟩ ⟨a'⟩ ⟨b'⟩ => (sum_symbol_mul_star ⟨a, b⟩ ⟨a', b'⟩).trans (by congr),
      fun q q' ⟨b⟩ ⟨a⟩ ⟨b'⟩ ⟨a'⟩ => (sum_star_mul_symbol ⟨a, b⟩ ⟨a', b'⟩).trans (by congr)⟩
  pentagon x y z w u p q t s := by
    have key (r : M) (h : symbol T x y z q p r * symbol T x r w u q s * symbol T y z w s r t ≠ 0) :
        Nonempty ((T.V x y p × T.V p z q × T.V q w u × T.V x s u × T.V y t s × T.V z w t) ×
          T.V x r q × T.V y z r × T.V r w s) := by
      obtain ⟨⟨a, b⟩, h₁, h₂⟩ :=
        nonempty_of_symbol_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h))
      obtain ⟨⟨-, c⟩, a', h₃⟩ :=
        nonempty_of_symbol_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h))
      obtain ⟨-, b', c'⟩ := nonempty_of_symbol_ne_zero (right_ne_zero_of_mul h)
      exact ⟨⟨a, b, c, a', b', c'⟩, h₁, h₂, h₃⟩
    by_cases h : Nonempty (T.V x y p × T.V p z q × T.V q w u × T.V x s u × T.V y t s × T.V z w t)
    · obtain ⟨a, b, c, a', b', c'⟩ := h
      have h := T.pentagon x y z w u p q s t a b c a' b' c'
      simp only [← symbol_eq] at h
      rw [sum_const fun h => (nonempty_of_symbol_ne_zero (left_ne_zero_of_mul h)).map (·.2.1)] at h
      rw [h, Finset.sum_filter_of_ne fun r _ hr => (key r hr).map (·.2.2.1)]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [sum_const fun hr => (key r hr).map (·.2.2.2),
        sum_const fun hr => (key r hr).map (·.2.2.1), sum_const fun hr => (key r hr).map (·.2.1)]
    · rw [Finset.sum_eq_zero fun r _ => by_contra fun hr => h ((key r hr).map (·.1))]
      by_contra h'
      obtain ⟨⟨b, c⟩, -, c'⟩ := nonempty_of_symbol_ne_zero (left_ne_zero_of_mul h')
      obtain ⟨⟨a, -⟩, a', b'⟩ := nonempty_of_symbol_ne_zero (right_ne_zero_of_mul h')
      exact h ⟨a, b, c, a', b', c'⟩

end OfTheory

/-- A fusion theory corresponds to at most one system of 6j-symbols. -/
theorem Corresponds.eq {T : FusionTheory M} {S S' : Canon.FusionSymbols ℂ M} (h : Corresponds T S)
    (h' : Corresponds T S') : S = S' := by
  have h₁ : S.unit = S'.unit := h.unit_eq.trans h'.unit_eq.symm
  have h₂ : S.fusion = S'.fusion := by
    ext a b c
    rw [h.mem_fusion_iff, h'.mem_fusion_iff]
  have h₃ : S.F = S'.F := by
    ext x y z w p q
    by_cases hpq : p ∈ S.fusion x y ∧ w ∈ S.fusion p z ∧ q ∈ S.fusion y z ∧ w ∈ S.fusion x q
    · simp only [h.mem_fusion_iff] at hpq
      obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩ := hpq
      exact (h.F_eq x y z w ⟨p, a, b⟩ ⟨q, d, c⟩).trans (h'.F_eq x y z w ⟨p, a, b⟩ ⟨q, d, c⟩).symm
    · rw [S.F_eq_zero _ _ _ _ _ _ hpq, S'.F_eq_zero _ _ _ _ _ _ (h₂ ▸ hpq)]
  cases S
  cases S'
  cases h₁
  cases h₂
  cases h₃
  rfl

/-- A fusion theory corresponds to 6j-symbols exactly when it has no multiplicities, that is, when
each label can be split into two given ones in at most one way. -/
theorem exists_corresponds_iff_subsingleton (T : FusionTheory M) :
    (∃ S, Corresponds T S) ↔ ∀ a b c, Subsingleton (T.V a b c) := by
  refine ⟨fun ⟨S, hS⟩ a b c => ⟨fun v v' => ?_⟩, fun hT =>
    ⟨ofTheory T, rfl, fun a b c => by simp [ofTheory], symbol_eq⟩⟩
  have h := T.F_mul_star a b T.one c ⟨c, v, T.unitL c⟩ ⟨c, v', T.unitL c⟩
  have h' := T.F_mul_star a b T.one c ⟨c, v, T.unitL c⟩ ⟨c, v, T.unitL c⟩
  simp only [← hS.F_eq] at h h'
  rw [h', if_pos trivial] at h
  by_contra hv
  rw [if_neg fun e => hv (by simpa using e)] at h
  exact one_ne_zero h

section ToTheory

variable {S : Canon.FusionSymbols ℂ M}

omit [Fintype M] [DecidableEq M] in
private theorem mem_of_F_ne_zero {x y z w p q : M} (h : S.F x y z w p q ≠ 0) :
    p ∈ S.fusion x y ∧ w ∈ S.fusion p z ∧ q ∈ S.fusion y z ∧ w ∈ S.fusion x q :=
  not_imp_comm.1 (S.F_eq_zero x y z w p q) h

variable (S) in
/-- The associativity matrix of 6j-symbols, with trees as indices. -/
private noncomputable def assocMatrix (x y z w : M) :
    Matrix (Σ e, PLift (e ∈ S.fusion x y) × PLift (w ∈ S.fusion e z))
      (Σ f, PLift (w ∈ S.fusion x f) × PLift (f ∈ S.fusion y z)) ℂ :=
  fun l r => S.F x y z w l.1 r.1

variable (hS : IsUnitary S)
include hS

open Matrix in
private theorem assocMatrix_mul_conjTranspose (x y z w : M) :
    assocMatrix S x y z w * (assocMatrix S x y z w)ᴴ = 1 := by
  ext ⟨p, ⟨a⟩, ⟨b⟩⟩ ⟨p', ⟨a'⟩, ⟨b'⟩⟩
  refine Eq.trans ?_ ((hS x y z w p a p' a' b b').trans ?_)
  · refine (sum_sigma_fst (fun q => S.F x y z w p q * star (S.F x y z w p' q)) fun q hq => ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
    · have h := mem_of_F_ne_zero (left_ne_zero_of_mul hq)
      exact ⟨⟨h.2.2.2⟩, ⟨h.2.2.1⟩⟩
    · rw [S.F_eq_zero _ _ _ _ _ _ fun h => hq h.2.2.1, zero_mul]
  · rw [Matrix.one_apply]
    congr 1
    simp only [Sigma.mk.injEq, eq_iff_iff]
    exact ⟨fun h => ⟨h, by subst h; rfl⟩, fun h => h.1⟩

open Matrix in
private theorem conjTranspose_mul_assocMatrix (x y z w : M) :
    (assocMatrix S x y z w)ᴴ * assocMatrix S x y z w = 1 := by
  obtain ⟨G, -, hG⟩ := S.exists_inverse x y z w
  let B : Matrix (Σ f, PLift (w ∈ S.fusion x f) × PLift (f ∈ S.fusion y z))
      (Σ e, PLift (e ∈ S.fusion x y) × PLift (w ∈ S.fusion e z)) ℂ := fun r l => G r.1 l.1
  have hB : B * assocMatrix S x y z w = 1 := by
    ext ⟨q, ⟨a⟩, ⟨b⟩⟩ ⟨q', ⟨a'⟩, ⟨b'⟩⟩
    refine Eq.trans ?_ ((hG q q' b a b' a').trans ?_)
    · refine (sum_sigma_fst (fun p => G q p * S.F x y z w p q') fun p hp => ?_).trans
        (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
      · have h := mem_of_F_ne_zero (right_ne_zero_of_mul hp)
        exact ⟨⟨h.1⟩, ⟨h.2.1⟩⟩
      · rw [S.F_eq_zero _ _ _ _ _ _ fun h => hp h.1, mul_zero]
    · rw [Matrix.one_apply]
      congr 1
      simp only [Sigma.mk.injEq, eq_iff_iff]
      exact ⟨fun h => ⟨h, by subst h; rfl⟩, fun h => h.1⟩
  calc (assocMatrix S x y z w)ᴴ * assocMatrix S x y z w
      = B * (assocMatrix S x y z w * (assocMatrix S x y z w)ᴴ) * assocMatrix S x y z w := by
        rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
    _ = 1 := by rw [assocMatrix_mul_conjTranspose hS, Matrix.mul_one, hB]

/-- The fusion theory of unitary 6j-symbols with duals. -/
private noncomputable def toTheory (b : M → M) (hb : ∀ a, S.F a (b a) a a S.unit S.unit ≠ 0) :
    FusionTheory M where
  V a b c := PLift (c ∈ S.fusion a b)
  one := S.unit
  dual := b
  F a b c u l r := S.F a b c u l.1 r.1
  unitL a := ⟨by simp [S.fusion_unit]⟩
  unitR a := ⟨by simp [S.unit_fusion]⟩
  cup a := ⟨(mem_of_F_ne_zero (hb a)).1⟩
  cupRev a := ⟨(mem_of_F_ne_zero (hb a)).2.2.1⟩
  unitL_unique _ _ := rfl
  unitR_unique _ _ := rfl
  vacuum_right a b h := by simpa [S.fusion_unit, eq_comm] using h.down
  vacuum_left a b h := by simpa [S.unit_fusion, eq_comm] using h.down
  F_mul_star a b c u l l' :=
    (congrFun (congrFun (assocMatrix_mul_conjTranspose hS a b c u) l) l').trans Matrix.one_apply
  star_F_mul a b c u r r' :=
    (congrFun (congrFun (conjTranspose_mul_assocMatrix hS a b c u) r) r').trans Matrix.one_apply
  triangle x w u ψ := S.F_unit x w u ψ.down
  pentagon x y z w u p q s t _ _ _ _ _ _ := by
    have key (r : M) (h : S.F x y z q p r * S.F x r w u q s * S.F y z w s r t ≠ 0) :
        q ∈ S.fusion x r ∧ r ∈ S.fusion y z ∧ s ∈ S.fusion r w :=
      have h' := (mem_of_F_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h))).2.2
      ⟨h'.2, h'.1, (mem_of_F_ne_zero (right_ne_zero_of_mul h)).2.1⟩
    dsimp only
    rw [sum_const fun h => ⟨⟨(mem_of_F_ne_zero (right_ne_zero_of_mul h)).2.1⟩⟩,
      S.pentagon x y z w u p q t s]
    refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).trans
      (Finset.sum_congr rfl fun r _ => ?_)
    · exact by_contra fun h => hr (key r h).2.1
    · simp_rw [sum_const fun h => ⟨PLift.up (key r h).2.2⟩,
        sum_const fun h => ⟨PLift.up (key r h).2.1⟩, sum_const fun h => ⟨PLift.up (key r h).1⟩]
  duality a := hb a

end ToTheory

/-- Complex 6j-symbols on a finite set of labels correspond to a fusion theory exactly when their
associativity matrices are unitary and each label `a` has a dual: a label `b` for which the entry
between the trees `a → (a b) a` and `a → a (b a)` through the vacuum is not zero. -/
theorem exists_corresponds_iff (S : Canon.FusionSymbols ℂ M) :
    (∃ T, Corresponds T S) ↔ IsUnitary S ∧ ∀ a, ∃ b, S.F a b a a S.unit S.unit ≠ 0 := by
  refine ⟨fun ⟨T, hT⟩ => ⟨fun x y z w p hp p' hp' hw hw' => ?_, fun a => ⟨T.dual a, ?_⟩⟩,
    fun ⟨hS, hS'⟩ => ?_⟩
  · have := (exists_corresponds_iff_subsingleton T).1 ⟨S, hT⟩
    obtain rfl := hT.eq (S' := ofTheory T) ⟨rfl, fun a b c => by simp [ofTheory], symbol_eq⟩
    rw [hT.mem_fusion_iff] at hp hp' hw hw'
    obtain ⟨a⟩ := hp
    obtain ⟨a'⟩ := hp'
    obtain ⟨b⟩ := hw
    obtain ⟨b'⟩ := hw'
    exact sum_symbol_mul_star (a, b) (a', b')
  · rw [hT.unit_eq]
    exact (hT.F_eq a _ a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩).trans_ne
      (T.duality a)
  · choose b hb using hS'
    exact ⟨toTheory hS b hb, rfl, fun _ _ _ => ⟨fun h => ⟨⟨h⟩⟩, fun ⟨h⟩ => h.down⟩,
      fun _ _ _ _ _ _ => rfl⟩

end Published3.Links.FusionSymbols
