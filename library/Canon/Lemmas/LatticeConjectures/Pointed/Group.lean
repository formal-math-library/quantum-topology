/-
Fusion theories in which every label is invertible: the group of labels and the 3-cocycle.
-/
import Canon.FusionTheory.LevinWen
import Canon.Lemmas.FusionTheory.Duality
import Canon.Lemmas.LatticeConjectures.Basic

/-!
# Pointed fusion theories

If every label of a fusion theory `T` is invertible, then the labels form a group, with the
antiparticle as inverse and the vacuum as unit, such that the label `c` splits into `a b` in one
way when `a * b = c` and in no way otherwise (`exists_group`). Over such a group the F-symbols
are the values of one function of three labels, `cocycle T a b c`, a normalised 3-cocycle with
values of absolute value one, and all quantum dimensions are one.

## Main results

* `LatticeConjectures.Pointed.exists_group`: the group of labels.
* `LatticeConjectures.Pointed.F_eq`: every F-symbol is a value of `cocycle`.
* `LatticeConjectures.Pointed.cocycle_pentagon`, `norm_cocycle`, `cocycle_one_left`,
  `cocycle_one_middle`, `cocycle_one_right`: the laws of the cocycle.
* `LatticeConjectures.Pointed.qdim_eq_one`, `vertexWeight_eq_one`.
-/

namespace LatticeConjectures.Pointed

open FusionTheory

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- If every label has an inverse for the fusion rules, then every quantum dimension is one. -/
theorem qdim_eq_one_of_invertible
    (h : ∀ a, ∃ b, ∀ c, Fintype.card (T.V a b c) = (if c = T.one then 1 else 0) ∧
      Fintype.card (T.V b a c) = (if c = T.one then 1 else 0)) (a : M) :
    T.qdim a = 1 := by
  obtain ⟨b, hb⟩ := h a
  obtain ⟨ψ⟩ : Nonempty (T.V a b T.one) := Fintype.card_pos_iff.mp (by simp [(hb T.one).1])
  have hs := T.sum_card_V_mul_qdim a b
  simp only [fun c => (hb c).1, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, qdim_vacuum] at hs
  rw [T.eq_dual_of_V_one ψ, qdim_dual] at hs
  nlinarith [T.qdim_pos a]

/-- If every quantum dimension is one, any two labels fuse to one label in one way. -/
theorem exists_unique_fusion (hd : ∀ a, T.qdim a = 1) (a b : M) :
    ∃ c, ∀ c', Fintype.card (T.V a b c') = if c' = c then 1 else 0 := by
  have h := T.sum_card_V_mul_qdim a b
  simp only [hd, mul_one, ← Nat.cast_sum, Nat.cast_eq_one] at h
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card (T.V a b c) ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    simp [hn] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
  refine ⟨c, fun c' => ?_⟩
  by_cases hcc : c' = c
  · subst hcc
    rw [if_pos rfl]
    omega
  · rw [if_neg hcc]
    have := Finset.single_le_sum (f := fun x => Fintype.card (T.V a b x))
      (fun x _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hcc, Finset.mem_univ c'⟩)
    omega

/-- A left tree gives a right tree with the same three labels and total charge, because the
matrices of the associativity isomorphisms are unitary. -/
theorem nonempty_right_tree {a b c u : M} (l : Σ e, T.V a b e × T.V e c u) :
    Nonempty (Σ f, T.V a f u × T.V b c f) := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  simpa using T.F_mul_star a b c u l l

/-- When every label is invertible the labels form a group such that `c` splits into `a b` in
one way when `a * b = c` and in no way otherwise. -/
theorem exists_group
    (h : ∀ a, ∃ b, ∀ c, Fintype.card (T.V a b c) = (if c = T.one then 1 else 0) ∧
      Fintype.card (T.V b a c) = (if c = T.one then 1 else 0)) :
    ∃ _ : Group M, ∀ a b c : M, Fintype.card (T.V a b c) = if a * b = c then 1 else 0 := by
  choose m hm using exists_unique_fusion T (qdim_eq_one_of_invertible T h)
  have key : ∀ a b c, T.V a b c → m a b = c := fun a b c x => by
    by_contra hne
    have hpos := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [hm, if_neg (Ne.symm hne)] at hpos
    exact lt_irrefl 0 hpos
  have hne : ∀ a b, Nonempty (T.V a b (m a b)) := fun a b =>
    Fintype.card_pos_iff.mp (by simp [hm])
  have hassoc : ∀ a b c, m (m a b) c = m a (m b c) := fun a b c => by
    obtain ⟨x⟩ := hne a b
    obtain ⟨y⟩ := hne (m a b) c
    obtain ⟨⟨f, v, w⟩⟩ := nonempty_right_tree T (u := m (m a b) c) ⟨m a b, x, y⟩
    rw [← key _ _ _ v, ← key _ _ _ w]
  refine ⟨{
    mul := m
    mul_assoc := hassoc
    one := T.one
    one_mul := fun a => key _ _ _ (T.unitR a)
    mul_one := fun a => key _ _ _ (T.unitL a)
    inv := T.dual
    inv_mul_cancel := fun a => key _ _ _ (T.cupRev a) }, fun a b c => ?_⟩
  change Fintype.card (T.V a b c) = if m a b = c then 1 else 0
  rw [hm]
  exact if_congr eq_comm rfl rfl

/-- The value of the F-symbols of the theory `T` on the labels `a b c`, in a group of labels:
the sum of the entries of the matrix `F a b c (a * b * c)`, which has one entry when the theory
is pointed. -/
noncomputable def cocycle [Mul M] (a b c : M) : ℂ :=
  ∑ l, ∑ r, T.F a b c (a * b * c) l r

variable {T}
variable [Group M] (hV : ∀ a b c : M, Fintype.card (T.V a b c) = if a * b = c then 1 else 0)

include hV

/-- A splitting of `c` into `a b` exists only when `a * b = c`. -/
theorem mul_eq_of_V {a b c : M} (x : T.V a b c) : a * b = c := by
  by_contra hne
  have hpos := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [hV, if_neg hne] at hpos
  exact lt_irrefl 0 hpos

/-- The label `c` splits into `a b` exactly when `a * b = c`. -/
theorem nonempty_V_iff {a b c : M} : Nonempty (T.V a b c) ↔ a * b = c :=
  ⟨fun ⟨x⟩ => mul_eq_of_V hV x, fun h => Fintype.card_pos_iff.mp (by simp [hV, h])⟩

/-- A splitting space of a pointed theory has at most one basis vector. -/
theorem subsingleton_V (a b c : M) : Subsingleton (T.V a b c) :=
  Fintype.card_le_one_iff_subsingleton.mp (by rw [hV]; split_ifs <;> simp)

/-- A splitting space of labels with `a * b ≠ c` is zero. -/
theorem isEmpty_V {a b c : M} (h : a * b ≠ c) : IsEmpty (T.V a b c) :=
  ⟨fun x => h (mul_eq_of_V hV x)⟩

/-- A sum over a splitting space has the one term of any of its basis vectors. -/
theorem sum_V {A : Type*} [AddCommMonoid A] {a b c : M} (x : T.V a b c) (f : T.V a b c → A) :
    ∑ y, f y = f x := by
  have := subsingleton_V hV a b c
  exact Fintype.sum_subsingleton _ x

/-- The vacuum is the unit of the group of labels. -/
theorem one_eq : T.one = 1 := by
  simpa using mul_eq_of_V hV (T.unitL T.one)

/-- The antiparticle of a label is its inverse in the group of labels. -/
theorem dual_eq (a : M) : T.dual a = a⁻¹ := by
  have h := mul_eq_of_V hV (T.cup a)
  rw [one_eq hV] at h
  exact eq_inv_of_mul_eq_one_right h

/-- All quantum dimensions of a pointed theory are one. -/
theorem qdim_eq_one (a : M) : T.qdim a = 1 := by
  refine qdim_eq_one_of_invertible T (fun a => ⟨a⁻¹, fun c => ?_⟩) a
  simp only [hV, one_eq hV, mul_inv_cancel, inv_mul_cancel, eq_comm (a := (1 : M))]
  exact ⟨trivial, trivial⟩

/-- The vertex weights of a pointed theory are one. -/
theorem vertexWeight_eq_one (a b c : M) : T.vertexWeight a b c = 1 := by
  simp [vertexWeight, qdim_eq_one hV]

/-- The left trees of given labels form a subsingleton. -/
theorem subsingleton_left_tree (a b c u : M) :
    Subsingleton (Σ e, T.V a b e × T.V e c u) := by
  refine ⟨fun ⟨e, x, y⟩ ⟨e', x', y'⟩ => ?_⟩
  obtain rfl := (mul_eq_of_V hV x).symm.trans (mul_eq_of_V hV x')
  have := subsingleton_V hV a b e
  have := subsingleton_V hV e c u
  rw [Subsingleton.elim x x', Subsingleton.elim y y']

/-- The right trees of given labels form a subsingleton. -/
theorem subsingleton_right_tree (a b c u : M) :
    Subsingleton (Σ f, T.V a f u × T.V b c f) := by
  refine ⟨fun ⟨f, x, y⟩ ⟨f', x', y'⟩ => ?_⟩
  obtain rfl := (mul_eq_of_V hV y).symm.trans (mul_eq_of_V hV y')
  have := subsingleton_V hV a f u
  have := subsingleton_V hV b c f
  rw [Subsingleton.elim x x', Subsingleton.elim y y']

/-- Every F-symbol of a pointed theory is the value of the cocycle on its three labels. -/
theorem F_eq {a b c u : M} (l : Σ e, T.V a b e × T.V e c u) (r : Σ f, T.V a f u × T.V b c f) :
    T.F a b c u l r = cocycle T a b c := by
  obtain ⟨e, x, y⟩ := l
  obtain rfl := mul_eq_of_V hV x
  obtain rfl := mul_eq_of_V hV y
  have := subsingleton_left_tree hV a b c (a * b * c)
  have := subsingleton_right_tree hV a b c (a * b * c)
  rw [cocycle, Fintype.sum_subsingleton _ ⟨a * b, x, y⟩, Fintype.sum_subsingleton _ r]

/-- The values of the cocycle have absolute value one. -/
theorem norm_cocycle (a b c : M) : ‖cocycle T a b c‖ = 1 := by
  obtain ⟨x⟩ := (nonempty_V_iff hV).mpr (rfl : a * b = a * b)
  obtain ⟨y⟩ := (nonempty_V_iff hV).mpr (rfl : a * b * c = a * b * c)
  obtain ⟨r⟩ := nonempty_right_tree T (u := a * b * c) ⟨a * b, x, y⟩
  have := subsingleton_right_tree hV a b c (a * b * c)
  have h := T.F_mul_star a b c _ ⟨a * b, x, y⟩ ⟨a * b, x, y⟩
  rw [Fintype.sum_subsingleton _ r, if_pos rfl, F_eq hV, Complex.star_def, Complex.mul_conj'] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h)

/-- The pentagon equation of a pointed theory is the 3-cocycle equation. -/
theorem cocycle_pentagon (x y z w : M) :
    cocycle T (x * y) z w * cocycle T x y (z * w) =
      cocycle T x y z * cocycle T x (y * z) w * cocycle T y z w := by
  obtain ⟨a⟩ := (nonempty_V_iff hV).mpr (rfl : x * y = x * y)
  obtain ⟨b⟩ := (nonempty_V_iff hV).mpr (rfl : x * y * z = x * y * z)
  obtain ⟨c⟩ := (nonempty_V_iff hV).mpr (rfl : x * y * z * w = x * y * z * w)
  obtain ⟨a'⟩ := (nonempty_V_iff hV (a := x) (b := y * z * w) (c := x * y * z * w)).mpr (by group)
  obtain ⟨b'⟩ := (nonempty_V_iff hV (a := y) (b := z * w) (c := y * z * w)).mpr (by group)
  obtain ⟨c'⟩ := (nonempty_V_iff hV).mpr (rfl : z * w = z * w)
  obtain ⟨g⟩ := (nonempty_V_iff hV (a := x * y) (b := z * w) (c := x * y * z * w)).mpr (by group)
  obtain ⟨h⟩ := (nonempty_V_iff hV (a := x) (b := y * z) (c := x * y * z)).mpr (by group)
  obtain ⟨i⟩ := (nonempty_V_iff hV).mpr (rfl : y * z = y * z)
  obtain ⟨j⟩ := (nonempty_V_iff hV).mpr (rfl : y * z * w = y * z * w)
  have hp := T.pentagon x y z w (x * y * z * w) (x * y) (x * y * z) (y * z * w) (z * w)
    a b c a' b' c'
  rw [sum_V hV g, Fintype.sum_eq_single (y * z)] at hp
  · rw [sum_V hV h, sum_V hV i, sum_V hV j] at hp
    simpa only [F_eq hV] using hp
  · intro r hr
    have := isEmpty_V hV (a := y) (b := z) (c := r) (Ne.symm hr)
    simp

/-- The cocycle is one when its middle argument is the unit. -/
theorem cocycle_one_middle (a b : M) : cocycle T a 1 b = 1 := by
  obtain ⟨ψ⟩ := (nonempty_V_iff hV).mpr (rfl : a * b = a * b)
  have h := T.triangle a b (a * b) ψ
  rwa [F_eq hV, one_eq hV] at h

/-- The cocycle is one when its first argument is the unit. -/
theorem cocycle_one_left (a b : M) : cocycle T 1 a b = 1 := by
  obtain ⟨ψ⟩ := (nonempty_V_iff hV).mpr (rfl : a * b = a * b)
  have h := T.F_vacuum_left a b (a * b) ψ ψ
  rwa [if_pos rfl, F_eq hV, one_eq hV] at h

/-- The cocycle is one when its last argument is the unit. -/
theorem cocycle_one_right (a b : M) : cocycle T a b 1 = 1 := by
  obtain ⟨ψ⟩ := (nonempty_V_iff hV).mpr (rfl : a * b = a * b)
  have h := T.F_vacuum_right a b (a * b) ψ ψ
  rwa [if_pos rfl, F_eq hV, one_eq hV] at h

/-- The vertices of a pointed theory carry no state of their own. -/
theorem vertex_eq_none {D : Type u} {V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}
    {v : V}
    (x : T.SiteBasis Γ (Sum.inr v)) : x = none := by
  rcases x with _ | ⟨⟨a, b, c, y⟩, hy⟩
  · rfl
  · have := subsingleton_V hV a b c
    exact absurd hy (not_lt.mpr (Fintype.card_le_one_iff_subsingleton.mpr this))

end LatticeConjectures.Pointed
