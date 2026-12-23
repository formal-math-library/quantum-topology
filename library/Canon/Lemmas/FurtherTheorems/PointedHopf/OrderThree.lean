import Canon.Lemmas.FurtherTheorems.PointedHopf.Invariants
import Canon.Lemmas.FurtherTheorems.PointedHopf.LatticeModule
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.QuantumGroup.SymmetricPair.CorootSum

/-!
# The order three at a double bond with a further neighbour

Let the scalars `χ_i(g_i)` have order three on a component of type `B_n` or `C_n` with `n ≥ 3` or
`F_4`.  Then the Serre relations and the vanishing of the cubes of root vectors do not define a
finite-dimensional algebra, whatever the root vectors are, and this algebra has a cyclic module
whose cohomology is not finite over its cohomology algebra.

For a double bond with short end `i` and long end `j`, and a neighbour `m` of an end, there is a
module with seven or eight weight vectors, up to translation.  The monomial `x_m x_i x_j x_i x_i` or
`x_m x_j x_i x_i x_j x_i` acts on it without being nilpotent, and one of the weight vectors spans
invariants.

## Main statements

* `FurtherTheorems.PointedHopf.not_finite_of_orderOf_eq_three`: the quotient is infinite-dimensional.
* `FurtherTheorems.PointedHopf.exists_not_finite_extModule_of_orderOf_eq_three`: the module whose
  cohomology is not finite.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In finite type, the Cartan integers at a double bond with short end `i` and long end `j` and a
neighbour `m` of an end. -/
theorem IsFiniteType.cartan_of_cartan_eq_neg_two (hC : C.IsFiniteType) {i j m : I}
    (h : C.cartan i j = -2) (hi : m ≠ i) (hj : m ≠ j) (hm : C.cartan i m ≠ 0 ∨ C.cartan j m ≠ 0) :
    C.cartan j i = -1 ∧
      (C.cartan i m = -1 ∧ C.cartan m i = -1 ∧ C.cartan j m = 0 ∧ C.cartan m j = 0 ∨
        C.cartan i m = 0 ∧ C.cartan m i = 0 ∧ C.cartan j m = -1 ∧ C.cartan m j = -1) := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    rw [C.cartan_diag] at h
    norm_num at h
  have hji : C.cartan j i = -1 := by
    have h4 := hC.cartan_mul_cartan_lt_four hij
    have hle := C.cartan_nonpos j i hij.symm
    have hne : C.cartan j i ≠ 0 := fun h0 => by
      rw [(C.cartan_eq_zero_iff i j).2 h0] at h
      norm_num at h
    rw [h] at h4
    omega
  have hd : (C.d j : ℤ) = 2 * C.d i := by
    have hs := C.symm i j
    rw [h, hji] at hs
    linarith
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hdm : (0 : ℤ) < C.d m := by exact_mod_cast C.d_pos m
  have him := C.cartan_nonpos i m hi.symm
  have hjm := C.cartan_nonpos j m hj.symm
  have hmi := C.cartan_nonpos m i hi
  have hmj := C.cartan_nonpos m j hj
  have hsi := C.symm i m
  have hsj := C.symm j m
  have key : ∀ x y z : ℤ, z ≠ 0 → 0 < 2 * C.d i * x ^ 2 + 4 * C.d i * y ^ 2 + 2 * C.d m * z ^ 2
      - 4 * x * y * C.d i + 2 * x * z * (C.d i * C.cartan i m)
      + 4 * y * z * (C.d i * C.cartan j m) := fun x y z hz => by
    have hpos := hC (x • Pi.single i 1 + y • Pi.single j 1 + z • Pi.single m 1) fun h0 => by
      have h := congrFun h0 m
      simp [hi, hj, hz] at h
    rw [rootNorm_smul_single_add, h, hd] at hpos
    linarith
  refine ⟨hji, ?_⟩
  have hzi := C.cartan_eq_zero_iff i m
  have hzj := C.cartan_eq_zero_iff j m
  rw [hd] at hsj
  generalize C.cartan i m = a at *
  generalize C.cartan j m = b at *
  generalize C.cartan m i = a' at *
  generalize C.cartan m j = b' at *
  generalize (C.d i : ℤ) = D at *
  generalize (C.d m : ℤ) = M at *
  obtain rfl | ha := eq_or_ne a 0
  · have ha' : a' = 0 := hzi.1 rfl
    have hb : b ≠ 0 := hm.resolve_left (absurd rfl)
    have hb' : b' ≤ -1 := by
      have : b' ≠ 0 := fun h => hb (hzj.2 h)
      omega
    have h1 : M ≤ -(2 * D * b) := by nlinarith
    have h2 : 0 < D * (2 + b) := by linarith [key 2 2 1 one_ne_zero]
    have h3 := (mul_pos_iff_of_pos_left hdi).1 h2
    obtain rfl : b = -1 := by omega
    have h4 : 0 < M * (2 + b') := by linarith [key 1 1 1 one_ne_zero]
    have h5 := (mul_pos_iff_of_pos_left hdm).1 h4
    exact Or.inr ⟨rfl, ha', rfl, by omega⟩
  · have ha' : a' ≤ -1 := by
      have : a' ≠ 0 := fun h => ha (hzi.2 h)
      omega
    have h1 : M ≤ -(D * a) := by nlinarith
    have h2 : 0 < D * (2 + a + 2 * b) := by linarith [key 2 1 1 one_ne_zero]
    have h3 := (mul_pos_iff_of_pos_left hdi).1 h2
    obtain rfl : a = -1 := by omega
    obtain rfl : b = 0 := by omega
    have h4 : 0 < M * (2 + a') := by linarith [key 2 1 2 two_ne_zero]
    have h5 := (mul_pos_iff_of_pos_left hdm).1 h4
    exact Or.inl ⟨rfl, by omega, rfl, hzj.1 rfl⟩

end QuantumGroup.CartanDatum

open FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

open LatticeModule

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] {D : FiniteCartanDatum θ Γ k}

namespace OrderThree

variable {i j m : Fin θ}

/-- The steps of the three generators. -/
def step (i j m : Fin θ) (s : ℤ) (a : Fin θ) : ℤ × ℤ :=
  if a = i then (0, -1) else if a = j then (-1, 0) else if a = m then (s, 3) else 0

/-- The coefficients of the generators, for a neighbour `m` of the short end `i`. -/
def shortCoeff (i j m : Fin θ) (r : k) (a : Fin θ) (v : ℤ × ℤ) : k :=
  if a = i then if v = (0, 2) ∨ v = (0, 1) ∨ v = (1, 4) ∨ v = (1, 3) then 1 else 0
  else if a = j then if v = (1, 2) ∨ v = (2, 4) then 1 else 0
  else if a = m then if v = (0, 0) then r else if v = (0, 1) then 1 else 0
  else 0

/-- The coefficients of the generators, for a neighbour `m` of the long end `j`. -/
def longCoeff (i j m : Fin θ) (r : k) (a : Fin θ) (v : ℤ × ℤ) : k :=
  if a = i then if v = (0, 1) ∨ v = (1, 3) ∨ v = (1, 2) ∨ v = (2, 4) ∨ v = (2, 5) then 1 else 0
  else if a = j then if v = (2, 3) ∨ v = (1, 1) then 1 else 0
  else if a = m then if v = (0, 0) then 1 else if v = (0, 1) then r else 0
  else 0

/-- The position of a point of the root lattice. -/
def pos (i j m : Fin θ) (s : ℤ) : (Fin θ → ℤ) →+ ℤ × ℤ where
  toFun δ := (s * δ m - δ j, 3 * δ m - δ i)
  map_zero' := by simp
  map_add' δ δ' := by
    simp only [Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring

/-- The simple roots are the steps. -/
theorem pos_single (hij : i ≠ j) (him : m ≠ i) (hjm : m ≠ j) (s : ℤ) (a : Fin θ) :
    pos i j m s (Pi.single a 1) = step i j m s a := by
  change (s * (Pi.single a 1 : Fin θ → ℤ) m - (Pi.single a 1 : Fin θ → ℤ) j,
    3 * (Pi.single a 1 : Fin θ → ℤ) m - (Pi.single a 1 : Fin θ → ℤ) i) = _
  by_cases hi : a = i
  · subst hi; simp [step, him, hij.symm]
  by_cases hj : a = j
  · subst hj; simp [step, hi, hjm, hij]
  by_cases hm : a = m
  · subst hm; simp [step, hi, hj, Ne.symm hi, Ne.symm hj]
  · simp [step, hi, hj, hm, Ne.symm hi, Ne.symm hj, Ne.symm hm]

/-- The positions at which the generators act, in the two cases `t = 0` and `t = 1`. -/
def IsVertex (t : ℤ) (v : ℤ × ℤ) : Prop :=
  0 ≤ v.1 ∧ v.1 ≤ 2 ∧ 2 * v.1 - t ≤ v.2 ∧ v.2 ≤ 2 * v.1 - t + 2

/-- Two positions do not differ by three times a nonzero vector. -/
theorem IsVertex.eq_zero {t : ℤ} {v u : ℤ × ℤ} (h : IsVertex t v) (h' : IsVertex t (v + 3 • u)) :
    u = 0 := by
  obtain ⟨x, y⟩ := v
  obtain ⟨a, b⟩ := u
  simp only [IsVertex, Prod.smul_mk, Prod.mk_add_mk, nsmul_eq_mul, Nat.cast_ofNat] at h h'
  rw [Prod.mk_eq_zero]
  omega

/-- The generators act between positions, for a neighbour of the short end. -/
theorem shortCoeff_ne_zero (hij : i ≠ j) (him : m ≠ i) (hjm : m ≠ j) {r : k} {a : Fin θ} {v : ℤ × ℤ}
    (h : shortCoeff i j m r a v ≠ 0) :
    (a = i ∨ a = j ∨ a = m) ∧ IsVertex 0 v ∧ IsVertex 0 (v + step i j m 1 a) := by
  simp only [shortCoeff] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 <;> first | exact absurd rfl h | skip
  · subst h1; rcases h2 with rfl | rfl | rfl | rfl <;> simp [IsVertex, step]
  · subst h3; rcases h4 with rfl | rfl <;> simp [IsVertex, step, *]
  all_goals subst_vars; simp [IsVertex, step, *]

/-- The generators act between positions, for a neighbour of the long end. -/
theorem longCoeff_ne_zero (hij : i ≠ j) (him : m ≠ i) (hjm : m ≠ j) {r : k} {a : Fin θ} {v : ℤ × ℤ}
    (h : longCoeff i j m r a v ≠ 0) :
    (a = i ∨ a = j ∨ a = m) ∧ IsVertex 1 v ∧ IsVertex 1 (v + step i j m 2 a) := by
  simp only [longCoeff] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 <;> first | exact absurd rfl h | skip
  · subst h1; rcases h2 with rfl | rfl | rfl | rfl | rfl <;> simp [IsVertex, step]
  · subst h3; rcases h4 with rfl | rfl <;> simp [IsVertex, step, *]
  all_goals subst_vars; simp [IsVertex, step, *]

/-- **The Serre relations** for a neighbour of the short end. -/
theorem string_shortCoeff (hij : i ≠ j) (him : m ≠ i) (hjm : m ≠ j)
    (h3 : (1 : k) + D.χ i (D.g i) + D.χ i (D.g i) ^ 2 = 0)
    (e1 : D.serreExp i m = 2) (e2 : D.serreExp m i = 2) (e3 : D.serreExp i j = 3)
    (e4 : D.serreExp j i = 2) (e5 : D.serreExp j m = 1) (e6 : D.serreExp m j = 1) {a b : Fin θ}
    (ha : a = i ∨ a = j ∨ a = m) (hb : b = i ∨ b = j ∨ b = m) (hab : a ≠ b) (v : ℤ × ℤ) :
    string D (step i j m 1) (shortCoeff i j m ((1 + D.χ i (D.g i)) * D.χ m (D.g i))) a b
      (D.serreExp a b) v = 0 := by
  by_cases h : IsVertex 0 v
  · obtain ⟨x, y⟩ := v
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only at h1 h2 h3 h4
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | skip
    all_goals
      simp only [e1, e2, e3, e4, e5, e6]
      interval_cases x <;> interval_cases y <;>
        simp [string, step, shortCoeff, him, hjm, hij.symm]
    all_goals grind
  · have h0 : ∀ a, shortCoeff i j m ((1 + D.χ i (D.g i) : k) * D.χ m (D.g i)) a v = 0 := fun a =>
      of_not_not fun h' => h (shortCoeff_ne_zero hij him hjm h').2.1
    exact string_apply_eq_zero (h0 a) (h0 b) _

/-- **The Serre relations** for a neighbour of the long end. -/
theorem string_longCoeff (hij : i ≠ j) (him : m ≠ i) (hjm : m ≠ j)
    (h3 : (1 : k) + D.χ i (D.g i) + D.χ i (D.g i) ^ 2 = 0)
    (hq : (D.χ i (D.g m) : k) * D.χ m (D.g i) = 1)
    (e1 : D.serreExp i m = 1) (e2 : D.serreExp m i = 1) (e3 : D.serreExp i j = 3)
    (e4 : D.serreExp j i = 2) (e5 : D.serreExp j m = 2) (e6 : D.serreExp m j = 2) {a b : Fin θ}
    (ha : a = i ∨ a = j ∨ a = m) (hb : b = i ∨ b = j ∨ b = m) (hab : a ≠ b) (v : ℤ × ℤ) :
    string D (step i j m 2) (longCoeff i j m (D.χ i (D.g m) : k)) a b (D.serreExp a b) v = 0 := by
  by_cases h : IsVertex 1 v
  · obtain ⟨x, y⟩ := v
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only at h1 h2 h3 h4
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | skip
    all_goals
      simp only [e1, e2, e3, e4, e5, e6]
      interval_cases x <;> interval_cases y <;>
        simp [string, step, longCoeff, him, hjm, hij.symm]
    all_goals grind
  · have h0 : ∀ a, longCoeff i j m (D.χ i (D.g m) : k) a v = 0 := fun a =>
      of_not_not fun h' => h (longCoeff_ne_zero hij him hjm h').2.1
    exact string_apply_eq_zero (h0 a) (h0 b) _

/-- The weight of a combination of three simple roots. -/
theorem toWeight_eq (hij : i ≠ j) (him : m ≠ i) (hjm : m ≠ j) {β : Fin θ → ℤ}
    (hβ : ∀ a, ¬(a = i ∨ a = j ∨ a = m) → β a = 0) (a : Fin θ) : D.toWeight β a =
      β i * D.cartan a i + β j * D.cartan a j + β m * D.cartan a m := by
  rw [D.toWeight_apply, ← Finset.sum_subset (Finset.subset_univ {i, j, m}) fun b _ hb => by
    rw [hβ b (by simpa using hb), zero_mul], Finset.sum_insert (by simp [hij, him.symm]),
    Finset.sum_insert (by simp [hjm.symm]), Finset.sum_singleton, add_assoc]

/-- The values of a reflected combination of three simple roots. -/
theorem rootReflection_apply_of_ne {a b : Fin θ} (h : b ≠ a) (β : Fin θ → ℤ) :
    D.rootReflection a β b = β b := by
  simp [QuantumGroup.CartanDatum.rootReflection, h]

/-- The reflected coefficient. -/
theorem rootReflection_apply_self (a : Fin θ) (β : Fin θ → ℤ) :
    D.rootReflection a β a = β a - D.toWeight β a := by
  simp [QuantumGroup.CartanDatum.rootReflection]

/-- No root lies at the position zero, for a neighbour of the short end. -/
theorem pos_ne_zero_of_short (hij : i ≠ j) (him : m ≠ i) (hjm : m ≠ j) (e1 : D.cartan i j = -2)
    (e2 : D.cartan i m = -1) (e3 : D.cartan m i = -1) (e4 : D.cartan m j = 0) {β : Fin θ → ℤ}
    (hβ : β ∈ D.roots) (hs : ∀ a, ¬(a = i ∨ a = j ∨ a = m) → β a = 0) : pos i j m 1 β ≠ 0 := by
  intro h
  have h1 : 1 * β m - β j = 0 := congrArg Prod.fst h
  have h2 : 3 * β m - β i = 0 := congrArg Prod.snd h
  have hβ' := D.rootReflection_mem_roots i hβ
  have w1 := toWeight_eq (D := D) hij him hjm hs i
  have w2 := toWeight_eq (D := D) hij him hjm (β := D.rootReflection i β) (fun a ha => by
    rw [rootReflection_apply_of_ne fun h => ha (Or.inl h), hs a ha]) m
  rw [D.cartan_diag, e1, e2] at w1
  rw [D.cartan_diag, e3, e4, rootReflection_apply_self, rootReflection_apply_of_ne hij.symm,
    rootReflection_apply_of_ne him, w1] at w2
  have hm : β m = 0 := by
    obtain h | h := D.isSemisimple.1.nonneg_or_nonpos_of_mem_roots
      (D.rootReflection_mem_roots m hβ') <;>
    · have h3 := h m
      have h4 := h j
      rw [rootReflection_apply_self, rootReflection_apply_of_ne him, w2] at h3
      rw [rootReflection_apply_of_ne hjm.symm, rootReflection_apply_of_ne hij.symm] at h4
      simp only [Pi.zero_apply] at h3 h4
      linarith
  refine D.ne_zero_of_mem_roots hβ (funext fun a => ?_)
  by_cases ha : a = i ∨ a = j ∨ a = m
  · rcases ha with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith
  · exact hs a ha

/-- No root lies at the position zero, for a neighbour of the long end. -/
theorem pos_ne_zero_of_long (hij : i ≠ j) (him : m ≠ i) (hjm : m ≠ j) (e1 : D.cartan i j = -2)
    (e2 : D.cartan i m = 0) (e3 : D.cartan m i = 0) (e4 : D.cartan m j = -1)
    (e5 : D.cartan j i = -1) (e6 : D.cartan j m = -1) {β : Fin θ → ℤ} (hβ : β ∈ D.roots)
    (hs : ∀ a, ¬(a = i ∨ a = j ∨ a = m) → β a = 0) : pos i j m 2 β ≠ 0 := by
  intro h
  have h1 : 2 * β m - β j = 0 := congrArg Prod.fst h
  have h2 : 3 * β m - β i = 0 := congrArg Prod.snd h
  have hβ' := D.rootReflection_mem_roots i hβ
  have hs' : ∀ a, ¬(a = i ∨ a = j ∨ a = m) → D.rootReflection i β a = 0 := fun a ha => by
    rw [rootReflection_apply_of_ne fun h => ha (Or.inl h), hs a ha]
  have w1 := toWeight_eq (D := D) hij him hjm hs i
  have w2 := toWeight_eq (D := D) hij him hjm hs' j
  have w3 := toWeight_eq (D := D) hij him hjm (β := D.rootReflection j (D.rootReflection i β))
    (fun a ha => by rw [rootReflection_apply_of_ne fun h => ha (Or.inr (Or.inl h)), hs' a ha]) m
  rw [D.cartan_diag, e1, e2] at w1
  rw [D.cartan_diag, e5, e6, rootReflection_apply_self, rootReflection_apply_of_ne hij.symm,
    rootReflection_apply_of_ne him, w1] at w2
  rw [D.cartan_diag, e3, e4, rootReflection_apply_self, rootReflection_apply_of_ne hij,
    rootReflection_apply_of_ne hjm, w2, rootReflection_apply_self, rootReflection_apply_of_ne him,
    rootReflection_apply_of_ne hij.symm, w1] at w3
  have hm : β m = 0 := by
    obtain h | h := D.isSemisimple.1.nonneg_or_nonpos_of_mem_roots
      (D.rootReflection_mem_roots m (D.rootReflection_mem_roots j hβ')) <;>
    · have h3 := h m
      have h4 := h i
      rw [rootReflection_apply_self, rootReflection_apply_of_ne hjm, rootReflection_apply_of_ne him,
        w3] at h3
      rw [rootReflection_apply_of_ne him.symm, rootReflection_apply_of_ne hij,
        rootReflection_apply_self, w1] at h4
      simp only [Pi.zero_apply] at h3 h4
      linarith
  refine D.ne_zero_of_mem_roots hβ (funext fun a => ?_)
  by_cases ha : a = i ∨ a = j ∨ a = m
  · rcases ha with rfl | rfl | rfl <;> simp only [Pi.zero_apply] <;> linarith
  · exact hs a ha

/-- There are infinitely many invariants, up to characters, when the generators act between the
positions, a monomial `y` leads from the position zero to itself and a monomial `p` from there to a
position `e` at which all generators act as zero. -/
theorem exists_semiinvariants_of_coeff (hij : i ≠ j) (him : m ≠ i) (hjm : m ≠ j) {s t : ℤ}
    {c : Fin θ → ℤ × ℤ → k} (hc : ∀ a v, c a v ≠ 0 →
      (a = i ∨ a = j ∨ a = m) ∧ IsVertex t v ∧ IsVertex t (v + step i j m s a))
    (hserre : ∀ a b, (a = i ∨ a = j ∨ a = m) → (b = i ∨ b = j ∨ b = m) → a ≠ b → ∀ v,
      string D (step i j m s) c a b (D.serreExp a b) v = 0)
    (hroot : ∀ β ∈ D.roots, (∀ a, ¬(a = i ∨ a = j ∨ a = m) → β a = 0) → pos i j m s β ≠ 0)
    {p y : List (Fin θ)} {e : ℤ × ℤ} (hy0 : wordDegree y ≠ 0) (hy1 : pos i j m s (wordDegree y) = 0)
    (hp1 : pos i j m s (wordDegree p) + e = 0) (hy : coefficient (step i j m s) c y 0 ≠ 0)
    (hp : coefficient (step i j m s) c p e ≠ 0) (he : ∀ a, c a (e - step i j m s a) = 0)
    {lam : D.LinkingParameters} (hlam : lam.scalar = 0) :
    ∃ (φ : LinkedHopfAlgebra lam →ₐ[k] Module.End k ((Fin θ → ℤ) → k)) (f : (Fin θ → ℤ) → k)
      (a : ℕ → LinkedHopfAlgebra lam) (χ : Γ →* kˣ),
      (∀ β ∈ D.roots, ∀ x ∈ freePiece k β, ∀ N, 3 ≤ N →
        φ (lift k (LinkedHopfAlgebra.x lam) x ^ N) = 0) ∧
      LinearIndependent k (fun n => φ (a n) f) ∧ ∀ n,
        (∀ i, φ (LinkedHopfAlgebra.x lam i) (φ (a n) f) = 0) ∧
        ∀ g, φ (LinkedHopfAlgebra.group lam g) (φ (a n) f) = (χ g : k) ^ n • φ (a n) f := by
  have h0 : ∀ a, ¬(a = i ∨ a = j ∨ a = m) → c a = 0 := fun a ha => funext fun v =>
    of_not_not fun h => ha (hc a v h).1
  have hserre' : ∀ a b, a ≠ b → string D (fun a => Pi.single a 1)
      (fun a δ => c a (pos i j m s δ + e)) a b (D.serreExp a b) = 0 :=
    fun a b hab => funext fun δ => by
    rw [string_comp, funext (pos_single hij him hjm s)]
    have hn : D.serreExp a b ≠ 0 := by
      have := D.cartan_nonpos a b hab
      rw [QuantumGroup.CartanDatum.serreExp]
      omega
    by_cases ha : a = i ∨ a = j ∨ a = m
    · by_cases hb : b = i ∨ b = j ∨ b = m
      · exact hserre a b ha hb hab _
      · rw [string_eq_zero (Or.inr (h0 b hb)) hn, Pi.zero_apply, Pi.zero_apply]
    · rw [string_eq_zero (Or.inl (h0 a ha)) hn, Pi.zero_apply, Pi.zero_apply]
  obtain ⟨f, a, hind, ha⟩ := exists_semiinvariants hlam hserre' (p := p) hy0
    (fun n => by
      rwa [coefficient_comp, funext (pos_single hij him hjm s), map_sub, map_nsmul, hy1, smul_zero,
        sub_zero, hp1])
    (fun n => by
      rwa [coefficient_comp, funext (pos_single hij him hjm s), map_neg, map_nsmul, hy1, smul_zero,
        neg_zero, zero_add])
    fun a n => by
      rw [map_sub, map_neg, map_nsmul, hy1, smul_zero, neg_zero, pos_single hij him hjm, zero_sub,
        neg_add_eq_sub, he]
  refine ⟨rep hlam hserre', f, a, character D (wordDegree y), fun β hβ x hx N hN => ?_, hind, ha⟩
  rw [map_pow, rep_lift]
  refine lift_pow_eq_zero (S := {δ | IsVertex t (pos i j m s δ + e)})
    (L := {a | a = i ∨ a = j ∨ a = m}) (fun a δ h => ?_)
    (D.ne_zero_of_mem_roots hβ) hx (fun h δ hδ h' => ?_) hN
  · obtain ⟨h1, h2, h3⟩ := hc a _ h
    refine ⟨h1, h2, ?_⟩
    rwa [Set.mem_ofPred_eq, map_add, pos_single hij him hjm, add_right_comm]
  · rw [Set.mem_ofPred_eq, map_add, map_nsmul, add_right_comm] at h'
    exact hroot _ hβ h (IsVertex.eq_zero hδ h')

end OrderThree

open OrderThree

/-- **Order three at a double bond with a further neighbour.**  Let the scalar `χ_i(g_i)` have order
three at the short end `i` of a double bond one of whose ends has a further neighbour `m`.  Then
`U(D, 0)` has a representation in which the third and higher powers of all elements whose degree is
a root act as zero, and some vector has infinitely many linearly independent images on which the
`x_i` act as zero and the group by the powers of a character. -/
theorem exists_representation_of_orderOf_eq_three {i j m : Fin θ}
    (h3 : orderOf (D.χ i (D.g i)) = 3) (h : D.cartan i j = -2) (hi : m ≠ i) (hj : m ≠ j)
    (hm : D.cartan i m ≠ 0 ∨ D.cartan j m ≠ 0) {lam : D.LinkingParameters} (hlam : lam.scalar = 0) :
    ∃ (φ : LinkedHopfAlgebra lam →ₐ[k] Module.End k ((Fin θ → ℤ) → k)) (f : (Fin θ → ℤ) → k)
      (a : ℕ → LinkedHopfAlgebra lam) (χ : Γ →* kˣ),
      (∀ β ∈ D.roots, ∀ x ∈ freePiece k β, ∀ N, 3 ≤ N →
        φ (lift k (LinkedHopfAlgebra.x lam) x ^ N) = 0) ∧
      LinearIndependent k (fun n => φ (a n) f) ∧ ∀ n,
        (∀ i, φ (LinkedHopfAlgebra.x lam i) (φ (a n) f) = 0) ∧
        ∀ g, φ (LinkedHopfAlgebra.group lam g) (φ (a n) f) = (χ g : k) ^ n • φ (a n) f := by
  have hij : i ≠ j := by
    rintro rfl
    rw [D.cartan_diag] at h
    norm_num at h
  have hq : (1 : k) + D.χ i (D.g i) + D.χ i (D.g i) ^ 2 = 0 := by
    have h1 : (D.χ i (D.g i) : k) ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← h3, pow_orderOf_eq_one, Units.val_one]
    have h2 : (D.χ i (D.g i) : k) - 1 ≠ 0 := sub_ne_zero.2 (Units.val_eq_one.not.2 (D.ne_one i))
    exact (mul_eq_zero.1 (by linear_combination h1 : ((D.χ i (D.g i) : k) - 1) *
      (1 + D.χ i (D.g i) + D.χ i (D.g i) ^ 2) = 0)).resolve_left h2
  obtain ⟨hji, ⟨him, hmi, hjm, hmj⟩ | ⟨him, hmi, hjm, hmj⟩⟩ :=
    D.isSemisimple.1.cartan_of_cartan_eq_neg_two h hi hj hm
  · have hr : (1 + D.χ i (D.g i)) * (D.χ m (D.g i) : k) ≠ 0 :=
      mul_ne_zero (fun h0 => pow_ne_zero 2 (Units.ne_zero (D.χ i (D.g i)))
        (by linear_combination hq - h0)) (Units.ne_zero _)
    refine exists_semiinvariants_of_coeff (s := 1) (t := 0) (y := [m, i, j, i, i])
      (p := [j, i, i, j, i, i]) (e := (2, 4)) hij hi hj
      (fun a v => shortCoeff_ne_zero hij hi hj)
      (fun a b ha hb hab => string_shortCoeff hij hi hj hq ?_ ?_ ?_ ?_ ?_ ?_ ha hb hab)
      (fun β => pos_ne_zero_of_short hij hi hj h him hmi hmj) ?_ ?_ ?_ ?_ ?_ ?_ hlam
    any_goals simp [QuantumGroup.CartanDatum.serreExp, *]; done
    · exact fun h0 => by simpa [wordDegree, hi.symm, hj.symm] using congrFun h0 m
    · simp [wordDegree_cons, pos_single hij hi hj, step, hi, hj, hij.symm]
    · simp [wordDegree_cons, pos_single hij hi hj, step, hij.symm]
    · change coefficient _ _ _ (0, 0) ≠ 0
      simpa [coefficient, step, shortCoeff, hi, hj, hij.symm] using hr
    · simp [coefficient, step, shortCoeff, hij.symm]
    · intro a
      by_contra h0
      rcases (shortCoeff_ne_zero hij hi hj h0).1 with rfl | rfl | rfl <;>
        simp [step, hi, hj, hij.symm, shortCoeff] at h0
  · refine exists_semiinvariants_of_coeff (s := 2) (t := 1) (y := [m, j, i, i, j, i])
      (p := [i, i, j, i, i, j, i]) (e := (2, 5)) hij hi hj
      (fun a v => longCoeff_ne_zero hij hi hj)
      (fun a b ha hb hab => string_longCoeff hij hi hj hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb hab)
      (fun β => pos_ne_zero_of_long hij hi hj h him hmi hmj hji hjm) ?_ ?_ ?_ ?_ ?_ ?_ hlam
    any_goals simp [QuantumGroup.CartanDatum.serreExp, *]; done
    · rw [← Units.val_mul, D.cartan_condition, hmi, zpow_zero, Units.val_one]
    · exact fun h0 => by simpa [wordDegree, hi.symm, hj.symm] using congrFun h0 m
    · simp [wordDegree_cons, pos_single hij hi hj, step, hi, hj, hij.symm]
    · simp [wordDegree_cons, pos_single hij hi hj, step, hij.symm]
    · change coefficient _ _ _ (0, 0) ≠ 0
      simp [coefficient, step, longCoeff, hi, hj, hij.symm]
    · simp [coefficient, step, longCoeff, hij.symm]
    · intro a
      by_contra h0
      rcases (longCoeff_ne_zero hij hi hj h0).1 with rfl | rfl | rfl <;>
        simp [step, hi, hj, hij.symm, longCoeff] at h0

section Quotient

variable [hodd : D.HasOddOrders] {i j m : Fin θ}
  (h3 : orderOf (D.χ i (D.g i)) = 3) (h : D.cartan i j = -2) (hi : m ≠ i) (hj : m ≠ j)
  (hm : D.cartan i m ≠ 0 ∨ D.cartan j m ≠ 0) {lam : D.LinkingParameters} (hlam : lam.scalar = 0)
  {w : List (Fin θ)} {x : Fin w.length → FreeAlgebra k (Fin θ)}
  (hx : ∀ r, x r ∈ freePiece k (D.wordRoot w r))

include h3 h hi hj hm hlam hx

/-- The representation on a quotient of `U(D, 0)` by powers of elements whose degrees are roots. -/
theorem exists_representation_quotient {I : Ideal (LinkedHopfAlgebra lam)} [I.IsTwoSided]
    (hI : I ≤ (TwoSidedIdeal.span (Set.range fun r =>
      lift k (LinkedHopfAlgebra.x lam) (x r) ^ D.rootOrder w r)).asIdeal) :
    ∃ (φ : LinkedHopfAlgebra lam ⧸ I →ₐ[k] Module.End k ((Fin θ → ℤ) → k)) (f : (Fin θ → ℤ) → k)
      (a : ℕ → LinkedHopfAlgebra lam ⧸ I) (χ : Γ →* kˣ),
      LinearIndependent k (fun n => φ (a n) f) ∧ ∀ n,
        (∀ i, φ (Ideal.Quotient.mk I (LinkedHopfAlgebra.x lam i)) (φ (a n) f) = 0) ∧
        ∀ g, φ (Ideal.Quotient.mk I (LinkedHopfAlgebra.group lam g)) (φ (a n) f) =
          (χ g : k) ^ n • φ (a n) f := by
  obtain ⟨φ, f, a, χ, hφ, hind, ha⟩ :=
    exists_representation_of_orderOf_eq_three h3 h hi hj hm hlam
  have hI' : TwoSidedIdeal.span (Set.range fun r =>
      lift k (LinkedHopfAlgebra.x lam) (x r) ^ D.rootOrder w r) ≤ TwoSidedIdeal.ker φ :=
    TwoSidedIdeal.span_le.2 (by
      rintro _ ⟨r, rfl⟩
      refine (TwoSidedIdeal.mem_ker φ).2
        (hφ _ (D.coe_wordRoot_mem_roots w r) _ (hx r) _ ?_)
      obtain ⟨n, hn⟩ := hodd.odd (w.get r)
      have h1 : orderOf (D.χ (w.get r) (D.g (w.get r))) ≠ 1 := fun h =>
        D.ne_one _ (orderOf_eq_one_iff.1 h)
      have h2 : D.rootOrder w r = orderOf (D.χ (w.get r) (D.g (w.get r))) := rfl
      omega)
  exact ⟨Ideal.Quotient.liftₐ I φ fun b hb =>
    (TwoSidedIdeal.mem_ker φ).1 (hI' (TwoSidedIdeal.mem_asIdeal.1 (hI hb))), f,
    fun n => Ideal.Quotient.mk I (a n), χ, hind, ha⟩

/-- **The quotient is infinite-dimensional.**  Let the scalars `χ_i(g_i)` have odd orders, and order
three at the short end `i` of a double bond one of whose ends has a further neighbour `m`.  For the
roots `β` at the positions of a word choose any elements `x_β` of degree `β`.  Then the quotient of
`U(D, 0)` by the powers `x_β ^ N_β` is infinite-dimensional. -/
theorem not_finite_of_orderOf_eq_three :
    ¬ Module.Finite k (LinkedHopfAlgebra lam ⧸ (TwoSidedIdeal.span (Set.range fun r =>
      lift k (LinkedHopfAlgebra.x lam) (x r) ^ D.rootOrder w r)).asIdeal) := fun _ => by
  obtain ⟨φ, f, a, -, hind, -⟩ := exists_representation_quotient h3 h hi hj hm hlam hx le_rfl
  exact (LinearIndependent.of_comp ((LinearMap.applyₗ f).comp φ.toLinearMap) hind).finite.false

end Quotient

universe u

open Bialgebra
open Coalgebra (counit)

/-- **A cyclic module whose cohomology is not finite.**  In the situation of
`not_finite_of_orderOf_eq_three` let the group be finite.  Then every bialgebra that is the quotient
of `U(D, 0)` by the ideal of the powers `x_β ^ N_β`, or by a smaller ideal, has a cyclic module
whose cohomology is not finitely generated over the cohomology algebra. -/
theorem exists_not_finite_extModule_of_orderOf_eq_three {Γ k : Type u} [CommGroup Γ] [Finite Γ]
    [Field k] {D : FiniteCartanDatum θ Γ k} [D.HasOddOrders] {i j m : Fin θ}
    (h3 : orderOf (D.χ i (D.g i)) = 3) (h : D.cartan i j = -2) (hi : m ≠ i) (hj : m ≠ j)
    (hm : D.cartan i m ≠ 0 ∨ D.cartan j m ≠ 0) {lam : D.LinkingParameters} (hlam : lam.scalar = 0)
    {w : List (Fin θ)} {x : Fin w.length → FreeAlgebra k (Fin θ)}
    (hx : ∀ r, x r ∈ freePiece k (D.wordRoot w r))
    {I : Ideal (LinkedHopfAlgebra lam)} [I.IsTwoSided] [(I.restrictScalars k).IsCoideal]
    (hI : I ≤ (TwoSidedIdeal.span (Set.range fun r =>
      lift k (LinkedHopfAlgebra.x lam) (x r) ^ D.rootOrder w r)).asIdeal) :
    ∃ M : ModuleCat.{u} (LinkedHopfAlgebra lam ⧸ I), Module.Finite (LinkedHopfAlgebra lam ⧸ I) M ∧
      ¬ Module.Finite (CohomologyAlgebra k (LinkedHopfAlgebra lam ⧸ I))ᵐᵒᵖ
        (ExtModule (trivialModule k (LinkedHopfAlgebra lam ⧸ I)) M) := by
  obtain ⟨φ, f, a, χ, hind, ha⟩ := exists_representation_quotient h3 h hi hj hm hlam hx hI
  refine exists_not_finite_extModule φ f (a := fun n : ℕ => a (Nat.card Γ * n))
    (hind.comp _ fun n n' h => ?_) fun n b => ?_
  · exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Bialgebra.Quotient.counit_mk]
    have hv := ha (Nat.card Γ * n)
    generalize φ (a (Nat.card Γ * n)) f = v at hv ⊢
    induction b using LinkedHopfAlgebra.induction_on with
    | scalar r =>
      rw [Bialgebra.counit_algebraMap]
      exact LinearMap.congr_fun (φ.commutes r) v
    | x i =>
      rw [hv.1, show counit (R := k) (LinkedHopfAlgebra.x lam i) = 0 from
        LinkedHopfAlgebra.counitHom_x lam i, zero_smul]
    | group g =>
      rw [hv.2, pow_mul, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one,
        Units.val_one, one_pow, show counit (R := k) (LinkedHopfAlgebra.group lam g) = 1 from
          LinkedHopfAlgebra.counitHom_group lam g]
    | add b c hb hc => rw [map_add, map_add, LinearMap.add_apply, hb, hc, map_add, add_smul]
    | mul b c hb hc =>
      rw [map_mul, map_mul, Module.End.mul_apply, hc, map_smul, hb, Bialgebra.counit_mul, smul_smul,
        mul_comm]

end FurtherTheorems.PointedHopf

end
