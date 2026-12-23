import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Boundary
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# The differential graded nerve is a quasicategory

An inner horn prescribes the values of a simplex on every chain except the whole one and the one
that omits the vertex of the horn.  The first value is taken to be zero; the prescribed
differential of the whole chain then determines the second, and the equation for it holds because
the boundary equations are compatible.

## Main results

* `InfinityCat.quasicategory_dgNerve`
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

namespace DGNerve

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

namespace Simplex

variable {n : ℕ}

/-- A simplex with its vertices replaced by equal ones. -/
def castObj (x : Simplex k C n) (Y : Fin (n + 1) → C) (h : x.obj = Y) : Simplex k C n where
  obj := Y
  f := h ▸ x.f
  f_self := by subst h; exact x.f_self
  f_eq_zero := by subst h; exact x.f_eq_zero
  d_f_zero := by subst h; exact x.d_f_zero
  d_f_succ := by subst h; exact x.d_f_succ

/-- Replacing the vertices by equal ones changes nothing. -/
theorem castObj_eq (x : Simplex k C n) (Y : Fin (n + 1) → C) (h : x.obj = Y) :
    x.castObj Y h = x := by
  subst h; rfl

/-- Equal simplices have the same values. -/
theorem f_heq {x y : Simplex k C n} (e : x = y) {m : ℕ} {i i' j j' : Fin (n + 1)} (hi : i = i')
    (hj : j = j') {c c' : Fin m → Fin (n + 1)} (hc : c = c') (h : IsChain i j c)
    (h' : IsChain i' j' c') : HEq (x.f m i j c h) (y.f m i' j' c' h') := by
  subst e hi hj hc; rfl

end Simplex

namespace Horn

variable {n : ℕ} (j : Fin (n + 3))

/-- A map of vertices misses a vertex other than `j`. -/
def Covered {l : ℕ} (α : Fin (l + 1) → Fin (n + 3)) : Prop := ∃ p, p ≠ j ∧ ∀ a, α a ≠ p

/-- A tuple misses a vertex other than `j`. -/
def CoveredChain {m : ℕ} (i l : Fin (n + 3)) (c : Fin m → Fin (n + 3)) : Prop :=
  ∃ p, p ≠ j ∧ i ≠ p ∧ l ≠ p ∧ ∀ t, c t ≠ p

variable {j}

/-- There is a vertex other than two given ones. -/
theorem exists_ne_ne (a b : Fin (n + 3)) : ∃ p, p ≠ a ∧ p ≠ b := by
  classical
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b})
    (t := (Finset.univ : Finset (Fin (n + 3))))
    (lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp))
  exact ⟨p, fun h => hp (by simp [h]), fun h => hp (by simp [h])⟩

/-- A single vertex misses a vertex other than `j`. -/
theorem covered_const (a : Fin (n + 3)) : Covered j (fun _ : Fin 1 => a) :=
  let ⟨p, h, h'⟩ := exists_ne_ne j a
  ⟨p, h, fun _ => h'.symm⟩

/-- The image of a tuple under a map that misses a vertex misses it too. -/
theorem Covered.chain {l : ℕ} {α : Fin (l + 1) → Fin (n + 3)} (h : Covered j α)
    {m : ℕ} (a b : Fin (l + 1)) (e : Fin m → Fin (l + 1)) :
    CoveredChain j (α a) (α b) (α ∘ e) :=
  let ⟨p, hp, hα⟩ := h
  ⟨p, hp, hα a, hα b, fun t => hα (e t)⟩

/-- The tuple `i, c 0, …, c (m-1), l` as a map of vertices. -/
def tuple {N m : ℕ} (i l : Fin (N + 1)) (c : Fin m → Fin (N + 1)) : Fin (m + 2) → Fin (N + 1) :=
  Fin.cases i (Fin.snoc c l)

/-- The last entry of a tuple. -/
theorem tuple_last {N m : ℕ} (i l : Fin (N + 1)) (c : Fin m → Fin (N + 1)) :
    tuple i l c (Fin.last (m + 1)) = l := by
  rw [← Fin.succ_last, tuple, Fin.cases_succ, Fin.snoc_last]

/-- The interior entries of a tuple. -/
theorem tuple_mid {N m : ℕ} (i l : Fin (N + 1)) (c : Fin m → Fin (N + 1)) (t : Fin m) :
    tuple i l c t.castSucc.succ = c t := by
  rw [tuple, Fin.cases_succ, Fin.snoc_castSucc]

/-- The interior entries of a tuple lie weakly between the ends. -/
theorem isChain_mid (m : ℕ) :
    IsChain (0 : Fin (m + 1 + 1)) (Fin.last (m + 1)) (fun t : Fin m => t.castSucc.succ) :=
  ⟨Fin.zero_le _, fun _ _ hab => Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 hab),
    fun _ => Fin.zero_le _, fun _ => Fin.le_last _⟩

/-- The tuple of a chain is monotone. -/
theorem monotone_tuple {N m : ℕ} {i l : Fin (N + 1)} {c : Fin m → Fin (N + 1)}
    (h : IsChain i l c) : Monotone (tuple i l c) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ b =>
      induction b using Fin.lastCases with
      | last => simpa [tuple, ← Fin.succ_last] using h.le
      | cast b => simp [tuple, h.left_le b]
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (not_le.2 (Fin.succ_pos a))
    | succ b =>
      rw [Fin.succ_le_succ_iff] at hab
      induction b using Fin.lastCases with
      | last =>
        induction a using Fin.lastCases with
        | last => rfl
        | cast a => simpa [tuple, ← Fin.succ_last] using h.le_right a
      | cast b =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
        | cast a => simpa [tuple] using h.mono (Fin.castSucc_le_castSucc_iff.1 hab)

/-- The tuple of a chain that misses a vertex misses it. -/
theorem CoveredChain.tuple {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : CoveredChain j i l c) : Covered j (Horn.tuple i l c) := by
  obtain ⟨p, hp, hi, hl, hc⟩ := h
  refine ⟨p, hp, fun a => ?_⟩
  induction a using Fin.cases with
  | zero => simpa [Horn.tuple] using hi
  | succ a =>
    induction a using Fin.lastCases with
    | last => simpa [Horn.tuple, ← Fin.succ_last] using hl
    | cast a => simpa [Horn.tuple] using hc a

/-- A tuple that misses a vertex is fixed by a monotone map of all vertices that misses it. -/
theorem CoveredChain.exists_fixing {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : CoveredChain j i l c) :
    ∃ α : Fin (n + 3) →o Fin (n + 3), Covered j α ∧ α i = i ∧ α l = l ∧ ∀ t, α (c t) = c t := by
  obtain ⟨p, hp, hi, hl, hc⟩ := h
  obtain ⟨q, hqp, hq⟩ : ∃ q : Fin (n + 3), q ≠ p ∧
      ((q : ℕ) = p + 1 ∨ ((p : ℕ) = n + 2 ∧ (q : ℕ) = n + 1)) := by
    by_cases hx : (p : ℕ) < n + 2
    · exact ⟨⟨p + 1, by omega⟩, fun e => absurd (congrArg Fin.val e) (show (p : ℕ) + 1 ≠ p by omega),
        Or.inl rfl⟩
    · exact ⟨⟨n + 1, by omega⟩, fun e => absurd (congrArg Fin.val e) (show n + 1 ≠ (p : ℕ) by omega),
        Or.inr ⟨by omega, rfl⟩⟩
  refine ⟨⟨fun x => if x = p then q else x, ?_⟩, ⟨p, hp, fun a => ?_⟩, if_neg hi, if_neg hl,
    fun t => if_neg (hc t)⟩
  · intro a b hab
    simp only [Fin.le_def] at hab ⊢
    simp only [Fin.ext_iff, ne_eq] at hqp ⊢
    split_ifs <;> omega
  · show (if a = p then q else a) ≠ p
    split_ifs with h
    · exact hqp
    · exact h

variable (σ : (Λ[n + 2, j] : SSet.{max u v}) ⟶ dgNerve k C)

/-- The simplex a horn assigns to a map of vertices that misses a vertex other than `j`. -/
def value {l : ℕ} (α : Fin (l + 1) →o Fin (n + 3)) (h : Covered j α) : Simplex k C l :=
  σ.app (op ⦋l⦌) ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk α), by
    obtain ⟨p, hp, hα⟩ := h
    exact (mem_horn_iff_notMem_range _ _).2 ⟨p, hp, fun ⟨a, ha⟩ => hα a ha⟩⟩

/-- The values of a horn are compatible with restriction. -/
theorem value_map {l l' : ℕ} (α : Fin (l + 1) →o Fin (n + 3)) (h : Covered j α)
    (β : Fin (l' + 1) →o Fin (l + 1)) (h' : Covered j (α.comp β)) :
    (value σ α h).map β = value σ (α.comp β) h' :=
  (ConcreteCategory.congr_hom (σ.naturality (show ⦋l'⦌ ⟶ ⦋l⦌ from SimplexCategory.Hom.mk β).op) _).symm

/-- The vertices of a horn. -/
def vertex (a : Fin (n + 3)) : C := (value σ (OrderHom.const (Fin 1) a) (covered_const a)).obj 0

/-- The vertices of a value of a horn are vertices of the horn. -/
theorem value_obj {l : ℕ} (α : Fin (l + 1) →o Fin (n + 3)) (h : Covered j α) :
    (value σ α h).obj = vertex σ ∘ α :=
  funext fun a => congrArg (fun x : Simplex k C 0 => x.obj 0)
    (value_map σ α h (OrderHom.const (Fin 1) a) (covered_const (α a)))

/-- The value of a horn, with the vertices of the horn. -/
def simplex {l : ℕ} (α : Fin (l + 1) →o Fin (n + 3)) (h : Covered j α) : Simplex k C l :=
  (value σ α h).castObj (vertex σ ∘ α) (value_obj σ α h)

/-- The values of a horn, with its vertices, are compatible with restriction. -/
theorem simplex_map {l l' : ℕ} (α : Fin (l + 1) →o Fin (n + 3)) (h : Covered j α)
    (β : Fin (l' + 1) →o Fin (l + 1)) (h' : Covered j (α.comp β)) :
    (simplex σ α h).map β = simplex σ (α.comp β) h' := by
  rw [simplex, simplex, Simplex.castObj_eq, Simplex.castObj_eq, value_map σ α h β h']

/-- The complex of morphisms between two vertices of a horn, in one degree. -/
abbrev Value (m : ℕ) (i l : Fin (n + 3)) :=
  (hom (k := k) (vertex σ i) (vertex σ l)).X (m : ℤ)

open Classical in
/-- The value of a horn on a chain that misses a vertex other than `j`, and zero elsewhere. -/
def chainValue (m : ℕ) (i l : Fin (n + 3)) (c : Fin m → Fin (n + 3)) : Value σ m i l :=
  if h : IsChain i l c ∧ CoveredChain j i l c then
    cast (congrArg (fun b => (Value σ m i b : Type v)) (tuple_last i l c))
      ((simplex σ ⟨tuple i l c, monotone_tuple h.1⟩ h.2.tuple).f m 0 (Fin.last _)
        (fun t => t.castSucc.succ) (isChain_mid m))
  else 0

/-- The value on a chain is read off from any value of the horn that covers it. -/
theorem chainValue_map {m l : ℕ} (α : Fin (l + 1) →o Fin (n + 3)) (hα : Covered j α)
    (a b : Fin (l + 1)) (e : Fin m → Fin (l + 1)) (h : IsChain a b e) :
    chainValue σ m (α a) (α b) (α ∘ e) = (simplex σ α hα).f m a b e h := by
  classical
  let β : Fin (m + 1 + 1) →o Fin (l + 1) := ⟨tuple a b e, monotone_tuple h⟩
  have hch : IsChain (α a) (α b) (α ∘ e) ∧ CoveredChain j (α a) (α b) (α ∘ e) :=
    ⟨h.map α, hα.chain a b e⟩
  have hβ : (⟨tuple (α a) (α b) (α ∘ e), monotone_tuple hch.1⟩ :
      Fin (m + 1 + 1) →o Fin (n + 3)) = α.comp β := by
    refine OrderHom.ext _ _ (funext fun x => ?_)
    induction x using Fin.cases with
    | zero => rfl
    | succ x =>
      induction x using Fin.lastCases with
      | last =>
        rw [Fin.succ_last]
        exact (tuple_last (α a) (α b) (α ∘ e)).trans (congrArg α (tuple_last a b e).symm)
      | cast x =>
        exact (tuple_mid (α a) (α b) (α ∘ e) x).trans (congrArg α (tuple_mid a b e x).symm)
  have hcov : Covered j (α.comp β) :=
    let ⟨p, hp, hp'⟩ := hα
    ⟨p, hp, fun x => hp' (β x)⟩
  have hs : simplex σ ⟨tuple (α a) (α b) (α ∘ e), monotone_tuple hch.1⟩ hch.2.tuple =
      (simplex σ α hα).map β := by
    rw [simplex_map σ α hα β hcov]
    congr 1
  rw [chainValue, dif_pos hch]
  refine eq_of_heq ((cast_heq _ _).trans
    ((Simplex.f_heq hs rfl rfl rfl (isChain_mid m) (isChain_mid m)).trans ?_))
  exact Simplex.f_heq (x := simplex σ α hα) rfl rfl (tuple_last a b e)
    (funext fun t => tuple_mid a b e t) _ h

/-- On a covered chain without interior entries between equal ends the value is the identity. -/
theorem chainValue_self (i : Fin (n + 3)) (c : Fin 0 → Fin (n + 3)) (h : IsChain i i c) :
    chainValue σ 0 i i c = EnrichedDGCategory.id (k := k) (vertex σ i) := by
  have h' : IsChain (0 : Fin 1) 0 (Fin.elim0 : Fin 0 → Fin 1) :=
    ⟨le_rfl, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  obtain rfl : c = (OrderHom.const (Fin 1) i) ∘ Fin.elim0 := funext fun a => a.elim0
  refine (chainValue_map σ (OrderHom.const (Fin 1) i) (covered_const i) 0 0 _ h').trans ?_
  exact (simplex σ _ _).f_self _ _ _

/-- On a chain with a repetition and at least one interior entry the value is zero. -/
theorem chainValue_eq_zero (m : ℕ) (i l : Fin (n + 3)) (c : Fin (m + 1) → Fin (n + 3))
    (hs : ¬ IsStrictChain i l c) : chainValue σ (m + 1) i l c = 0 := by
  classical
  by_cases h : IsChain i l c ∧ CoveredChain j i l c
  · obtain ⟨α, hα, hi, hl, hc⟩ := h.2.exists_fixing
    have key : chainValue σ (m + 1) (α i) (α l) (α ∘ c) = (0 : Value σ (m + 1) (α i) (α l)) :=
      (chainValue_map σ α hα i l c h.1).trans ((simplex σ α hα).f_eq_zero m i l c h.1 hs)
    rwa [hi, hl, show (α : Fin (n + 3) → Fin (n + 3)) ∘ c = c from funext hc] at key
  · rw [chainValue, dif_neg h]

/-- The equation holds on every chain that misses a vertex other than `j`. -/
theorem boundaryEq_chainValue {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : IsChain i l c) (hc : CoveredChain j i l c) :
    BoundaryEq (chainValue σ) m i l c := by
  obtain ⟨α, hα, hi, hl, hfix⟩ := hc.exists_fixing
  suffices H : BoundaryEq (chainValue σ) m (α i) (α l) (α ∘ c) by
    rwa [hi, hl, show (α : Fin (n + 3) → Fin (n + 3)) ∘ c = c from funext hfix] at H
  cases m with
  | zero =>
    refine (congrArg _ (chainValue_map σ α hα i l c h)).trans ?_
    exact (simplex σ α hα).d_f_zero' i l c h
  | succ m =>
    refine ((congrArg _ (chainValue_map σ α hα i l c h)).trans
      ((simplex σ α hα).d_f_succ' m i l c h)).trans ?_
    refine Finset.sum_congr rfl fun t _ => congrArg _ (congrArg₂ (· - ·) ?_ ?_)
    · exact (chainValue_map σ α hα i l _ (h.delete t)).symm
    · exact (congrArg₂ (fun x y => EnrichedDGCategory.comp (k := k) ((m - t : ℕ) : ℤ)
          ((t : ℕ) : ℤ) (m : ℤ) (by omega) x y)
        (chainValue_map σ α hα (c t) l _ (h.upper t))
        (chainValue_map σ α hα i (c t) _ (h.lower t))).symm

/-- The prescribed differential depends only on the values on the deletions and the pieces. -/
theorem rhs_congr {N : ℕ} {X : Fin (N + 1) → C}
    {g g' : ∀ (m : ℕ) (a b : Fin (N + 1)), (Fin m → Fin (N + 1)) →
      (hom (k := k) (X a) (X b)).X (m : ℤ)} {m : ℕ} {i l : Fin (N + 1)}
    {c : Fin (m + 1) → Fin (N + 1)}
    (hd : ∀ t : Fin (m + 1), g m i l (c ∘ t.succAbove) = g' m i l (c ∘ t.succAbove))
    (hu : ∀ t : Fin (m + 1), g (m - t) (c t) l (upperPiece c t) =
      g' (m - t) (c t) l (upperPiece c t))
    (hl : ∀ t : Fin (m + 1), g t i (c t) (lowerPiece c t) = g' t i (c t) (lowerPiece c t)) :
    rhs g m i l c = rhs g' m i l c := by
  unfold rhs two
  exact Finset.sum_congr rfl fun t _ => by rw [hd t, hu t, hl t]

/-- The composite of two cycles of degree `0` is a cycle. -/
theorem d_two_zero {N : ℕ} {X : Fin (N + 1) → C}
    {g : ∀ (m : ℕ) (a b : Fin (N + 1)), (Fin m → Fin (N + 1)) →
      (hom (k := k) (X a) (X b)).X (m : ℤ)} {p q : ℕ} (hp : p = 0) (hq : q = 0) (h : p + q = 0)
    {i v l : Fin (N + 1)} {u : Fin p → Fin (N + 1)} {e : Fin q → Fin (N + 1)}
    (hu : BoundaryEq g p v l u) (he : BoundaryEq g q i v e) :
    ((hom (k := k) (X i) (X l)).d ((0 : ℕ) : ℤ) (-1)).hom (two g h i v l u e) = 0 := by
  subst hp hq
  refine (EnrichedDGCategory.leibniz (k := k) _ _ _ (-1) (-1) _ _ (by norm_num) (by norm_num)
    (by norm_num) _ _).trans ?_
  rw [show ((hom (k := k) (X v) (X l)).d ((0 : ℕ) : ℤ) (-1)).hom (g 0 v l u) = 0 from hu,
    show ((hom (k := k) (X i) (X v)).d ((0 : ℕ) : ℤ) (-1)).hom (g 0 i v e) = 0 from he]
  simp

/-- Deleting an entry keeps a chain covered. -/
theorem CoveredChain.delete {m : ℕ} {i l : Fin (n + 3)} {c : Fin (m + 1) → Fin (n + 3)}
    (h : CoveredChain j i l c) (t : Fin (m + 1)) : CoveredChain j i l (c ∘ t.succAbove) :=
  let ⟨p, hp, hi, hl, hc⟩ := h
  ⟨p, hp, hi, hl, fun _ => hc _⟩

/-- The part of a covered chain from an entry on is covered. -/
theorem CoveredChain.upper {m : ℕ} {i l : Fin (n + 3)} {c : Fin (m + 1) → Fin (n + 3)}
    (h : CoveredChain j i l c) (t : Fin (m + 1)) : CoveredChain j (c t) l (upperPiece c t) :=
  let ⟨p, hp, _, hl, hc⟩ := h
  ⟨p, hp, hc t, hl, fun _ => hc _⟩

/-- The part of a covered chain up to an entry is covered. -/
theorem CoveredChain.lower {m : ℕ} {i l : Fin (n + 3)} {c : Fin (m + 1) → Fin (n + 3)}
    (h : CoveredChain j i l c) (t : Fin (m + 1)) : CoveredChain j i (c t) (lowerPiece c t) :=
  let ⟨p, hp, hi, _, hc⟩ := h
  ⟨p, hp, hi, hc t, fun _ => hc _⟩

/-- The vertices strictly between the first and the last. -/
def innerVertices (n : ℕ) : Fin (n + 1) → Fin (n + 3) := fun t => t.castSucc.succ

/-- The inner vertices increase. -/
theorem strictMono_innerVertices (n : ℕ) : StrictMono (innerVertices n) :=
  fun _ _ h => Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.2 h)

/-- Every vertex other than the two ends is inner. -/
theorem exists_innerVertices (p : Fin (n + 3)) (hp : p ≠ 0) (hp' : p ≠ Fin.last (n + 2)) :
    ∃ t, innerVertices n t = p :=
  ⟨⟨p - 1, by
      have h₁ := Fin.val_ne_of_ne hp
      have h₂ := Fin.val_ne_of_ne hp'
      have := p.isLt
      simp only [Fin.val_zero, Fin.val_last] at h₁ h₂
      omega⟩,
    Fin.ext (by
      have h₁ := Fin.val_ne_of_ne hp
      simp only [Fin.val_zero] at h₁
      simp only [innerVertices, Fin.val_succ, Fin.val_castSucc]
      omega)⟩

/-- An inner vertex is not the last one. -/
theorem innerVertices_lt_last (n : ℕ) (t : Fin (n + 1)) :
    innerVertices n t < Fin.last (n + 2) := by
  rw [Fin.lt_def, innerVertices, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

/-- An inner vertex is not the first one. -/
theorem innerVertices_ne_zero (n : ℕ) (t : Fin (n + 1)) : innerVertices n t ≠ 0 :=
  Fin.succ_ne_zero _

/-- The value on the chain that omits the vertex of the horn which makes the equation of the
whole chain hold with value zero. -/
def correction (J : Fin (n + 1)) : Value σ n 0 (Fin.last (n + 2)) :=
  -(((n + 1 - J : ℕ) : ℤ).negOnePow •
    rhs (chainValue σ) n 0 (Fin.last (n + 2)) (innerVertices n))

open Classical in
/-- The values of the filler of a horn. -/
def filledValue (J : Fin (n + 1)) (m : ℕ) (i l : Fin (n + 3)) (c : Fin m → Fin (n + 3)) :
    Value σ m i l :=
  if h : m = n ∧ i = 0 ∧ l = Fin.last (n + 2) ∧ HEq c (innerVertices n ∘ J.succAbove) then
    cast (by obtain ⟨rfl, rfl, rfl, -⟩ := h; rfl) (correction σ J)
  else chainValue σ m i l c

variable {J : Fin (n + 1)} (hJ : innerVertices n J = j)

/-- The whole chain misses no vertex but possibly that of the horn. -/
theorem not_coveredChain_innerVertices :
    ¬ CoveredChain j 0 (Fin.last (n + 2)) (innerVertices n) := by
  rintro ⟨p, hp, hi, hl, hc⟩
  obtain ⟨t, rfl⟩ := exists_innerVertices p hi.symm hl.symm
  exact hc t rfl

include hJ in
/-- The chain that omits the vertex of the horn is not covered. -/
theorem not_coveredChain_omit :
    ¬ CoveredChain j 0 (Fin.last (n + 2)) (innerVertices n ∘ J.succAbove) := by
  rintro ⟨p, hp, hi, hl, hc⟩
  obtain ⟨t, rfl⟩ := exists_innerVertices p hi.symm hl.symm
  obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (x := t) (y := J)
    (fun h => hp (by rw [← hJ, h]))
  exact hc s rfl

/-- The deletion of another inner vertex is covered. -/
theorem coveredChain_omit_of_ne (hJ : innerVertices n J = j) {t : Fin (n + 1)} (ht : t ≠ J) :
    CoveredChain j 0 (Fin.last (n + 2)) (innerVertices n ∘ t.succAbove) :=
  ⟨innerVertices n t, fun h => ht ((strictMono_innerVertices n).injective (h.trans hJ.symm)),
    (innerVertices_ne_zero _ _).symm,
    (innerVertices_lt_last _ _).ne',
    fun _ h => Fin.succAbove_ne t _ ((strictMono_innerVertices n).injective h)⟩

/-- The piece above an inner vertex is covered. -/
theorem coveredChain_upper (hJ : innerVertices n J = j) (t : Fin (n + 1)) :
    CoveredChain j (innerVertices n t) (Fin.last (n + 2)) (upperPiece (innerVertices n) t) :=
  ⟨0, hJ ▸ (innerVertices_ne_zero _ _).symm, innerVertices_ne_zero _ _, Fin.last_pos.ne',
    fun _ => innerVertices_ne_zero _ _⟩

/-- The piece below an inner vertex is covered. -/
theorem coveredChain_lower (hJ : innerVertices n J = j) (t : Fin (n + 1)) :
    CoveredChain j 0 (innerVertices n t) (lowerPiece (innerVertices n) t) :=
  ⟨Fin.last (n + 2), hJ ▸ (innerVertices_lt_last _ _).ne', Fin.last_pos.ne,
    (innerVertices_lt_last _ _).ne,
    fun _ => (innerVertices_lt_last _ _).ne⟩

include hJ in
/-- On a covered chain the filler has the value of the horn. -/
theorem filledValue_of_covered {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : CoveredChain j i l c) : filledValue σ J m i l c = chainValue σ m i l c := by
  rw [filledValue, dif_neg]
  rintro ⟨rfl, rfl, rfl, e⟩
  exact not_coveredChain_omit hJ (eq_of_heq e ▸ h)

/-- The value of the filler on the chain that omits the vertex of the horn. -/
theorem filledValue_omit :
    filledValue σ J n 0 (Fin.last (n + 2)) (innerVertices n ∘ J.succAbove) = correction σ J := by
  rw [filledValue, dif_pos ⟨rfl, rfl, rfl, HEq.rfl⟩, cast_eq]

include hJ in
/-- The values of the horn extended by zero vanish on the chain that omits its vertex. -/
theorem chainValue_omit :
    chainValue σ n 0 (Fin.last (n + 2)) (innerVertices n ∘ J.succAbove) = 0 := by
  rw [chainValue, dif_neg fun h => not_coveredChain_omit hJ h.2]

/-- The filler is zero on the whole chain. -/
theorem filledValue_top :
    filledValue σ J (n + 1) 0 (Fin.last (n + 2)) (innerVertices n) = 0 := by
  rw [filledValue, dif_neg fun h => absurd h.1 (Nat.succ_ne_self n), chainValue,
    dif_neg fun h => not_coveredChain_innerVertices h.2]

include hJ in
/-- The filler satisfies the equation of the whole chain. -/
theorem rhs_filledValue_top :
    rhs (filledValue σ J) n 0 (Fin.last (n + 2)) (innerVertices n) = 0 := by
  have h : rhs (filledValue σ J) n 0 (Fin.last (n + 2)) (innerVertices n) -
      rhs (chainValue σ) n 0 (Fin.last (n + 2)) (innerVertices n) =
      ((n + 1 - J : ℕ) : ℤ).negOnePow • correction σ J := by
    unfold rhs two
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single J]
    · rw [← smul_sub, filledValue_omit, chainValue_omit σ hJ,
        filledValue_of_covered σ hJ (coveredChain_upper hJ J),
        filledValue_of_covered σ hJ (coveredChain_lower hJ J)]
      congr 1
      abel
    · intro t _ ht
      rw [filledValue_of_covered σ hJ (coveredChain_omit_of_ne hJ ht),
        filledValue_of_covered σ hJ (coveredChain_upper hJ t),
        filledValue_of_covered σ hJ (coveredChain_lower hJ t), sub_self]
    · exact fun h => absurd (Finset.mem_univ J) h
  rw [correction, smul_neg, smul_smul, Int.units_mul_self, one_smul] at h
  exact (sub_eq_neg_self.1 h)

include hJ in
/-- The filler satisfies the equation on covered chains. -/
theorem boundaryEq_filledValue_of_covered {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : IsChain i l c) (hc : CoveredChain j i l c) : BoundaryEq (filledValue σ J) m i l c := by
  have := boundaryEq_chainValue σ h hc
  cases m with
  | zero =>
    simp only [BoundaryEq, filledValue_of_covered σ hJ hc]
    exact this
  | succ m =>
    simp only [BoundaryEq, filledValue_of_covered σ hJ hc]
    refine Eq.trans this (rhs_congr (fun t => ?_) (fun t => ?_) fun t => ?_)
    · exact (filledValue_of_covered σ hJ (hc.delete t)).symm
    · exact (filledValue_of_covered σ hJ (hc.upper t)).symm
    · exact (filledValue_of_covered σ hJ (hc.lower t)).symm

include hJ in
/-- The filler satisfies the equation on the chain that omits the vertex of the horn. -/
theorem boundaryEq_filledValue_omit :
    BoundaryEq (filledValue σ J) n 0 (Fin.last (n + 2)) (innerVertices n ∘ J.succAbove) := by
  cases n with
  | zero =>
    simp only [BoundaryEq, filledValue_omit, correction, map_neg, Units.smul_def, map_zsmul,
      neg_eq_zero]
    refine (congrArg _ ?_).trans (smul_zero _)
    have hc : IsChain (0 : Fin 3) (Fin.last 2) (innerVertices 0) := isChain_mid 1
    unfold rhs
    rw [Fin.sum_univ_one, Units.smul_def, map_zsmul, map_sub]
    refine (congrArg _ ?_).trans (smul_zero _)
    have e : J = 0 := Fin.fin_one_eq_zero J
    subst e
    rw [chainValue_omit σ hJ, map_zero, zero_sub, neg_eq_zero]
    exact d_two_zero (by simp) (by simp) (by simp)
      (boundaryEq_chainValue σ (hc.upper 0) (coveredChain_upper hJ 0))
      (boundaryEq_chainValue σ (hc.lower 0) (coveredChain_lower hJ 0))
  | succ m =>
    have hc : IsChain (0 : Fin (m + 4)) (Fin.last (m + 3)) (innerVertices (m + 1)) :=
      isChain_mid (m + 2)
    have key := sum_rhs_sub_d_two_eq_zero (chainValue σ) (m := m) (0 : Fin (m + 4))
      (Fin.last (m + 3)) (innerVertices (m + 1))
      (fun t => boundaryEq_chainValue σ (hc.upper t) (coveredChain_upper hJ t))
      (fun t => boundaryEq_chainValue σ (hc.lower t) (coveredChain_lower hJ t))
    have hd : ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (m + 3)))).d ((m + 1 : ℕ) : ℤ)
        (m : ℤ)).hom (rhs (chainValue σ) (m + 1) 0 (Fin.last (m + 3)) (innerVertices (m + 1))) =
        -(((m + 1 + 1 - J : ℕ) : ℤ).negOnePow •
          rhs (chainValue σ) m 0 (Fin.last (m + 3)) (innerVertices (m + 1) ∘ J.succAbove)) := by
      rw [← sub_zero (((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (m + 3)))).d
        ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom _), ← key]
      conv_lhs => enter [1, 2]; unfold rhs
      simp only [map_sum, Units.smul_def, map_zsmul, map_sub]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single J]
      · rw [← smul_sub, chainValue_omit σ hJ, map_zero, sub_sub_sub_cancel_right, zero_sub,
          smul_neg]
      · intro t _ ht
        have : ((hom (k := k) (vertex σ 0) (vertex σ (Fin.last (m + 3)))).d ((m + 1 : ℕ) : ℤ)
            (m : ℤ)).hom (chainValue σ (m + 1) 0 (Fin.last (m + 3))
              (innerVertices (m + 1) ∘ t.succAbove)) =
            rhs (chainValue σ) m 0 (Fin.last (m + 3)) (innerVertices (m + 1) ∘ t.succAbove) :=
          boundaryEq_chainValue σ (hc.delete t) (coveredChain_omit_of_ne hJ ht)
        rw [this, sub_self]
      · exact fun h => absurd (Finset.mem_univ J) h
    simp only [BoundaryEq, filledValue_omit, correction, map_neg, Units.smul_def, map_zsmul]
    rw [hd, ← Units.smul_def, smul_neg, neg_neg, smul_smul, Int.units_mul_self, one_smul]
    have hcov : ∀ t, CoveredChain j 0 (Fin.last (m + 3))
        ((innerVertices (m + 1) ∘ J.succAbove) ∘ Fin.succAbove t) := fun t => by
      refine ⟨innerVertices (m + 1) (J.succAbove t), fun h => Fin.succAbove_ne J t
        ((strictMono_innerVertices _).injective (h.trans hJ.symm)),
        (innerVertices_ne_zero _ _).symm, (innerVertices_lt_last _ _).ne', fun s h => ?_⟩
      exact Fin.succAbove_ne t s
        (Fin.succAbove_right_injective ((strictMono_innerVertices _).injective h))
    refine rhs_congr (fun t => ?_) (fun t => ?_) fun t => ?_
    · exact (filledValue_of_covered σ hJ (hcov t)).symm
    · exact (filledValue_of_covered σ hJ ⟨0, hJ ▸ (innerVertices_ne_zero _ _).symm,
        innerVertices_ne_zero _ _, Fin.last_pos.ne', fun _ => innerVertices_ne_zero _ _⟩).symm
    · exact (filledValue_of_covered σ hJ ⟨Fin.last (m + 3),
        hJ ▸ (innerVertices_lt_last _ _).ne', Fin.last_pos.ne,
        (innerVertices_lt_last _ _).ne,
        fun _ => (innerVertices_lt_last _ _).ne⟩).symm

include hJ in
/-- A strict chain that is not covered is the whole chain or omits the vertex of the horn. -/
theorem eq_of_not_covered {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : IsStrictChain i l c) (hc : ¬ CoveredChain j i l c) :
    i = 0 ∧ l = Fin.last (n + 2) ∧ ((m = n + 1 ∧ HEq c (innerVertices n)) ∨
      (m = n ∧ HEq c (innerVertices n ∘ J.succAbove))) := by
  classical
  have cov : ∀ p, p ≠ j → p = i ∨ p = l ∨ ∃ t, c t = p := fun p hp => by
    by_contra hh
    simp only [not_or, not_exists] at hh
    exact hc ⟨p, hp, Ne.symm hh.1, Ne.symm hh.2.1, hh.2.2⟩
  obtain rfl : i = 0 := by
    rcases cov 0 (hJ ▸ (innerVertices_ne_zero _ _).symm) with e | e | ⟨t, e⟩
    · exact e.symm
    · exact absurd h.lt (e ▸ Fin.not_lt_zero i)
    · exact absurd (h.left_lt t) (e ▸ Fin.not_lt_zero i)
  obtain rfl : l = Fin.last (n + 2) := by
    rcases cov (Fin.last (n + 2)) (hJ ▸ (innerVertices_lt_last _ _).ne') with
      e | e | ⟨t, e⟩
    · exact absurd e Fin.last_pos.ne'
    · exact e.symm
    · exact absurd (h.lt_right t) (e ▸ not_lt.2 (Fin.le_last l))
  refine ⟨rfl, rfl, ?_⟩
  have hsub : ∀ t, ∃ s, innerVertices n s = c t := fun t =>
    exists_innerVertices _ (h.left_lt t).ne' (h.lt_right t).ne
  have hsup : ∀ s, s ≠ J → ∃ t, c t = innerVertices n s := fun s hs => by
    rcases cov (innerVertices n s) (fun e => hs ((strictMono_innerVertices n).injective
      (e.trans hJ.symm))) with e | e | e
    · exact absurd e (innerVertices_ne_zero _ _)
    · exact absurd e (innerVertices_lt_last _ _).ne
    · exact e
  by_cases hj : ∃ t, c t = j
  · left
    have hr : Set.range c = Set.range (innerVertices n) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 hsub) (Set.range_subset_iff.2 fun s => ?_)
      by_cases hs : s = J
      · obtain ⟨t, ht⟩ := hj
        exact ⟨t, by rw [ht, hs, hJ]⟩
      · exact hsup s hs
    have hm : m = n + 1 := by
      have := congrArg Set.ncard hr
      rwa [Set.ncard_range_of_injective h.strictMono.injective,
        Set.ncard_range_of_injective (strictMono_innerVertices n).injective, Nat.card_fin,
        Nat.card_fin] at this
    subst hm
    exact ⟨rfl, heq_of_eq ((h.strictMono.range_inj (strictMono_innerVertices n)).1 hr)⟩
  · right
    have hmono : StrictMono (innerVertices n ∘ J.succAbove) :=
      (strictMono_innerVertices n).comp (Fin.strictMono_succAbove J)
    have hr : Set.range c = Set.range (innerVertices n ∘ J.succAbove) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ?_)
        (Set.range_subset_iff.2 fun s => hsup _ (Fin.succAbove_ne J s))
      obtain ⟨s, hs⟩ := hsub t
      obtain ⟨s', rfl⟩ := Fin.exists_succAbove_eq (x := s) (y := J)
        (fun e => hj ⟨t, by rw [← hs, e, hJ]⟩)
      exact ⟨s', hs⟩
    have hm : m = n := by
      have := congrArg Set.ncard hr
      rwa [Set.ncard_range_of_injective h.strictMono.injective,
        Set.ncard_range_of_injective hmono.injective, Nat.card_fin, Nat.card_fin] at this
    subst hm
    exact ⟨rfl, heq_of_eq ((h.strictMono.range_inj hmono).1 hr)⟩

include hJ in
/-- The filler satisfies every equation. -/
theorem boundaryEq_filledValue {m : ℕ} {i l : Fin (n + 3)} {c : Fin m → Fin (n + 3)}
    (h : IsStrictChain i l c) : BoundaryEq (filledValue σ J) m i l c := by
  by_cases hc : CoveredChain j i l c
  · exact boundaryEq_filledValue_of_covered σ hJ h.isChain hc
  obtain ⟨rfl, rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := eq_of_not_covered hJ h hc
  · obtain rfl := eq_of_heq e
    simp only [BoundaryEq, filledValue_top σ, map_zero, rhs_filledValue_top σ hJ]
  · obtain rfl := eq_of_heq e
    exact boundaryEq_filledValue_omit σ hJ

/-- The simplex that fills a horn. -/
def filler : Simplex k C (n + 2) where
  obj := vertex σ
  f m i l c _ := filledValue σ J m i l c
  f_self i c h := by
    obtain ⟨p, hp, hp'⟩ := exists_ne_ne j i
    rw [filledValue_of_covered σ hJ ⟨p, hp, hp'.symm, hp'.symm, fun a => a.elim0⟩,
      chainValue_self σ i c h]
  f_eq_zero m i l c _ hs := by
    rw [filledValue, dif_neg, chainValue_eq_zero σ m i l c hs]
    rintro ⟨rfl, rfl, rfl, e⟩
    obtain rfl := eq_of_heq e
    exact hs ⟨Fin.last_pos, (strictMono_innerVertices _).comp (Fin.strictMono_succAbove J),
      fun _ => Fin.pos_of_ne_zero (innerVertices_ne_zero _ _),
      fun _ => innerVertices_lt_last _ _⟩
  d_f_zero i l c _ hs := boundaryEq_filledValue σ hJ hs
  d_f_succ m i l c _ hs := boundaryEq_filledValue σ hJ hs

/-- The filler restricts to the values of the horn. -/
theorem filler_map {l : ℕ} (α : Fin (l + 1) →o Fin (n + 3))
    (hα : Covered j α) : (filler σ hJ).map α = value σ α hα := by
  rw [← Simplex.castObj_eq (value σ α hα) (vertex σ ∘ α) (value_obj σ α hα)]
  refine Simplex.ext_of_f rfl (heq_of_eq ?_)
  funext m a b e h
  exact (filledValue_of_covered σ hJ (hα.chain a b e)).trans (chainValue_map σ α hα a b e h)

end Horn

end DGNerve

open DGNerve Horn in
/-- The differential graded nerve of a differential graded category is a quasicategory. -/
instance quasicategory_dgNerve (k : Type w) [CommRing k] (C : Type u)
    [EnrichedDGCategory.{v} k C] : Quasicategory (dgNerve k C) := by
  refine quasicategory_of_filler _ fun n j σ h0 hn => ?_
  obtain ⟨J, hJ⟩ := exists_innerVertices j h0.ne' hn.ne
  refine ⟨filler σ hJ, fun p hp => ?_⟩
  exact (filler_map σ hJ (SimplexCategory.δ p).toOrderHom
    ⟨p, hp, fun a => Fin.succAbove_ne p a⟩).trans (congrArg (σ.app _) (Subtype.ext rfl))

end InfinityCat
