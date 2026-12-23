import Canon.Lemmas.GarsideBaxter.Artin.Affine.SpecialVertex
import Canon.Lemmas.GarsideBaxter.Artin.Affine.VerticalOrbit
import Canon.Lemmas.GarsideBaxter.Artin.Parabolic
import Canon.Lemmas.GarsideBaxter.Artin.PositiveRoot
import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteOrder
import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteType

/-!
# An order of the horizontal roots

Let `E` be the Euler form of an ordering of the indices of an irreducible affine Coxeter matrix
and call a root horizontal when `E δ` vanishes on it. At a special index `s` every root is
congruent modulo `δ` to a root of the finite subsystem on the other indices, and on horizontal
roots the Euler form descends modulo `δ`. So the order of the positive roots of that subsystem,
with the signs it carries, orders the classes of horizontal roots with the sign properties of an
axial order.

* `GarsideBaxter.exists_horizontal_order`: the signs and the rank.
* `GarsideBaxter.exists_horizontal_tie`: an injective integer key refining the rank on finitely
  many horizontal reflections.
* `GarsideBaxter.exists_pow_coxeter_eq_self`: a power of the Coxeter element fixes the horizontal
  vectors.
-/

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

/-- On horizontal vectors the Euler form depends only on the classes modulo `δ`. -/
theorem eulerForm_add_smul_nullVector (hmem : ∀ b, b ∈ l) {x y : B → ℝ}
    (hx : eulerForm M l (nullVector M) x = 0) (hy : eulerForm M l (nullVector M) y = 0) (r s : ℝ) :
    eulerForm M l (x + r • nullVector M) (y + s • nullVector M) = eulerForm M l x y := by
  simp [eulerForm_nullVector_self hmem, eulerForm_nullVector_right hmem, hx, hy]

/-- There are signs and a rank on the roots such that for horizontal roots `x`, `y` with the rank
of `x` at most that of `y` the signed roots either differ by a multiple of `δ` or satisfy
`E x y ≤ 0 ≤ E y x`. -/
theorem exists_horizontal_order (hM : M.IsIrreducibleAffine) (hl : l.Nodup)
    (hmem : ∀ b, b ∈ l) :
    ∃ (sgn : (B → ℝ) → ℝ) (rank : (B → ℝ) → ℕ ×ₗ ℕ), (∀ x, sgn x = 1 ∨ sgn x = -1) ∧
      ∀ x y, IsRoot M x → IsRoot M y → eulerForm M l (nullVector M) x = 0 →
        eulerForm M l (nullVector M) y = 0 → rank x ≤ rank y →
        (eulerForm M l (sgn x • x) (sgn y • y) ≤ 0 ∧ 0 ≤ eulerForm M l (sgn y • y) (sgn x • x)) ∨
          sgn y • y - sgn x • x ∈ Submodule.span ℝ {nullVector M} := by
  classical
  obtain ⟨s, hs⟩ := exists_special_vertex hM
  set T : Set B := {s}ᶜ
  have hfin : Finite (M.restrict T).Group :=
    finite_restrict_group hM ((Set.ne_univ_iff_exists_notMem _).2 ⟨s, by simp [T]⟩)
  set l' := restrictList T l
  have hl' : l'.Nodup := nodup_restrictList T hl
  have hmem' : ∀ a, a ∈ l' := fun a => (mem_restrictList T).2 (hmem a)
  -- the representative of a root in the subsystem
  let a : (B → ℝ) → (T → ℝ) := fun x t =>
    if h : IsRoot M x then (hs x h).choose (t : B) else 0
  let σ : (B → ℝ) → ℝ := fun x => if 0 ≤ a x then 1 else -1
  have hσ : ∀ x, σ x = 1 ∨ σ x = -1 := fun x => by by_cases h : 0 ≤ a x <;> simp [σ, h]
  have ha : ∀ x, IsRoot M x → IsRoot (M.restrict T) (a x) ∧
      ∃ r : ℝ, x = extendRoot T (a x) + r • nullVector M := fun x hx => by
    obtain ⟨hβ, hβs, hxβ⟩ := (hs x hx).choose_spec
    have hext : extendRoot T (a x) = (hs x hx).choose := by
      rw [show a x = fun t : T => (hs x hx).choose (t : B) from funext fun t => dif_pos hx]
      exact extendRoot_restrict T fun b hb => by
        rw [show b = s by simpa [T] using hb, hβs]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hxβ
    exact ⟨(isRoot_extendRoot_iff M T).1 (hext ▸ hβ), r, by rw [hext, hr]; abel⟩
  have hpos : ∀ x, IsRoot M x →
      IsRoot (M.restrict T) (σ x • a x) ∧ 0 ≤ σ x • a x := fun x hx => by
    by_cases h : 0 ≤ a x
    · simpa [σ, h] using And.intro (ha x hx).1 h
    · have h' := (ha x hx).1.nonneg_or_nonpos.resolve_left h
      simpa [σ, h] using And.intro (ha x hx).1.neg h'
  have hfix : ∀ v, (M.restrict T).titsRepresentation
      ((M.restrict T).toCoxeterSystem.wordProd l') v = v → v = 0 :=
    fun v => eq_zero_of_coxeter_eq_self (M.restrict T) hl' hmem'
  refine ⟨σ, fun x => rootKey (M.restrict T) l' (σ x • a x), hσ, fun x y hx hy hdx hdy hle => ?_⟩
  obtain ⟨r, hr⟩ := (ha x hx).2
  obtain ⟨r', hr'⟩ := (ha y hy).2
  have hx' : σ x • x = extendRoot T (σ x • a x) + (σ x * r) • nullVector M :=
    (congrArg (σ x • ·) hr).trans (by simp [mul_smul])
  have hy' : σ y • y = extendRoot T (σ y • a y) + (σ y * r') • nullVector M :=
    (congrArg (σ y • ·) hr').trans (by simp [mul_smul])
  rcases hle.lt_or_eq with hlt | heq
  · refine Or.inl ?_
    have hd : ∀ z (r : ℝ), z = extendRoot T (a z) + r • nullVector M →
        eulerForm M l (nullVector M) z = 0 →
        eulerForm M l (nullVector M) (extendRoot T (σ z • a z)) = 0 := fun z r hz hdz => by
      rw [hz] at hdz
      simp only [map_add, map_smul, smul_eq_mul, eulerForm_nullVector_self hmem, mul_zero,
        add_zero] at hdz
      simp [hdz]
    rw [hx', hy', eulerForm_add_smul_nullVector hmem (hd x r hr hdx) (hd y r' hr' hdy),
      eulerForm_add_smul_nullVector hmem (hd y r' hr' hdy) (hd x r hr hdx),
      eulerForm_extendRoot M T hmem, eulerForm_extendRoot M T hmem]
    exact eulerForm_sign_of_rootKey_lt hl' hmem' hfix (hpos x hx).1 (hpos x hx).2 (hpos y hy).1
      (hpos y hy).2 hlt
  · refine Or.inr (Submodule.mem_span_singleton.2 ⟨σ y * r' - σ x * r, ?_⟩)
    rw [hx', hy', rootKey_injOn hl' hmem' hfix (hpos x hx) (hpos y hy) heq, sub_smul]
    abel

/-- Finitely many horizontal reflections carry signs and an injective integer key with the sign
properties of an axial order. -/
theorem exists_horizontal_tie (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
    {H : Set M.Group} (hH : H.Finite)
    (hHd : ∀ t ∈ H, M.toCoxeterSystem.IsReflection t ∧
      eulerForm M l (nullVector M) (positiveRoot M t) = 0) :
    ∃ (sgn : M.Group → ℝ) (tie : M.Group → ℤ), (∀ t, sgn t = 1 ∨ sgn t = -1) ∧ H.InjOn tie ∧
      ∀ s ∈ H, ∀ t ∈ H, tie s < tie t →
        (eulerForm M l (sgn s • positiveRoot M s) (sgn t • positiveRoot M t) ≤ 0 ∧
          0 ≤ eulerForm M l (sgn t • positiveRoot M t) (sgn s • positiveRoot M s)) ∨
        sgn t • positiveRoot M t - sgn s • positiveRoot M s ∈
          Submodule.span ℝ {nullVector M} := by
  classical
  obtain ⟨σ, rank, hσ, horder⟩ := exists_horizontal_order hM hl hmem
  -- break ties by a position in a list of the finitely many reflections
  let g : M.Group → (ℕ ×ₗ ℕ) ×ₗ ℕ := fun t =>
    toLex (rank (positiveRoot M t), hH.toFinset.toList.idxOf t)
  let tie : M.Group → ℤ := fun t => ((hH.toFinset.filter fun u => g u < g t).card : ℤ)
  have hmono : ∀ s ∈ H, ∀ t, g s < g t → tie s < tie t := fun s hs t hst =>
    Int.ofNat_lt.2 (Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (Finset.monotone_filter_right _ fun u _ hu => lt_trans hu hst)).2
        ⟨s, by simp [hs, hst], by simp⟩))
  refine ⟨fun t => σ (positiveRoot M t), tie, fun t => hσ _, fun s hs t ht hst => ?_,
    fun s hs t ht hst => ?_⟩
  · rcases lt_trichotomy (g s) (g t) with h | h | h
    · exact absurd hst (hmono s hs t h).ne
    · exact (List.idxOf_inj (by simpa using hs)).1 (Prod.ext_iff.1 (toLex.injective h)).2
    · exact absurd hst (hmono t ht s h).ne'
  · have hle : rank (positiveRoot M s) ≤ rank (positiveRoot M t) := by
      refine le_of_not_gt fun h => hst.not_gt (hmono t ht s ?_)
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
    exact horder _ _ (positiveRoot_spec (hHd s hs).1).1 (positiveRoot_spec (hHd t ht).1).1
      (hHd s hs).2 (hHd t ht).2 hle

/-- A power of the Coxeter element fixes every horizontal vector. -/
theorem exists_pow_coxeter_eq_self (hM : M.IsIrreducibleAffine) (hl : l.Nodup)
    (hmem : ∀ b, b ∈ l) :
    ∃ h, 0 < h ∧ ∀ x, eulerForm M l (nullVector M) x = 0 →
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ h) x = x := by
  obtain ⟨s, -⟩ := exists_special_vertex hM
  obtain ⟨h, hpos, hh⟩ := exists_pow_sub_mem hM (M.toCoxeterSystem.wordProd l)
  refine ⟨h, hpos, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hh x)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hh (projectiveRoot M l s))
  have key := eulerForm_coxeter_zpow (M := M) hl hmem h x (projectiveRoot M l s)
  rw [zpow_natCast] at key
  rw [← sub_add_cancel (M.titsRepresentation _ x) x, ← ha,
    ← sub_add_cancel (M.titsRepresentation _ (projectiveRoot M l s)) (projectiveRoot M l s),
    ← hb] at key
  simp [eulerForm_nullVector_self hmem, eulerForm_nullVector_right hmem, hx,
    eulerForm_projectiveRoot M hl hmem] at key
  rcases key with ha0 | hs0
  · exact sub_eq_zero.1 (by rw [← ha, ha0, zero_smul])
  · exact absurd hs0 (nullVector_pos hM s).ne'

end GarsideBaxter
