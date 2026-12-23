import Canon.Lemmas.GarsideBaxter.Artin.Affine.Index

/-!
# The sequence of the vertical reflections of an affine Coxeter element

Let `c = s₀ ⋯ sₙ₋₁` be a Coxeter element of an irreducible affine Coxeter group, and let
`r : ℤ → W` be the sequence with `r i = s₀ ⋯ sᵢ ⋯ s₀` for `0 ≤ i < n` and
`r (k + n) = c * r k * c⁻¹` for all `k`.  Its values are the reflections in the translates of the
projective roots.  So they are distinct, the index of a reflection is its place in the sequence,
and the reflections outside the sequence commute with a power of `c`.

## Main results

* `Published3.Links.VerticalSequence.vertIndex_eq_some_iff`: the index is the place, counted from
  one.
* `Published3.Links.VerticalSequence.injective`: the values are distinct.
* `Published3.Links.VerticalSequence.exists_commute`: the other reflections.
-/

namespace Published3.Links.VerticalSequence

open GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  {r : ℤ → M.Group}
variable (h0 : ∀ (i : ℕ) (hi : i < l.length), r i = M.toCoxeterSystem.wordProd (l.take i) *
    M.toCoxeterSystem.simple l[i] * (M.toCoxeterSystem.wordProd (l.take i))⁻¹)
variable (h1 : ∀ k, r (k + l.length) =
    M.toCoxeterSystem.wordProd l * r k * (M.toCoxeterSystem.wordProd l)⁻¹)

include h0 h1 in
/-- The values are the reflections in the translates of the projective roots. -/
theorem reflectionOf_orbitRoot (hl : l.Nodup) {i : ℕ} (hi : i < l.length) (m : ℤ) :
    reflectionOf M (orbitRoot M l m l[i]) = r (i + l.length * m) := by
  have key : ∀ k : ℤ, reflectionOf M (orbitRoot M l (k + 1) l[i]) = M.toCoxeterSystem.wordProd l *
      reflectionOf M (orbitRoot M l k l[i]) * (M.toCoxeterSystem.wordProd l)⁻¹ := fun k => by
    rw [← reflectionOf_titsRepresentation (isRoot_orbitRoot M l k _), add_comm k,
      ← titsRepresentation_zpow_orbitRoot, zpow_one]
  induction m with
  | zero =>
    rw [mul_zero, add_zero, h0 i hi, orbitRoot, zpow_zero, map_one, Module.End.one_apply,
      projectiveRoot, reflectionOf_titsRepresentation (isRoot_single M _), reflectionOf_single,
      hl.idxOf_getElem, M.toCoxeterSystem_simple]
  | succ m ih => rw [key, ih, ← h1, mul_add, mul_one, add_assoc]
  | pred m ih =>
    have h2 := key (-m - 1)
    have h3 := h1 (i + l.length * (-m - 1))
    rw [sub_add_cancel, ih] at h2
    rw [add_assoc, ← mul_add_one, sub_add_cancel, h2] at h3
    exact mul_left_cancel (mul_right_cancel h3)

variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include h0 h1 hM hl hmem in
/-- The index of a reflection is its place in the sequence, counted from one. -/
theorem vertIndex_eq_some_iff {t : M.Group} {n : ℤ} :
    vertIndex M l t = some n ↔ r (n - 1) = t := by
  constructor
  · intro h
    obtain ⟨m, s, rfl, rfl⟩ := exists_of_vertIndex_eq hM hl hmem h
    have := reflectionOf_orbitRoot h0 h1 hl (List.idxOf_lt_length_iff.2 (hmem s)) m
    rw [List.getElem_idxOf] at this
    rw [this]
    congr 1
    ring
  · rintro rfl
    obtain ⟨b⟩ := hM.1.nonempty
    have hn : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_of_mem (hmem b)
    have h2 := Int.emod_nonneg (n - 1) hn.ne'
    have hi : ((n - 1) % l.length).toNat < l.length := by
      have := Int.emod_lt_of_pos (n - 1) hn
      lia
    have h3 : (((n - 1) % l.length).toNat : ℤ) + l.length * ((n - 1) / l.length) = n - 1 := by
      rw [Int.toNat_of_nonneg h2, Int.emod_add_mul_ediv]
    rw [← h3, ← reflectionOf_orbitRoot h0 h1 hl hi, vertIndex_reflectionOf hM hl hmem,
      hl.idxOf_getElem, Option.some_inj]
    linarith

include h0 h1 hM hl hmem in
/-- The values of the sequence are distinct. -/
theorem injective : Function.Injective r := by
  intro a b h
  have h2 := (vertIndex_eq_some_iff h0 h1 hM hl hmem (n := a + 1)).2 rfl
  have h3 := (vertIndex_eq_some_iff h0 h1 hM hl hmem (n := b + 1)).2 rfl
  simp only [add_sub_cancel_right] at h2 h3
  rw [h, h3] at h2
  simpa using h2.symm

include h0 h1 hM hl hmem in
/-- Some power of the Coxeter element commutes with a reflection outside the sequence. -/
theorem exists_commute {t : M.Group} (ht : M.toCoxeterSystem.IsReflection t) (h : ∀ k, r k ≠ t) :
    ∃ m : ℕ, 0 < m ∧ Commute (M.toCoxeterSystem.wordProd l ^ m) t := by
  set c := M.toCoxeterSystem.wordProd l with hc
  obtain ⟨hα, hpos, hαt⟩ := positiveRoot_spec ht
  set α := positiveRoot M t
  have hne : ∀ β, IsRoot M β → reflectionOf M β = t → ¬ 0 < eulerForm M l (nullVector M) β := by
    intro β hβ hβt hd
    obtain ⟨m, s, rfl⟩ := exists_orbitRoot_eq hM hl hmem hβ hd
    refine h _ ((reflectionOf_orbitRoot h0 h1 hl
      (List.idxOf_lt_length_iff.2 (hmem s)) m).symm.trans ?_)
    rwa [List.getElem_idxOf]
  have hd : eulerForm M l (nullVector M) α = 0 := by
    have h2 := hne α hα hαt
    have h3 := hne (-α) hα.neg (by rw [reflectionOf_neg hα, hαt])
    rw [map_neg] at h3
    linarith
  obtain ⟨m, hm, hsub⟩ := exists_pow_sub_mem hM c
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hsub α)
  obtain ⟨s⟩ := hM.1.nonempty
  have hδ := nullVector_pos hM s
  have iter : ∀ (g : M.Group) (b : ℝ), M.titsRepresentation g α = α + b • nullVector M →
      ∀ n : ℕ, M.titsRepresentation (g ^ n) α = α + (n * b) • nullVector M := by
    intro g b hg n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_add, hg, map_smul,
        titsRepresentation_nullVector]
      push_cast
      module
  have key : ∀ (e : ℤ) (b : ℝ), M.titsRepresentation (c ^ e) α = α + b • nullVector M →
      0 ≤ b := by
    intro e b hb
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (α s / (-b * nullVector M s))
    have h2 := nonneg_coxeter_zpow_apply hM hl hmem hα hpos hd (e * n) s
    rw [← hc, zpow_mul, zpow_natCast, iter _ _ hb] at h2
    rw [div_lt_iff₀ (by nlinarith)] at hn
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    nlinarith
  have hm1 : M.titsRepresentation (c ^ m) α = α + a • nullVector M := by rw [ha]; abel
  have h2 := key m a (by rwa [zpow_natCast])
  have h3 := key (-m) (-a) (by
    have := congrArg (M.titsRepresentation (c ^ (-m : ℤ))) hm1
    rw [map_add, map_smul, titsRepresentation_nullVector, zpow_neg, zpow_natCast,
      Representation.inv_self_apply] at this
    rw [zpow_neg, zpow_natCast]
    linear_combination (norm := module) -this)
  have ha0 : a = 0 := by linarith
  refine ⟨m, hm, ?_⟩
  rw [ha0, zero_smul, add_zero] at hm1
  have := reflectionOf_titsRepresentation hα (c ^ m)
  rw [hm1, hαt] at this
  exact mul_inv_eq_iff_eq_mul.1 this.symm

end Published3.Links.VerticalSequence
