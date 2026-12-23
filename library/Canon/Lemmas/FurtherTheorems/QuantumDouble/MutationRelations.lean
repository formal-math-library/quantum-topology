import Canon.Lemmas.Cluster.QuantumDoubleRelabel
import Canon.Lemmas.FurtherTheorems.QuantumDouble.PentagonStep

/-!
# The pentagon and rectangle relations for the quantum mutations of the double

For two directions `k`, `l` of a feed with `ε k l = ± 1` and `ε l k = ∓ 1`, five quantum mutations
of the double, alternately in the directions `k` and `l`, compose to the relabelling of the
generators by the transposition of `k` and `l`. For two directions with `ε k l = ε l k = 0` the
quantum mutations of the double commute.

## Main results

* `FurtherTheorems.QuantumDouble.doubleMutation_pentagon`
* `FurtherTheorems.QuantumDouble.doubleMutation_rectangle`
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open Cluster Cluster.Feed Cluster.Feed.QuantumTorus Cluster.IsQuantumDouble Skein
  Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The functional of the twist by `X k` on the basis vector `e l`. -/
theorem expX_single_inr (f : Feed I) (k l : I) :
    expX f k (Pi.single (Sum.inr l) 1) = f.ε l k := by
  simp [expX_apply, Pi.single_apply]

/-- The functional of the twist by `X k` vanishes on the vector of `X̃ l`. -/
theorem expX_tildeVec_apply (f : Feed I) (k l : I) : expX f k (tildeVec f l) = 0 := by
  simp [expX_apply, tildeVec, Pi.single_apply]

/-- The functional of the twist by `X̃ k` on the vector of `X̃ l`. -/
theorem expT_tildeVec_apply (f : Feed I) (k l : I) : expT k (tildeVec f l) = -f.ε l k := by
  simp [expT_apply, tildeVec]

/-- The monomial part of the mutation in the direction `k` on the vector of `X̃ l` of the mutated
feed, for `l ≠ k`. -/
theorem latticeMap_tildeVec_of_ne (f f' : Feed I) {k l : I} (hkl : l ≠ k)
    (hε : f'.ε = matrixMutation id f.ε k) :
    latticeMap f.ε k (tildeVec f' l) = tildeVec f l + max (f.ε l k) 0 • tildeVec f k := by
  ext (j | j)
  · rw [latticeMap_apply_inl]
    simp only [tildeVec, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, hε,
      matrixMutation_apply_right]
    by_cases hj : j = k
    · subst hj
      rw [matrixMutation_apply_right, coeffB_self, ε_self]
      ring
    · have h1 : matrixMutation id f.ε k l j =
          f.ε l j + (|f.ε l k| * f.ε k j + f.ε l k * |f.ε k j|) / 2 := by
        simp [matrixMutation, hkl, hj]
      have h2 : |f.ε l k| * f.ε k j + f.ε l k * |f.ε k j| =
          2 * (max (f.ε l k) 0 * f.ε k j + f.ε l k * max (-f.ε k j) 0) := by
        rcases le_total 0 (f.ε l k) with ha | ha <;> rcases le_total 0 (f.ε k j) with hb | hb
        · rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left ha, max_eq_right (neg_nonpos.2 hb)]
          ring
        · rw [abs_of_nonneg ha, abs_of_nonpos hb, max_eq_left ha, max_eq_left (neg_nonneg.2 hb)]
          ring
        · rw [abs_of_nonpos ha, abs_of_nonneg hb, max_eq_right ha, max_eq_right (neg_nonpos.2 hb)]
          ring
        · rw [abs_of_nonpos ha, abs_of_nonpos hb, max_eq_right ha, max_eq_left (neg_nonneg.2 hb)]
          ring
      rw [h1, h2, Int.mul_ediv_cancel_left _ two_ne_zero, coeffB_of_ne _ hj]
      ring
  · rw [latticeMap_apply_inr]
    simp only [tildeVec, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
    have h1 : ∑ i, coeffX f.ε k i * (Pi.single l 1 : I → ℤ) i = max (f.ε l k) 0 := by
      simp [Pi.single_apply, coeffX_of_ne _ hkl]
    rw [h1]
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]

/-- The quantum mutation of the double in the direction `k` is a step of the pentagon for the
directions `k` and `l`, when `ε l k = ± 1`. -/
theorem isDoubleStep_doubleMutation {D : Type*} [DivisionRing D] [Algebra ℚ[T;T⁻¹] D]
    (f f' : Feed I) {k l : I} (hkl : l ≠ k) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (h1 : f.ε l k = 1 ∨ f.ε l k = -1)
    (Φ : (doubleFeed f).SkewField →ₐ[ℚ[T;T⁻¹]] D) :
    IsDoubleStep laurentRoot (qk f k) ((lcmD f / f.d k : ℕ) : ℤ) (doubleFeed f).torusForm
      (doubleFeed f').torusForm (fun x => Φ (gen f x))
      (fun x => Φ (doubleMutation f f' k hd hε (gen f' x))) (latticeMap f.ε k).toAddMonoidHom
      (Pi.single (Sum.inr k) 1) (Pi.single (Sum.inr l) 1) (tildeVec f k) (tildeVec f l)
      (Pi.single (Sum.inr l) 1) (Pi.single (Sum.inr k) 1) (tildeVec f' l) (tildeVec f' k)
      (expX f k) (expT k) where
  isometry x y := form_latticeMap f f' k hd hε x y
  form_fst x := form_single_inr f k x
  form_snd x := form_tildeVec f k x
  snd_mem := mem_perp.2 ⟨by rw [form_single_inr, expX_tildeVec_apply, mul_zero],
    by rw [form_single_inr, expX_tildeVec_apply, mul_zero]⟩
  next_snd_mem := mem_perp.2 ⟨by rw [form_single_inr, expX_tildeVec_apply, mul_zero],
    by rw [form_single_inr, expX_tildeVec_apply, mul_zero]⟩
  map_old_fst := latticeMap_single_inr_self f.ε k
  map_next_fst := by
    change latticeMap f.ε k _ = _
    rw [latticeMap_inr, expX_single_inr, coeffX_of_ne _ hkl]
    rcases h1 with h | h <;> rw [h] <;> simp
  map_old_snd := latticeMap_tildeVec f f' k hε
  map_next_snd := by
    change latticeMap f.ε k _ = _
    rw [latticeMap_tildeVec_of_ne f f' hkl hε, expT_tildeVec_apply]
    rcases h1 with h | h <;> rw [h] <;> simp
  factor_ne_zero a := by
    rw [← map_dilogFactor Φ]
    exact (map_ne_zero Φ).2 (dilogFactor_gen_ne_zero f _ (single_ne_zero _) a)
  apply_eq x := by
    rw [doubleMutation_gen_aux, map_mul, map_mul, map_inv₀, DilogTwist.map_ratio,
      DilogTwist.map_ratio]
    rfl

omit [Fintype I] in
/-- The relabelling of a vector of the double lattice by a transposition, for a vector whose
entries at the two generators `B` agree. -/
theorem relabelLattice_swap (k l : I) {x : I ⊕ I → ℤ} (hx : x (Sum.inl k) = x (Sum.inl l)) :
    relabelLattice (Equiv.sumCongr (Equiv.swap k l) (Equiv.swap k l)) x =
      x + (x (Sum.inr l) - x (Sum.inr k)) • Pi.single (Sum.inr k) 1 +
        (x (Sum.inr k) - x (Sum.inr l)) • Pi.single (Sum.inr l) 1 := by
  ext (j | j)
  · rw [relabelLattice_sumCongr_inl]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, reduceCtorEq, if_false,
      mul_zero, add_zero]
    rcases eq_or_ne j k with rfl | hjk
    · rw [Equiv.swap_apply_left, hx]
    · rcases eq_or_ne j l with rfl | hjl
      · rw [Equiv.swap_apply_right, hx]
      · rw [Equiv.swap_apply_of_ne_of_ne hjk hjl]
  · rw [relabelLattice_sumCongr_inr]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Sum.inr.injEq]
    rcases eq_or_ne k l with rfl | hkl
    · simp
    rcases eq_or_ne j k with rfl | hjk
    · rw [Equiv.swap_apply_left, if_pos rfl, if_neg hkl]
      ring
    · rcases eq_or_ne j l with rfl | hjl
      · rw [Equiv.swap_apply_right, if_neg hjk, if_pos rfl]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne hjk hjl, if_neg hjk, if_neg hjl]
        ring

/-- The monomial part of the mutation in the direction `k` moves a vector with a vanishing entry at
`B k` by a multiple of the basis vector `e k`. -/
theorem exists_latticeMap_eq (ε : Matrix I I ℤ) (k : I) {x : I ⊕ I → ℤ} (hx : x (Sum.inl k) = 0) :
    ∃ n : ℤ, latticeMap ε k x = x + n • Pi.single (Sum.inr k) 1 := by
  refine ⟨∑ i, coeffX ε k i * x (Sum.inr i), ?_⟩
  change latticeFun ε k x = _
  rw [latticeFun, hx, zero_smul, add_zero]

omit [DecidableEq I] in
/-- The scales `N / d` of feeds with the same multipliers, at directions with the same
multiplier. -/
theorem scale_congr {f f' : Feed I} (hd : f'.d = f.d) {k l : I} (hkl : f.d l = f.d k) :
    lcmD f' / f'.d l = lcmD f / f.d k := by
  have h : lcmD f' = lcmD f := by
    unfold lcmD
    simp only [hd]
  rw [h, hd, hkl]

omit [DecidableEq I] in
/-- The scale `N / d` of a direction is not zero. -/
theorem scale_ne_zero (f : Feed I) (k : I) : ((lcmD f / f.d k : ℕ) : ℤ) ≠ 0 := by
  have h : 0 < lcmD f := by
    rw [Nat.pos_iff_ne_zero, lcmD, Ne, Finset.lcm_eq_zero_iff]
    simpa using fun k => (f.d_pos k).ne'
  exact_mod_cast (Nat.div_pos (Nat.le_of_dvd h (d_dvd_lcmD f k)) (f.d_pos k)).ne'

/-- Two vectors orthogonal to the basis vectors `e k` and `e l` are equal when they differ by a
combination of these two basis vectors. -/
theorem eq_of_mem_perp (f : Feed I) {k l : I} (h₁ : f.ε l k ≠ 0) (h₂ : f.ε k l ≠ 0)
    {x y : I ⊕ I → ℤ}
    (hx : x ∈ perp (doubleFeed f).torusForm (Pi.single (Sum.inr k) 1) (Pi.single (Sum.inr l) 1))
    (hy : y ∈ perp (doubleFeed f).torusForm (Pi.single (Sum.inr k) 1) (Pi.single (Sum.inr l) 1))
    {a b : ℤ} (h : x = y + a • Pi.single (Sum.inr k) 1 + b • Pi.single (Sum.inr l) 1) :
    x = y := by
  have hval : ∀ j, expX f j (Pi.single (Sum.inr j) 1) = 0 := fun j => by
    rw [expX_single_inr, ε_self]
  have hz : ∀ j, ∀ z : I ⊕ I → ℤ, (doubleFeed f).torusForm z (Pi.single (Sum.inr j) 1) = 0 →
      expX f j z = 0 := fun j z hz => by
    rw [form_single_inr] at hz
    exact (mul_eq_zero.mp hz).resolve_left (scale_ne_zero f j)
  have hb : b = 0 := by
    have h3 := hz k x (mem_perp.1 hx).1
    rw [h, map_add, map_add, map_zsmul, map_zsmul, hz k y (mem_perp.1 hy).1, hval,
      expX_single_inr, smul_zero, add_zero, zero_add, smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_right h₁
  have ha : a = 0 := by
    have h3 := hz l x (mem_perp.1 hx).2
    rw [h, map_add, map_add, map_zsmul, map_zsmul, hz l y (mem_perp.1 hy).2, hval,
      expX_single_inr, smul_zero, add_zero, zero_add, smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_right h₂
  rw [h, ha, hb, zero_smul, zero_smul, add_zero, add_zero]

/-- **The pentagon relation for the quantum mutations of the double.** Let `f₀, …, f₅` be feeds,
each the mutation of the one before in the directions `k`, `l`, `k`, `l`, `k`, with
`ε k l = ± 1` and `ε l k = ∓ 1` in `f₀`, such that `f₅` is `f₀` with `k` and `l` exchanged. Then
the composite of the five quantum mutations of the double is the relabelling of the generators by
the transposition of `k` and `l`. -/
theorem doubleMutation_pentagon (f₀ f₁ f₂ f₃ f₄ f₅ : Feed I) {k l : I} (hkl : l ≠ k)
    (hd₁ : f₁.d = f₀.d) (hε₁ : f₁.ε = matrixMutation id f₀.ε k)
    (hd₂ : f₂.d = f₁.d) (hε₂ : f₂.ε = matrixMutation id f₁.ε l)
    (hd₃ : f₃.d = f₂.d) (hε₃ : f₃.ε = matrixMutation id f₂.ε k)
    (hd₄ : f₄.d = f₃.d) (hε₄ : f₄.ε = matrixMutation id f₃.ε l)
    (hd₅ : f₅.d = f₄.d) (hε₅ : f₅.ε = matrixMutation id f₄.ε k)
    (h₁ : f₀.ε l k = 1 ∨ f₀.ε l k = -1) (h₂ : f₀.ε k l = -f₀.ε l k)
    (hε : ∀ a b, f₅.ε (Equiv.swap k l a) (Equiv.swap k l b) = f₀.ε a b)
    (hd : ∀ a, f₅.d (Equiv.swap k l a) = f₀.d a) (y : (doubleFeed f₅).SkewField) :
    doubleMutation f₀ f₁ k hd₁ hε₁ (doubleMutation f₁ f₂ l hd₂ hε₂ (doubleMutation f₂ f₃ k hd₃ hε₃
      (doubleMutation f₃ f₄ l hd₄ hε₄ (doubleMutation f₄ f₅ k hd₅ hε₅ y)))) =
        relabelEquiv f₀ f₅ (Equiv.swap k l) hε hd y := by
  have hdkl : f₀.d l = f₀.d k := by
    have h3 := f₀.skew k l
    have hk : ((f₀.d k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (f₀.d_pos k).ne'
    have hl : ((f₀.d l : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (f₀.d_pos l).ne'
    rw [h₂] at h3
    rcases h₁ with h | h <;> rw [h] at h3 <;> field_simp at h3 <;> push_cast at h3
    · have : ((f₀.d l : ℕ) : ℚ) = f₀.d k := by linarith
      exact_mod_cast this
    · have : ((f₀.d l : ℕ) : ℚ) = f₀.d k := by linarith
      exact_mod_cast this
  -- all five steps have the same parameter and the same scale
  set c : ℤ := ((lcmD f₀ / f₀.d k : ℕ) : ℤ) with hc
  set q : ℚ[T;T⁻¹]ˣ := qk f₀ k with hq
  have hc0 : c ≠ 0 := scale_ne_zero f₀ k
  have hqc : q = laurentRoot ^ c := by rw [hq, qk, hc, zpow_natCast]
  have hscale : ∀ f : Feed I, f.d = f₀.d → ∀ j, f₀.d j = f₀.d k →
      ((lcmD f / f.d j : ℕ) : ℤ) = c ∧ qk f j = q := fun f hf j hj => by
    have h := scale_congr hf hj
    exact ⟨by rw [h], by rw [qk, h, hq, qk]⟩
  have e₁ := hd₁
  have e₂ := hd₂.trans e₁
  have e₃ := hd₃.trans e₂
  have e₄ := hd₄.trans e₃
  have e₅ := hd₅.trans e₄
  obtain ⟨c₁, q₁⟩ := hscale f₁ e₁ l hdkl
  obtain ⟨c₂, q₂⟩ := hscale f₂ e₂ k rfl
  obtain ⟨c₃, q₃⟩ := hscale f₃ e₃ l hdkl
  obtain ⟨c₄, q₄⟩ := hscale f₄ e₄ k rfl
  obtain ⟨c₅, -⟩ := hscale f₅ e₅ l hdkl
  obtain ⟨c₅', -⟩ := hscale f₅ e₅ k rfl
  -- the entries at `k` and `l`
  have m₁ : f₁.ε k l = f₀.ε l k ∧ f₁.ε l k = -f₀.ε l k := by
    rw [hε₁, matrixMutation_apply_left, matrixMutation_apply_right, h₂, neg_neg]
    exact ⟨rfl, rfl⟩
  have m₂ : f₂.ε l k = f₀.ε l k ∧ f₂.ε k l = -f₀.ε l k := by
    rw [hε₂, matrixMutation_apply_left, matrixMutation_apply_right, m₁.1, m₁.2, neg_neg]
    exact ⟨rfl, rfl⟩
  have m₃ : f₃.ε k l = f₀.ε l k ∧ f₃.ε l k = -f₀.ε l k := by
    rw [hε₃, matrixMutation_apply_left, matrixMutation_apply_right, m₂.1, m₂.2, neg_neg]
    exact ⟨rfl, rfl⟩
  have m₄ : f₄.ε l k = f₀.ε l k ∧ f₄.ε k l = -f₀.ε l k := by
    rw [hε₄, matrixMutation_apply_left, matrixMutation_apply_right, m₃.1, m₃.2, neg_neg]
    exact ⟨rfl, rfl⟩
  have m₅ : f₅.ε k l = f₀.ε l k := by
    rw [hε₅, matrixMutation_apply_left, m₄.2, neg_neg]
  -- the five steps
  set Φ₀ := doubleMutation f₀ f₁ k hd₁ hε₁ with hΦ₀
  set Φ₁ := doubleMutation f₁ f₂ l hd₂ hε₂ with hΦ₁
  set Φ₂ := doubleMutation f₂ f₃ k hd₃ hε₃ with hΦ₂
  set Φ₃ := doubleMutation f₃ f₄ l hd₄ hε₄ with hΦ₃
  set Φ₄ := doubleMutation f₄ f₅ k hd₅ hε₅ with hΦ₄
  have s₀ := isDoubleStep_doubleMutation f₀ f₁ hkl hd₁ hε₁ h₁ (AlgHom.id ℚ[T;T⁻¹] _)
  have s₁ := isDoubleStep_doubleMutation f₁ f₂ hkl.symm hd₂ hε₂ (by rw [m₁.1]; exact h₁)
    Φ₀.toAlgHom
  have s₂ := isDoubleStep_doubleMutation f₂ f₃ hkl hd₃ hε₃ (by rw [m₂.1]; exact h₁)
    (Φ₀.toAlgHom.comp Φ₁.toAlgHom)
  have s₃ := isDoubleStep_doubleMutation f₃ f₄ hkl.symm hd₄ hε₄ (by rw [m₃.1]; exact h₁)
    (Φ₀.toAlgHom.comp (Φ₁.toAlgHom.comp Φ₂.toAlgHom))
  have s₄ := isDoubleStep_doubleMutation f₄ f₅ hkl hd₅ hε₅ (by rw [m₄.1]; exact h₁)
    (Φ₀.toAlgHom.comp (Φ₁.toAlgHom.comp (Φ₂.toAlgHom.comp Φ₃.toAlgHom)))
  rw [← hc, ← hq] at s₀
  rw [c₁, q₁] at s₁
  rw [c₂, q₂] at s₂
  rw [c₃, q₃] at s₃
  rw [c₄, q₄] at s₄
  -- the images of the generators form twisted families
  have t₀ : IsTwisted laurentRoot (doubleFeed f₀).torusForm
      fun x => AlgHom.id ℚ[T;T⁻¹] _ (gen f₀ x) := isTwisted_gen f₀
  have t₁ := (isTwisted_gen f₁).map Φ₀.toAlgHom
  have t₂ := (isTwisted_gen f₂).map (Φ₀.toAlgHom.comp Φ₁.toAlgHom)
  have t₃ := (isTwisted_gen f₃).map (Φ₀.toAlgHom.comp (Φ₁.toAlgHom.comp Φ₂.toAlgHom))
  have t₄ := (isTwisted_gen f₄).map
    (Φ₀.toAlgHom.comp (Φ₁.toAlgHom.comp (Φ₂.toAlgHom.comp Φ₃.toAlgHom)))
  have t₅ := (isTwisted_gen f₅).map
    (Φ₀.toAlgHom.comp (Φ₁.toAlgHom.comp (Φ₂.toAlgHom.comp (Φ₃.toAlgHom.comp Φ₄.toAlgHom))))
  set P := relabelLattice (Equiv.sumCongr (Equiv.swap k l) (Equiv.swap k l)) with hP
  have hPiso : ∀ x y, (doubleFeed f₀).torusForm (P x) (P y) = (doubleFeed f₅).torusForm x y :=
    form_relabelLattice (doubleFeed f₀) (doubleFeed f₅) _ (doubleFeed_ε_sumCongr f₀ f₅ _ hε)
      (doubleFeed_d_sumCongr f₀ f₅ _ hd)
  have hPe : ∀ a b, Equiv.swap k l a = b → P (Pi.single (Sum.inr b) 1) = Pi.single (Sum.inr a) 1 :=
    fun a b h => by rw [← h]; exact relabelLattice_single_inr _ a
  have hPt : ∀ a b, Equiv.swap k l a = b → P (tildeVec f₅ b) = tildeVec f₀ a :=
    fun a b h => by rw [← h]; exact relabelLattice_tildeVec f₀ f₅ _ hε a
  have hsw₁ : Equiv.swap k l k = l := Equiv.swap_apply_left k l
  have hsw₂ : Equiv.swap k l l = k := Equiv.swap_apply_right k l
  have key : ∀ x, Φ₀ (Φ₁ (Φ₂ (Φ₃ (Φ₄ (gen f₅ x))))) = gen f₀ (P x) := by
    intro x
    refine double_pentagon (D := (doubleFeed f₀).SkewField) hc0 hqc (doubleFeed f₀).torusForm_self
      t₀ t₁ t₂ t₃ t₄ t₅ s₀ s₁ s₂ s₃ s₄ (by rw [expX_single_inr]; exact h₁)
      (by rw [expX_single_inr, m₁.1]; exact h₁) (by rw [expX_single_inr, m₂.1]; exact h₁)
      (by rw [expX_single_inr, m₃.1]; exact h₁) (by rw [expX_single_inr, m₄.1]; exact h₁)
      (by rw [expT_tildeVec_apply]; rcases h₁ with h | h <;> rw [h] <;> norm_num)
      (σ₅ := expX f₅ l) (ρ₅ := expX f₅ k)
      (fun x => by rw [form_single_inr, c₅]) (fun x => by rw [form_single_inr, c₅'])
      (by rw [expX_single_inr, m₅]; exact h₁) P.toAddMonoidHom
      (hPe k l hsw₁) (hPe l k hsw₂) (hPt k l hsw₁) (hPt l k hsw₂) hPiso ?_ x
    intro y hy₁ hy₂
    have hn₁ : f₀.ε l k ≠ 0 := by rcases h₁ with h | h <;> rw [h] <;> norm_num
    have hzero : ∀ j, (doubleFeed f₅).torusForm y (tildeVec f₅ j) = 0 → y (Sum.inl j) = 0 :=
      fun j hj => by
        rw [form_tildeVec, expT_apply] at hj
        exact neg_eq_zero.1 ((mul_eq_zero.mp hj).resolve_left (scale_ne_zero f₅ j))
    have hyl := hzero l (mem_perp.1 hy₂).1
    have hyk := hzero k (mem_perp.1 hy₂).2
    obtain ⟨n₄, r₄⟩ := exists_latticeMap_eq f₄.ε k hyk
    obtain ⟨n₃, r₃⟩ := exists_latticeMap_eq f₃.ε l (x := latticeMap f₄.ε k y)
      (by rw [r₄]; simp [hyl])
    obtain ⟨n₂, r₂⟩ := exists_latticeMap_eq f₂.ε k (x := latticeMap f₃.ε l (latticeMap f₄.ε k y))
      (by rw [r₃, r₄]; simp [hyk])
    obtain ⟨n₁, r₁⟩ := exists_latticeMap_eq f₁.ε l
      (x := latticeMap f₂.ε k (latticeMap f₃.ε l (latticeMap f₄.ε k y)))
      (by rw [r₂, r₃, r₄]; simp [hyl])
    obtain ⟨n₀, r₀⟩ := exists_latticeMap_eq f₀.ε k
      (x := latticeMap f₁.ε l (latticeMap f₂.ε k (latticeMap f₃.ε l (latticeMap f₄.ε k y))))
      (by rw [r₁, r₂, r₃, r₄]; simp [hyk])
    have hPy := relabelLattice_swap k l (x := y) (by rw [hyk, hyl])
    refine eq_of_mem_perp f₀ hn₁ (by rw [h₂]; exact neg_ne_zero.2 hn₁)
      (s₀.map_mem_fst (s₁.map_mem_fst (s₂.map_mem_fst (s₃.map_mem_fst (s₄.map_mem_fst hy₁)))))
      (a := n₄ + n₂ + n₀ - (y (Sum.inr l) - y (Sum.inr k)))
      (b := n₃ + n₁ - (y (Sum.inr k) - y (Sum.inr l))) (mem_perp.2 ⟨?_, ?_⟩) ?_
    · change (doubleFeed f₀).torusForm (P y) _ = 0
      rw [← hPe k l hsw₁, hPiso]
      exact (mem_perp.1 hy₁).1
    · change (doubleFeed f₀).torusForm (P y) _ = 0
      rw [← hPe l k hsw₂, hPiso]
      exact (mem_perp.1 hy₁).2
    · change latticeMap f₀.ε k (latticeMap f₁.ε l (latticeMap f₂.ε k (latticeMap f₃.ε l
        (latticeMap f₄.ε k y)))) = P y + _ + _
      rw [r₀, r₁, r₂, r₃, r₄, hP, hPy]
      module
  have hfin : Φ₀.toAlgHom.comp (Φ₁.toAlgHom.comp (Φ₂.toAlgHom.comp (Φ₃.toAlgHom.comp
      Φ₄.toAlgHom))) = (relabelEquiv f₀ f₅ (Equiv.swap k l) hε hd).toAlgHom := by
    refine FractionField.algHom_ext_e fun x => ?_
    exact (key x).trans (relabelEquiv_gen f₀ f₅ (Equiv.swap k l) hε hd x).symm
  exact DFunLike.congr_fun hfin y

omit [Fintype I] in
/-- The mutation in the direction `k` changes neither the column nor the row of an index `l` with
`ε k l = ε l k = 0`. -/
theorem matrixMutation_of_eq_zero (ε : Matrix I I ℤ) {k l : I} (hkl : l ≠ k) (h₁ : ε k l = 0)
    (h₂ : ε l k = 0) (i : I) :
    matrixMutation id ε k i l = ε i l ∧ matrixMutation id ε k l i = ε l i := by
  unfold matrixMutation
  constructor <;> by_cases hi : i = k <;> simp [hi, hkl, h₁, h₂]

/-- The monomial parts of the mutations in two directions `k`, `l` with `ε k l = ε l k = 0`
commute. -/
theorem latticeMap_comm (ε : Matrix I I ℤ) {k l : I} (hkl : l ≠ k) (h₁ : ε k l = 0)
    (h₂ : ε l k = 0) (x : I ⊕ I → ℤ) :
    latticeMap ε k (latticeMap ε l x) = latticeMap ε l (latticeMap ε k x) := by
  ext (j | j)
  · simp only [latticeMap_apply_inl, coeffB_of_ne ε hkl, coeffB_of_ne ε hkl.symm, h₁, h₂, neg_zero,
      max_self, mul_zero, add_zero]
    ring
  · simp only [latticeMap_apply_inr, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, coeffX_of_ne ε hkl, coeffX_of_ne ε hkl.symm,
      h₁, h₂, max_self, zero_mul, add_zero]
    ring

/-- The monomial part of the mutation in the direction `l` after the mutation in a direction `k`
with `ε k l = ε l k = 0`. -/
theorem latticeMap_matrixMutation (f f' : Feed I) {k l : I} (hkl : l ≠ k)
    (hε : f'.ε = matrixMutation id f.ε k) (h₁ : f.ε k l = 0) (h₂ : f.ε l k = 0) (x : I ⊕ I → ℤ) :
    latticeMap f'.ε l x = latticeMap f.ε l x := by
  have hX : coeffX f'.ε l = coeffX f.ε l := funext fun i => by
    rw [coeffX, coeffX, hε, (matrixMutation_of_eq_zero f.ε hkl h₁ h₂ i).1]
  have hB : coeffB f'.ε l = coeffB f.ε l := funext fun i => by
    rw [coeffB, coeffB, hε, (matrixMutation_of_eq_zero f.ε hkl h₁ h₂ i).2]
  change latticeFun _ _ _ = latticeFun _ _ _
  rw [latticeFun, latticeFun, hX, hB]

/-- The composite of the quantum mutations of the double in two directions `k`, `l` with
`ε k l = ε l k = 0`, on the generators. -/
theorem doubleMutation_doubleMutation_of_eq_zero (f₀ f₁ f₂ : Feed I) {k l : I} (hkl : l ≠ k)
    (hd₁ : f₁.d = f₀.d) (hε₁ : f₁.ε = matrixMutation id f₀.ε k)
    (hd₂ : f₂.d = f₁.d) (hε₂ : f₂.ε = matrixMutation id f₁.ε l)
    (h₁ : f₀.ε k l = 0) (h₂ : f₀.ε l k = 0) (w x : I ⊕ I → ℤ)
    (hx : x = latticeMap f₀.ε k (latticeMap f₀.ε l w)) :
    doubleMutation f₀ f₁ k hd₁ hε₁ (doubleMutation f₁ f₂ l hd₂ hε₂ (gen f₂ w)) =
      dilogRatio (qk f₀ l) (gen f₀ (tildeVec f₀ l)) (expT l x) *
        ((dilogRatio (qk f₀ l) (gen f₀ (Pi.single (Sum.inr l) 1)) (expX f₀ l x))⁻¹ *
          (dilogRatio (qk f₀ k) (gen f₀ (tildeVec f₀ k)) (expT k x) *
            ((dilogRatio (qk f₀ k) (gen f₀ (Pi.single (Sum.inr k) 1)) (expX f₀ k x))⁻¹ *
              gen f₀ x))) := by
  have hmap : ∀ y s, doubleMutation f₀ f₁ k hd₁ hε₁ (dilogRatio (qk f₁ l) y s) =
      dilogRatio (qk f₁ l) (doubleMutation f₀ f₁ k hd₁ hε₁ y) s := fun y s =>
    DilogTwist.map_ratio (doubleMutation f₀ f₁ k hd₁ hε₁).toAlgHom (qk f₁ l) y s
  have hM := latticeMap_matrixMutation f₀ f₁ hkl hε₁ h₁ h₂ w
  have hT : latticeMap f₀.ε k (tildeVec f₁ l) = tildeVec f₀ l := by
    rw [latticeMap_tildeVec_of_ne f₀ f₁ hkl hε₁, h₂, max_self, zero_smul, add_zero]
  have hX : latticeMap f₀.ε k (Pi.single (Sum.inr l) 1) = Pi.single (Sum.inr l) 1 := by
    rw [latticeMap_inr, coeffX_of_ne _ hkl, h₂, max_self, zero_smul, add_zero]
  have hΦT : doubleMutation f₀ f₁ k hd₁ hε₁ (gen f₁ (tildeVec f₁ l)) = gen f₀ (tildeVec f₀ l) := by
    rw [doubleMutation_gen_aux, hT, expT_tildeVec_apply, expX_tildeVec_apply, h₂, neg_zero,
      dilogRatio_zero, dilogRatio_zero, inv_one, one_mul, one_mul]
  have hΦX : doubleMutation f₀ f₁ k hd₁ hε₁ (gen f₁ (Pi.single (Sum.inr l) 1)) =
      gen f₀ (Pi.single (Sum.inr l) 1) := by
    rw [doubleMutation_gen_aux, hX, expX_single_inr, expT_apply, h₂, Pi.single_eq_of_ne (by simp),
      neg_zero, dilogRatio_zero, dilogRatio_zero, inv_one, one_mul, one_mul]
  have heT : expT l (latticeMap f₀.ε l w) = expT l x := by
    rw [hx, expT_apply, expT_apply, latticeMap_apply_inl _ k, coeffB_of_ne _ hkl, h₁, neg_zero,
      max_self, mul_zero, add_zero]
  have heX : expX f₁ l (latticeMap f₀.ε l w) = expX f₀ l x := by
    have hc : ∀ i, f₁.ε i l = f₀.ε i l := fun i => by
      rw [hε₁, (matrixMutation_of_eq_zero f₀.ε hkl h₁ h₂ i).1]
    rw [hx, expX_apply, expX_apply, latticeMap_apply_inl _ k, coeffB_of_ne _ hkl, h₁, neg_zero,
      max_self, mul_zero, add_zero]
    simp only [hc, latticeMap_apply_inr _ k, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, h₁, zero_mul, add_zero]
  rw [doubleMutation_gen_aux f₁ f₂, hM, heT, heX, map_mul, map_mul, map_inv₀, hmap, hmap, hΦT, hΦX,
    qk_congr hd₁, doubleMutation_gen_aux f₀ f₁, ← hx]

omit [DecidableEq I] in
/-- Generators of orthogonal vectors commute. -/
theorem commute_gen (f : Feed I) {x y : I ⊕ I → ℤ} (h : (doubleFeed f).torusForm x y = 0) :
    Commute (gen f x) (gen f y) := by
  have h1 := (isTwisted_gen f).mul_comm' x y
  rwa [h, form_antisymm (doubleFeed f).torusForm_self, h, neg_zero, sub_zero, zpow_zero,
    Units.val_one, one_smul] at h1

/-- **The rectangle relation for the quantum mutations of the double.** For two directions `k`, `l`
with `ε k l = ε l k = 0` the quantum mutations of the double in these directions commute. -/
theorem doubleMutation_rectangle (f₀ f₁ f₁' f₂ : Feed I) {k l : I} (hkl : l ≠ k)
    (hd₁ : f₁.d = f₀.d) (hε₁ : f₁.ε = matrixMutation id f₀.ε k)
    (hd₂ : f₂.d = f₁.d) (hε₂ : f₂.ε = matrixMutation id f₁.ε l)
    (hd₁' : f₁'.d = f₀.d) (hε₁' : f₁'.ε = matrixMutation id f₀.ε l)
    (hd₂' : f₂.d = f₁'.d) (hε₂' : f₂.ε = matrixMutation id f₁'.ε k)
    (h₁ : f₀.ε k l = 0) (h₂ : f₀.ε l k = 0) (y : (doubleFeed f₂).SkewField) :
    doubleMutation f₀ f₁ k hd₁ hε₁ (doubleMutation f₁ f₂ l hd₂ hε₂ y) =
      doubleMutation f₀ f₁' l hd₁' hε₁' (doubleMutation f₁' f₂ k hd₂' hε₂' y) := by
  have key : ∀ w, doubleMutation f₀ f₁ k hd₁ hε₁ (doubleMutation f₁ f₂ l hd₂ hε₂ (gen f₂ w)) =
      doubleMutation f₀ f₁' l hd₁' hε₁' (doubleMutation f₁' f₂ k hd₂' hε₂' (gen f₂ w)) := by
    intro w
    rw [doubleMutation_doubleMutation_of_eq_zero f₀ f₁ f₂ hkl hd₁ hε₁ hd₂ hε₂ h₁ h₂ w _ rfl,
      doubleMutation_doubleMutation_of_eq_zero f₀ f₁' f₂ hkl.symm hd₁' hε₁' hd₂' hε₂' h₂ h₁ w _
        (latticeMap_comm f₀.ε hkl h₁ h₂ w)]
    have hTT : Commute (gen f₀ (tildeVec f₀ l)) (gen f₀ (tildeVec f₀ k)) :=
      commute_gen f₀ (by rw [form_tildeVec, expT_tildeVec_apply, h₂, neg_zero, mul_zero])
    have hTX : Commute (gen f₀ (tildeVec f₀ l)) (gen f₀ (Pi.single (Sum.inr k) 1)) :=
      commute_gen f₀ (by rw [form_single_inr, expX_tildeVec_apply, mul_zero])
    have hXT : Commute (gen f₀ (Pi.single (Sum.inr l) 1)) (gen f₀ (tildeVec f₀ k)) :=
      (commute_gen f₀ (by rw [form_single_inr, expX_tildeVec_apply, mul_zero])).symm
    have hXX : Commute (gen f₀ (Pi.single (Sum.inr l) 1)) (gen f₀ (Pi.single (Sum.inr k) 1)) :=
      commute_gen f₀ (by rw [form_single_inr, expX_single_inr, h₂, mul_zero])
    have hc : ∀ {q q' : ℚ[T;T⁻¹]ˣ} {a b c d : ℤ}, Commute
        (dilogRatio q (gen f₀ (tildeVec f₀ l)) a *
          (dilogRatio q (gen f₀ (Pi.single (Sum.inr l) 1)) b)⁻¹)
        (dilogRatio q' (gen f₀ (tildeVec f₀ k)) c *
          (dilogRatio q' (gen f₀ (Pi.single (Sum.inr k) 1)) d)⁻¹) := by
      intro q q' a b c d
      have h₁ : ∀ {x y : (doubleFeed f₀).SkewField} {a b : ℤ}, Commute x y →
          Commute (dilogRatio q x a) (dilogRatio q' y b) := fun {x y a b} h =>
        DilogTwist.commute_ratio (DilogTwist.commute_ratio h.symm b).symm a
      exact ((h₁ hTT).mul_right (h₁ hTX).inv_right₀).mul_left
        ((h₁ hXT).mul_right (h₁ hXX).inv_right₀).inv_left₀
    simp only [← mul_assoc]
    rw [mul_assoc _ _ (dilogRatio _ _ _)⁻¹, hc.eq, ← mul_assoc]
  have hfin : (doubleMutation f₀ f₁ k hd₁ hε₁).toAlgHom.comp
      (doubleMutation f₁ f₂ l hd₂ hε₂).toAlgHom =
        (doubleMutation f₀ f₁' l hd₁' hε₁').toAlgHom.comp
          (doubleMutation f₁' f₂ k hd₂' hε₂').toAlgHom :=
    FractionField.algHom_ext_e key
  exact DFunLike.congr_fun hfin y

end FurtherTheorems.QuantumDouble
