import Canon.Lemmas.GarsideBaxter.Artin.PositiveRoot

/-!
# Vertical reflections and finiteness below an affine Coxeter element

Let the radical of the form of `M` be the line of a vector `δ`, and let the defect of a vector
`x` be `E δ x` for the Euler form `E` of an ordering. Every reduced factorisation of the Coxeter
element `c` has a letter of nonzero defect. The complement in `c` of such a letter has a subspace
off `δ`, so that only finitely many reflections lie below it when there are finitely many roots up
to multiples of `δ`. It follows that only finitely many reflections of defect zero lie below `c`.

* `GarsideBaxter.exists_eulerForm_delta_ne_zero`: every factorisation has a vertical letter.
* `GarsideBaxter.delta_notMem_intervalSpace_mul_right`: the subspace of a complement misses `δ`.
* `GarsideBaxter.finite_horizontal`: finitely many horizontal reflections below `c`.
-/

namespace GarsideBaxter

open Module Submodule

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] {δ : B → ℝ}
variable (hδ : LinearMap.ker (cartanForm M) = span ℝ {δ})

include hδ in
/-- A radical spanned by one vector has dimension at most one. -/
theorem finrank_ker_cartanForm_le_one_of_ker_eq : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1 := by
  rw [hδ]
  simpa using finrank_span_le_card (R := ℝ) ({δ} : Set (B → ℝ))

include hδ in
/-- The radical vector is orthogonal to everything. -/
theorem cartanForm_apply_delta (x : B → ℝ) : cartanForm M x δ = 0 := by
  have h : δ ∈ LinearMap.ker (cartanForm M) := hδ ▸ mem_span_singleton_self δ
  rw [cartanForm_comm, LinearMap.mem_ker.1 h]
  rfl

variable {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hδ hmem in
/-- Against the radical vector on the right the Euler form is minus the defect. -/
theorem eulerForm_apply_delta (x : B → ℝ) : eulerForm M l x δ = -eulerForm M l δ x := by
  have := eulerForm_add_flip M hmem x δ
  rw [cartanForm_apply_delta hδ] at this
  linarith

include hδ hl hmem in
/-- Every reduced factorisation of the Coxeter element has a letter of nonzero defect. -/
theorem exists_eulerForm_delta_ne_zero (hne : δ ≠ 0) {L : List M.Group}
    (hL : IsReducedFactorization M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) L) :
    ∃ t ∈ L, eulerForm M l δ (positiveRoot M t) ≠ 0 := by
  by_contra h
  push Not at h
  have htop : intervalSpace M (M.toCoxeterSystem.wordProd l) ≤
      LinearMap.ker (eulerForm M l δ) := by
    rw [hL.intervalSpace_eq hl hmem (finrank_ker_cartanForm_le_one_of_ker_eq hδ)
      (self_mem_reflectionInterval _ _), span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  refine hne (eulerForm_eq_zero_of_forall hl hmem (M := M) fun x ↦ ?_)
  have hx : x ∈ intervalSpace M (M.toCoxeterSystem.wordProd l) := by
    refine (mem_intervalSpace_iff hl hmem (finrank_ker_cartanForm_le_one_of_ker_eq hδ)
      (self_mem_reflectionInterval _ _)).2 fun b hb ↦ ?_
    rw [inv_mul_cancel, intervalSpace, span_eq_bot.2, mem_bot] at hb
    · simp [hb]
    · rintro y ⟨-, hy⟩
      simp at hy
  rw [eulerForm_apply_delta hδ hmem, LinearMap.mem_ker.1 (htop hx), neg_zero]

variable {r : M.Group}

include hδ hl hmem in
/-- The subspace of the left complement of a reflection of nonzero defect misses the radical. -/
theorem delta_notMem_intervalSpace_mul_right
    (hr : IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) r)
    (hd : eulerForm M l δ (positiveRoot M r) ≠ 0) :
    δ ∉ intervalSpace M (M.toCoxeterSystem.wordProd l * r) := by
  obtain ⟨L, hL⟩ := exists_isReducedFactorization M.toCoxeterSystem
    (M.toCoxeterSystem.wordProd l * r)
  have hker := finrank_ker_cartanForm_le_one_of_ker_eq hδ
  have htri := (List.pairwise_append.1 ((hr.snoc hL).pairwise_positiveRoot hl hmem hker
    (self_mem_reflectionInterval _ _))).2.2
  rw [hL.intervalSpace_eq hl hmem hker (hr.mul_right_mem (self_mem_reflectionInterval _ _))]
  intro h
  have : span ℝ (positiveRoot M '' {s | s ∈ L}) ≤
      LinearMap.ker (eulerForm M l (positiveRoot M r)) :=
    span_le.2 fun x ⟨s, hs, hx⟩ ↦ hx ▸ htri s hs r (List.mem_singleton_self r)
  have h0 : eulerForm M l (positiveRoot M r) δ = 0 := this h
  exact hd (by simpa [eulerForm_apply_delta hδ hmem] using h0)

/-- When there are finitely many roots up to multiples of a vector, a subspace missing that
vector contains finitely many roots. -/
theorem finite_roots_of_notMem {S : Submodule ℝ (B → ℝ)} (hS : δ ∉ S)
    (hfin : ((span ℝ {δ}).mkQ '' {α | IsRoot M α}).Finite) :
    {α | IsRoot M α ∧ α ∈ S}.Finite := by
  refine Set.Finite.of_finite_image
    (hfin.subset (Set.image_mono fun α hα ↦ hα.1)) fun α hα β hβ h ↦ ?_
  obtain ⟨k, hk⟩ := mem_span_singleton.1 ((Submodule.Quotient.eq _).1 h)
  by_cases hk0 : k = 0
  · rw [hk0, zero_smul] at hk
    exact sub_eq_zero.1 hk.symm
  · exact absurd ((S.smul_mem_iff hk0).1 (hk ▸ sub_mem hα.2 hβ.2)) hS

variable (hfin : ((span ℝ {δ}).mkQ '' {α | IsRoot M α}).Finite)

include hfin in
/-- Only finitely many reflections lie below an element whose subspace misses the radical. -/
theorem finite_isReflectionBelow_of_notMem {v : M.Group} (hS : δ ∉ intervalSpace M v) :
    {t | IsReflectionBelow M.toCoxeterSystem v t}.Finite := by
  refine Set.Finite.of_finite_image (f := positiveRoot M)
    ((finite_roots_of_notMem hS hfin).subset ?_) fun s hs t ht h ↦
      eq_of_positiveRoot_eq_or_eq_neg hs.isReflection ht.isReflection (Or.inl h.symm)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(positiveRoot_spec ht.isReflection).1, ht.positiveRoot_mem_intervalSpace⟩

omit [Fintype B] [DecidableEq B] in
/-- A reflection other than a given letter of a reduced factorisation, standing before it, lies
below the left complement of that letter. -/
theorem IsReducedFactorization.isReflectionBelow_mul {W : Type*} [Group W]
    {cs : CoxeterSystem M W} {u s t : W} {L : List W}
    (h : IsReducedFactorization cs u (s :: L)) (ht : t ∈ L) :
    IsReflectionBelow cs (u * t) s := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
  have hb : ∀ x ∈ b, cs.IsReflection x := fun x hx ↦ h.isReflection x (by simp [hx])
  have htr : cs.IsReflection t := h.isReflection t (by simp)
  have hconj : IsReducedFactorization cs u
      (s :: a ++ b.map (fun x ↦ t * x * t⁻¹) ++ [t]) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | (hx | ⟨y, hy, rfl⟩) | rfl
      · exact h.isReflection _ (by simp)
      · exact h.isReflection x (by simp [hx])
      · exact (hb y hy).conj t
      · exact htr
    · have hf : (fun x ↦ t * x * t⁻¹) = ⇑(MulAut.conj t) := rfl
      have e : (b.map (fun x ↦ t * x * t⁻¹)).prod = t * b.prod * t⁻¹ := by
        rw [hf, ← map_list_prod, MulAut.conj_apply]
      rw [← h.prod_eq]
      simp only [List.cons_append, List.prod_cons, List.prod_append, e, List.prod_nil, mul_one]
      group
    · simp [← h.length_eq]
  have h' := hconj.of_append.1
  have hp : (s :: a ++ b.map (fun x ↦ t * x * t⁻¹)).prod = u * t := by
    conv_rhs => rw [← hconj.prod_eq, List.prod_append]
    simp [mul_assoc, htr.mul_self]
  exact hp ▸ h'.isReflectionBelow List.mem_cons_self

include hδ hl hmem hfin in
/-- Suppose that every reflection of nonzero defect below `c` is moved by a power of `c` into a
finite set and that a power of `c` fixes the vectors of zero defect. Then only finitely many
reflections of zero defect lie below `c`. -/
theorem finite_horizontal (hne : δ ≠ 0) {T₀ : Set M.Group} (hT₀ : T₀.Finite)
    (horbit : ∀ t, IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) t →
      eulerForm M l δ (positiveRoot M t) ≠ 0 → ∃ m : ℤ,
        M.toCoxeterSystem.wordProd l ^ m * t * (M.toCoxeterSystem.wordProd l ^ m)⁻¹ ∈ T₀ ∧
        IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)
          (M.toCoxeterSystem.wordProd l ^ m * t * (M.toCoxeterSystem.wordProd l ^ m)⁻¹) ∧
        eulerForm M l δ (positiveRoot M
          (M.toCoxeterSystem.wordProd l ^ m * t * (M.toCoxeterSystem.wordProd l ^ m)⁻¹)) ≠ 0)
    {h : ℕ} (hpos : 0 < h) (hper : ∀ x, eulerForm M l δ x = 0 →
      M.titsRepresentation (M.toCoxeterSystem.wordProd l ^ h) x = x) :
    {t | IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) t ∧
      eulerForm M l δ (positiveRoot M t) = 0}.Finite := by
  set c := M.toCoxeterSystem.wordProd l with hc
  set F : Set M.Group := ⋃ k ∈ {t ∈ T₀ | IsReflectionBelow M.toCoxeterSystem c t ∧
    eulerForm M l δ (positiveRoot M t) ≠ 0}, {s | IsReflectionBelow M.toCoxeterSystem (c * k) s}
    with hF
  have hFfin : F.Finite := (hT₀.subset fun t ht ↦ ht.1).biUnion fun k hk ↦
    finite_isReflectionBelow_of_notMem hfin
      (delta_notMem_intervalSpace_mul_right hδ hl hmem hk.2.1 hk.2.2)
  refine (((Set.finite_lt_nat h).prod hFfin).image
    fun p : ℕ × M.Group ↦ c ^ p.1 * p.2 * (c ^ p.1)⁻¹).subset ?_
  rintro s ⟨hs, hsd⟩
  obtain ⟨L, hL⟩ := exists_isReducedFactorization M.toCoxeterSystem (s * c)
  obtain ⟨t, ht, htd⟩ := exists_eulerForm_delta_ne_zero hδ hl hmem hne (hs.cons hL)
  have htL : t ∈ L := (List.mem_cons.1 ht).resolve_left fun e ↦ htd (e ▸ hsd)
  have hst := (hs.cons hL).isReflectionBelow_mul htL
  obtain ⟨m, hm, hmb, hmd⟩ := horbit t ((hs.cons hL).isReflectionBelow ht) htd
  -- the conjugate of `s` lies below the complement of the conjugate of `t`
  set t' := c ^ m * t * (c ^ m)⁻¹ with ht'
  set s' := c ^ m * s * (c ^ m)⁻¹ with hs'
  have hs'F : s' ∈ F := by
    refine Set.mem_biUnion (x := t') ⟨hm, hmb, hmd⟩ ⟨hs.isReflection.conj _, ?_⟩
    have e1 : s' * (c * t') = c ^ m * (s * (c * t)) * (c ^ m)⁻¹ := by
      simp only [hs', ht']; group
    have e2 : c * t' = c ^ m * (c * t) * (c ^ m)⁻¹ := by
      simp only [ht']; group
    rw [e1, e2, reflectionLength_conj, reflectionLength_conj]
    exact hst.length_mul
  -- the period brings the exponent into `[0, h)`
  have hcomm : c ^ (h : ℤ) * s * (c ^ (h : ℤ))⁻¹ = s := by
    obtain ⟨hα, -, he⟩ := positiveRoot_spec hs.isReflection
    rw [← he, zpow_natCast, ← reflectionOf_titsRepresentation hα, hper _ hsd]
  have hcomm' : ∀ q : ℤ, c ^ ((h : ℤ) * q) * s * (c ^ ((h : ℤ) * q))⁻¹ = s := fun q ↦ by
    have : Commute (c ^ (h : ℤ)) s := mul_inv_eq_iff_eq_mul.1 hcomm
    rw [zpow_mul, (this.zpow_left q).eq, mul_inv_cancel_right]
  refine ⟨(((-m) % (h : ℤ)).toNat, s'), ⟨?_, hs'F⟩, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    have h1 := Int.emod_lt_of_pos (-m) (Int.natCast_pos.2 hpos)
    omega
  · have h0 := Int.emod_nonneg (-m) (Int.natCast_ne_zero.2 hpos.ne')
    have e : c ^ (((-m) % (h : ℤ)).toNat) * c ^ m = c ^ ((h : ℤ) * -((-m) / (h : ℤ))) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← zpow_add, Int.emod_def]
      congr 1
      ring
    calc c ^ (((-m) % (h : ℤ)).toNat) * s' * (c ^ (((-m) % (h : ℤ)).toNat))⁻¹
        = (c ^ (((-m) % (h : ℤ)).toNat) * c ^ m) * s *
            (c ^ (((-m) % (h : ℤ)).toNat) * c ^ m)⁻¹ := by simp only [hs']; group
      _ = s := by rw [e, hcomm']

end GarsideBaxter
