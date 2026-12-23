/-
The symmetry of weight multiplicities and the multiplicity of the highest weight.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.FiniteDimensional

/-!
# Weight multiplicities

In a finite-dimensional module of a semisimple Lie algebra the multiplicities of the weights are
invariant under the reflections of the Weyl group, and in a highest weight module the highest
weight has multiplicity one.

## Main statements

* `LieAlgebra.IsKilling.finrank_weightSpace_reflection`: invariance of the multiplicities.
* `LieAlgebra.IsKilling.finrank_weightSpace_highest`: the highest weight has multiplicity one.
* `LieAlgebra.IsKilling.eq_or_exists_pos_of_weightSpace_ne_bot`: the other weights are lower.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

open formalCharacter

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K L) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V]

omit [IsKilling K L] [FiniteDimensional K L] in
/-- In a finite-dimensional module a power of `e` kills every eigenvector of `h`. -/
theorem exists_pow_ι_e_smul_eq_zero [FiniteDimensional K V] {h e f : L} (t : IsSl2Triple h e f)
    {w : V} {c : K} (hw : ι K h • w = c • w) : ∃ p : ℕ, (ι K e) ^ p • w = 0 := by
  let _ := LieRingModule.compLieHom V (envelopingAction K L V)
  have _ := LieModule.compLieHom (R := K) V (envelopingAction K L V)
  obtain ⟨p, hp⟩ := t.exists_pow_toEnd_e_eq_zero (R := K) (M := V) (m := w) (μ := c) hw
  exact ⟨p, by rwa [toEnd_pow_apply] at hp⟩

omit [IsKilling K L] [FiniteDimensional K L] in
/-- In a finite-dimensional module the eigenvalues of `h` are integers. -/
theorem exists_int_of_ι_h_smul [FiniteDimensional K V] {h e f : L} (t : IsSl2Triple h e f)
    {w : V} {c : K} (hw0 : w ≠ 0) (hw : ι K h • w = c • w) : ∃ z : ℤ, c = z := by
  let _ := LieRingModule.compLieHom V (envelopingAction K L V)
  have _ := LieModule.compLieHom (R := K) V (envelopingAction K L V)
  exact t.exists_int_of_lie_h (R := K) (M := V) (m := w) hw0 hw

/-- The weights of a finite-dimensional module take integers at the coroots. -/
theorem exists_int_of_weightSpace_ne_bot' [FiniteDimensional K V] {ν : Dual K H}
    (hν : weightSpace H V ν ≠ ⊥) (α : H.root) : ∃ z : ℤ, ν (coroot α.1) = z := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hν
  obtain ⟨e, f, t, -, -⟩ := exists_sl2_of_root α
  exact exists_int_of_ι_h_smul t hw0 (mem_weightSpace_iff.1 hw _)

/-- The reflection of a root maps a weight space injectively to the reflected one. -/
theorem finrank_weightSpace_le_reflection [FiniteDimensional K V] (α : H.root) (ν : Dual K H) :
    finrank K (weightSpace H V ν) ≤
      finrank K (weightSpace H V ((rootSystem H).reflection α ν)) := by
  by_cases hν : weightSpace H V ν = ⊥
  · rw [hν, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨z, hz⟩ := exists_int_of_weightSpace_ne_bot' hν α
  obtain ⟨e, f, t, he, hf⟩ := exists_sl2_of_root α
  -- a power of a root vector that is injective on the weight space
  suffices ∃ u : UniversalEnvelopingAlgebra K L, ∀ w ∈ weightSpace H V ν,
      u • w ∈ weightSpace H V ((rootSystem H).reflection α ν) ∧ (u • w = 0 → w = 0) by
    obtain ⟨u, hu⟩ := this
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (Algebra.lsmul K K V u).restrict fun w hw => (hu w hw).1) fun v w hvw => ?_
    refine Subtype.ext (sub_eq_zero.1 ((hu _ (sub_mem v.2 w.2)).2 ?_))
    rw [smul_sub, sub_eq_zero]
    exact congrArg Subtype.val hvw
  have hrefl : (rootSystem H).reflection α ν = ν - (z : K) • (rootSystem H).root α := by
    rw [RootPairing.reflection_apply]
    exact congrArg (fun c : K => ν - c • (rootSystem H).root α) hz
  rcases le_total 0 z with hpos | hneg
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    refine ⟨(ι K f) ^ k, fun w hw => ?_⟩
    have heig : ι K ((coroot α.1 : H) : L) • w = (k : K) • w := by
      rw [mem_weightSpace_iff.1 hw, hz, Int.cast_natCast]
    refine ⟨?_, fun h0 => by_contra fun hw0 =>
      pow_ι_f_smul_ne_zero t hw0 heig (exists_pow_ι_e_smul_eq_zero t heig) h0⟩
    have h := pow_ι_smul_mem_weightSpace hf hw k
    rw [(rootSystem H).root_reflectionPerm, RootPairing.reflection_apply_self] at h
    rw [hrefl]
    simpa [Nat.cast_smul_eq_nsmul, sub_eq_add_neg] using h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hneg)
    obtain rfl : z = -(k : ℤ) := by omega
    refine ⟨(ι K e) ^ k, fun w hw => ?_⟩
    have heig : ι K (-((coroot α.1 : H) : L)) • w = (k : K) • w := by
      rw [map_neg, neg_smul, mem_weightSpace_iff.1 hw, hz, Int.cast_neg, Int.cast_natCast,
        neg_smul, neg_neg]
    refine ⟨?_, fun h0 => by_contra fun hw0 =>
      pow_ι_f_smul_ne_zero t.symm hw0 heig (exists_pow_ι_e_smul_eq_zero t.symm heig) h0⟩
    rw [hrefl, show ν - ((-(k : ℤ) : ℤ) : K) • (rootSystem H).root α =
      ν + k • (rootSystem H).root α from LinearMap.ext fun x => by simp [nsmul_eq_mul]]
    exact pow_ι_smul_mem_weightSpace he hw k

/-- The multiplicities of the weights of a finite-dimensional module are invariant under the
reflections of the Weyl group. -/
theorem finrank_weightSpace_reflection [FiniteDimensional K V] (α : H.root) (ν : Dual K H) :
    finrank K (weightSpace H V ((rootSystem H).reflection α ν)) =
      finrank K (weightSpace H V ν) := by
  refine le_antisymm ?_ (finrank_weightSpace_le_reflection α ν)
  have h := finrank_weightSpace_le_reflection (V := V) α ((rootSystem H).reflection α ν)
  rwa [RootPairing.reflection_same] at h

variable {b : (rootSystem H).Base} {g : V} {μ : Dual K H}
  (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
  (hh : ∀ h : H, ι K (h : L) • g = μ h • g)
  (hgen : ∀ m : V, ∃ u : UniversalEnvelopingAlgebra K L, u • g = m)

include hn hh hgen

/-- A weight of a highest weight module is the highest weight or is lower. -/
theorem eq_or_exists_pos_of_weightSpace_ne_bot {ν : Dual K H} (hν : weightSpace H V ν ≠ ⊥) :
    ν = μ ∨ ∃ n : ℕ, 0 < n ∧ ν (sumPosCoroot H b) = μ (sumPosCoroot H b) - 2 * n := by
  obtain ⟨n, l, hl, hνl, hval⟩ := exists_list_of_weightSpace_ne_bot hn hh hgen hν
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · left
    rw [hνl, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)]
    simp
  · exact Or.inr ⟨n, hpos, hval⟩

/-- The highest weight of a highest weight module has multiplicity one. -/
theorem finrank_weightSpace_highest (hg : g ≠ 0) : finrank K (weightSpace H V μ) = 1 := by
  have hgw : g ∈ weightSpace H V μ := mem_weightSpace_iff.2 hh
  suffices weightSpace H V μ ≤ K ∙ g by
    rw [le_antisymm this ((Submodule.span_singleton_le_iff_mem _ _).2 hgw),
      finrank_span_singleton hg]
  intro v hv
  set P := ⨆ (ν : Dual K H) (_ : ν ≠ μ), weightSpace H V ν
  have htop : (⊤ : Submodule K V) ≤ (K ∙ g) ⊔ P := by
    rw [← span_isLowered_eq_top H b hn hh hgen, Submodule.span_le]
    rintro w ⟨n, hw⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [hw.eq_of_zero rfl]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self g)
    · obtain ⟨l, -, hmem, hval⟩ := hw.exists_list hh
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem (fun e => ?_) hmem))
      rw [e] at hval
      have : ((n : ℕ) : K) = 0 := by linear_combination hval / 2
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)
  obtain ⟨a, ha, p, hp, rfl⟩ := Submodule.mem_sup.1 (htop (x := v) trivial)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have hp' : p ∈ weightSpace H V μ := by
    have := sub_mem hv (Submodule.smul_mem _ c hgw)
    rwa [add_sub_cancel_left] at this
  rw [(Submodule.disjoint_def.1 (iSupIndep_weightSpace H V μ)) p hp' hp, add_zero]
  exact ha

end LieAlgebra.IsKilling

end
