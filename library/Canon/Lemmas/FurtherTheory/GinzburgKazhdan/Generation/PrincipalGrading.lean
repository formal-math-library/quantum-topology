/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Parabolic
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Transversal

/-!
# The principal grading of a semisimple Lie algebra

## Main results

* `FurtherTheory.GinzburgKazhdan.Generation.mem_of_lie_principalElement_eq_zero`: the part of
  degree zero is the Cartan subalgebra.
* `FurtherTheory.GinzburgKazhdan.Generation.exists_lie_eq`: the bracket with a principal nilpotent
  element is onto from each degree at least zero to the next.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

/-- An additive property of the homogeneous elements of degree in `S` holds on their sums. -/
theorem gradedPart_induction {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {θ : L}
    {S : Set ℤ} {p : L → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hmem : ∀ n ∈ S, ∀ x, ⁅θ, x⁆ = (n : K) • x → p x) {x : L}
    (hx : x ∈ gradedPart (K := K) θ S) : p x := by
  rw [gradedPart, iSup_subtype'] at hx
  exact Submodule.iSup_induction _ (motive := p) hx
    (fun n x hx ↦ hmem n n.2 x (End.mem_eigenspace_iff.1 hx)) h0 hadd

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base}

/-- A root vector has the degree of the height of its root. -/
theorem lie_principalElement {α : H.root} {x : L} (hx : x ∈ rootSpace H (α.1 : H → K)) :
    ⁅(principalElement b : L), x⁆ = (b.height α : K) • x := by
  rw [← root_principalElement]
  exact lie_eq_smul_of_mem_rootSpace hx (principalElement b)

/-- The part of degree zero is the Cartan subalgebra. -/
theorem mem_of_lie_principalElement_eq_zero {z : L} (hz : ⁅(principalElement b : L), z⁆ = 0) :
    z ∈ H := by
  have htop : ⊤ ≤ H.toSubmodule ⊔
      ⨆ μ ≠ (0 : K), (ad K L (principalElement b : L)).eigenspace μ := by
    rw [← LieSubmodule.top_toSubmodule (R := K) (L := H) (M := L),
      ← iSup_genWeightSpace_eq_top' K H L, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ ?_
    by_cases hχ : χ.IsZero
    · refine le_sup_of_le_left fun x hx ↦ ?_
      rw [hχ] at hx
      exact (rootSpace_zero_eq K L H).le hx
    · refine le_sup_of_le_right fun x hx ↦ ?_
      refine Submodule.mem_iSup_of_mem (b.height ⟨χ, by simpa using hχ⟩ : K)
        (Submodule.mem_iSup_of_mem (Int.cast_ne_zero.2 (b.height_ne_zero _)) ?_)
      exact End.mem_eigenspace_iff.2 (lie_principalElement hx)
  obtain ⟨h, hh, s, hs, rfl⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top : z ∈ ⊤))
  have h0 : ⁅(principalElement b : L), h⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero H H (principalElement b) ⟨h, hh⟩)
  rw [lie_add, h0, zero_add] at hz
  rw [Submodule.disjoint_def.1 (End.eigenspaces_iSupIndep (ad K L (principalElement b : L)) 0) s
    (End.mem_eigenspace_iff.2 (hz.trans (zero_smul K s).symm)) hs, add_zero]
  exact hh

/-- A sum of nonzero vectors of the simple root spaces is the raising element of a triple. -/
theorem exists_isSl2Triple_principalElement {c : H.root → L}
    (hc : ∀ i ∈ b.support, c i ∈ rootSpace H (i.1 : H → K) ∧ c i ≠ 0)
    (h0 : principalElement b ≠ 0) :
    ∃ f, IsSl2Triple ((2 : K) • (principalElement b : L)) (∑ i ∈ b.support, c i) f := by
  let α' (i : H.root) : H := (cartanEquivDual H).symm ((rootSystem H).root i)
  -- lowering vectors
  have hf (i : H.root) : ∃ f : L, i ∈ b.support →
      f ∈ rootSpace H (((rootSystem H).reflectionPerm i i).1 : H → K) ∧ ⁅c i, f⁆ = α' i := by
    by_cases hi : i ∈ b.support
    swap
    · exact ⟨0, fun h ↦ absurd h hi⟩
    obtain ⟨w, hw, hne⟩ : ∃ w ∈ rootSpace H (-(i.1 : H → K)), killingForm K L (c i) w ≠ 0 := by
      by_contra! hcon
      exact (hc i hi).2 (by simpa using
        mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H (hc i hi).1 hcon)
    have hw' : (killingForm K L (c i) w)⁻¹ • w ∈
        rootSpace H (((rootSystem H).reflectionPerm i i).1 : H → K) := by
      rw [coe_reflectionPerm_self]
      exact Submodule.smul_mem _ _ hw
    exact ⟨_, fun _ ↦ ⟨hw', lie_rootVectors (hc i hi).1 hw' (by simp [hne])⟩⟩
  choose f hf using hf
  -- the principal element is a combination of the simple coroots
  obtain ⟨t, ht⟩ : ∃ t : H.root → K, ∑ i ∈ b.support, t i • α' i = principalElement b := by
    have h : cartanEquivDual H (principalElement b) ∈
        Submodule.span K ((rootSystem H).root '' b.support) := by
      rw [b.span_root_support, RootPairing.rootSpan, RootPairing.IsRootSystem.span_root_eq_top]
      exact Submodule.mem_top
    obtain ⟨t, ht⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).1 h
    refine ⟨t, ?_⟩
    rw [← (cartanEquivDual H).symm_apply_apply (principalElement b), ← ht, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  -- distinct simple roots have commuting vectors of opposite sign
  have hcomm {i j : H.root} (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j) :
      ⁅c i, f j⁆ = 0 := by
    have h := lie_mem_genWeightSpace_of_mem_genWeightSpace (hc i hi).1 (hf j hj).1
    rw [coe_reflectionPerm_self] at h
    by_contra h0
    have hbot : rootSpace H ((i.1 : H → K) + -(j.1 : H → K)) ≠ ⊥ := fun hbot ↦
      h0 ((LieSubmodule.eq_bot_iff _).1 hbot _ h)
    let γ : Weight K H L := ⟨_, hbot⟩
    have hγ : γ.IsNonZero := fun hz ↦ hij <| Subtype.ext <| Weight.ext fun x ↦ by
      have h := congrFun (show (γ : H → K) = 0 from hz) x
      exact eq_of_sub_eq_zero (by simpa [γ, sub_eq_add_neg] using h)
    exact b.sub_notMem_range_root hi hj ⟨⟨γ, by simpa using hγ⟩,
      LinearMap.ext fun x ↦ (sub_eq_add_neg (i.1 x) (j.1 x)).symm⟩
  refine ⟨(2 : K) • ∑ j ∈ b.support, t j • f j,
    smul_ne_zero two_ne_zero fun h ↦ h0 (Subtype.ext h), ?_, ?_, ?_⟩
  · have h (i : H.root) (hi : i ∈ b.support) : ⁅c i, ∑ j ∈ b.support, t j • f j⁆ = t i • α' i := by
      rw [lie_sum, Finset.sum_eq_single i (fun j hj hji ↦ by
        rw [lie_smul, hcomm hi hj hji.symm, smul_zero]) (fun h ↦ absurd hi h), lie_smul,
        (hf i hi).2]
    rw [lie_smul, sum_lie, Finset.sum_congr rfl h, ← ht]
    simp
  · rw [smul_lie, lie_sum, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lie_principalElement (hc i hi).1, b.height_one_of_mem_support hi, Int.cast_one, one_smul]
  · rw [smul_lie, lie_smul, lie_sum, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, ← smul_neg,
      ← smul_neg, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lie_smul, lie_principalElement (hf i hi).1,
      show b.height ((rootSystem H).reflectionPerm i i) = -1 from
        (b.height_reflectionPerm_self i).trans (by rw [b.height_one_of_mem_support hi]),
      Int.cast_neg, Int.cast_one, neg_one_smul, smul_neg]

/-- The bracket with a principal nilpotent element is onto from each degree at least zero to the
next. -/
theorem exists_lie_eq {c : H.root → L}
    (hc : ∀ i ∈ b.support, c i ∈ rootSpace H (i.1 : H → K) ∧ c i ≠ 0) {n : ℕ} {y : L}
    (hy : ⁅(principalElement b : L), y⁆ = ((n + 1 : ℕ) : K) • y) :
    ∃ z : L, ⁅(principalElement b : L), z⁆ = (n : K) • z ∧ ⁅z, ∑ i ∈ b.support, c i⁆ = y := by
  by_cases h0 : principalElement b = 0
  · rw [h0, ZeroMemClass.coe_zero, zero_lie, eq_comm, smul_eq_zero] at hy
    refine ⟨0, by simp, ?_⟩
    rw [zero_lie, hy.resolve_left (Nat.cast_ne_zero.2 n.succ_ne_zero)]
  obtain ⟨f, t⟩ := exists_isSl2Triple_principalElement hc h0
  have hy' : y ∈ (ad K L ((2 : K) • (principalElement b : L))).eigenspace
      ((2 * (n + 1) : ℤ) : K) := by
    rw [End.mem_eigenspace_iff, ad_apply, smul_lie, hy, smul_smul]
    push_cast
    rfl
  obtain ⟨a, x, ha, hx, rfl⟩ := exists_add_lie_lie_of_mem_eigenspace t hy'
  set e := ∑ i ∈ b.support, c i
  have hfx : ⁅(principalElement b : L), ⁅f, x⁆⁆ = (n : K) • ⁅f, x⁆ := by
    have h := congrArg ((2 : K)⁻¹ • ·) (leibniz_lie ((2 : K) • (principalElement b : L)) f x)
    rw [End.mem_eigenspace_iff, ad_apply] at hx
    simp only [t.lie_lie_smul_f K, hx, smul_lie, lie_smul, inv_smul_smul₀ (two_ne_zero (α := K)),
      neg_lie] at h
    rw [h, ← neg_smul, ← add_smul, smul_smul]
    congr 1
    push_cast
    field_simp
    ring
  have ha0 : a = 0 := by
    by_contra hne
    have he : ⁅(principalElement b : L), e⁆ = e := by
      have h := t.lie_h_e_smul K
      rwa [smul_lie, (smul_right_injective L (two_ne_zero (α := K))).eq_iff] at h
    rw [lie_add, leibniz_lie, he, hfx, lie_smul, smul_add] at hy
    have hθa : ⁅(principalElement b : L), a⁆ = ((n + 1 : ℕ) : K) • a := by
      rw [← add_left_inj, hy]
      push_cast
      module
    have hw : ⁅-((2 : K) • (principalElement b : L)), a⁆ = (-(2 * (n + 1 : ℕ)) : K) • a := by
      rw [neg_lie, smul_lie, hθa, smul_smul, neg_smul]
    obtain ⟨k, hk⟩ := (⟨hne, hw, ha⟩ : t.symm.HasPrimitiveVectorWith a _).exists_nat
    rw [neg_eq_iff_add_eq_zero] at hk
    exact absurd hk (by exact_mod_cast (by omega : 2 * (n + 1) + k ≠ 0))
  exact ⟨-⁅f, x⁆, by rw [lie_neg, hfx, smul_neg], by rw [ha0, zero_add, neg_lie, lie_skew]⟩

/-- The bracket with a principal nilpotent element takes the parabolic subalgebra onto the part of
positive degree. -/
theorem exists_mem_parabolic_lie_eq {c : H.root → L}
    (hc : ∀ i ∈ b.support, c i ∈ rootSpace H (i.1 : H → K) ∧ c i ≠ 0) {y : L}
    (hy : y ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n}) :
    ∃ z ∈ parabolic (K := K) (principalElement b : L), ⁅z, ∑ i ∈ b.support, c i⁆ = y := by
  refine gradedPart_induction (p := fun y ↦ ∃ z ∈ parabolic (K := K) (principalElement b : L),
    ⁅z, ∑ i ∈ b.support, c i⁆ = y) ⟨0, zero_mem _, zero_lie _⟩ ?_ (fun n hn y hy ↦ ?_) hy
  · rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', add_mem hz hz', add_lie ..⟩
  · obtain ⟨m, rfl⟩ := Int.eq_succ_of_zero_lt hn
    obtain ⟨z, hz, hzy⟩ := exists_lie_eq hc (n := m) (by simpa using hy)
    exact ⟨z, Submodule.mem_iSup_of_mem (m : ℤ) (Submodule.mem_iSup_of_mem (Int.natCast_nonneg m)
      (End.mem_eigenspace_iff.2 (by simpa using hz))), hzy⟩

end FurtherTheory.GinzburgKazhdan.Generation
