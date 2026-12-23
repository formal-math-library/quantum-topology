/-
The generator of a Verma module lies outside the sum of the proper submodules.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.InducedModule
import Canon.Lemmas.Lie.HighestWeightMaximalSubmodule
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Every linear form is a highest weight

Let `h₀` be the element of the Cartan subalgebra on which every root takes its height.  The sum
`n` of the eigenspaces of `ad h₀` for negative heights is a subalgebra, the sum `b` of the others
is a complementary subalgebra, and the eigenspace of `0` is the Cartan subalgebra.  A linear form
on the Cartan subalgebra, extended by zero on the other eigenspaces, kills the brackets of `b`, so
the induced module on `U(n)` has a vector of that highest weight.

## Main result

* `LieAlgebra.IsKilling.vermaRadical_ne_top`: the sum of the proper submodules of every Verma
  module is proper.
-/

noncomputable section

open LieModule Module UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- Every linear form on the Cartan subalgebra is the weight of a non-zero vector, killed by the
positive root vectors, of some module of `U(g)`; so the sum of the proper submodules of every
Verma module is proper. -/
theorem vermaRadical_ne_top (l : Dual K H) : vermaRadical H b l ≠ ⊤ := by
  obtain ⟨h₀, h₀spec⟩ := exists_apply_root_eq_height H b
  let E : K → Submodule K L := Module.End.eigenspace (LieAlgebra.ad K L (h₀ : L))
  have hE : ∀ {c : K} {x : L}, x ∈ E c ↔ ⁅(h₀ : L), x⁆ = c • x := fun {c x} => by simp [E]
  have hmul : ∀ {a c : K} {x y : L}, x ∈ E a → y ∈ E c → ⁅x, y⁆ ∈ E (a + c) :=
    fun {a c x y} hx hy => hE.2 (by
      rw [leibniz_lie, hE.1 hx, hE.1 hy, smul_lie, lie_smul, ← add_smul])
  have hH : ∀ x ∈ H, x ∈ E 0 := fun x hx => hE.2 (by
    have h : ⁅h₀, (⟨x, hx⟩ : H)⁆ = 0 := LieModule.IsTrivial.trivial _ _
    simpa using congrArg Subtype.val h)
  have hroot : ∀ (α : H.root), ∀ x ∈ rootSpace H (α.1 : H → K), x ∈ E (b.height α : K) :=
    fun α x hx => hE.2 (by rw [← h₀spec α]; exact lie_eq_smul_of_mem_rootSpace hx h₀)
  have hind : iSupIndep E := Module.End.eigenspaces_iSupIndep _
  let N : Submodule K L := ⨆ k : ℕ, E (-((k + 1 : ℕ) : K))
  let B : Submodule K L := ⨆ k : ℕ, E (k : K)
  let O : Submodule K L := ⨆ (c : K) (_ : c ≠ 0), E c
  have hNN : ∀ x ∈ N, ∀ y ∈ N, ⁅x, y⁆ ∈ N := by
    intro x hx y hy
    refine Submodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ N) hx (fun i x hx => ?_)
      (by simp) fun p q hp hq => by rw [add_lie]; exact N.add_mem hp hq
    refine Submodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ N) hy (fun j y hy => ?_)
      (by simp) fun p q hp hq => by rw [lie_add]; exact N.add_mem hp hq
    refine Submodule.mem_iSup_of_mem (i + j + 1) ?_
    convert hmul hx hy using 2
    push_cast
    ring
  -- an element of `b` is the sum of one of the Cartan subalgebra and one of positive height
  have hBB : ∀ x ∈ B, ∀ y ∈ B, ⁅x, y⁆ ∈ B := by
    intro x hx y hy
    refine Submodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ B) hx (fun i x hx => ?_)
      (by simp) fun p q hp hq => by rw [add_lie]; exact B.add_mem hp hq
    refine Submodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ B) hy (fun j y hy => ?_)
      (by simp) fun p q hp hq => by rw [lie_add]; exact B.add_mem hp hq
    refine Submodule.mem_iSup_of_mem (i + j) ?_
    convert hmul hx hy using 2
    push_cast
    ring
  let R : Submodule K L := ⨆ α : H.root, (rootSpace H (α.1 : H → K)).toSubmodule
  have htop : ∀ x : L, x ∈ H.toSubmodule ⊔ R := by
    intro x
    have hle : (H.toLieSubmodule ⊔ ⨆ α : Weight K H L, ⨆ (_ : α.IsNonZero),
        rootSpace H (α : H → K) : LieSubmodule K H L).toSubmodule ≤ H.toSubmodule ⊔ R := by
      rw [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule]
      refine sup_le_sup le_rfl (iSup_le fun α => ?_)
      rw [LieSubmodule.iSup_toSubmodule]
      exact iSup_le fun hα =>
        le_iSup_of_le ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩⟩ le_rfl
    rw [cartan_sup_iSup_rootSpace_eq_top, LieSubmodule.top_toSubmodule] at hle
    exact hle Submodule.mem_top
  have hRO : R ≤ O := iSup_le fun α y hy => Submodule.mem_iSup_of_mem _
    (Submodule.mem_iSup_of_mem (Int.cast_ne_zero.2 (b.height_ne_zero α)) (hroot α y hy))
  have hdec : ∀ x : L, x ∈ H.toSubmodule ⊔ O := fun x => sup_le_sup le_rfl hRO (htop x)
  have hEO : Disjoint (E 0) O := hind 0
  have hE0 : E 0 ≤ H.toSubmodule := by
    intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (hdec x)
    have hq0 : q ∈ E 0 := by
      have h := (E 0).sub_mem hx (hH p hp)
      rwa [add_sub_cancel_left] at h
    rwa [Submodule.disjoint_def.1 hEO q hq0 hq, add_zero]
  have hcH : IsCompl H.toSubmodule O :=
    ⟨hEO.mono_left hH, codisjoint_iff.2 (eq_top_iff.2 fun x _ => hdec x)⟩
  have hcompl : IsCompl N B := by
    refine ⟨?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
    · refine (hind.disjoint_biSup_biSup (s := Set.range fun k : ℕ => -((k + 1 : ℕ) : K))
        (t := Set.range fun k : ℕ => (k : K)) ?_).mono
        (iSup_le fun k => le_iSup₂_of_le _ ⟨k, rfl⟩ le_rfl)
        (iSup_le fun k => le_iSup₂_of_le _ ⟨k, rfl⟩ le_rfl)
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      have : ((j + i + 1 : ℕ) : K) = 0 := by
        push_cast at hj ⊢
        linear_combination hj
      exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.1 this)
    · obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (htop x)
      have hle : R ≤ N ⊔ B := by
        refine iSup_le fun α y hy => ?_
        rcases lt_or_ge (b.height α) 0 with h | h
        · refine Submodule.mem_sup_left
            (Submodule.mem_iSup_of_mem ((-b.height α).toNat - 1) ?_)
          have : (((-b.height α).toNat - 1 + 1 : ℕ) : ℤ) = -b.height α := by omega
          have hc : -(((-b.height α).toNat - 1 + 1 : ℕ) : K) = (b.height α : K) := by
            rw [← Int.cast_natCast, this, Int.cast_neg, neg_neg]
          rw [hc]
          exact hroot α y hy
        · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (b.height α).toNat ?_)
          have hc : ((b.height α).toNat : K) = (b.height α : K) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
          rw [hc]
          exact hroot α y hy
      exact Submodule.add_mem _ (Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem 0 (by simpa using hH p hp))) (hle hq)
  let n : LieSubalgebra K L := { N with lie_mem' := fun {x y} hx hy => hNN x hx y hy }
  let χ : L →ₗ[K] K := (l - halfSumPos H b) ∘ₗ H.toSubmodule.projectionOnto O hcH
  have hχO : ∀ x ∈ O, χ x = 0 := fun x hx => by
    simp [χ, Submodule.projectionOnto_apply_of_mem_right hcH hx]
  have hχH : ∀ h : H, χ (h : L) = (l - halfSumPos H b) h := fun h => by
    have : H.toSubmodule.projectionOnto O hcH (h : L) = h :=
      Submodule.projectionOnto_apply_left hcH h
    simp [χ, this]
  have hχBB : ∀ x ∈ B, ∀ y ∈ B, χ ⁅x, y⁆ = 0 := by
    intro x hx y hy
    refine Submodule.iSup_induction _ (motive := fun x => χ ⁅x, y⁆ = 0) hx (fun i x hx => ?_)
      (by simp) fun p q hp hq => by rw [add_lie, map_add, hp, hq, add_zero]
    refine Submodule.iSup_induction _ (motive := fun y => χ ⁅x, y⁆ = 0) hy (fun j y hy => ?_)
      (by simp) fun p q hp hq => by rw [lie_add, map_add, hp, hq, add_zero]
    by_cases hij : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      rw [Nat.cast_zero] at hx hy
      have h : ⁅(⟨x, hE0 hx⟩ : H), (⟨y, hE0 hy⟩ : H)⁆ = 0 := LieModule.IsTrivial.trivial _ _
      have h' : ⁅x, y⁆ = 0 := by simpa using congrArg Subtype.val h
      rw [h', map_zero]
    · refine hχO _ (Submodule.mem_iSup_of_mem ((i : K) + j) (Submodule.mem_iSup_of_mem ?_
        (hmul hx hy)))
      exact_mod_cast hij
  obtain ⟨ρ, hρ⟩ := exists_lieHom_induced n B hcompl hBB χ hχBB
  let ρ' := lift K ρ
  let _ : Module (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K n) :=
    Module.compHom _ ρ'.toRingHom
  have hsmul : ∀ (u : UniversalEnvelopingAlgebra K L) (v : UniversalEnvelopingAlgebra K n),
      u • v = ρ' u v := fun _ _ => rfl
  have hone : (1 : UniversalEnvelopingAlgebra K n) ≠ 0 := fun h => by
    simpa using congrArg (lift K (0 : n →ₗ⁅K⁆ K)) h
  refine vermaRadical_ne_top_of_highestWeight H b hone (fun α hα x hx => ?_) fun h => ?_
  · have hpos : (0 : ℤ) < b.height α := hα
    have hxB : x ∈ B := by
      refine Submodule.mem_iSup_of_mem (b.height α).toNat ?_
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
      exact hroot α x hx
    have hxO : x ∈ O := Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem (Int.cast_ne_zero.2 hpos.ne') (hroot α x hx))
    rw [hsmul, lift_ι_apply, hρ x hxB, hχO x hxO, zero_smul]
  · have hhB : (h : L) ∈ B := Submodule.mem_iSup_of_mem 0 (by simpa using hH _ h.2)
    rw [hsmul, hsmul, lift_ι_apply, hρ _ hhB, hχH, AlgHom.commutes,
      Module.algebraMap_end_apply]

end LieAlgebra.IsKilling

end
