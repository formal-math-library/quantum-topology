import Canon.Lemmas.Lie.TrigonometricRMatrix.FixedEngel
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopFrame
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopTransport
import Mathlib.Algebra.Lie.CartanExists

/-!
# A Cartan subalgebra in degree zero

Let the degrees of a graded Cayley family be the eigenspaces of a periodic automorphism that lies
on an entire path of automorphisms from the identity. The frame of the family is then toral of
dimension at least the rank, so it is a Cartan subalgebra, and an automorphism carries it to any
given one.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.IsFramedBy`: a subalgebra in degree zero that preserves the
  eigenspaces of a family.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.exists_framed`: a framed family conjugate to a given
  one.
-/

noncomputable section

open Module Module.End LieModule

namespace LieAlgebra

/-- A toral subalgebra of dimension at least the rank is a Cartan subalgebra. -/
theorem isCartanSubalgebra_of_toral {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L] (h : LieSubalgebra ℂ L) [IsLieAbelian h]
    (hss : ∀ k ∈ h, ∀ (a : ℂ), ∀ y ∈ (ad ℂ L k).maxGenEigenspace a, ⁅k, y⁆ = a • y)
    (hd : rank ℂ L ≤ finrank ℂ h) : h.IsCartanSubalgebra := by
  let Z : LieSubalgebra ℂ L :=
    { carrier := {y | ∀ k ∈ h, ⁅k, y⁆ = 0}
      add_mem' := fun ha hb k hk ↦ by rw [lie_add, ha k hk, hb k hk, add_zero]
      zero_mem' := fun k _ ↦ lie_zero k
      smul_mem' := fun r a ha k hk ↦ by rw [lie_smul, ha k hk, smul_zero]
      lie_mem' := fun ha hb k hk ↦ by
        rw [leibniz_lie, ha k hk, hb k hk, zero_lie, lie_zero, add_zero] }
  have hab : ∀ a ∈ h, ∀ c ∈ h, ⁅a, c⁆ = 0 := fun a ha c hc ↦
    congrArg Subtype.val (trivial_lie_zero h h ⟨a, ha⟩ ⟨c, hc⟩)
  obtain ⟨z₀, hC⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ Z
  set C := LieSubalgebra.engel ℂ z₀
  have hhC : ∀ k ∈ h, ∃ z ∈ C, (z : L) = k := by
    intro k hk
    have hkZ : k ∈ Z := fun k' hk' ↦ hab k' hk' k hk
    refine ⟨⟨k, hkZ⟩, ?_, rfl⟩
    rw [← hC.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro z _
    have hz : ⁅(⟨k, hkZ⟩ : Z), z⁆ = 0 := Subtype.ext (z.2 k hk)
    rw [hz]
    exact C.zero_mem
  let C' : LieSubalgebra ℂ L := C.map Z.incl
  have hC' : C'.IsCartanSubalgebra := by
    have := hC.nilpotent
    refine { nilpotent := ?_, self_normalizing := ?_ }
    · let e : C ≃ₗ⁅ℂ⁆ C' :=
        C.equivMapOfInjective Z.incl Subtype.val_injective
      exact e.nilpotent_iff_equiv_nilpotent.mp inferInstance
    · refine le_antisymm (fun x hx ↦ ?_) C'.le_normalizer
      rw [LieSubalgebra.mem_normalizer_iff] at hx
      have hxZ : x ∈ Z := by
        intro k hk
        have h2 : ∀ k' ∈ h, ⁅k', ⁅k, x⁆⁆ = 0 := fun k' hk' ↦ by
          obtain ⟨z, hz, hzk⟩ := hhC k hk
          obtain ⟨w, hw, hwx⟩ := hx k ⟨z, hz, hzk⟩
          have := w.2 k' hk'
          rw [show (w : L) = ⁅x, k⁆ from hwx] at this
          rw [← lie_skew k x, lie_neg, this, neg_zero]
        have := hss k hk 0 x ((mem_maxGenEigenspace _ _ _).mpr ⟨2, by
          simpa [pow_two] using h2 k hk⟩)
        simpa using this
      refine ⟨⟨x, hxZ⟩, ?_, rfl⟩
      change _ ∈ C
      rw [← hC.self_normalizing, LieSubalgebra.mem_normalizer_iff]
      intro z hz
      obtain ⟨w, hw, hwx⟩ := hx z ⟨z, hz, rfl⟩
      rwa [show ⁅(⟨x, hxZ⟩ : Z), z⁆ = w from Subtype.ext hwx.symm]
  have hle : h.toSubmodule ≤ C'.toSubmodule := fun k hk ↦ by
    obtain ⟨z, hz, rfl⟩ := hhC k hk
    exact ⟨z, hz, rfl⟩
  have heq : h.toSubmodule = C'.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le hle ((finrank_cartan_eq_rank C').le.trans hd)
  rwa [show h = C' from LieSubalgebra.toSubmodule_injective heq]

namespace BelavinDrinfeld

/-- A subalgebra in degree zero that preserves the generalised eigenspaces of a family and of the
reversed one. -/
structure IsFramedBy {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (h : LieSubalgebra K L)
    (V : ℤ → Submodule K L) (F : ℤ → Module.End K L) : Prop where
  le_zero : h.toSubmodule ≤ V 0
  lie_upper : ∀ k ∈ h, ∀ n, ∀ x ∈ loopUpper V F n, ⁅k, x⁆ ∈ loopUpper V F n
  lie_one : ∀ k ∈ h, ∀ n, ∀ x ∈ loopOne V F n, ⁅k, x⁆ ∈ loopOne V F n
  lie_upper_dual : ∀ k ∈ h, ∀ n, ∀ x ∈ loopUpper (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n,
    ⁅k, x⁆ ∈ loopUpper (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n
  lie_one_dual : ∀ k ∈ h, ∀ n, ∀ x ∈ loopOne (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n,
    ⁅k, x⁆ ∈ loopOne (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) n

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  {N : ℕ} {V : ℤ → Submodule ℂ L} {F : ℤ → Module.End ℂ L}

/-- A family on the eigenspaces of a periodic automorphism on an entire path from the identity is
carried to one framed by a given Cartan subalgebra. -/
theorem IsLoopCayley.exists_framed (hF : IsLoopCayley (killingForm ℂ L) N V F)
    (A : ℂ → L ≃ₗ⁅ℂ⁆ L) (h0 : ∀ x, A 0 x = x)
    (hA : ∀ (x : L) (ξ : Dual ℂ L), Differentiable ℂ fun u ↦ ξ (A u x)) {m : ℕ} (hm : m ≠ 0)
    (hAm : (A 1 : L →ₗ[ℂ] L) ^ m = 1) (hfix : ∀ x, A 1 x = x ↔ x ∈ V 0)
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ φ : L ≃ₗ⁅ℂ⁆ L, IsFramedBy H (mapGrading φ V) (conjFamily φ F) := by
  classical
  obtain ⟨h, hab, hle, hss, hcen, hst⟩ := hF.exists_frame
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun χ : {χ : LieModule.Weight ℂ h L // ¬∀ q, χ q = 0} ↦
      (LieModule.Weight.toLinear ℂ h L χ.1).ker)
    (fun χ htop ↦ χ.2 fun q ↦ LinearMap.mem_ker.mp
      (htop.symm ▸ Submodule.mem_top : q ∈ (LieModule.Weight.toLinear ℂ h L χ.1).ker))
  have hengel : eigenspace (A 1 : L →ₗ[ℂ] L) 1 ⊓ (ad ℂ L x).maxGenEigenspace 0 ≤
      h.toSubmodule := by
    rintro y ⟨hy1, hy0⟩
    refine hcen y ((hfix y).mp (by simpa using mem_eigenspace_iff.mp hy1)) fun k hk ↦ ?_
    have hxy : ⁅(x : L), y⁆ = 0 := by simpa using hss x x.2 0 y hy0
    have hlin : ∀ z : L, z ∈ ⨆ χ : LieModule.Weight ℂ h L,
        (LieAlgebra.rootSpace h χ).toSubmodule := fun z ↦ by
      rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top']; trivial
    have heq : ∀ (χ : LieModule.Weight ℂ h L) (q : h), ∀ u ∈ LieAlgebra.rootSpace h χ,
        ⁅(q : L), u⁆ = χ q • u := fun χ q u hu ↦ by
      refine hss q q.2 _ u ((mem_maxGenEigenspace _ _ _).mpr ?_)
      obtain ⟨j, hj⟩ := (LieModule.mem_genWeightSpace _ _ _).mp hu q
      exact ⟨j, hj⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ y).mp (hlin y)
    have hx' : ∀ χ ∈ c.support, χ x • (c χ : L) = 0 := by
      refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        (LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace' ℂ h L))
        c.support (fun χ ↦ χ x • (c χ : L))
        (fun χ _ ↦ Submodule.smul_mem _ _ (c χ).2) ?_
      rw [← hxy, ← hc]
      simp only [DFinsupp.sum, lie_sum]
      exact Finset.sum_congr rfl fun χ _ ↦ (heq χ x _ (c χ).2).symm
    rw [← hc]
    simp only [DFinsupp.sum, lie_sum]
    refine Finset.sum_eq_zero fun χ hχ ↦ ?_
    rw [heq χ ⟨k, hk⟩ _ (c χ).2]
    rcases smul_eq_zero.mp (hx' χ hχ) with h1 | h1
    · have : ∀ q, χ q = 0 := by
        by_contra hne
        exact hx ⟨χ, hne⟩ (LinearMap.mem_ker.mpr h1)
      rw [this, zero_smul]
    · rw [h1, smul_zero]
  have hd : rank ℂ L ≤ finrank ℂ h :=
    (rank_le_finrank_fixed_engel A h0 hA hm hAm ((hfix x).mpr (hle x.2))).trans
      (Submodule.finrank_mono hengel)
  have := isCartanSubalgebra_of_toral h hss hd
  obtain ⟨φ, hφ⟩ := exists_lieEquiv_map_cartan_eq H h
  have hmem : ∀ k ∈ H, φ.symm k ∈ h := by
    intro k hk
    rw [← hφ] at hk
    obtain ⟨z, hz, rfl⟩ := hk
    simpa using hz
  refine ⟨φ, fun k hk ↦ mem_mapGrading.mpr (hle (hmem k hk)), fun k hk n y hy ↦ ?_,
    fun k hk n y hy ↦ ?_, fun k hk n y hy ↦ ?_, fun k hk n y hy ↦ ?_⟩
  · rw [mem_loopUpper_map, LieEquiv.map_lie] at *
    exact (hst _ (hmem k hk) n).1 _ hy
  · rw [mem_loopOne_map, LieEquiv.map_lie] at *
    exact (hst _ (hmem k hk) n).2.1 _ hy
  all_goals rw [show (fun n ↦ 1 - conjFamily φ F (-n)) = conjFamily φ (fun n ↦ 1 - F (-n)) from
    funext fun n ↦ LinearMap.ext fun z ↦ by simp [conjFamily_apply]] at *
  · change ⁅k, y⁆ ∈ loopUpper (mapGrading φ fun n ↦ V (-n)) _ n
    change y ∈ loopUpper (mapGrading φ fun n ↦ V (-n)) _ n at hy
    rw [mem_loopUpper_map, LieEquiv.map_lie] at *
    exact (hst _ (hmem k hk) n).2.2.1 _ hy
  · change ⁅k, y⁆ ∈ loopOne (mapGrading φ fun n ↦ V (-n)) _ n
    change y ∈ loopOne (mapGrading φ fun n ↦ V (-n)) _ n at hy
    rw [mem_loopOne_map, LieEquiv.map_lie] at *
    exact (hst _ (hmem k hk) n).2.2.2 _ hy

end BelavinDrinfeld

end LieAlgebra

end
