/-
Transversality of the Slodowy slice and of the image of the lowering operator.
-/
import Canon.Lemmas.LanglandsSpectral.LS.JacobsonMorozovTriple
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer.RepresentationBound
import Canon.Lemmas.SatakeTheory.Sl2EvenKernel
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Transversality along a Slodowy slice

For an `𝔰𝔩₂`-triple `(h, e, f)` in a finite-dimensional Lie algebra `L` and an element `v` of the
centraliser of `f`, every element of `L` is the sum of one centralised by `f` and one of the form
`⁅e + v, ⁅f, x⁆⁆`.  So the invariant form `(x, y) ↦ κ(e + v, ⁅x, y⁆)` is nondegenerate on the image
of `ad f`, which is what makes `G × (e + ker ad f)` a symplectic subvariety of `T*G`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_add_lie_lie`: the decomposition.
* `FurtherTheory.GinzburgKazhdan.lie_eq_zero_of_forall_killingForm`: the nondegeneracy.
-/

open Module Module.End LieModule LanglandsSpectral

namespace FurtherTheory.GinzburgKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {h e f : L}

/-- The bracket with the raising element of a triple is nilpotent. -/
theorem isNilpotent_ad_of_isSl2Triple (t : IsSl2Triple h e f) :
    IsNilpotent (LieAlgebra.ad K L e) := by
  refine SatakeTheory.isNilpotent_of_commutator_eq (k := K)
    (R := (2 : K)⁻¹ • LieAlgebra.ad K L h) ?_
  have h1 : LieAlgebra.ad K L h * LieAlgebra.ad K L e - LieAlgebra.ad K L e * LieAlgebra.ad K L h =
      (2 : K) • LieAlgebra.ad K L e := by
    rw [← map_smul, ← t.lie_h_e_smul K, LieHom.map_lie]
    rfl
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h1, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

/-- An eigenvector of `h` is the sum of one centralised by `f` and one in the image of
`ad e ∘ ad f`. -/
theorem exists_add_lie_lie_of_mem_eigenspace (t : IsSl2Triple h e f) {z : ℤ} {y : L}
    (hy : y ∈ (LieAlgebra.ad K L h).eigenspace (z : K)) :
    ∃ a x, ⁅f, a⁆ = 0 ∧ x ∈ (LieAlgebra.ad K L h).eigenspace (z : K) ∧ y = a + ⁅e, ⁅f, x⁆⁆ := by
  let W := (LieAlgebra.ad K L h).eigenspace (z : K)
  have hf : ∀ x ∈ W, ⁅f, x⁆ ∈ (LieAlgebra.ad K L h).eigenspace ((z : K) - 2) := fun x hx ↦
    SatakeTheory.Sl2.lie_f_mem_eigenspace t (by rwa [sub_add_cancel])
  have hmaps : ∀ x ∈ W, (LieAlgebra.ad K L e * LieAlgebra.ad K L f) x ∈ W := fun x hx ↦ by
    have := SatakeTheory.Sl2.lie_e_mem_eigenspace t (hf x hx)
    rwa [sub_add_cancel] at this
  -- the composite kills only what `f` kills
  have h1 : ∀ x ∈ W, ⁅e, ⁅f, x⁆⁆ = 0 → ⁅f, x⁆ = 0 := fun x hx h0 ↦ by
    by_contra hne
    have hw : ⁅h, ⁅f, x⁆⁆ = (((z - 2 : ℤ)) : K) • ⁅f, x⁆ := by
      push_cast
      exact mem_eigenspace_iff.1 (hf x hx)
    obtain ⟨a, ha⟩ := (⟨hne, hw, h0⟩ : t.HasPrimitiveVectorWith _ (((z - 2 : ℤ)) : K)).exists_nat
    have hx0 : x ≠ 0 := fun hx0 ↦ hne (by rw [hx0, lie_zero])
    refine SatakeTheory.Sl2.lie_e_lie_f_ne_zero (K := K) t hx0 (a := a) ?_ h0
    rw [← ha, Int.cast_sub, Int.cast_ofNat, sub_add_cancel]
    exact mem_eigenspace_iff.1 hx
  -- what it kills is not in its image
  have h2 : ∀ x ∈ W, ⁅f, ⁅e, ⁅f, x⁆⁆⁆ = 0 → ⁅e, ⁅f, x⁆⁆ = 0 := fun x hx h0 ↦ by
    by_contra hne
    have hw : ⁅-h, ⁅e, ⁅f, x⁆⁆⁆ = ((-z : ℤ) : K) • ⁅e, ⁅f, x⁆⁆ := by
      rw [neg_lie, show ⁅h, ⁅e, ⁅f, x⁆⁆⁆ = (z : K) • ⁅e, ⁅f, x⁆⁆ from
        mem_eigenspace_iff.1 (hmaps x hx)]
      push_cast
      rw [neg_smul]
    obtain ⟨a, ha⟩ :=
      (⟨hne, hw, h0⟩ : t.symm.HasPrimitiveVectorWith _ ((-z : ℤ) : K)).exists_nat
    have hx0 : ⁅f, x⁆ ≠ 0 := fun hx0 ↦ hne (by rw [hx0, lie_zero])
    refine SatakeTheory.Sl2.lie_e_lie_f_ne_zero (K := K) t.symm hx0 (a := a) ?_ h0
    rw [← ha, Int.cast_neg, show -(z : K) + 2 = -((z : K) - 2) by ring, neg_lie, neg_smul]
    exact congrArg Neg.neg (mem_eigenspace_iff.1 (hf x hx))
  let T : W →ₗ[K] W := (LieAlgebra.ad K L e * LieAlgebra.ad K L f).restrict hmaps
  have hT : ∀ x : W, (T x : L) = ⁅e, ⁅f, (x : L)⁆⁆ := fun x ↦ rfl
  have hmaps' : ∀ x ∈ LinearMap.range T, T x ∈ LinearMap.range T := fun x _ ↦ ⟨x, rfl⟩
  have hinj : Function.Injective (T.restrict hmaps') := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨_, x, rfl⟩ h0
    have h0' : ⁅e, ⁅f, ⁅e, ⁅f, (x : L)⁆⁆⁆⁆ = 0 :=
      congrArg (fun u ↦ ((u : LinearMap.range T) : W).1) h0
    exact Subtype.ext (Subtype.ext (h2 x x.2 (h1 _ (T x).2 h0')))
  obtain ⟨⟨_, x, rfl⟩, hx⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨T ⟨y, hy⟩, ⟨_, rfl⟩⟩
  have hx' : ⁅e, ⁅f, ⁅e, ⁅f, (x : L)⁆⁆⁆⁆ = ⁅e, ⁅f, y⁆⁆ :=
    congrArg (fun u ↦ ((u : LinearMap.range T) : W).1) hx
  refine ⟨y - ⁅e, ⁅f, (x : L)⁆⁆, x, h1 _ (sub_mem hy (T x).2) ?_, x.2, (sub_add_cancel _ _).symm⟩
  rw [lie_sub, lie_sub, hx', sub_self]

variable (K) in
include K in
/-- **Transversality**: every element is the sum of one centralised by `f` and one of the form
`⁅e + v, ⁅f, x⁆⁆`, for `v` centralised by `f`. -/
theorem exists_add_lie_lie (t : IsSl2Triple h e f) {v : L} (hv : ⁅f, v⁆ = 0) (y : L) :
    ∃ a x, ⁅f, a⁆ = 0 ∧ y = a + ⁅e + v, ⁅f, x⁆⁆ := by
  have hneg : ⁅f, e⁆ = -h := by rw [← lie_skew, t.lie_e_f]
  have hf : ⁅⁅f, e⁆, f⁆ = (2 : K) • f := by rw [hneg, neg_lie, t.lie_lie_smul_f K, neg_neg]
  have he : ⁅⁅f, e⁆, e⁆ = -((2 : K) • e) := by rw [hneg, neg_lie, t.lie_h_e_smul K]
  have hnil : IsNilpotent (LieAlgebra.ad K L f) := isNilpotent_ad_of_isSl2Triple t.symm
  let M : Submodule K L := LinearMap.ker (LieAlgebra.ad K L f) ⊔
    LinearMap.range (LieAlgebra.ad K L (e + v) * LieAlgebra.ad K L f)
  have hM : ∀ y ∈ M, ∃ a x, ⁅f, a⁆ = 0 ∧ y = a + ⁅e + v, ⁅f, x⁆⁆ := fun y hy ↦ by
    obtain ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨a, x, ha, rfl⟩
  have hvw : v ∈ weightAtLeast K ⁅f, e⁆ 0 := centralizer_le_weightAtLeast hf hnil hv
  obtain ⟨n, hn⟩ := id hnil
  -- the parts of large weight are zero
  have hbot : weightAtLeast K ⁅f, e⁆ n = ⊥ := by
    refine eq_bot_iff.2 (iSup₂_le fun z hz ↦ ?_)
    by_contra hne
    obtain ⟨w, hw, -, hwn⟩ := exists_int_of_maxGenEigenspace_ne_bot hf hn
      fun h0 ↦ hne h0.le
    have : z = w := by exact_mod_cast hw
    omega
  have key : ∀ j : ℕ, weightAtLeast K ⁅f, e⁆ ((n : ℤ) - j) ≤ M := by
    intro j
    induction j with
    | zero => rw [Nat.cast_zero, sub_zero, hbot]; exact bot_le
    | succ j ih =>
      refine iSup₂_le fun z hz y hy ↦ ?_
      rw [(isSemisimple_ad_lie hf he
        hnil).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at hy
      have hy' : y ∈ (LieAlgebra.ad K L h).eigenspace ((-z : ℤ) : K) := by
        rw [mem_eigenspace_iff, LieAlgebra.ad_apply] at hy ⊢
        rw [hneg, neg_lie, neg_eq_iff_eq_neg] at hy
        rw [hy, Int.cast_neg, neg_smul]
      obtain ⟨a, x, ha, hx, rfl⟩ := exists_add_lie_lie_of_mem_eigenspace t hy'
      have hx' : x ∈ weightAtLeast K ⁅f, e⁆ z := by
        refine maxGenEigenspace_le_weightAtLeast _ le_rfl (eigenspace_le_maxGenEigenspace ?_)
        rw [mem_eigenspace_iff, LieAlgebra.ad_apply] at hx ⊢
        rw [hneg, neg_lie, hx, Int.cast_neg, neg_smul, neg_neg]
      have hfx : ⁅v, ⁅f, x⁆⁆ ∈ weightAtLeast K ⁅f, e⁆ ((n : ℤ) - j) := by
        refine weightAtLeast_anti _ (by push_cast at hz; omega) (lie_mem_weightAtLeast _ hvw
          (lie_mem_weightAtLeast _ (i := 2) ?_ hx'))
        refine maxGenEigenspace_le_weightAtLeast _ le_rfl (eigenspace_le_maxGenEigenspace ?_)
        rw [mem_eigenspace_iff, LieAlgebra.ad_apply, hf]
        norm_num
      rw [show a + ⁅e, ⁅f, x⁆⁆ = (a + ⁅e + v, ⁅f, x⁆⁆) - ⁅v, ⁅f, x⁆⁆ by rw [add_lie]; abel]
      exact sub_mem (Submodule.add_mem_sup ha ⟨x, rfl⟩) (ih hfx)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ a : K, (LieAlgebra.ad K L ⁅f, e⁆).maxGenEigenspace a ≤
      weightAtLeast K ⁅f, e⁆ ((n : ℤ) - j) := by
    refine ⟨3 * n, fun a ↦ ?_⟩
    by_cases ha : (LieAlgebra.ad K L ⁅f, e⁆).maxGenEigenspace a = ⊥
    · rw [ha]; exact bot_le
    · obtain ⟨z, rfl, hz, -⟩ := exists_int_of_maxGenEigenspace_ne_bot hf hn ha
      exact maxGenEigenspace_le_weightAtLeast _ (by push_cast; omega)
  refine hM y (key j ?_)
  have hy : y ∈ ⨆ μ : K, (LieAlgebra.ad K L ⁅f, e⁆).eigenspace μ :=
    iSup_eigenspace_ad_eq_top hf he t.f_ne_zero hnil ▸ Submodule.mem_top
  exact (iSup_le fun μ ↦ eigenspace_le_maxGenEigenspace.trans (hj μ)) hy

/-- The form `(x, y) ↦ κ(e + v, ⁅x, y⁆)` is nondegenerate on the image of `ad f`, for `v`
centralised by `f`. -/
theorem lie_eq_zero_of_forall_killingForm [LieAlgebra.IsKilling K L] (t : IsSl2Triple h e f) {v : L}
    (hv : ⁅f, v⁆ = 0) {u : L} (hu : ∀ w, killingForm K L (e + v) ⁅⁅f, u⁆, ⁅f, w⁆⁆ = 0) :
    ⁅f, u⁆ = 0 := by
  refine (LieAlgebra.IsKilling.killingForm_nondegenerate K L).2 _ fun y ↦ ?_
  obtain ⟨a, x, ha, rfl⟩ := exists_add_lie_lie K t hv y
  rw [map_add, LinearMap.add_apply]
  have h1 : killingForm K L a ⁅f, u⁆ = 0 := by
    rw [← LieModule.traceForm_apply_lie_apply, ← lie_skew, ha, neg_zero, map_zero,
      LinearMap.zero_apply]
  have h2 : killingForm K L ⁅e + v, ⁅f, x⁆⁆ ⁅f, u⁆ = 0 := by
    rw [LieModule.traceForm_apply_lie_apply, ← lie_skew, map_neg, hu, neg_zero]
  rw [h1, h2, add_zero]

end FurtherTheory.GinzburgKazhdan
