/-
Positive frames from centred families.
-/
import Canon.Lemmas.GradedModule.PrimitiveResidue
import Canon.Lemmas.KLR.Positivity.Frame
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Family

/-!
# Positive frames from centred families

A centred family of non-zero idempotents that is complete gives a positive frame once the
endomorphisms of centre degree are scalars, and they are when the graded simple modules are split:
the corner of a member in degree `0` is then made of scalars up to nilpotents, and its non-zero
elements are invertible.  The family may live in any algebra to which the graded algebra maps
bijectively degree by degree.

* `QuantumGroup.PositivityRoute.IsCentredFamily.exists_eq_smul`
* `QuantumGroup.PositivityRoute.IsCentredFamily.hasPositiveFrame`
-/

open GradedModuleCatB

namespace QuantumGroup.PositivityRoute

variable {K R A ι : Type*} [Field K] [Ring R] [Algebra K R] [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜] {e : ι → A} {z : ι → ℤ}

/-- In a split algebra the endomorphisms of degree `0` of a member are its multiples. -/
theorem IsCentredFamily.exists_eq_smul (h : IsCentredFamily 𝒜 e z) (hsplit : IsSplit K 𝒜)
    (hfin : ∀ n, Module.Finite K (𝒜 n)) {i : ι} (hne : e i ≠ 0) {a : A} (ha : a ∈ 𝒜 0) :
    ∃ c : K, e i * a * e i = c • e i := by
  obtain ⟨N, m, hN, hres⟩ := exists_nilpotent_residue hsplit hfin (h.mem_zero i) (h.idem i).eq hne
    fun g hg hgg hfg hgf => or_iff_not_imp_left.2
      (h.eq_of_isIdempotentElem hg (by rw [hfg, hgf]) hgg)
  obtain ⟨c, hc⟩ := hres a ha
  refine ⟨c, sub_eq_zero.1 ?_⟩
  set d := e i * a * e i - c • e i with hd
  by_contra hd0
  have hdm : d ∈ 𝒜 (z i - z i) := by
    rw [sub_self]
    exact sub_mem (mem_sandwich (h.mem_zero i) (h.mem_zero i) ha)
      (Submodule.smul_mem _ c (h.mem_zero i))
  have hfix : e i * d * e i = d := by
    simp only [hd, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, (h.idem i).eq]
    rw [mul_assoc _ (e i) (e i), (h.idem i).eq]
  obtain ⟨y, -, -, hdy, hyd⟩ := h.exists_inverse i i d hdm hfix hd0
  refine hne ?_
  have hzero : d ^ (m + 1) = 0 := by
    have : d ^ m ∈ N ^ m := Submodule.pow_mem_pow _ hc m
    rw [hN, Submodule.mem_bot] at this
    rw [pow_succ, this, zero_mul]
  calc e i = (d * y) ^ (m + 1) := by
        rw [hdy, (h.idem i).pow_succ_eq m]
    _ = 0 := by
        have hcomm : Commute d y := hdy.trans hyd.symm
        rw [hcomm.mul_pow, hzero, zero_mul]

/-- A complete centred family of non-zero idempotents in an algebra to which a split graded
algebra maps bijectively degree by degree gives a positive frame. -/
theorem IsCentredFamily.hasPositiveFrame [Fintype ι] {ℬ : ℤ → Submodule K R} {g : ι → R}
    (h : IsCentredFamily ℬ g z) (hg : CompleteOrthogonalIdempotents g) (hne : ∀ i, g i ≠ 0)
    (φ : A →ₐ[K] R) (hsurj : ∀ n, (𝒜 n).map φ.toLinearMap = ℬ n)
    (hinj : ∀ n, ∀ a ∈ 𝒜 n, φ a = 0 → a = 0) (hsplit : IsSplit K 𝒜)
    (hfin : ∀ n, Module.Finite K (𝒜 n)) : Submodule.HasPositiveFrame 𝒜 := by
  classical
  have himg : ∀ {n} {a}, a ∈ 𝒜 n → φ a ∈ ℬ n := fun {n a} ha =>
    hsurj n ▸ Submodule.mem_map_of_mem (f := φ.toLinearMap) ha
  have hpre : ∀ n, ∀ b ∈ ℬ n, ∃ a ∈ 𝒜 n, φ a = b := fun n b hb => by
    rw [← hsurj n] at hb
    exact Submodule.mem_map.1 hb
  have heq : ∀ {n} {a b}, a ∈ 𝒜 n → b ∈ 𝒜 n → φ a = φ b → a = b := fun {n a b} ha hb hab =>
    sub_eq_zero.1 (hinj n _ (sub_mem ha hb) (by rw [map_sub, hab, sub_self]))
  choose e he hφ using fun i => hpre 0 (g i) (h.mem_zero i)
  have hmul : ∀ {a b}, a ∈ 𝒜 0 → b ∈ 𝒜 0 → a * b ∈ 𝒜 0 := fun {a b} ha hb => by
    simpa using SetLike.mul_mem_graded ha hb
  have hidem : ∀ i, IsIdempotentElem (e i) := fun i =>
    heq (hmul (he i) (he i)) (he i) (by rw [map_mul, hφ, (h.idem i).eq])
  have hc : CompleteOrthogonalIdempotents e :=
    ⟨⟨hidem, fun i j hij => hinj 0 _ (hmul (he i) (he j)) (by
        rw [map_mul, hφ, hφ, hg.ortho hij])⟩,
      heq (Submodule.sum_mem _ fun i _ => he i) SetLike.GradedOne.one_mem (by
        rw [map_sum, map_one, ← hg.complete]
        exact Finset.sum_congr rfl fun i _ => hφ i)⟩
  have hcf : IsCentredFamily 𝒜 e z := by
    refine ⟨he, hidem, fun i j δ hδ x hx => hinj δ _ (mem_sandwich (he i) (he j) hx) ?_,
      fun i j x hx hfix hx0 => ?_⟩
    · rw [map_mul, map_mul, hφ, hφ, h.eq_zero i j δ hδ _ (himg hx)]
    · obtain ⟨y, hy, hyfix, hxy, hyx⟩ := h.exists_inverse i j (φ x) (himg hx)
        (by rw [← hφ i, ← hφ j, ← map_mul, ← map_mul, hfix])
        fun h0 => hx0 (hinj _ x hx h0)
      obtain ⟨y', hy', rfl⟩ := hpre _ y hy
      refine ⟨y', hy', heq (mem_sandwich (he j) (he i) hy') hy'
          (by rw [map_mul, map_mul, hφ, hφ, hyfix]), heq ?_ (he i) (by rw [map_mul, hxy, hφ]),
        heq ?_ (he j) (by rw [map_mul, hyx, hφ])⟩
      · simpa using SetLike.mul_mem_graded hx hy'
      · simpa using SetLike.mul_mem_graded hy' hx
  have hne' : ∀ i, e i ≠ 0 := fun i h0 => hne i (by rw [← hφ i, h0, map_zero])
  let σ := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, e ∘ σ, z ∘ σ, (CompleteOrthogonalIdempotents.equiv σ).2 hc, fun i => he _,
    fun i a ha => hcf.exists_eq_smul hsplit hfin (hne' _) ha, fun i j n a ha hne0 => ?_⟩
  simp only [Function.comp_apply] at hne0 ⊢
  have hn : z (σ i) - z (σ j) ≤ n := not_lt.1 fun hlt => hne0 (hcf.eq_zero _ _ n hlt a ha)
  refine ⟨by omega, fun hn0 => ?_⟩
  have hfix : e (σ i) * (e (σ i) * a * e (σ j)) * e (σ j) = e (σ i) * a * e (σ j) := by
    simp only [← mul_assoc, (hidem (σ i)).eq]
    rw [mul_assoc _ (e (σ j)) (e (σ j)), (hidem (σ j)).eq]
  have hn1 : n = z (σ i) - z (σ j) := by omega
  obtain ⟨y, hy, hyfix, hxy, hyx⟩ := hcf.exists_inverse _ _ _
    (hn1 ▸ mem_sandwich (he _) (he _) ha) hfix hne0
  refine ⟨y, ?_, by rw [hyfix, hxy], by rw [hyfix, hyx]⟩
  have hn2 : -n = z (σ j) - z (σ i) := by omega
  exact hn2 ▸ hy

end QuantumGroup.PositivityRoute
