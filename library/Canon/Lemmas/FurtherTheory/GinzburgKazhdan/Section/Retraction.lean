/-
The slice of an even `sl₂`-triple meets every orbit of the lower unipotent group once.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Elimination
import Canon.Lemmas.SatakeTheory.Sl2EvenKernel

/-!
# The retraction to the slice

Let `(h, e, f)` be an `sl₂`-triple in a Lie algebra on which `h` has even eigenvalues, and grade
the Lie algebra by `h / 2`.  Exponentials of elements of negative degree carry each `e + v`, with
`v` of degree at most zero, to exactly one element `e + s` with `⁅f, s⁆ = 0`, and `s` is a
polynomial in `v`.

## Main results

* `FurtherTheory.KostantSection.exists_retraction`: existence, with polynomial dependence.
* `FurtherTheory.KostantSection.eq_of_isShiftUnipotent_slice`: uniqueness.
-/

noncomputable section

open HopfAlgebra Module

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  {h e f : L}

/-- The element that grades by half the eigenvalues of `h`. -/
abbrev halfNeutral (k : Type*) [Field k] [LieAlgebra k L] (h : L) : L := (2 : k)⁻¹ • h

/-- The homogeneous elements for the grading by `h / 2`. -/
theorem mem_weightPiece_halfNeutral {n : ℤ} {x : L} :
    x ∈ weightPiece (k := k) (halfNeutral k h) n ↔ ⁅h, x⁆ = (2 * n : k) • x := by
  rw [mem_weightPiece, smul_lie, inv_smul_eq_iff₀ two_ne_zero, smul_smul]

/-- The opposite grading. -/
theorem weightPiece_halfNeutral_neg (n : ℤ) : weightPiece (k := k) (halfNeutral k (-h)) n =
    weightPiece (halfNeutral k h) (-n) := by
  ext x
  rw [mem_weightPiece_halfNeutral, mem_weightPiece_halfNeutral, neg_lie, neg_eq_iff_eq_neg,
    ← neg_smul, Int.cast_neg, mul_neg]

/-- The homogeneous elements for the opposite grading span when those for the grading do. -/
theorem iSup_weightPiece_halfNeutral_neg
    (htop : ⨆ n, weightPiece (k := k) (halfNeutral k h) n = ⊤) :
    ⨆ n, weightPiece (k := k) (halfNeutral k (-h)) n = ⊤ := by
  rw [← htop]
  simp only [weightPiece_halfNeutral_neg]
  exact (Equiv.neg ℤ).iSup_comp (g := fun n ↦ weightPiece (k := k) (halfNeutral k h) n)

/-- The raising element has degree one. -/
theorem e_mem_weightPiece (t : IsSl2Triple h e f) :
    e ∈ weightPiece (k := k) (halfNeutral k h) 1 := by
  rw [mem_weightPiece_halfNeutral, t.lie_h_e_smul k]
  simp

/-- The lowering element has degree minus one. -/
theorem f_mem_weightPiece (t : IsSl2Triple h e f) :
    f ∈ weightPiece (k := k) (halfNeutral k h) (-1) := by
  rw [mem_weightPiece_halfNeutral, t.lie_lie_smul_f k]
  simp

variable [FiniteDimensional k L]

/-- A homogeneous element of negative degree killed by `f ∘ e` is zero. -/
theorem eq_zero_of_lie_f_lie_e (t : IsSl2Triple h e f) {n : ℤ} (hn : n < 0) {z : L}
    (hz : z ∈ weightPiece (k := k) (halfNeutral k h) n) (h0 : ⁅f, ⁅e, z⁆⁆ = 0) : z = 0 := by
  by_contra hz0
  refine SatakeTheory.Sl2.lie_e_lie_f_ne_zero (K := k) t.symm hz0 (a := (-2 * n - 2).toNat) ?_ h0
  rw [mem_weightPiece_halfNeutral] at hz
  have h1 : (((-2 * n - 2).toNat : ℕ) : k) = -2 * n - 2 := by
    have h2 : (((-2 * n - 2).toNat : ℕ) : ℤ) = -2 * n - 2 := Int.toNat_of_nonneg (by omega)
    have h3 := congrArg (Int.cast : ℤ → k) h2
    push_cast at h3
    exact h3
  rw [neg_lie, hz, h1, ← neg_smul]
  congr 1
  ring

omit [FiniteDimensional k L] in
/-- The homogeneous elements are eigenvectors of `-h`. -/
theorem weightPiece_halfNeutral_eq_eigenspace (n : ℤ) : weightPiece (k := k) (halfNeutral k h) n =
    (LieModule.toEnd k L L (-h)).eigenspace ((2 * (-n) : ℤ) : k) := by
  ext x
  rw [mem_weightPiece_halfNeutral, Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply,
    neg_lie, neg_eq_iff_eq_neg, ← neg_smul]
  push_cast
  rw [mul_neg, neg_neg]

variable (htop : ⨆ n, weightPiece (k := k) (halfNeutral k h) n = ⊤)

include htop in
omit [FiniteDimensional k L] in
/-- The even eigenspaces of `-h` span. -/
theorem iSup_eigenspace_neg_eq_top :
    ⨆ m : ℤ, (LieModule.toEnd k L L (-h)).eigenspace ((2 * m : ℤ) : k) = ⊤ := by
  rw [← htop]
  refine le_antisymm (iSup_le fun m ↦ ?_) (iSup_le fun n ↦ ?_)
  · have h2 := (weightPiece_halfNeutral_eq_eigenspace (k := k) (h := h) (-m)).ge
    rw [neg_neg] at h2
    exact h2.trans (le_iSup (fun n ↦ weightPiece (k := k) (halfNeutral k h) n) (-m))
  · rw [weightPiece_halfNeutral_eq_eigenspace]
    exact le_iSup (fun m : ℤ ↦ (LieModule.toEnd k L L (-h)).eigenspace ((2 * m : ℤ) : k)) (-n)

include htop in
/-- The elements killed by `f` have degree at most zero. -/
theorem ker_ad_f_le (t : IsSl2Triple h e f) :
    LinearMap.ker (LieAlgebra.ad k L f) ≤ lowerPart (k := k) (halfNeutral k h) 0 := by
  refine (SatakeTheory.Sl2.ker_toEnd_e_le (K := k) (M := L) t.symm
    (iSup_eigenspace_neg_eq_top htop)).trans (iSup_le fun m ↦ ?_)
  have h2 := (weightPiece_halfNeutral_eq_eigenspace (k := k) (h := h) (-m)).ge
  rw [neg_neg] at h2
  refine le_trans (le_of_eq ?_) (h2.trans (weightPiece_le_lowerPart _ (by omega)))
  push_cast
  rfl

include htop in
/-- The dimension of the elements killed by `f` is that of the elements of degree zero. -/
theorem finrank_ker_ad_f_eq (t : IsSl2Triple h e f) :
    Module.finrank k (LinearMap.ker (LieAlgebra.ad k L f)) =
      Module.finrank k (weightPiece (k := k) (halfNeutral k h) 0) := by
  rw [weightPiece_halfNeutral_eq_eigenspace]
  refine (SatakeTheory.Sl2.finrank_ker_toEnd_e (K := k) (M := L) t.symm
    (iSup_eigenspace_neg_eq_top htop)).trans ?_
  rw [neg_zero, mul_zero, Int.cast_zero]

omit [FiniteDimensional k L] in
/-- The elements killed by `f` have components killed by `f`. -/
theorem component_mem_ker_ad_f (t : IsSl2Triple h e f) (n : ℤ) {x : L}
    (hx : x ∈ LinearMap.ker (LieAlgebra.ad k L f)) :
    component (halfNeutral k h) htop n x ∈ LinearMap.ker (LieAlgebra.ad k L f) := by
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply] at hx ⊢
  rw [← component_lie _ htop (f_mem_weightPiece t), hx, map_zero]

include htop in
/-- The bracket with `e` has a graded partial inverse on the elements of degree at most zero, up
to the elements killed by `f`. -/
theorem exists_partial_inverse (t : IsSl2Triple h e f) : ∃ Y : L →ₗ[k] L,
    ∀ n < 1, ∀ w ∈ weightPiece (k := k) (halfNeutral k h) n,
      Y w ∈ weightPiece (k := k) (halfNeutral k h) (n - 1) ∧
        w - ⁅e, Y w⁆ ∈ LinearMap.ker (LieAlgebra.ad k L f) := by
  have hP : ∀ n, ∀ x ∈ weightPiece (k := k) (halfNeutral k h) n,
      (LieAlgebra.ad k L f ∘ₗ LieAlgebra.ad k L e) x ∈
        weightPiece (k := k) (halfNeutral k h) n := by
    intro n x hx
    have h1 := lie_mem_weightPiece _ (f_mem_weightPiece t)
      (lie_mem_weightPiece _ (e_mem_weightPiece t) hx)
    rwa [show -1 + (1 + n) = n by ring] at h1
  obtain ⟨Q, hQ⟩ := exists_graded_inverse _ htop hP
    fun n hn x hx h0 ↦ eq_zero_of_lie_f_lie_e t hn hx h0
  refine ⟨Q ∘ₗ LieAlgebra.ad k L f, fun n hn w hw ↦ ?_⟩
  have hfw := lie_mem_weightPiece _ (f_mem_weightPiece t) hw
  rw [show -1 + n = n - 1 by ring] at hfw
  obtain ⟨h1, h2⟩ := hQ (n - 1) (by omega) _ hfw
  refine ⟨h1, ?_⟩
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply, lie_sub, sub_eq_zero]
  exact h2.symm

variable {Γ : Type*} [Group Γ] {ρ : Representation k Γ L}

include htop in
/-- **The retraction to the slice.** Exponentials of elements of negative degree carry `e + v`,
with `v` of degree at most zero, to `e + σ v` with `⁅f, σ v⁆ = 0`, and `σ` is polynomial. -/
theorem exists_retraction (t : IsSl2Triple h e f) (hexp : LieAlgebra.HasExponentials ρ) :
    ∃ σ : L → L, IsPolynomialMap k σ ∧ ∀ v ∈ lowerPart (k := k) (halfNeutral k h) 0,
      ⁅f, σ v⁆ = 0 ∧
        ∃ g, IsShiftUnipotent (halfNeutral k h) (Set.Iic (-1)) (ρ g) ∧ ρ g (e + v) = e + σ v := by
  obtain ⟨Y, hY⟩ := exists_partial_inverse htop t
  obtain ⟨σ, hσ, h1⟩ := exists_elimination _ htop hexp (e_mem_weightPiece t) Y hY
  exact ⟨σ, hσ, fun v hv ↦ ⟨(h1 v (by simpa using hv)).1, (h1 v (by simpa using hv)).2.2⟩⟩

include htop in
/-- **Uniqueness.** Two elements of the slice in one orbit of the lower unipotent automorphisms
are equal. -/
theorem eq_of_isShiftUnipotent_slice [LieAlgebra.IsKilling k L] (t : IsSl2Triple h e f)
    {u : L →ₗ[k] L} (hu : IsShiftUnipotent (halfNeutral k h) (Set.Iic (-1)) u)
    (hlie : ∀ x y, u ⁅x, y⁆ = ⁅u x, u y⁆) {s s' : L} (hs : ⁅f, s⁆ = 0) (hs' : ⁅f, s'⁆ = 0)
    (hus : u (e + s) = e + s') : s = s' := by
  have h1 := eq_self_of_isShiftUnipotent _ htop hu hlie
    (C := LinearMap.ker (LieAlgebra.ad k L f))
    (fun n x hx ↦ component_mem_ker_ad_f htop t n hx) (e_mem_weightPiece t)
    (fun j hj z hz h0 ↦ eq_zero_of_lie_f_lie_e t (by omega) hz (by
      rw [← lie_skew e z, lie_neg, neg_eq_zero]; exact h0))
    (ker_ad_f_le htop t hs) (by
      rw [hus, add_sub_add_left_eq_sub, LinearMap.mem_ker, LieAlgebra.ad_apply, lie_sub, hs, hs',
        sub_zero]) (e + s)
  exact add_left_cancel (h1.symm.trans hus)

end FurtherTheory.KostantSection
