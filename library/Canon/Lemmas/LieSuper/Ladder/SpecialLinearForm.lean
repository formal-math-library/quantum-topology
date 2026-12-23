import Canon.Lemmas.LieSuper.Ladder.GlModel
import Canon.Lemmas.LieSuper.Ladder.Schur
import Canon.Lemmas.LieSuper.SupertraceForm

/-!
# The supertrace form on a simple quotient of the matrices of supertrace zero

Let `S` be the Lie superalgebra of the matrices of supertrace zero on a super vector space with
degrees `p`, and let `φ : S → g` be a surjective linear map onto a simple Lie superalgebra `g`
over an algebraically closed field, metrized by a form `B`, which preserves the degree and the
bracket. If the kernel of `φ` is orthogonal to `S` for the supertrace form `str (x y)`, this
form is the pull-back of a multiple of `B`: it descends to an even invariant form on `g`, and
every such form is a multiple of `B` by Schur's lemma. This covers `sl(m|n)` for `m ≠ n`, where
`φ` is injective, and `psl(n|n)`, where the kernel of `φ` consists of the scalar matrices.

## Main results

* `Matrix.supertrace_mul_comm_of_mem`: `str (Y X) = (-1)^j str (X Y)` for a matrix `Y` of
  degree `j` and any matrix `X`.
* `LieSuperalgebraB.exists_mem_parityPart_map_eq`: a homogeneous element of `g` is the image of
  a homogeneous matrix of supertrace zero.
* `LieSuperalgebraB.exists_supertrace_mul_eq_mul_form`: the supertrace form is the pull-back
  of a multiple of `B`.
-/

noncomputable section

open LieSuper Matrix LieSuper.GlTensor

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (ε : ι → ZMod 2)

/-- The supertrace of a product with a homogeneous factor: `sTr (Y X) = (-1)^j sTr (X Y)` for
a matrix `Y` of degree `j` and any matrix `X`. -/
theorem supertrace_mul_comm_of_mem {j : ZMod 2} {Y : Matrix ι ι R} (hY : Y ∈ parityPart ε j)
    (X : Matrix ι ι R) :
    supertrace ε (Y * X) = (-1 : R) ^ j.val * supertrace ε (X * Y) := by
  have h0 := LieSuperalgebraB.parityComponent_mem ε (R := R) 0 X
  have h1 := LieSuperalgebraB.parityComponent_mem ε (R := R) 1 X
  have hX := LieSuperalgebraB.parityComponent_zero_add_one ε X
  have e : supertrace ε (Y * X) =
      supertrace ε (Y * LieSuperalgebraB.parityComponent ε 0 X) +
        supertrace ε (Y * LieSuperalgebraB.parityComponent ε 1 X) := by
    rw [← map_add, ← mul_add, hX]
  have e' : supertrace ε (X * Y) =
      supertrace ε (LieSuperalgebraB.parityComponent ε 0 X * Y) +
        supertrace ε (LieSuperalgebraB.parityComponent ε 1 X * Y) := by
    rw [← map_add, ← add_mul, hX]
  rw [e, e', supertrace_mul_comm ε hY h0, supertrace_mul_comm ε hY h1]
  rcases ZMod.two_eq_zero_or_one j with rfl | rfl
  · have hz : supertrace ε (LieSuperalgebraB.parityComponent ε 1 X * Y) = 0 :=
      LieSuperalgebraB.supertrace_of_mem_parityPart_one ε
        (by simpa using mul_mem_parityPart ε 1 0 _ _ h1 hY)
    simp [hz]
  · have hz : supertrace ε (LieSuperalgebraB.parityComponent ε 0 X * Y) = 0 :=
      LieSuperalgebraB.supertrace_of_mem_parityPart_one ε
        (by simpa using mul_mem_parityPart ε 0 1 _ _ h0 hY)
    simp [hz, ZMod.val_one]

end Matrix

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {I : Type*} [Fintype I] [DecidableEq I] {p : I → ZMod 2}
  {φ : kerStr K p →ₗ[K] L}

omit [DecidableEq I] in
/-- A matrix of supertrace zero is the sum of an even and an odd matrix of supertrace zero. -/
theorem exists_add_eq_of_kerStr (x : kerStr K p) :
    ∃ x₀ x₁ : kerStr K p, (x₀ : Matrix I I K) ∈ parityPart p 0 ∧
      (x₁ : Matrix I I K) ∈ parityPart p 1 ∧ x₀ + x₁ = x := by
  refine ⟨x - oddS p x, oddS p x, ?_, parityComponent_mem p 1 _, sub_add_cancel _ _⟩
  have h : ((x - oddS p x : kerStr K p) : Matrix I I K) = parityComponent p 0 x := by
    rw [Submodule.coe_sub, sub_eq_iff_eq_add]
    exact (parityComponent_zero_add_one p (x : Matrix I I K)).symm
  rw [h]
  exact parityComponent_mem p 0 _

omit [DecidableEq I] in
/-- If the kernel of `φ` is orthogonal to the matrices of supertrace zero on one side for the
supertrace form, it is orthogonal to them on the other side. -/
theorem supertrace_mul_eq_zero_of_map_eq_zero
    (hker : ∀ x : kerStr K p, φ x = 0 → ∀ y : kerStr K p,
      Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) = 0)
    {x : kerStr K p} (hx : φ x = 0) (y : kerStr K p) :
    Matrix.supertrace p ((y : Matrix I I K) * (x : Matrix I I K)) = 0 := by
  obtain ⟨y₀, y₁, h0, h1, rfl⟩ := exists_add_eq_of_kerStr y
  rw [Submodule.coe_add, add_mul, map_add, supertrace_mul_comm_of_mem p h0,
    supertrace_mul_comm_of_mem p h1, hker x hx y₀, hker x hx y₁, mul_zero, mul_zero, add_zero]

omit [DecidableEq I] in
/-- A homogeneous element of `g` is the image of a homogeneous matrix of supertrace zero. -/
theorem exists_mem_parityPart_map_eq (hφ : Function.Surjective φ)
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    {i : ZMod 2} {X : L} (hX : X ∈ g.part i) :
    ∃ x : kerStr K p, (x : Matrix I I K) ∈ parityPart p i ∧ φ x = X := by
  obtain ⟨x, rfl⟩ := hφ X
  obtain ⟨x₀, x₁, h0, h1, rfl⟩ := exists_add_eq_of_kerStr x
  have hd := Submodule.disjoint_def.mp g.isCompl.disjoint
  rw [map_add] at hX ⊢
  rcases zmod_two_cases i with rfl | rfl
  · have hz : φ x₁ = 0 := hd _
      (by simpa using Submodule.sub_mem _ hX (hpart 0 x₀ h0)) (hpart 1 x₁ h1)
    exact ⟨x₀, h0, by rw [hz, add_zero]⟩
  · have hz : φ x₀ = 0 := hd _ (hpart 0 x₀ h0)
      (by simpa using Submodule.sub_mem _ hX (hpart 1 x₁ h1))
    exact ⟨x₁, h1, by rw [hz, zero_add]⟩

/-- **The supertrace form on a simple quotient of the matrices of supertrace zero.** Let `φ` be
a surjective linear map from the matrices of supertrace zero onto a simple Lie superalgebra `g`
over an algebraically closed field, metrized by `B`, which preserves the degree and the bracket
and whose kernel is orthogonal to all matrices of supertrace zero for the supertrace form. Then
the supertrace form `str (x y)` is the pull-back of a multiple of `B`. -/
theorem exists_supertrace_mul_eq_mul_form [IsAlgClosed K] (hφ : Function.Surjective φ)
    (hker : ∀ x : kerStr K p, φ x = 0 → ∀ y : kerStr K p,
      Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) = 0)
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (hbr : ∀ x y z : kerStr K p, (z : Matrix I I K) =
      superCommutator (parityPart p) (x : Matrix I I K) (y : Matrix I I K) →
      φ z = g.bracket (φ x) (φ y))
    (hs : g.IsSimple) (h : g.IsMetrized B) :
    ∃ s : K, ∀ x y : kerStr K p,
      Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) = s * B (φ x) (φ y) := by
  have : FiniteDimensional K L := Module.Finite.of_surjective φ hφ
  obtain ⟨σ, hσ⟩ := φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hφ)
  have hσ' : ∀ X : L, φ (σ X) = X := fun X => LinearMap.congr_fun hσ X
  -- the supertrace form, carried to `g` by the section `σ` of `φ`
  let β : LinearMap.BilinForm K L := (supertraceFormOn p (kerStr K p)).compl₁₂ σ σ
  have hβ : ∀ x y : kerStr K p,
      β (φ x) (φ y) = Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) := by
    intro x y
    have h1 : φ (σ (φ x) - x) = 0 := by rw [map_sub, hσ', sub_self]
    have h2 : φ (σ (φ y) - y) = 0 := by rw [map_sub, hσ', sub_self]
    have e1 := hker _ h1 (σ (φ y))
    have e2 := supertrace_mul_eq_zero_of_map_eq_zero hker h2 x
    rw [Submodule.coe_sub, sub_mul, map_sub, sub_eq_zero] at e1
    rw [Submodule.coe_sub, mul_sub, map_sub, sub_eq_zero] at e2
    exact e1.trans e2
  have he : g.IsEvenForm β := by
    intro X hX Y hY
    obtain ⟨x, hx, rfl⟩ := exists_mem_parityPart_map_eq hφ hpart hX
    obtain ⟨y, hy, rfl⟩ := exists_mem_parityPart_map_eq hφ hpart hY
    rw [hβ, hβ]
    exact ⟨supertrace_of_mem_parityPart_one p (by simpa using mul_mem_parityPart p 0 1 _ _ hx hy),
      supertrace_of_mem_parityPart_one p (by simpa using mul_mem_parityPart p 1 0 _ _ hy hx)⟩
  have hinv : g.IsInvariantForm β :=
    isInvariantForm_of_forall_mem_part g β fun i j k X Y Z hX hY hZ => by
      obtain ⟨x, hx, rfl⟩ := exists_mem_parityPart_map_eq hφ hpart hX
      obtain ⟨y, hy, rfl⟩ := exists_mem_parityPart_map_eq hφ hpart hY
      obtain ⟨z, hz, rfl⟩ := exists_mem_parityPart_map_eq hφ hpart hZ
      rw [← hbr x y (adS p (x : Matrix I I K) y) rfl, ← hbr y z (adS p (y : Matrix I I K) z) rfl,
        hβ, hβ]
      exact supertrace_superCommutator_mul p hx hy hz
  obtain ⟨c, hc⟩ := h.exists_eq_smul_of_isSimple hs he hinv
  refine ⟨c, fun x y => ?_⟩
  rw [← hβ, hc, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

end LieSuperalgebraB
