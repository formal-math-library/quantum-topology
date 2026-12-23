import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Published2.PrincipalPart.NewPart
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The old and the new part of a level of a tower

Let `M` be a tower of finite-dimensional star-subalgebras, with Jones projections `e`, in the union
of a λ-lattice, for example one of the rows `A i i ⊆ A i (i + 1) ⊆ ⋯`. A level is the direct sum of
its old part and its new part, two ideals that are closed under the star.

## Main results

* `Published2.PrincipalPart.exists_sub_mem_newPart`: the decomposition of an element.
* `Published2.PrincipalPart.notMem_oldPart_iff`: a minimal projection lies in one of the two parts.
* `Published2.PrincipalPart.exists_isMinimalProjection_mul`: every nonzero element of the new part
  has a multiple which is a minimal projection.
-/

open Module LambdaLattice

namespace Published2.PrincipalPart

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {M : ℕ → StarSubalgebra ℂ 𝔄} {e : ℕ → 𝔄} {n : ℕ} {a b x y p : 𝔄}

/-- The old part is a left ideal of its level. -/
theorem mul_mem_oldPart (ha : a ∈ M n) (hx : x ∈ oldPart M e n) : a * x ∈ oldPart M e n := by
  match n with
  | 0 | 1 => rw [show x = 0 from hx, mul_zero]; exact zero_mem _
  | n + 2 =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      exact Submodule.subset_span ⟨a * u, mul_mem ha hu, v, hv, by simp only [mul_assoc]⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- The old part is a right ideal of its level. -/
theorem oldPart_mul_mem (ha : a ∈ M n) (hx : x ∈ oldPart M e n) : x * a ∈ oldPart M e n := by
  match n with
  | 0 | 1 => rw [show x = 0 from hx, zero_mul]; exact zero_mem _
  | n + 2 =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      exact Submodule.subset_span ⟨u, hu, v * a, mul_mem hv ha, by simp only [mul_assoc]⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- The old part lies in its level. -/
theorem mem_of_mem_oldPart (he : ∀ n, e (n + 1) ∈ M (n + 2)) (hx : x ∈ oldPart M e n) :
    x ∈ M n := by
  match n with
  | 0 | 1 => rw [show x = 0 from hx]; exact zero_mem _
  | n + 2 =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      exact mul_mem (mul_mem hu (he n)) hv
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact (M (n + 2)).smul_mem hx c

/-- The old part is closed under the star. -/
theorem star_mem_oldPart (he : ∀ n, star (e (n + 1)) = e (n + 1)) (hx : x ∈ oldPart M e n) :
    star x ∈ oldPart M e n := by
  match n with
  | 0 | 1 => rw [show x = 0 from hx, star_zero]; exact zero_mem _
  | n + 2 =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      exact Submodule.subset_span ⟨star v, star_mem hv, star u, star_mem hu, by
        rw [star_mul, star_mul, he, mul_assoc]⟩
    | zero => rw [star_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

/-- The new part is a left ideal of its level. -/
theorem mul_mem_newPart (ha : a ∈ M n) (hy : y ∈ newPart M e n) : a * y ∈ newPart M e n :=
  ⟨mul_mem ha hy.1, fun x hx => ⟨by rw [← mul_assoc, (hy.2 _ (oldPart_mul_mem ha hx)).1], by
    rw [mul_assoc, (hy.2 x hx).2, mul_zero]⟩⟩

/-- The new part is a right ideal of its level. -/
theorem newPart_mul_mem (ha : a ∈ M n) (hy : y ∈ newPart M e n) : y * a ∈ newPart M e n :=
  ⟨mul_mem hy.1 ha, fun x hx => ⟨by rw [← mul_assoc, (hy.2 x hx).1, zero_mul], by
    rw [mul_assoc, (hy.2 _ (mul_mem_oldPart ha hx)).2]⟩⟩

/-- The new part is closed under the star. -/
theorem star_mem_newPart (he : ∀ n, star (e (n + 1)) = e (n + 1)) (hy : y ∈ newPart M e n) :
    star y ∈ newPart M e n := by
  refine ⟨star_mem hy.1, fun x hx => ?_⟩
  have h := hy.2 _ (star_mem_oldPart he hx)
  constructor
  · rw [← star_star x, ← star_mul, h.2, star_zero]
  · rw [← star_star x, ← star_mul, h.1, star_zero]

/-- An element of the old and of the new part is zero. -/
theorem eq_zero_of_mem_oldPart (L : LambdaLattice 𝔄) (he : ∀ n, star (e (n + 1)) = e (n + 1))
    (hx : x ∈ oldPart M e n) (hy : x ∈ newPart M e n) : x = 0 :=
  L.star_mul_self_eq_zero_iff.1 (hy.2 _ (star_mem_oldPart he hx)).1

/-- Every element of a level is the sum of an element of the old part and one of the new part. -/
theorem exists_sub_mem_newPart (L : LambdaLattice 𝔄) (he : ∀ n, e (n + 1) ∈ M (n + 2))
    (he' : ∀ n, star (e (n + 1)) = e (n + 1)) [FiniteDimensional ℂ (M n)] (ha : a ∈ M n) :
    ∃ x ∈ oldPart M e n, a - x ∈ newPart M e n := by
  have hfin : FiniteDimensional ℂ (M n).toSubalgebra.toSubmodule :=
    inferInstanceAs (FiniteDimensional ℂ (M n))
  have hfin' : FiniteDimensional ℂ (oldPart M e n) :=
    Submodule.finiteDimensional_of_le (S₂ := (M n).toSubalgebra.toSubmodule)
      fun x hx => mem_of_mem_oldPart he hx
  let Φ : 𝔄 →ₗ[ℂ] Dual ℂ (oldPart M e n) :=
    ((L.tr.compRight ℂ).comp (LinearMap.mul ℂ 𝔄).flip).domRestrict₂ (oldPart M e n)
  have hΦ (x : 𝔄) (z : oldPart M e n) : Φ x z = L.tr (z * x) := rfl
  have hinj : Function.Injective (Φ.comp (oldPart M e n).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    exact L.eq_zero_of_tr_star_mul_self
      (LinearMap.congr_fun hx ⟨star x.1, star_mem_oldPart he' x.2⟩)
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj (Φ a)
  have key : ∀ z ∈ oldPart M e n, L.tr (z * (a - x)) = 0 := fun z hz => by
    have h := LinearMap.congr_fun hx ⟨z, hz⟩
    have h' : L.tr (z * x.1) = L.tr (z * a) := h
    rw [mul_sub, map_sub, h', sub_self]
  have hy : a - x ∈ M n := sub_mem ha (mem_of_mem_oldPart he x.2)
  refine ⟨x, x.2, hy, fun w hw => ⟨?_, ?_⟩⟩
  · refine L.eq_zero_of_tr_star_mul_self ?_
    rw [star_mul, mul_assoc, ← mul_assoc (star w), ← mul_assoc]
    exact key _ (mul_mem_oldPart (star_mem hy) (oldPart_mul_mem (mem_of_mem_oldPart he hw)
      (star_mem_oldPart he' hw)))
  · refine star_eq_zero.1 (L.eq_zero_of_tr_star_mul_self ?_)
    rw [star_star, star_mul, mul_assoc, L.tr_mul_comm, mul_assoc, mul_assoc, ← mul_assoc (star w),
      ← mul_assoc]
    exact key _ (mul_mem_oldPart (mem_of_mem_oldPart he hw) (oldPart_mul_mem (star_mem hy)
      (star_mem_oldPart he' hw)))

/-- A minimal projection of a level lies in the new part as soon as it does not lie in the old
one. -/
theorem notMem_oldPart_iff (L : LambdaLattice 𝔄) (he : ∀ n, e (n + 1) ∈ M (n + 2))
    (he' : ∀ n, star (e (n + 1)) = e (n + 1)) (hp : IsMinimalProjection (M n) p) :
    p ∉ oldPart M e n ↔ p ∈ newPart M e n := by
  obtain ⟨hpM, hpp, hp0, hpmin⟩ := hp
  refine ⟨fun h => ?_, fun h h' => hp0 (eq_zero_of_mem_oldPart L he' h' h)⟩
  have key : ∀ x ∈ oldPart M e n, x * p = 0 := fun x hx => by
    have hx' : star x * x ∈ oldPart M e n :=
      mul_mem_oldPart (star_mem (mem_of_mem_oldPart he hx)) hx
    obtain ⟨c, hc⟩ := hpmin _ (mem_of_mem_oldPart he hx')
    have hc0 : c = 0 := by
      by_contra hc0
      refine h ?_
      rw [← one_smul ℂ p, ← inv_mul_cancel₀ hc0, ← smul_smul, ← hc]
      exact Submodule.smul_mem _ _ (oldPart_mul_mem hpM (mul_mem_oldPart hpM hx'))
    refine L.star_mul_self_eq_zero_iff.1 ?_
    rw [star_mul, hpp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star x), ← mul_assoc, hc, hc0,
      zero_smul]
  refine ⟨hpM, fun x hx => ⟨key x hx, ?_⟩⟩
  have h' := congrArg star (key _ (star_mem_oldPart he' hx))
  rwa [star_mul, star_star, hpp.isSelfAdjoint.star_eq, star_zero] at h'

/-- Every nonzero element `y` of a level has a multiple `y * b` in the level that is a minimal
projection. If `y` lies in the new part, so does the projection. -/
theorem exists_isMinimalProjection_mul (L : LambdaLattice 𝔄) {B : StarSubalgebra ℂ 𝔄}
    [FiniteDimensional ℂ B] (hy : y ∈ B) (h0 : y ≠ 0) :
    ∃ b ∈ B, IsMinimalProjection B (y * b) := by
  have hys : y * star y ≠ 0 := fun h => h0 (star_eq_zero.1 (L.star_mul_self_eq_zero_iff.1 (by
    rw [star_star, h])))
  obtain ⟨b, hb, hproj, hb'⟩ := L.exists_isStarProjection_mul B (mul_mem hy (star_mem hy))
    (by rw [star_mul, star_star])
  obtain ⟨q, hq, hq'⟩ := L.exists_isMinimalProjection_mul_eq B
    (mul_mem (mul_mem hy (star_mem hy)) hb) hproj fun h => hys (by rw [← hb', h, zero_mul])
  refine ⟨star y * b * q, mul_mem (mul_mem (star_mem hy) hb) hq.1, ?_⟩
  rwa [← mul_assoc, ← mul_assoc, hq']

end Published2.PrincipalPart
