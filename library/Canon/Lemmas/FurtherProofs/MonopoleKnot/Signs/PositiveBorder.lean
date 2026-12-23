/-
Framings without unknowns whose equations are positive on a basis of the kernel, as the signs of the
trajectories need them.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PositiveValues
import Canon.MonopoleFloer.Orientation.NormalBorder

/-!
# Positive borders

A linear map which is onto has a framing without unknowns, with as many equations as its kernel has
dimensions.  The equations may be chosen to be positive on a given basis of the kernel.  In this way
the linearised equation of a trajectory gets the borders which orient it.  If the map is not onto,
right-hand sides which complete its image are the unknowns of such a framing.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isFraming_of_unknowns`: the framing with given unknowns.
* `FurtherProofs.MonopoleKnot.exists_isFraming_isPositiveOn`: the framing without unknowns.
* `FurtherProofs.MonopoleKnot.hasSign_of_isPositiveOn`: the sign of such a framing.
-/

open Module MonopoleFloer Set
open SingularInstanton (Border)
open FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open MonopoleFloer

/-- Multiples of evaluations are evaluations. -/
theorem smul_mem_evalForms {Y : Type*} (c : ℝ) (l : ExtendedPath Y → ℝ) (hl : l ∈ evalForms Y) :
    c • l ∈ evalForms Y := by
  obtain ⟨p, a, w, z, rfl⟩ := hl
  refine ⟨p, c * a, c • w, c • z, funext fun v => ?_⟩
  simp [mul_add, Finset.mul_sum, mul_assoc, real_inner_smul_left]

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
  {D : X → X} {k : ℕ}

/-- **Framings with given unknowns.**  If the right-hand sides `ψ` complete the image of a linear
map, it has a framing with these unknowns which is positive on a given basis of its kernel. -/
theorem exists_isFraming_of_unknowns {D : X → X} (hD : IsLinearMap ℝ fun u : U => D u) {m : ℕ}
    {ψ : Fin m → X} (hψ : ∀ j, ψ j ∈ U)
    (hon : ∀ f ∈ U, ∃ u ∈ U, ∃ p : Fin m → ℝ, D u + ∑ j, p j • ψ j = f)
    (h0 : ∀ u ∈ U, ∀ p : Fin m → ℝ, D u + ∑ j, p j • ψ j = 0 → p = 0)
    (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u)
    (hmul : ∀ (c : ℝ), ∀ q ∈ Q₀, c • q ∈ Q₀) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    {w : Fin k → U} (hw : LinearIndependent ℝ w)
    (hker : ∀ u : U, D u = 0 ↔ u ∈ Submodule.span ℝ (range w)) :
    ∃ q : Fin k → X → ℝ, Border.IsFraming ⟨m, k, ψ, fun u i => q i u, 0⟩ D U U Q₀ ∧
      IsPositiveOn ⟨m, k, ψ, fun u i => q i u, 0⟩ fun j => (w j : X) := by
  obtain ⟨q, hq, hdet⟩ := exists_det_pos hQ hmul hsep hw
  set A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => q i (w j) with hA
  let Q : U →ₗ[ℝ] Fin k → ℝ := LinearMap.pi fun i => (hQ (q i) (hq i)).mk' _
  have hQA (c : Fin k → ℝ) : Q (∑ j, c j • w j) = A.mulVec c := by
    ext i
    have h1 : Q (∑ j, c j • w j) i = ∑ j, c j • Q (w j) i := by simp
    rw [h1, Matrix.mulVec_eq_sum]
    simp [hA, Q]
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 hdet.ne'.isUnit
  have hext (v : U) (p : Fin m → ℝ) : Border.extend D ψ (fun u i => q i u)
      (0 : Matrix (Fin k) (Fin m) ℝ) ((v : X), p) = (D v + ∑ j, p j • ψ j, Q v) := by
    simp only [Border.extend, Matrix.zero_mulVec, add_zero]
    rfl
  refine ⟨q, ⟨hψ, hq, fun u hu v hv => ?_, fun c u hu => ?_, fun f hf y => ?_⟩, rfl, hdet⟩
  · exact Q.map_add ⟨u, hu⟩ ⟨v, hv⟩
  · exact Q.map_smul c ⟨u, hu⟩
  · obtain ⟨u, hu, p, rfl⟩ := hon f hf
    obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hunit (y - Q ⟨u, hu⟩)
    set z : U := ⟨u, hu⟩ + ∑ j, c j • w j
    have hz : D z = D u := (hD.map_add ⟨u, hu⟩ (∑ j, c j • w j)).trans (by
      rw [(hker (∑ j, c j • w j)).2 (sum_mem fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)), add_zero])
    have hz' : Q z = y := by rw [map_add, hQA, hc, add_sub_cancel]
    refine ⟨(z, p), ⟨z.2, (hext z p).trans (Prod.ext (congrArg (· + _) hz) hz')⟩, ?_⟩
    rintro ⟨v, p'⟩ ⟨hv, hvp⟩
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 ((hext ⟨v, hv⟩ p').symm.trans hvp)
    have h3 : D (⟨v, hv⟩ - z : U) = D v - D z := hD.map_sub ⟨v, hv⟩ z
    obtain rfl : p' = p := sub_eq_zero.1 (h0 _ (⟨v, hv⟩ - z : U).2 _ (by
      rw [h3, hz]
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [sub_add_sub_comm, sub_eq_zero]
      exact h1))
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((hker (⟨v, hv⟩ - z)).1 (h3.trans (by rw [hz, sub_eq_zero]; exact add_right_cancel h1)))
    have h4 : A.mulVec c' = 0 := by rw [← hQA, hc', map_sub, h2, hz', sub_self]
    obtain rfl : c' = 0 :=
      Matrix.mulVec_injective_iff_isUnit.2 hunit (h4.trans (Matrix.mulVec_zero A).symm)
    have h5 : (⟨v, hv⟩ : U) = z := (sub_eq_zero.1 (hc'.symm.trans (by simp)))
    exact Prod.ext (congrArg Subtype.val h5) rfl

/-- **A linear map which is onto has a framing without unknowns which is positive on a given basis
of its kernel.** -/
theorem exists_isFraming_isPositiveOn {D : X → X} (hD : IsLinearMap ℝ fun u : U => D u)
    (hon : ∀ f ∈ U, ∃ u ∈ U, D u = f) (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u)
    (hmul : ∀ (c : ℝ), ∀ q ∈ Q₀, c • q ∈ Q₀) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    {k : ℕ} {w : Fin k → U} (hw : LinearIndependent ℝ w)
    (hker : ∀ u : U, D u = 0 ↔ u ∈ Submodule.span ℝ (range w)) :
    ∃ b : Border X X, b.IsFraming D U U Q₀ ∧ b.m = 0 ∧ IsPositiveOn b fun j => (w j : X) := by
  obtain ⟨q, h1, h2⟩ := exists_isFraming_of_unknowns (Q₀ := Q₀) (ψ := Fin.elim0) hD (·.elim0)
    (fun f hf => (hon f hf).imp fun u hu => ⟨hu.1, 0, by simp [hu.2]⟩)
      (fun _ _ _ _ => Subsingleton.elim _ _) hQ hmul hsep hw hker
  exact ⟨_, h1, rfl, h2⟩

/-- **The sign of a positive border.**  Let `k` more equations make an operator invertible.  A
framing without unknowns has the sign of this operator if its equations are positive on solutions
on which the more equations are positive. -/
theorem hasSign_of_isPositiveOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : WeakSpaces U E F}
    {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} (h : P.Realises D (corner S)) (hS : S.IsInvertible)
    {b : Border X X} (hb : b.IsFraming D U U Q₀) (hm : b.m = 0)
    {w : Fin k → U} (hw : IsPositiveOn b fun j => (w j : X)) {x : Fin k → E}
    (hx : ∀ j, P.incl (x j) = P.value (w j)) (hx0 : ∀ j, (S (x j, 0)).1 = 0)
    (hdet : 0 < (Matrix.of fun i j => (S (x j, 0)).2 i).det) (σ : BorderFunction E F) :
    P.HasSign (corner S) σ b (σ S) :=
  hasSign_of_hasPositiveValues h hS hb hm hw hx hx0 hdet σ

end FurtherProofs.MonopoleKnot
