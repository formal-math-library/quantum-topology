import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.FrameDifferential

/-!
# The coefficients of the differential in the invariant frame

The coefficients of a vector field `P` on `X` in the frame pulled back along `f : X ⟶ G` are
linear in `P`, commute with restriction and, for a commutative `G`, are closed:
those of `⁅P, Q⁆` are `P (b Q) - Q (b P)`.

## Main definitions

* `ClassicalLanglands.frameCoeff`: the coefficients.

## Main results

* `ClassicalLanglands.frameCoeff_lie`: closedness.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open CartesianMonoidalCategory MonObj

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) {X : Over (Spec (CommRingCat.of k))} (f : X ⟶ G)
  {U : X.left.Opens}

/-- The coefficients of a vector field in the invariant frame. -/
def frameCoeff (P : vectorFields X U) : Fin n → Γ(X.left, U) :=
  (existsUnique_frameDifferential b j₀ h₀ f P).choose

/-- They are coefficients. -/
theorem isFrameDifferential_frameCoeff (P : vectorFields X U) :
    IsFrameDifferential b j₀ h₀ f P (frameCoeff b j₀ h₀ f P) :=
  (existsUnique_frameDifferential b j₀ h₀ f P).choose_spec.1

variable {b j₀ h₀ f}

/-- Coefficients are the coefficients. -/
theorem IsFrameDifferential.eq_frameCoeff {P : vectorFields X U} {c : Fin n → Γ(X.left, U)}
    (hc : IsFrameDifferential b j₀ h₀ f P c) : frameCoeff b j₀ h₀ f P = c :=
  (existsUnique_frameDifferential b j₀ h₀ f P).unique
    (isFrameDifferential_frameCoeff b j₀ h₀ f P) hc

variable (b j₀ h₀ f)

/-- They are additive. -/
theorem frameCoeff_add (P Q : vectorFields X U) :
    frameCoeff b j₀ h₀ f (P + Q) = frameCoeff b j₀ h₀ f P + frameCoeff b j₀ h₀ f Q :=
  IsFrameDifferential.eq_frameCoeff fun W V hVU h a => by
    change P.1.1 ⟨V, hVU⟩ _ + Q.1.1 ⟨V, hVU⟩ _ = _
    rw [isFrameDifferential_frameCoeff b j₀ h₀ f P W V hVU h a,
      isFrameDifferential_frameCoeff b j₀ h₀ f Q W V hVU h a, ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, map_add, add_mul]

/-- They are linear over the functions. -/
theorem frameCoeff_smul (a : Γ(X.left, U)) (P : vectorFields X U) (i : Fin n) :
    frameCoeff b j₀ h₀ f (a • P) i = a * frameCoeff b j₀ h₀ f P i :=
  congrFun (IsFrameDifferential.eq_frameCoeff (c := fun i => a * frameCoeff b j₀ h₀ f P i)
    fun W V hVU h c => by
      change restrictSections X hVU a * P.1.1 ⟨V, hVU⟩ _ = _
      rw [isFrameDifferential_frameCoeff b j₀ h₀ f P W V hVU h c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_mul, _root_.mul_assoc]) i

/-- They commute with restriction. -/
theorem frameCoeff_restrict {U' : X.left.Opens} (hU : U' ≤ U) (P : vectorFields X U) (i : Fin n) :
    frameCoeff b j₀ h₀ f (restrictVectorField hU P) i =
      restrictSections X hU (frameCoeff b j₀ h₀ f P i) :=
  congrFun (IsFrameDifferential.eq_frameCoeff
    (c := fun i => restrictSections X hU (frameCoeff b j₀ h₀ f P i)) fun W V hVU h a => by
      refine (isFrameDifferential_frameCoeff b j₀ h₀ f P W V (hVU.trans hU) h a).trans ?_
      simp only [restrictSections_restrictSections]) i

/-- **For a commutative group the coefficients are closed.** -/
theorem frameCoeff_lie [IsCommMonObj G] (P Q : vectorFields X U) (i : Fin n) :
    frameCoeff b j₀ h₀ f ⁅P, Q⁆ i = vectorFieldApply P (frameCoeff b j₀ h₀ f Q i) -
      vectorFieldApply Q (frameCoeff b j₀ h₀ f P i) :=
  congrFun (IsFrameDifferential.eq_frameCoeff (c := fun i =>
    vectorFieldApply P (frameCoeff b j₀ h₀ f Q i) -
      vectorFieldApply Q (frameCoeff b j₀ h₀ f P i)) fun W V hVU h a => by
    let F := cotangentFrame b j₀ h₀
    let x : Fin n → Γ(X.left, V) := fun i => restrictSections X hVU (frameCoeff b j₀ h₀ f P i)
    let y : Fin n → Γ(X.left, V) := fun i => restrictSections X hVU (frameCoeff b j₀ h₀ f Q i)
    have hP : ∀ a : Γ(G.left, W), P.1.1 ⟨V, hVU⟩ (pullSection f h a) =
        ∑ i, x i * pullSection f h ((F.field i).1.1 ⟨W, le_top⟩ a) :=
      isFrameDifferential_frameCoeff b j₀ h₀ f P W V hVU h
    have hQ : ∀ a : Γ(G.left, W), Q.1.1 ⟨V, hVU⟩ (pullSection f h a) =
        ∑ i, y i * pullSection f h ((F.field i).1.1 ⟨W, le_top⟩ a) :=
      isFrameDifferential_frameCoeff b j₀ h₀ f Q W V hVU h
    have hcomm : ∀ i j, (F.field i).1.1 ⟨W, le_top⟩ ((F.field j).1.1 ⟨W, le_top⟩ a) =
        (F.field j).1.1 ⟨W, le_top⟩ ((F.field i).1.1 ⟨W, le_top⟩ a) := fun i j => by
      have e := congrArg (fun v : vectorFields G ⊤ => v.1.1 ⟨W, le_top⟩ a) (F.bracket_eq_zero i j)
      exact sub_eq_zero.1 e
    have hlie : ∀ (R : vectorFields X U) (c : Γ(X.left, U)),
        restrictSections X hVU (vectorFieldApply R c) =
          R.1.1 ⟨V, hVU⟩ (restrictSections X hVU c) := fun R c =>
      R.1.2.1 ⟨U, le_rfl⟩ ⟨V, hVU⟩ hVU c
    let g : Fin n → Γ(X.left, V) := fun i => pullSection f h ((F.field i).1.1 ⟨W, le_top⟩ a)
    let g₂ : Fin n → Fin n → Γ(X.left, V) := fun i j =>
      pullSection f h ((F.field i).1.1 ⟨W, le_top⟩ ((F.field j).1.1 ⟨W, le_top⟩ a))
    have hPQ : P.1.1 ⟨V, hVU⟩ (Q.1.1 ⟨V, hVU⟩ (pullSection f h a)) =
        ∑ i, ∑ j, y i * (x j * g₂ j i) + ∑ i, g i * P.1.1 ⟨V, hVU⟩ (y i) := by
      rw [hQ, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (vectorFields_leibniz P ⟨V, hVU⟩ _ _).trans ?_
      exact congrArg (· + _) ((congrArg (y i * ·) (hP _)).trans (Finset.mul_sum _ _ _))
    have hQP : Q.1.1 ⟨V, hVU⟩ (P.1.1 ⟨V, hVU⟩ (pullSection f h a)) =
        ∑ i, ∑ j, x i * (y j * g₂ j i) + ∑ i, g i * Q.1.1 ⟨V, hVU⟩ (x i) := by
      rw [hP, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (vectorFields_leibniz Q ⟨V, hVU⟩ _ _).trans ?_
      exact congrArg (· + _) ((congrArg (x i * ·) (hQ _)).trans (Finset.mul_sum _ _ _))
    have hswap : ∑ i, ∑ j, x i * (y j * g₂ j i) = ∑ i, ∑ j, y i * (x j * g₂ j i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, show g₂ i j = g₂ j i from congrArg (pullSection f h) (hcomm i j)]
    change P.1.1 ⟨V, hVU⟩ (Q.1.1 ⟨V, hVU⟩ _) - Q.1.1 ⟨V, hVU⟩ (P.1.1 ⟨V, hVU⟩ _) = _
    rw [hPQ, hQP, hswap, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine ((mul_sub _ _ _).symm.trans (mul_comm _ _)).trans (congrArg (· * g i) ?_)
    exact ((map_sub (restrictSections X hVU) _ _).trans
      (congrArg₂ (· - ·) (hlie P _) (hlie Q _))).symm) i

end ClassicalLanglands

end
