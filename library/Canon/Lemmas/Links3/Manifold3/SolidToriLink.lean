/-
Tubes of links as embeddings of the product of the circle and the plane.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Tubes of links as solid tori

A tube of a link is parametrised by the line times the plane, with period `2π` in the first
variable.  Read on the circle times the plane it is a family of disjoint embedded solid tori, and
every such family is a tube of the link of its cores.

## Main definitions

* `Knot.Link.ofSolidTori`: the link of the cores of disjoint solid tori.
* `Knot.Tube.ofSolidTori`: the solid tori, as a tube of that link.

## Main results

* `Knot.Tube.isLocalDiffeomorph_of_apply_exp`: the solid tori of a tube are smoothly embedded.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A solid torus of a tube, read on the circle times the plane, is a local diffeomorphism. -/
theorem Tube.isLocalDiffeomorph_of_apply_exp [IsManifold (𝓡 3) ∞ M] {L : Link (𝓡 3) M n}
    (T : Tube L) {i : Fin n} {f : Circle × ℂ → M} (hf : ∀ a w, f (Circle.exp a, w) = T i (a, w)) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f := by
  rintro ⟨x, w⟩
  obtain ⟨a, rfl⟩ := Circle.exp_surjective x
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (j := Prod.map Circle.exp id) (w := (a, w))
    ((Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) (a, w)) ?_
  rw [show f ∘ Prod.map Circle.exp id = T i from funext fun q => hf q.1 q.2]
  simp only [← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod]
  exact T.isLocalDiffeomorphAt_self i _

/-- A solid torus, read on the line times the plane, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp_exp {g : Circle × ℂ → M}
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      fun p : ℝ × ℂ => g (Circle.exp p.1, p.2) := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡 3) M ((Manifold.isLocalDiffeomorph_circleExp.prodMap
    (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) p) (hg _)

theorem mfderiv_comp_exp_injective {g : Circle × ℂ → M}
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (fun p : ℝ × ℂ => g (Circle.exp p.1, p.2)) p) :=
  ((isLocalDiffeomorph_comp_exp hg p).mfderivToContinuousLinearEquiv (by simp)).injective

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {f : Fin n → Circle × ℂ → M}

/-- The link of the cores of disjoint solid tori. -/
def Link.ofSolidTori (hf : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f i))
    (hinj : ∀ i j p q, f i p = f j q → i = j ∧ p = q) : Link (𝓡 3) M n where
  toFun i t := f i (Circle.exp t, 0)
  contMDiff' i := Tube.contMDiff_comp_curve (isLocalDiffeomorph_comp_exp (hf i)).contMDiff
    contDiff_id contDiff_const
  periodic' i t := by simp [Circle.exp_add]
  mfderiv_ne_zero' i t :=
    Tube.mfderiv_comp_ne_zero (isLocalDiffeomorph_comp_exp (hf i)).contMDiff (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_comp_exp_injective (hf i) _)
  injective' i j s t h := by
    obtain ⟨hij, hst⟩ := hinj i j _ _ h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hst)
    exact ⟨hij, k, by linarith⟩

/-- Disjoint solid tori are a tube of the link of their cores. -/
def Tube.ofSolidTori (hf : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f i))
    (hinj : ∀ i j p q, f i p = f j q → i = j ∧ p = q) : Tube (Link.ofSolidTori hf hinj) where
  toFun i p := f i (Circle.exp p.1, p.2)
  contMDiff' i := (isLocalDiffeomorph_comp_exp (hf i)).contMDiff
  periodic' i t w := by simp [Circle.exp_add]
  mfderiv_injective' i p := mfderiv_comp_exp_injective (hf i) p
  injective' i j s t w w' h := by
    obtain ⟨hij, hst⟩ := hinj i j _ _ h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hst)
    exact ⟨hij, congrArg Prod.snd hst, k, by linarith⟩
  core' i t := rfl

end Knot
