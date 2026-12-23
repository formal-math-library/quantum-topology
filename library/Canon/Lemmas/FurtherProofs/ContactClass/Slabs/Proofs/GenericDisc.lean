/-
The boundary of an overtwisted disc in a slab is a Legendrian curve in general position.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.SlabDisc
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.GenericSystem

/-!
# Overtwisted discs and slabs

The boundary of an overtwisted disc in a slab, with finitely many critical heights none of which
lies over the skeleton or the middle of a band, is a Legendrian curve in general position over the
disc with bands, so levels cut it into clear slabs.

## Main results

* `FurtherProofs.ContactClass.exists_isGenericSystem_of_isDisc`: the boundary is in general
  position.
-/

open Set Filter Function Manifold3 ContactClass
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {W : Set M} {τ : M → ℝ} {q : M → Y}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a periodic curve is periodic. -/
theorem mfderiv_add_period {γ : ℝ → M} (hγ : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) γ) {T : ℝ}
    (h : Periodic γ T) (u : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (u + T) (1 : ℝ) =
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + T) u (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id u).add_const T).hasMFDerivAt
  have h2 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1)
    ((hγ (u + T)).hasMFDerivAt.comp u h1).mfderiv
  exact h2.symm.trans (by rw [show γ ∘ (· + T) = γ from funext h]; rfl)

/-- **The boundary of an overtwisted disc in a slab is a Legendrian curve in general position.** -/
theorem exists_isGenericSystem_of_isDisc (hW : B.IsSlabChart lam α C W τ q)
    (hlam : B.IsLiouville lam) (hα : IsContactForm o α) {D : ℂ → M} (hD : IsOvertwisted.IsDisc α D)
    (hDW : ∀ z, ‖z‖ = 1 → D z ∈ W)
    (hfin : {u ∈ Icc 0 (2 * Real.pi) |
      deriv (fun u : ℝ => τ (D (Complex.exp (u * Complex.I)))) u = 0}.Finite)
    (hcrit : ∀ u, deriv (fun u : ℝ => τ (D (Complex.exp (u * Complex.I)))) u = 0 →
      q (D (Complex.exp (u * Complex.I))) ∉ B.skeleton ∪ B.cocores) :
    ∃ η > 0, IsGenericSystem B lam C η
      (fun (_ : Unit) (u : ℝ) => q (D (Complex.exp (u * Complex.I))))
      (fun _ u => τ (D (Complex.exp (u * Complex.I)))) 0 (2 * Real.pi) := by
  let γ : ℝ → M := fun u => D (Complex.exp (u * Complex.I))
  have hγ : IsLegendrianCurve α γ := isLegendrianCurve_of_isDisc hD
  have hper : Periodic γ (2 * Real.pi) := fun u => congrArg D (by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  refine exists_isGenericSystem hW hlam hα (γ := fun _ : Unit => γ) (fun _ => hγ)
    (fun _ u _ => hDW _ (Complex.norm_exp_ofReal_mul_I u)) (fun _ _ u hu u' hu' h => ?_)
    (fun _ u hu => ?_) fun _ u _ h0 => Or.inl (hcrit u h0)
  · have h1 : Complex.exp (u * Complex.I) = Complex.exp (u' * Complex.I) :=
      hD.2.1 (by simp) (by simp) h
    by_cases h2 : |u - u'| < 2 * Real.pi
    · exact Or.inl ⟨rfl, eq_of_neg_exp_eq (congrArg Neg.neg h1) h2⟩
    · have h3 : u = 2 * Real.pi ∧ u' = 0 ∨ u = 0 ∧ u' = 2 * Real.pi := by
        rcases le_abs.1 (not_lt.1 h2) with h3 | h3
        · exact Or.inl ⟨by linarith [hu.2, hu'.1], by linarith [hu.2, hu'.1]⟩
        · exact Or.inr ⟨by linarith [hu.1, hu'.2], by linarith [hu.1, hu'.2]⟩
      have h4 : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u' (1 : ℝ) := by
        have h5 := mfderiv_add_period (hγ.contMDiff.mdifferentiable (by simp)) hper 0
        rw [zero_add] at h5
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h5, h5.symm]
      have h5 : ∀ s s' : ℝ, s * s' = -1 → ∀ r : ℝ, 0 < r →
          s • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)) ≠
            r • s' • (show EuclideanSpace ℝ (Fin 3) from
              mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u' (1 : ℝ)) := fun s s' hs r hr h6 => by
        rw [← h4, ← sub_eq_zero, smul_smul, ← sub_smul] at h6
        have h7 := (smul_eq_zero.1 h6).resolve_right (hγ.mfderiv_ne_zero u)
        rw [sub_eq_zero.1 h7, mul_assoc] at hs
        linarith [mul_nonneg hr.le (mul_self_nonneg s')]
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨-1, 1, by norm_num, by norm_num, fun x hx => by linarith [hx.2],
          fun x hx => by linarith [hx.1], h5 _ _ (by norm_num)⟩
      · exact Or.inr ⟨1, -1, by norm_num, by norm_num, fun x hx => by linarith [hx.1],
          fun x hx => by linarith [hx.2], h5 _ _ (by norm_num)⟩
  · have hder : Periodic (deriv (τ ∘ γ)) (2 * Real.pi) := fun r =>
      (deriv_comp_add_const _ _ _).symm.trans
        (congrArg (deriv · r) (funext fun r => congrArg τ (hper r)))
    have hS := (hfin.union (hfin.image (· - 2 * Real.pi))).union (hfin.image (· + 2 * Real.pi))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((hS.subset (sdiff_subset (t := {u}))).isClosed.isOpen_compl.mem_nhds (by simp)),
      nhdsWithin_le_nhds (Ioo_mem_nhds (sub_lt_self u Real.pi_pos)
        (lt_add_of_pos_right u Real.pi_pos))] with r h1 h2 h3 h4
    refine h2 ⟨?_, h1⟩
    rcases lt_or_ge r 0 with h5 | h5
    · exact Or.inl (Or.inr ⟨r + 2 * Real.pi, ⟨⟨by linarith [h3.1, hu.1, Real.pi_pos], by linarith⟩,
        (hder r).trans h4⟩, by ring⟩)
    · rcases le_or_gt r (2 * Real.pi) with h6 | h6
      · exact Or.inl (Or.inl ⟨⟨h5, h6⟩, h4⟩)
      · exact Or.inr ⟨r - 2 * Real.pi, ⟨⟨by linarith, by linarith [h3.2, hu.2, Real.pi_pos]⟩,
          (hder.sub_eq r).trans h4⟩, by ring⟩

end FurtherProofs.ContactClass
