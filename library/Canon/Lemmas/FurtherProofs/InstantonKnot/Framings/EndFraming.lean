/-
Framings of equations which are complex linear early.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LateKernel

/-!
# Framings of the operators of an end

Let `D = Q - T` be a symmetric operator, `T` solvable and `Q` of order zero, and let `J` be a
complex structure which commutes with `D` up to a term of order zero.  The operator on paths that is
`d/dt + D` late and `d/dt + (D - J D J) / 2 + J` early has a framing on the paths which decay late
and grow less than every exponential early.

## Main definition

* `FurtherProofs.InstantonKnot.switchedTerm T Q J s`: the term of order zero.

## Main result

* `FurtherProofs.InstantonKnot.IsPathSpace.exists_isFraming_end`: the framing.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q J : End ℝ S}
  {hT : SolvableOperator T}

variable (T Q J) in
/-- The term of order zero of the equation `d/dt - T` for the operator `D = Q - T` moved by `s`
towards its complex linear part plus the complex structure `J`. -/
def switchedTerm (s : ℝ) : End ℝ S :=
  Q + s • (complexPart J (Q - T) - (Q - T)) + s • J

namespace IsPathSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {Φ : U₀ →ₗ[ℝ] ℝ → S} {D : X → X}

/-- **Framings of the operators of an end.**  The operator that is `d/dt + Q - T` late and complex
linear early has a framing on the paths which decay late and grow less than every exponential
early. -/
theorem exists_isFraming_end
    (h : IsPathSpace hT Φ (fun _ j : Ioi (0 : ℝ) => (j : ℝ)) fun i _ => (i : Ioi (0 : ℝ)).1)
    (hc : HasSmoothCore hT) (hQ : IsBoundedTerm hT Q) (hQs : Q.IsSymmetric)
    (hJ : IsBoundedTerm hT J) (hJJ : ∀ u, J (J u) = -u) (hskew : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hR : IsBoundedTerm hT (T - complexPart J T))
    (hD : IsPathOperator T (fun t => switchedTerm T Q J (Real.smoothTransition (-t))) Φ D)
    {Q₀ : Set (X → ℝ)} (hQ₀ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U₀ => q u)
    (hsep : ∀ u ∈ U₀, (∀ q ∈ Q₀, q u = 0) → u = 0) :
    ∃ β : Border X X, β.IsFraming D U₀ U₀ Q₀ := by
  set s : ℝ → ℝ := fun t => Real.smoothTransition (-t)
  have hs0 : ∀ t, 0 ≤ t → s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
  have hs1 : ∀ t, t ≤ -1 → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (le_neg.1 ht)
  have hs : ∀ j, IsBddSmooth j s := isBddSmooth_of_eventually_const (p := 1) (q := 0)
    (Real.smoothTransition.contDiff.comp contDiff_neg) (fun t ht => hs1 t ht.le)
    fun t ht => hs0 t (zero_le_one.trans ht.le)
  have hnorm : ∀ u, ‖J u‖ = ‖u‖ := fun u => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hskew, hJJ, inner_neg_right, neg_neg]
  -- the part of the operator that does not commute with the complex structure
  have hQR : IsBoundedTerm hT (Q - complexPart J Q) :=
    hQ.sub ((hQ.sub (hJ.comp (hQ.comp hJ))).smul (1 / 2))
  have hpart : complexPart J (Q - T) - (Q - T) =
      (T - complexPart J T) - (Q - complexPart J Q) := LinearMap.ext fun u => by
    simp only [LinearMap.sub_apply, complexPart_apply, map_sub]
    module
  set K : Fin 3 → End ℝ S := ![Q, complexPart J (Q - T) - (Q - T), J]
  have hK : ∀ k, IsBoundedTerm hT (K k) := fun k => by
    fin_cases k
    exacts [hQ, (hpart ▸ hR.sub hQR : IsBoundedTerm hT _), hJ]
  set c : Fin 3 → ℝ → ℝ := ![fun _ => 1, s, s]
  have hc' : ∀ k j, IsBddSmooth j (c k) := fun k j => by
    fin_cases k
    exacts [isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) j,
      hs j, hs j]
  obtain ⟨B, hB⟩ := exists_isOrderZero_sum hK hc'
  have hterm : ∀ t, ∑ k, c k t • K k = switchedTerm T Q J (s t) := fun t => by
    simp [Fin.sum_univ_three, switchedTerm, c, K]
  simp only [hterm] at hB
  -- the early end
  set L : End ℝ S := complexPart J (T - Q) with hL
  have hTs : T.IsSymmetric := hT.isSymmetric
  have hLT : L - T = (Q - complexPart J Q) - Q - (T - complexPart J T) := LinearMap.ext fun u => by
    simp only [hL, LinearMap.sub_apply, complexPart_apply, map_sub]
    module
  have hLb : IsBoundedTerm hT (L - T) := hLT ▸ (hQR.sub hQ).sub hR
  have hLs : L.IsSymmetric := isSymmetric_complexPart hskew (hTs.sub hQs)
  have hLsolv : SolvableOperator L := by
    have h1 := hLb.solvableOperator_add hc (hLs.sub hTs)
    rwa [add_sub_cancel] at h1
  obtain ⟨γ, hγ, hle⟩ := exists_gap_eigenvalues hLsolv.toRegularOperator
  obtain ⟨R, hR'⟩ := hR.isScaleBounded_zero
  obtain ⟨C, hC'⟩ := (hLb.neg.sub hR).isScaleBounded_zero
  obtain ⟨Bc, -, -, hBc, hgap⟩ := exists_isEndGap_rotate_of_bounded (J := J) (D₀ := T)
    (D₁ := complexPart J T) (K := L) hLsolv.toRegularOperator hTs
    (isSymmetric_complexPart hskew hTs) (R := R) (by simpa using hR') (C := C)
    (fun u => by
      have h1 := hC' u
      simp only [pow_zero, LinearEquiv.coe_one, id_eq] at h1
      rwa [show complexPart J T - L = -(L - T) - (T - complexPart J T) by abel])
    hJJ hskew hnorm (complexPart_comm hJJ) (complexPart_comm hJJ)
  have hm : IsEndGap toCompletion (-(toCompletion ∘ₗ T))
      (Bc - γ • ContinuousLinearMap.id ℝ (Completion S)) γ := hgap γ γ hγ fun ν u h1 h0 => by
    rw [show -ν - γ = -(ν + γ) by ring, abs_neg]
    exact (hle ν u h1 h0).2
  have hBm : ∀ t, t ≤ -1 → B t = Bc := fun t ht =>
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hB.apply_coe, hBc]
      congr 1
      simp only [switchedTerm, hs1 t ht, hL, one_smul, LinearMap.add_apply, LinearMap.sub_apply,
        complexPart_apply, map_sub]
      module)
  exact h.exists_isFraming_of_late hm hc hB hD hQ hQs (fun t ht => by simp [switchedTerm, hs0 t ht])
    hBm hQ₀ hsep

end IsPathSpace

end FurtherProofs.InstantonKnot
