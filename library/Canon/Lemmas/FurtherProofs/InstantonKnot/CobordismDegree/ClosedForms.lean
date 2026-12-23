/-
Closed one-forms on manifolds with cylindrical ends modulo gradients.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.OpenManifold
import Canon.Lemmas.Manifold.EuclideanTransfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.BoundedForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.SingularHomology.CompactDeformation

/-!
# Closed one-forms modulo gradients

A manifold with cylindrical ends has homology of finite type.  Its first Betti number is the
dimension of the space of closed one-forms modulo gradients of functions, and this space has a basis
of bounded forms.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isHomologyFinite`: the homology.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_closedForms`: the basis.
-/

open scoped Manifold ContDiff
open Set Manifold Module AlgebraicTopology Manifold.DeRhamPeriods

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.IsEndSystem

open MetricBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

/-- **A manifold with cylindrical ends** has homology of finite type. -/
theorem exists_isHomologyFinite (h : IsEndSystem τ Φ) : ∃ N, IsHomologyFinite M N := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_push
  obtain ⟨k, _, -⟩ := (Homeomorph.refl M).exists_euclidean_chartedSpace I
  let g : C(M, M) := ⟨fun x => ψ (x, 1), hψ.continuous.comp (by fun_prop)⟩
  refine exists_isHomologyFinite_of_homotopic (n := k)
    ((h.isCompact_le 3).union ((h.isCompact_le 3).image g.continuous)) (f := g) ?_ fun x => ?_
  · exact ⟨⟨⟨fun p => ψ (p.2, p.1), hψ.continuous.comp (by fun_prop)⟩, h0, fun _ => rfl⟩⟩
  rcases le_or_gt (τ x) 3 with hx | hx
  · exact Or.inr (mem_image_of_mem g hx)
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (three_pos.trans hx)
  rw [h.apply_map k p hp] at hx
  have hs : 0 < (Φ k).sign * ((Φ k).sign * 2) := by
    rw [← mul_assoc, (Φ k).sign_mul_self]
    norm_num
  refine Or.inl ((congrArg τ (h1 k p hx.le)).trans_le ?_)
  rw [h.apply_map k _ (((Φ k).mem_source_map _).2 hs), ← mul_assoc, (Φ k).sign_mul_self]
  norm_num

/-- **The first Betti number** is the dimension of the space of closed one-forms modulo gradients,
and this space has a basis of bounded forms. -/
theorem exists_closedForms (h : IsEndSystem τ Φ) :
    ∃ θ : Fin (bettiNumber 1 M).toNat → M → PiLp 2 fun _ : Fin 4 => ℝ,
      (∀ l, (trivial T ℝ).forms.IsSmooth (θ l) ∧
        (∀ i j x, (trivial T ℝ).extDeriv (θ l) i j x = 0) ∧ ∃ C, ∀ x, ‖θ l x‖ ≤ C) ∧
      ∀ a, (trivial T ℝ).forms.IsSmooth a → (∀ i j x, (trivial T ℝ).extDeriv a i j x = 0) →
        ∃! c : Fin (bettiNumber 1 M).toNat → ℝ, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
          a = ∑ l, c l • θ l + (trivial T ℝ).gradient f := by
  have : SigmaCompactSpace M := ⟨fun n : ℕ => {x | τ x ≤ n}, fun n => h.isCompact_le n,
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (τ x))⟩
  obtain ⟨N, hN⟩ := h.exists_isHomologyFinite
  have := finiteDimensional_deRhamCohomology I M 0 (hN.1 1)
  let b := finBasisOfFinrankEq ℝ _ (finrank_deRhamCohomology I M 1)
  -- the class of a closed form
  let z : LinearMap.ker (extDerivLinear I M 1) →ₗ[ℝ] deRhamCohomology I M 1 := Submodule.mkQ _
  let K : LinearMap.ker (extDerivLinear I M 1) →ₗ[ℝ] M → PiLp 2 fun _ : Fin 4 => ℝ :=
    { toFun η := T.components η.1.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hz {η ζ : LinearMap.ker (extDerivLinear I M 1)} : z η = z ζ ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ K η = K ζ + (trivial T ℝ).gradient f := by
    refine (Submodule.Quotient.eq _).trans (T.mem_exactForms_one_iff.trans
      (exists_congr fun f => and_congr_right fun _ => ?_))
    exact (iff_of_eq (congrArg (· = _) (map_sub K η ζ))).trans sub_eq_iff_eq_add'
  have hK (η : LinearMap.ker (extDerivLinear I M 1)) : (trivial T ℝ).forms.IsSmooth (K η) ∧
      ∀ i j x, (trivial T ℝ).extDeriv (K η) i j x = 0 :=
    ⟨T.isSmooth_components η.1.2, fun i j x => (T.extDeriv_components η.1.2 i j x).trans
      (congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L ![T.frame i x, T.frame j x])
        (congrFun (LinearMap.mem_ker.1 η.2) x))⟩
  have hK' {a : M → PiLp 2 fun _ : Fin 4 => ℝ} (ha : (trivial T ℝ).forms.IsSmooth a)
      (hd : ∀ i j x, (trivial T ℝ).extDeriv a i j x = 0) : ∃ η, K η = a := by
    obtain ⟨θ, hθ, rfl⟩ := T.exists_components_eq ha
    exact ⟨⟨⟨θ, hθ⟩, LinearMap.mem_ker.2 (funext fun x => T.ext_twoForm fun i j =>
      (T.extDeriv_components hθ i j x).symm.trans (hd i j x))⟩, rfl⟩
  -- bounded forms with the classes of the basis
  have hb (l : Fin (bettiNumber 1 M).toNat) : ∃ η, z η = b l ∧ ∃ C, ∀ x, ‖K η x‖ ≤ C := by
    obtain ⟨η, hη⟩ : ∃ η, z η = b l := Submodule.mkQ_surjective _ (b l)
    obtain ⟨f, hf, C, hC⟩ := h.exists_norm_sub_gradient_le (hK η).1 (hK η).2
    obtain ⟨ζ, hζ⟩ := hK' (isSmooth_gradient (isSmooth_trivial.2 hf))
      fun i j x => extDeriv_gradient_trivial (hf x) i j
    have h1 : z ζ = z 0 := hz.2 ⟨f, hf, by rw [map_zero, zero_add, hζ]⟩
    refine ⟨η - ζ, by rw [map_sub, h1, map_zero, sub_zero, hη], C, fun x => ?_⟩
    rw [map_sub, hζ]
    exact hC x
  choose η hη C hC using hb
  refine ⟨fun l => K (η l), fun l => ⟨(hK _).1, (hK _).2, C l, hC l⟩, fun a ha hd => ?_⟩
  obtain ⟨ζ, rfl⟩ := hK' ha hd
  have h1 (c : Fin (bettiNumber 1 M).toNat → ℝ) : (∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      K ζ = ∑ l, c l • K (η l) + (trivial T ℝ).gradient f) ↔ b.equivFun (z ζ) = c := by
    have h2 := hz (η := ζ) (ζ := ∑ l, c l • η l)
    rw [map_sum, map_sum] at h2
    simp only [map_smul, hη] at h2
    rw [← h2, ← b.equivFun_symm_apply, ← LinearEquiv.eq_symm_apply]
  exact ⟨b.equivFun (z ζ), (h1 _).2 rfl, fun c hc => ((h1 c).1 hc).symm⟩

end FurtherProofs.InstantonKnot.IsEndSystem
