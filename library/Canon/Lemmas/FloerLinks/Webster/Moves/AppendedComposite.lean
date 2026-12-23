/-
Derived tensor products through a crossing inside a box with strands beside it.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BesideTor
import Canon.Lemmas.FloerLinks.Webster.Moves.CutBimoduleResolution
import Canon.Lemmas.FloerLinks.Webster.Moves.ResolvedBimodules

/-!
# A crossing inside a box, on derived categories

Let the bimodule `X` of two blocks be the box `L` with strands beside it, `Y` the crossing `B` of
the box followed by strands beside it and `X'` the crossed box `L'` with the strands. If a cut
resolution of `L` tensored with `B` has `L'`, shifted by `a`, as its only homology, at the cut
`t`, then the derived tensor product with `X` followed by that with `Y` is the derived tensor
product with `X'` followed by the shift `(a)[t]`.

## Main results

* `FloerLinks.Webster.BoxBeside.nonempty_derivedTensor_comp_shift_iso`
-/

universe u v

open CategoryTheory Limits MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

noncomputable section

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
  {ls'' : Fin l'' → I → ℕ} {ν'' : Multiset I}
  {P P' : Type max u v} [Ring P] [Algebra k P] [Ring P'] [Algebra k P']
  {𝒟 : ℤ → Submodule k P} {𝒟' : ℤ → Submodule k P'} [GradedAlgebra 𝒟] [GradedAlgebra 𝒟']
  {ι : P →ₙₐ[k] TensorProductAlgebra Q ls' ν'} {ι' : P' →ₙₐ[k] TensorProductAlgebra Q ls'' ν''}
  {L : RightGradedModuleCat 𝒟 ℤ} {L' : RightGradedModuleCat 𝒟' ℤ}
  {X : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  {X' : GradedBimodule (grading C Q D ls ν) (grading C Q D ls'' ν'') ℤ}
  {B : GradedBimodule 𝒟 𝒟' ℤ} {Y : GradedBimodule (grading C Q D ls' ν') (grading C Q D ls'' ν'') ℤ}

namespace BoxBeside

/-- **A crossing inside a box with strands beside it**: if a cut resolution of the box has, after
tensoring with the crossing, the crossed box shifted by `a` as its only homology at the cut `t`,
the derived tensor product with the box followed by that with the crossing is the one with the
crossed box followed by the shift `(a)[t]`. -/
theorem nonempty_derivedTensor_comp_shift_iso (hX : BoxBeside ι L X)
    (hX' : BoxBeside ι' L' X') (hY : CrossBeside ι ι' B Y)
    (hι : ∀ n, ∀ p ∈ 𝒟 n, ι p ∈ grading C Q D ls' ν' n)
    (hι' : ∀ n, ∀ p ∈ 𝒟' n, ι' p ∈ grading C Q D ls'' ν'' n)
    [Module.Projective P (BesideStrip ι)] [Module.Projective P' (BesideStrip ι')]
    (hrest : ∀ x, ∃ c c', IsRestPair hX hX' hY x c c') {t : ℕ} (R₀ : RightCutResolution L t)
    (hTor : IsTorAcyclic P (R₀.term t) B.carrier) (hex : R₀.IsExactBelow B.carrier) (a : ℤ)
    (φ : L' →ₗ[P'ᵐᵒᵖ] BalancedTensorProduct P (R₀.term t) B.carrier) (hφ : Function.Injective φ)
    (hφr : Set.range φ = R₀.cycles B.carrier t)
    (hφd : ∀ z, ∀ x ∈ L'.deg z, φ x ∈ tensorDeg B (R₀.term t) (z - a))
    (hres : HasUpperResolutions C Q D ls ν) (hres' : HasUpperResolutions C Q D ls' ν')
    {KX : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {KY : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    {KX' : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hKX : IsDerivedTensor X KX) (hKY : IsDerivedTensor Y KY) (hKX' : IsDerivedTensor X' KX') :
    Nonempty (KX ⋙ KY ≅ KX' ⋙ shift C Q D ls'' ν'' a t) := by
  classical
  have := finite_block C Q ls ν
  have := finite_block C Q ls' ν'
  let ψ := TensorProductAlgebra.flipHom Q ls' (ν := ν')
  have hinv := TensorProductAlgebra.flip_flip Q ls' (ν := ν')
  obtain ⟨W, ε, hW, hWfin, hsub, hproj, hsurj, h₀, hpos⟩ :=
    exists_cutBimoduleResolution ψ (unop_flipHom_mem C Q D) hinv X hKX.1 t
  let S := BimoduleCutResolution.ofLeft ψ (unop_flipHom_mem C Q D) hinv ε hW hsub hproj hsurj h₀
    hpos
  have : ∀ q, Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (termBimodule W q).carrier) := fun q => by
    have := hWfin q
    exact finite_bimoduleOfLeft ψ (unop_flipHom_mem C Q D) (W.X q)
  have hbelow := hX.isExactBelow hι hY R₀ S hex
  obtain ⟨ζ, hζinj, hζr⟩ := hX.exists_cycles_hom hι hY R₀ S hX' hι' (-a) hrest φ hφ hφr
    fun z x hx => by rw [← sub_eq_add_neg]; exact hφd z x hx
  have hzero : ∀ q : ℤ, q < 0 ∨ (t : ℤ) < q →
      ∀ y : BalancedTensorProduct (TensorProductAlgebra Q ls' ν') (termBimodule W q).carrier
        Y.carrier, y = 0 := fun q hq y => by
    have : Subsingleton (termBimodule W q).carrier := hsub q hq
    induction y using tmulHom_induction with
    | zero => rfl
    | tmul w y => rw [Subsingleton.elim w 0, map_zero, AddMonoidHom.zero_apply]
    | add y y' hy hy' => exact (congrArg₂ (· + ·) hy hy').trans (add_zero _)
  refine nonempty_derivedTensor_comp_shift_iso_of_resolution (P := X') W t a hres hres' hsub S.aug
    (fun x => S.exact_aug.apply_apply_eq_zero x) hsurj h₀ hpos (fun q h0 hq => ?_)
    (fun i j m hi hm hj y hy => ?_) ζ.1 ζ.2.1 ζ.2.2.1
    (fun n x hx => ζ.2.2.2 (n - a) x (by
      show x ∈ X'.deg (n - a - -a)
      rwa [sub_neg_eq_add, sub_add_cancel]))
    hζinj (fun m hm y => ?_) hKX hKY hKX'
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rcases (Int.ofNat_le.1 hq).lt_or_eq with hn | rfl
    · have : Module.Projective (TensorProductAlgebra Q ls' ν')ᵐᵒᵖ (termBimodule W n).carrier :=
        hproj n hn
      exact isTorAcyclic_of_projective_left
    · exact hX.isTorAcyclic_term hι hY R₀ S hTor
  · by_cases hj' : j < 0 ∨ (t : ℤ) < j
    · exact ⟨0, (map_zero _).trans (hzero j hj' y).symm⟩
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
      obtain rfl : i = ((n + 1 : ℕ) : ℤ) := by omega
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hbelow.1 (by omega) y
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        obtain rfl : m = (n : ℤ) := by omega
        exact (hbelow.2 n (by omega) y).1 hy
  · refine Iff.trans ?_ (Set.ext_iff.1 hζr y).symm
    rcases t with _ | s
    · exact iff_of_true (hzero m (Or.inl (by omega)) _) trivial
    · obtain rfl : m = (s : ℤ) := by omega
      rfl

end BoxBeside

end FloerLinks.Webster

end
