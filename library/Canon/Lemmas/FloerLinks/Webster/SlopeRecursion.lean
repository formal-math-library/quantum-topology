/-
Slope one from a periodic decomposition of the modules of a block.
-/
import Canon.Lemmas.FloerLinks.Homology.ExtTriangle
import Canon.Lemmas.FloerLinks.Webster.SlopeCovers

/-!
# Slope one from a periodic decomposition

Let every module that vanishes up to `m` sit in a triangle between a complex of projectives of
slope `D` and a module, shifted by `q > 0`, that vanishes up to `m + s` with `q D ≤ s`.  By
induction on the degree of `Ext` into the simple modules the block then has resolutions in `C↑`.

## Main results

* `FloerLinks.Webster.eq_zero_of_isLow_isBelow`
* `FloerLinks.Webster.hasUpperResolutions_of_triangles`
-/

universe w u v

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

variable {C Q D ls ν} in
/-- A module vanishing up to a degree has no map to one vanishing above it. -/
theorem eq_zero_of_isLow_isBelow {a b : ℤ} (hab : b ≤ a) {X Y : Mod C Q D ls ν}
    (hX : IsLow C Q D ls ν a X) (hY : IsBelow C Q D ls ν b Y) (f : X ⟶ Y) : f = 0 := by
  refine ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x => ?_)
  induction x using GradedModule.induction_of_isInternal X.obj.isInternal with
  | zero => simp
  | homogeneous j x hx =>
    rcases le_or_gt j a with hj | hj
    · rw [hX j hj, AddSubgroup.mem_bot] at hx
      rw [hx, map_zero, map_zero]
    · have h := f.hom.2 j x hx
      rw [hY j (by omega), AddSubgroup.mem_bot] at h
      exact h
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Slope one from a periodic decomposition.** The block has resolutions in `C↑` if every
module that vanishes up to `m` is the middle of a triangle on a complex of projectives whose term
of degree `-p` vanishes up to `m - c + p D` and the shift by `q > 0` of a module that vanishes up
to `m + s`, with `q D ≤ s`. -/
theorem hasUpperResolutions_of_triangles [HasDerivedCategory.{w} (Mod C Q D ls ν)] {q : ℕ}
    {s c : ℤ} (hq : 0 < q) (hs : (q : ℤ) * D ≤ s)
    (h : ∀ (m : ℤ) (M : Mod C Q D ls ν), IsLow C Q D ls ν m M →
      ∃ (Y : Mod C Q D ls ν) (R : CochainComplex (Mod C Q D ls ν) ℤ) (n : ℤ)
        (T : Triangle (DerivedCategory (Mod C Q D ls ν))), IsLow C Q D ls ν (m + s) Y ∧
          R.IsStrictlyLE n ∧ (∀ i, Projective (R.X i)) ∧
          (∀ p : ℤ, IsLow C Q D ls ν (m - c + p * D) (R.X (-p))) ∧ T ∈ distTriang _ ∧
          Nonempty (DerivedCategory.Q.obj R ≅ T.obj₁) ∧
          Nonempty ((DerivedCategory.singleFunctor _ 0).obj M ≅ T.obj₂) ∧
          Nonempty (((DerivedCategory.singleFunctor _ 0).obj Y)⟦(q : ℤ)⟧ ≅ T.obj₃)) :
    HasUpperResolutions C Q D ls ν := by
  let := HasExt.standard (Mod C Q D ls ν)
  refine hasUpperResolutions_of_subsingleton_ext C Q D ls ν c fun m M hM p => ?_
  induction p using Nat.strong_induction_on generalizing m M with
  | h p ih =>
    intro N hN
    obtain ⟨Y, R, n, T, hY, _, _, hR, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := h m M hM
    refine subsingleton_ext_of_triangle hT R n e₁ e₂ e₃
      (eq_zero_of_isLow_isBelow le_rfl (hR p) hN.2) fun hqp =>
        ih (p - q) (by omega) (m + s) Y hY N ⟨hN.1, fun j hj => hN.2 j ?_⟩
    have e : ((p - q : ℕ) : ℤ) * D = (p : ℤ) * D - (q : ℤ) * D := by
      rw [Nat.cast_sub hqp, sub_mul]
    rw [e] at hj
    omega

end FloerLinks.Webster

end
