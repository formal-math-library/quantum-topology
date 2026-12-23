/-
Morphisms between the terms of the complex of a crossing without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.CrossingLayer
import Canon.Lemmas.FoamCategories.Invariance.FarSlides
import Canon.Lemmas.FoamCategories.Invariance.InverseMove
import Canon.Lemmas.FoamCategories.Invariance.KilledWords
import Canon.Lemmas.FoamCategories.Invariance.RickardHoms

/-!
# The complex of a crossing without unbounded weights is rigid

Between neighbouring terms of the complex of a crossing there is at most one morphism forwards
and none backwards, the identity of a weight has no idempotents but `0` and `1`, and the complexes
of opposite crossings are inverse once opposite Rickard complexes are.

## Main results

* `FoamCat.eq_zero_killedCrossing_back`, `FoamCat.exists_smul_killedCrossing_next`.
* `FoamCat.eq_zero_or_eq_id_killedWeight`: idempotents of an identity.
* `FoamCat.nonempty_killedCrossing_inverse`: opposite crossings.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex KacMoody QuantumGroup

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

variable {N : ℕ} (x y : Strand N) (over : Bool) {i : Fin (m - 1)} {lam mu : Fin m → ℤ}

/-- A term of the complex of a crossing is the product of divided powers of its pattern. -/
theorem nonempty_killedCrossing_X (h : glReflect i lam = mu) {p : ℤ}
    (hp : (glCrossingShape k x y over i lam).live p) :
    ∃ hw : lam + Udot.wtDiv (glRoot m) ((glCrossingShape k x y over i lam).word p) = mu,
      Nonempty ((killedCrossing k n x y over i lam mu h).1.X p ≅ (toKilled (k := k) n lam mu).obj
        (glDivPowObj ((glCrossingShape k x y over i lam).word p) lam mu hw
          ((glCrossingShape k x y over i lam).qShift p))) :=
  ⟨(glCrossingModel (k := k) x y over i h).weight p hp,
    ⟨(toKilled (k := k) n lam mu).mapIso ((glCrossingModel (k := k) x y over i h).iso p hp)⟩⟩

/-- The other terms of the complex of a crossing are zero. -/
theorem isZero_killedCrossing_X (h : glReflect i lam = mu) {p : ℤ}
    (hp : ¬ (glCrossingShape k x y over i lam).live p) :
    IsZero ((killedCrossing k n x y over i lam mu h).1.X p) :=
  (toKilled (k := k) n lam mu).map_isZero ((glCrossingModel (k := k) x y over i h).isZero p hp)

/-- Without unbounded weights there is no morphism to the term before. -/
theorem eq_zero_killedCrossing_back (h : glReflect i lam = mu) (p : ℤ)
    (f : (killedCrossing k n x y over i lam mu h).1.X (p + 1) ⟶
      (killedCrossing k n x y over i lam mu h).1.X p) : f = 0 := by
  by_cases hp : (glCrossingShape k x y over i lam).live p
  swap
  · exact (isZero_killedCrossing_X x y over h hp).eq_of_tgt _ _
  by_cases hq : (glCrossingShape k x y over i lam).live (p + 1)
  swap
  · exact (isZero_killedCrossing_X x y over h hq).eq_of_src _ _
  obtain ⟨hw, ⟨e⟩⟩ := nonempty_killedCrossing_X (n := n) x y over h hp
  obtain ⟨hw', ⟨e'⟩⟩ := nonempty_killedCrossing_X (n := n) x y over h hq
  subst h
  refine hom_eq_zero_of_iso e' e ?_ f
  cases over
  · simp only [glCrossingShape, BlockShape.shift, glRickardShape, rickardShape] at hp hq ⊢
    refine hom_killed_blocks_eq_zero (k := k) (C := glCartan m) (hQ0 := fun j => glQ_self k j)
      (hQ := glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)
      {nu | ¬ IsBounded n nu} (rickardSign_mul _ _) (rickardSign_mul _ _) ?_
    rw [show (p + 1 + crossingShift x y false).toNat = (p + crossingShift x y false).toNat + 1 by
      omega]
    simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm]
  · simp only [glCrossingShape, BlockShape.shift, glRickardShape, rickardInvShape] at hp hq ⊢
    refine hom_killed_blocks_eq_zero (k := k) (C := glCartan m) (hQ0 := fun j => glQ_self k j)
      (hQ := glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)
      {nu | ¬ IsBounded n nu} (rickardInvSign_mul _ _) (rickardInvSign_mul _ _) ?_
    rw [show (-(p + crossingShift x y true)).toNat =
      (-(p + 1 + crossingShift x y true)).toNat + 1 by omega]
    simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm]

/-- Without unbounded weights there is at most one morphism to the term after. -/
theorem exists_smul_killedCrossing_next (h : glReflect i lam = mu) (p : ℤ)
    (f g : (killedCrossing k n x y over i lam mu h).1.X p ⟶
      (killedCrossing k n x y over i lam mu h).1.X (p + 1)) (hf : f ≠ 0) :
    ∃ r : k, g = r • f := by
  by_cases hp : (glCrossingShape k x y over i lam).live p
  swap
  · exact absurd ((isZero_killedCrossing_X x y over h hp).eq_of_src _ _) hf
  by_cases hq : (glCrossingShape k x y over i lam).live (p + 1)
  swap
  · exact absurd ((isZero_killedCrossing_X x y over h hq).eq_of_tgt _ _) hf
  obtain ⟨hw, ⟨e⟩⟩ := nonempty_killedCrossing_X (n := n) x y over h hp
  obtain ⟨hw', ⟨e'⟩⟩ := nonempty_killedCrossing_X (n := n) x y over h hq
  subst h
  refine exists_smul_of_iso e e' ?_ f g hf
  cases over
  · simp only [glCrossingShape, BlockShape.shift, glRickardShape, rickardShape] at hp hq ⊢
    refine exists_smul_killed_blocks (k := k) (C := glCartan m) (hQ0 := fun j => glQ_self k j)
      (hQ := glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)
      {nu | ¬ IsBounded n nu} (rickardSign_mul _ _) (rickardSign_mul _ _) ?_
    rw [show (p + 1 + crossingShift x y false).toNat = (p + crossingShift x y false).toNat + 1 by
      omega]
    simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm]
  · simp only [glCrossingShape, BlockShape.shift, glRickardShape, rickardInvShape] at hp hq ⊢
    refine exists_smul_killed_blocks (k := k) (C := glCartan m) (hQ0 := fun j => glQ_self k j)
      (hQ := glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)
      {nu | ¬ IsBounded n nu} (rickardInvSign_mul _ _) (rickardInvSign_mul _ _) ?_
    rw [show (-(p + crossingShift x y true)).toNat =
      (-(p + 1 + crossingShift x y true)).toNat + 1 by omega]
    simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm]

/-- The identity of a weight has no idempotents but `0` and `1`. -/
theorem eq_zero_or_eq_id_killedWeight (ψ : 𝟙 (killedWeight (k := k) n lam) ⟶ 𝟙 _)
    (hψ : ψ ≫ ψ = ψ) : ψ = 0 ∨ ψ = 𝟙 _ := by
  have key : ∀ {P : killedWeight (k := k) n lam ⟶ killedWeight n lam},
      P = killedWord n [] lam lam rfl 0 → ∀ φ : P ⟶ P, ∃ r : k, φ = r • 𝟙 P := by
    rintro _ rfl φ
    exact (isTriangular_killedUnit (k := k) (n := n) lam).exists_smul 0 φ
  obtain ⟨r, rfl⟩ := key (killedWord_nil lam).symm ψ
  by_cases h0 : r = 0
  · exact .inl (by rw [h0, zero_smul])
  right
  rw [Linear.smul_comp, Category.id_comp, smul_smul] at hψ
  calc r • 𝟙 (𝟙 (killedWeight (k := k) n lam))
      = r⁻¹ • ((r * r) • 𝟙 (𝟙 (killedWeight (k := k) n lam))) := by
        rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    _ = _ := by rw [hψ, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- The complex of a crossing is the shifted Rickard complex. -/
theorem nonempty_killedCrossing_shifted (h : glReflect i lam = mu) :
    Nonempty ((killedCrossing k n x y over i lam mu h).1 ≅
      (killedShifted (killedRickard (k := k) n i lam mu h over) (crossingShift x y over)).1) := by
  subst h
  have e : glCrossingComplex (k := k) x y over i lam (glReflect i lam) =
      rickardShifted i lam over (crossingShift x y over) := by
    rw [glCrossingComplex, dif_pos rfl]
  refine ⟨eqToIso (congrArg (fun J => ((toKilled (k := k) n lam
    (glReflect i lam)).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) e) ≪≫
      HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun a b _ => ?_⟩
  refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  exact ((toKilled (k := k) n lam (glReflect i lam)).map_units_smul
    (r := (crossingShift x y over).negOnePow) (R := ℤ) _).symm

/-- **Opposite crossings are inverse** once the opposite Rickard complexes are. -/
theorem nonempty_killedCrossing_inverse (h : glReflect i lam = mu) (h' : glReflect i mu = lam)
    (hpair : Nonempty (HomotopyEquiv (killedCrossingPair k n i over lam).1
      (identityComplex (killedWeight n lam)).1)) :
    Nonempty (HomotopyEquiv (hcompComplex (killedCrossing k n x y over i lam mu h)
        (killedCrossing k n y x (!over) i mu lam h')).1
      (identityComplex (killedWeight (k := k) n lam)).1) := by
  obtain ⟨e₁⟩ := nonempty_killedCrossing_shifted (k := k) (n := n) x y over h
  obtain ⟨e₂⟩ := nonempty_killedCrossing_shifted (k := k) (n := n) y x (!over) h'
  obtain ⟨e₃⟩ := nonempty_hcompComplex_killedShifted
    (killedRickard (k := k) n i lam mu h over) (killedRickard n i mu lam h' (!over))
    (crossingShift_add_swap x y over)
  obtain ⟨e₄⟩ := hpair
  subst h
  exact ⟨((hcompComplexHomotopyEquiv (.ofIso e₁) (.ofIso e₂)).trans (.ofIso e₃)).trans e₄⟩

end FoamCat

end
