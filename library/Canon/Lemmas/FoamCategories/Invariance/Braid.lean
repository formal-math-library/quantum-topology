/-
The braid relation of Rickard complexes beside a spare label.
-/
import Canon.Lemmas.FoamCategories.Invariance.BraidSlide

/-!
# The braid relation

Let `b = a + 1` and let a label `n` stand further right.  The terms of `T_a` slide through
`T_b T_a` onto those of `T_b`, and the complex of `T_b` is rigid, so `T_a T_b T_a ≃ T_b T_a T_b`;
the relation for the opposite complexes follows as inverses are unique.

## Main results

* `FoamCat.nonempty_rickard_braid`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- There is no morphism to the term before in a Rickard complex without unbounded weights. -/
theorem eq_zero_killedRickard_back (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    (h : glReflect i lam = mu) (p : ℤ)
    (f : (killedRickard (k := k) n i lam mu h false).1.X (p + 1) ⟶
      (killedRickard (k := k) n i lam mu h false).1.X p) : f = 0 := by
  by_cases hp : 0 ≤ p
  swap
  · exact ((nonempty_killedRickard_X (k := k) (n := n) i h p).1 hp).eq_of_tgt _ _
  obtain ⟨hw, ⟨e⟩⟩ := (nonempty_killedRickard_X (k := k) (n := n) i h p).2 hp
  obtain ⟨hw', ⟨e'⟩⟩ := (nonempty_killedRickard_X (k := k) (n := n) i h (p + 1)).2 (by omega)
  subst h
  refine hom_eq_zero_of_iso e' e ?_ f
  generalize hq : (p + 1).toNat = q at hw' e' ⊢
  obtain rfl : q = p.toNat + 1 := by omega
  refine hom_killed_blocks_eq_zero (k := k) (C := glCartan m) (hQ0 := fun j => glQ_self k j)
    (hQ := glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)
    {nu | ¬ IsBounded n nu} (rickardSign_mul _ _) (rickardSign_mul _ _) ?_
  simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm]

/-- There is at most one morphism to the term after in a Rickard complex without unbounded
weights. -/
theorem exists_smul_killedRickard_next (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    (h : glReflect i lam = mu) (p : ℤ)
    (f g : (killedRickard (k := k) n i lam mu h false).1.X p ⟶
      (killedRickard (k := k) n i lam mu h false).1.X (p + 1)) (hf : f ≠ 0) :
    ∃ r : k, g = r • f := by
  by_cases hp : 0 ≤ p
  swap
  · exact absurd (((nonempty_killedRickard_X (k := k) (n := n) i h p).1 hp).eq_of_src _ _) hf
  obtain ⟨hw, ⟨e⟩⟩ := (nonempty_killedRickard_X (k := k) (n := n) i h p).2 hp
  obtain ⟨hw', ⟨e'⟩⟩ := (nonempty_killedRickard_X (k := k) (n := n) i h (p + 1)).2 (by omega)
  subst h
  refine exists_smul_of_iso e e' ?_ f g hf
  generalize hq : (p + 1).toNat = q at hw' e' ⊢
  obtain rfl : q = p.toNat + 1 := by omega
  refine exists_smul_killed_blocks (k := k) (C := glCartan m) (hQ0 := fun j => glQ_self k j)
    (hQ := glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)
    {nu | ¬ IsBounded n nu} (rickardSign_mul _ _) (rickardSign_mul _ _) ?_
  simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm]

/-- Composites of three invertible complexes are invertible. -/
theorem nonempty_hcompComplex_inverse_three {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
    [LocallyPreadditive B] {w x y z : B} {K : BoundedHomComplex w x} {L : BoundedHomComplex x y}
    {M : BoundedHomComplex y z} {K' : BoundedHomComplex x w} {L' : BoundedHomComplex y x}
    {M' : BoundedHomComplex z y}
    (hK : Nonempty (HomotopyEquiv (hcompComplex K K').1 (identityComplex w).1))
    (hL : Nonempty (HomotopyEquiv (hcompComplex L L').1 (identityComplex x).1))
    (hM : Nonempty (HomotopyEquiv (hcompComplex M M').1 (identityComplex y).1)) :
    Nonempty (HomotopyEquiv
      (hcompComplex (hcompComplex K (hcompComplex L M)) (hcompComplex M' (hcompComplex L' K'))).1
      (identityComplex w).1) := by
  obtain ⟨hK⟩ := hK
  obtain ⟨hL⟩ := hL
  obtain ⟨hM⟩ := hM
  obtain ⟨h₂⟩ := nonempty_hcompComplex_inverse hL hM
  obtain ⟨h₃⟩ := nonempty_hcompComplex_inverse hK h₂
  exact ⟨(hcompComplexHomotopyEquiv (K := hcompComplex K (hcompComplex L M)) (.refl _)
    (HomotopyEquiv.ofIso (hcompComplexAssociator M' L' K').symm)).trans h₃⟩

/-- Inverses of homotopy equivalent complexes are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_inverse {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
    [LocallyPreadditive B] {x y : B} {K L : BoundedHomComplex x y}
    {K' L' : BoundedHomComplex y x}
    (hK : Nonempty (HomotopyEquiv (hcompComplex K K').1 (identityComplex x).1))
    (hL : Nonempty (HomotopyEquiv (hcompComplex L' L).1 (identityComplex y).1))
    (h : Nonempty (HomotopyEquiv K'.1 L'.1)) : Nonempty (HomotopyEquiv K.1 L.1) := by
  obtain ⟨hK⟩ := hK
  obtain ⟨hL⟩ := hL
  obtain ⟨h⟩ := h
  refine ⟨(HomotopyEquiv.ofIso (hcompComplexSingleIso K (𝟙 y) ≪≫ (NatIso.mapHomologicalComplex
    (NatIso.ofComponents (fun W => ρ_ W) fun η => rightUnitor_naturality η) _).app _ ≪≫
      (Functor.mapHomologicalComplexIdIso _ _).app _)).symm.trans ?_⟩
  refine (hcompComplexHomotopyEquiv (K := K) (.refl _)
    (((hcompComplexHomotopyEquiv h (.refl _)).trans hL).symm)).trans ?_
  refine (HomotopyEquiv.ofIso (hcompComplexAssociator K K' L).symm).trans ?_
  exact (hcompComplexHomotopyEquiv hK (.refl _)).trans (.ofIso (hcompComplexLeftUnitor L))

/-- The braid relation of the complexes `T_a`, `T_b` themselves. -/
theorem nonempty_rickard_braid_false (a b : Fin (m - 1))
    (hab : (a : ℕ) + 1 = b) (lam l₁ l₂ l₁' l₂' mu : Fin m → ℤ)
    (h₁ : glReflect a lam = l₁) (h₂ : glReflect b l₁ = l₂) (h₃ : glReflect a l₂ = mu)
    (h₁' : glReflect b lam = l₁') (h₂' : glReflect a l₁' = l₂') (h₃' : glReflect b l₂' = mu)
    (hr : ∃ r : Fin m, (b : ℕ) + 1 < r ∧ lam r = n) :
    Nonempty (HomotopyEquiv
      (hcompComplex (killedRickard (k := k) n a lam l₁ h₁ false)
        (hcompComplex (killedRickard n b l₁ l₂ h₂ false)
          (killedRickard n a l₂ mu h₃ false))).1
      (hcompComplex (killedRickard (k := k) n b lam l₁' h₁' false)
        (hcompComplex (killedRickard n a l₁' l₂' h₂' false)
          (killedRickard n b l₂' mu h₃' false))).1) := by
  obtain ⟨r, hr, hlam⟩ := hr
  subst h₁ h₂ h₁' h₂'
  subst h₃
  have hlam' : glReflect a lam r = n := by rw [glReflect_apply_of_gt a _ r (by omega)]; exact hlam
  have hσ : glReflect a (glReflect b lam) r = n := by
    rw [glReflect_glReflect_apply hab lam r hr]; exact hlam
  obtain ⟨X', ⟨eX⟩, ⟨eX'⟩⟩ :=
    exists_inverse_braidPair (k := k) (n := n) hab (glReflect a lam) r hr hlam'
  obtain ⟨Y', ⟨eY⟩, ⟨eY'⟩⟩ := exists_inverse_braidPair (k := k) (n := n) hab lam r hr hlam
  obtain ⟨Ti, ⟨eT⟩, ⟨eTi⟩⟩ := exists_inverse_killedRickard (crossingPairsCommute (k := k)) a false
    (lam := lam) rfl r (by omega) hlam
  obtain ⟨Ti', ⟨eT'⟩, ⟨eTi'⟩⟩ :=
    exists_inverse_killedRickard (crossingPairsCommute (k := k)) b false h₃' r hr hσ
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_slide (k := k) eX eX' eY eY' eT eTi eT' eTi'
    (nonempty_slide_rickardTerm hab r hr lam hlam h₃') eq_zero_or_eq_id_killedWeight
    (eq_zero_killedRickard_back b h₃') (exists_smul_killedRickard_next b h₃')
  exact ⟨e.trans (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _))⟩

/-- **The braid relation** of the Rickard complexes `T_a`, `T_b`, `b = a + 1`, beside a spare
label. -/
theorem nonempty_rickard_braid (a b : Fin (m - 1))
    (hab : (a : ℕ) + 1 = b) (inverse : Bool) (lam l₁ l₂ l₁' l₂' mu : Fin m → ℤ)
    (h₁ : glReflect a lam = l₁) (h₂ : glReflect b l₁ = l₂) (h₃ : glReflect a l₂ = mu)
    (h₁' : glReflect b lam = l₁') (h₂' : glReflect a l₁' = l₂') (h₃' : glReflect b l₂' = mu)
    (hr : ∃ r : Fin m, (b : ℕ) + 1 < r ∧ lam r = n) :
    Nonempty (HomotopyEquiv
      (hcompComplex (killedRickard (k := k) n a lam l₁ h₁ inverse)
        (hcompComplex (killedRickard n b l₁ l₂ h₂ inverse)
          (killedRickard n a l₂ mu h₃ inverse))).1
      (hcompComplex (killedRickard (k := k) n b lam l₁' h₁' inverse)
        (hcompComplex (killedRickard n a l₁' l₂' h₂' inverse)
          (killedRickard n b l₂' mu h₃' inverse))).1) := by
  cases inverse
  · exact nonempty_rickard_braid_false a b hab _ _ _ _ _ _ h₁ h₂ h₃ h₁' h₂' h₃' hr
  obtain ⟨r, hr, hlam⟩ := hr
  have back : ∀ {i : Fin (m - 1)} {x y : Fin m → ℤ}, glReflect i x = y → glReflect i y = x :=
    fun h => h ▸ glReflect_glReflect _ _
  have hl₁ : l₁ r = n := by rw [← h₁, glReflect_apply_of_gt a _ r (by omega)]; exact hlam
  have hl₂ : l₂ r = n := by rw [← h₂, glReflect_apply_of_gt b _ r hr]; exact hl₁
  have hmu : mu r = n := by rw [← h₃, glReflect_apply_of_gt a _ r (by omega)]; exact hl₂
  have hl₁' : l₁' r = n := by rw [← h₁', glReflect_apply_of_gt b _ r hr]; exact hlam
  have hl₂' : l₂' r = n := by rw [← h₂', glReflect_apply_of_gt a _ r (by omega)]; exact hl₁'
  have hK := nonempty_hcompComplex_inverse_three
    (nonempty_killedRickard_inverse (crossingPairsCommute (k := k))
      a true h₁ (back h₁) r (by omega) hlam)
    (nonempty_killedRickard_inverse (crossingPairsCommute (k := k)) b true h₂ (back h₂) r hr hl₁)
    (nonempty_killedRickard_inverse (crossingPairsCommute (k := k))
      a true h₃ (back h₃) r (by omega) hl₂)
  have hL := nonempty_hcompComplex_inverse_three
    (nonempty_killedRickard_inverse (crossingPairsCommute (k := k)) b false (back h₃') h₃' r hr hmu)
    (nonempty_killedRickard_inverse (crossingPairsCommute (k := k))
      a false (back h₂') h₂' r (by omega) hl₂')
    (nonempty_killedRickard_inverse (crossingPairsCommute (k := k))
      b false (back h₁') h₁' r hr hl₁')
  refine nonempty_homotopyEquiv_of_inverse hK hL ?_
  exact nonempty_rickard_braid_false a b hab _ _ _ _ _ _ (back h₃) (back h₂) (back h₁)
    (back h₃') (back h₂') (back h₁') ⟨r, hr, hmu⟩

end FoamCat

end
