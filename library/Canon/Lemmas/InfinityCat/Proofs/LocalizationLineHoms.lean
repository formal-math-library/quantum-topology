import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationExt

/-!
# Maps between shifts of an object with extensions on lines

Let `H` be the functor on complexes of a localisation at quasi-isomorphisms over a field `R` and
`K` a complex isomorphic to an object `M` in degree `0`.  If the endomorphisms of `M` are a line,
`r ↦ H (r • 𝟙)` is bijective on endomorphisms of `H K`; if some `Ext^n (M, M)` is a line, some
`ε : H K ⟶ (H K)⟦n⟧` is a basis over them; where extensions vanish so do the maps.

## Main results

* `InfinityCat.exists_bijective_map_smul_comp`: a basis in a degree;
* `InfinityCat.bijective_map_smul`: endomorphisms;
* `InfinityCat.subsingleton_shift_hom`: vanishing.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityFoundations
open CategoryTheory.Abelian
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace InfinityCat

variable {A : Type (u + 1)} [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A]
  {C : SSet.{u + 1}} [Quasicategory C] (hC : IsStableCategory C)
  [Preadditive (hoFunctor.obj C)] [HasShift (hoFunctor.obj C) ℤ]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  {L : nerve (CochainComplex A ℤ) ⟶ C}
  (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
  {H : CochainComplex A ℤ ⥤ hoFunctor.obj C}
  (hH : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L) = H)
  {K : CochainComplex A ℤ} {M : A}
  (e : K ≅ (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M)
  {R : Type u} [Field R] [Linear R A] [HasExt.{u} A]

include hC φ hL hH e in
/-- **A line of extensions is a basis of maps to a shift.** -/
theorem exists_bijective_map_smul_comp (n : ℕ)
    (h : ∃ x : Ext M M n, Function.Bijective fun r : R => r • x) :
    ∃ ε : H.obj K ⟶ (H.obj K)⟦(n : ℤ)⟧,
      Function.Bijective fun r : R => H.map (r • 𝟙 K) ≫ ε := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨β, hβ⟩ := exists_ext_equiv_of_isLocalizationAt hC φ hL hH e (R := R) n
  refine ⟨β.symm x, ?_⟩
  rw [show (fun r : R => H.map (r • 𝟙 K) ≫ β.symm x) = β.symm ∘ fun r => r • x from
    funext fun r => β.injective (by simp [hβ])]
  exact β.symm.bijective.comp hx

include hC φ hL hH e in
/-- **A line of endomorphisms is that of the scalars.** -/
theorem bijective_map_smul (h : ∃ x : Ext M M 0, Function.Bijective fun r : R => r • x) :
    Function.Bijective fun r : R => H.map (r • 𝟙 K) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨β, hβ⟩ := exists_ext_equiv_of_isLocalizationAt hC φ hL hH e (R := R) 0
  let z : H.obj K ≅ (H.obj K)⟦((0 : ℕ) : ℤ)⟧ :=
    ((shiftFunctorZero' _ ((0 : ℕ) : ℤ) rfl).app (H.obj K)).symm
  obtain ⟨r₀, hr₀⟩ := hx.2 (β z.hom)
  dsimp only at hr₀
  have hne : r₀ ≠ 0 := fun h₀ => by
    rw [h₀, zero_smul] at hr₀
    have hz : z.hom = 0 := β.injective (by rw [← hr₀, map_zero])
    have hs : Subsingleton (H.obj K ⟶ (H.obj K)⟦((0 : ℕ) : ℤ)⟧) :=
      subsingleton_of_forall_eq 0 fun f => by
        calc f = z.hom ≫ z.inv ≫ f := (z.hom_inv_id_assoc f).symm
          _ = 0 := by rw [hz, zero_comp]
    have : (1 : R) = 0 := hx.1 (β.symm.injective (Subsingleton.elim _ _))
    exact one_ne_zero this
  have key : (fun f : H.obj K ⟶ H.obj K => β (f ≫ z.hom)) ∘ (fun r : R => H.map (r • 𝟙 K)) =
      (fun r => r • x) ∘ fun r => r * r₀ := funext fun r => by
    simp only [Function.comp_apply, hβ, ← hr₀, smul_smul]
  refine (Function.Bijective.of_comp_iff' (β.bijective.comp
    (Iso.homCongr (Iso.refl _) z).bijective |> fun h => by simpa [Function.comp_def] using h) _).1 ?_
  rw [key]
  exact hx.comp (mulRight_bijective₀ r₀ hne)

variable (R)

include hC φ hL hH e R in
/-- **No maps where there are no extensions.** -/
theorem subsingleton_shift_hom {n : ℤ}
    (h : ∀ m : ℕ, (m : ℤ) = -n → Subsingleton (Ext M M m)) :
    Subsingleton ((H.obj K)⟦n⟧ ⟶ H.obj K) := by
  have hs : Subsingleton (H.obj K ⟶ (H.obj K)⟦-n⟧) := by
    rcases lt_or_ge (-n) 0 with hn | hn
    · exact subsingleton_hom_shift_of_isLocalizationAt hC φ hL hH e hn
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -n := ⟨(-n).toNat, Int.toNat_of_nonneg hn⟩
      obtain ⟨β, -⟩ := exists_ext_equiv_of_isLocalizationAt hC φ hL hH e (R := R) m
      have := h m hm
      rw [← hm]
      exact β.toEquiv.subsingleton
  let b : (H.obj K)⟦n⟧⟦-n⟧ ≅ H.obj K :=
    (shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app (H.obj K)
  exact ((Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor (hoFunctor.obj C) (-n))).homEquiv.trans
      (Iso.homCongr b (Iso.refl _))).subsingleton

end InfinityCat

end
