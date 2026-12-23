/-
Quasi-coherent sheaves on the spaces of flags of ideals.
-/
import Canon.Lemmas.Supplements.FunctorHomology
import Canon.Lemmas.FurtherNotions.HilbertAction.Subsheaves

/-!
# Quasi-coherent sheaves

The coherent sheaves without the condition of finiteness.  They are closed under finite products and
under the homology of complexes.

## Main definitions and results

* `Supplements.HilbertKTheory.IsQuasiCoherent F`: the condition.
* `Supplements.HilbertKTheory.IsQuasiCoherent.homology`,
  `Supplements.HilbertKTheory.IsQuasiCoherent.pi`: homology and products.
-/

noncomputable section

open CategoryTheory Limits

-- the zero morphisms of the additive structure
attribute [local instance 2000] Preadditive.preadditiveHasZeroMorphisms

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {F : Site s ⥤ ModuleCat.{0} ℂ} {A B C : Site s}

/-- A **quasi-coherent sheaf**: the maps are linear in the functions, the sections on a smaller
chart are fractions, and a section that vanishes there is killed by an invertible function. -/
structure IsQuasiCoherent (F : Site s ⥤ ModuleCat.{0} ℂ) : Prop where
  linear {A B : Site s} (c : ℂ) (f g h : A ⟶ B) (hfg : Hom.fn h = c • Hom.fn f + Hom.fn g) :
    F.map h = c • F.map f + F.map g
  exists_eq {A B : Site s} {ρ : A ⟶ B} (hρ : Hom.fn ρ = 1) (y : F.obj B) :
    ∃ (A' : Site s) (k : A ⟶ A') (x : F.obj A'), InvertibleOn k B ∧
      ∀ {C : Site s} (f : A' ⟶ C) (g : B ⟶ C), k ≫ f = ρ ≫ g → F.map f x = F.map g y
  exists_map_eq_zero {A B : Site s} {ρ : A ⟶ B} (hρ : Hom.fn ρ = 1) {x : F.obj A}
    (hx : F.map ρ x = 0) : ∃ (A' : Site s) (k : A ⟶ A'), InvertibleOn k B ∧ F.map k x = 0

theorem IsCoherent.isQuasiCoherent (hF : IsCoherent F) : IsQuasiCoherent F where
  linear := hF.linear
  exists_eq := hF.exists_eq
  exists_map_eq_zero := hF.exists_map_eq_zero

theorem IsQuasiCoherent.isLinear (hF : IsQuasiCoherent F) : IsLinear F := ⟨hF.linear⟩

/-- The homology of a complex of quasi-coherent sheaves is quasi-coherent. -/
theorem IsQuasiCoherent.homology {S : ShortComplex (Site s ⥤ ModuleCat.{0} ℂ)}
    (h₁ : IsQuasiCoherent S.X₁) (h₂ : IsQuasiCoherent S.X₂) (h₃ : IsQuasiCoherent S.X₃) :
    IsQuasiCoherent S.homology where
  linear {A B} c f g h hfg := ModuleCat.hom_ext <| LinearMap.ext fun y => by
    obtain ⟨x, hx⟩ := exists_hasClass y
    have h1 : S.X₂.map h x = c • S.X₂.map f x + S.X₂.map g x := by
      rw [h₂.linear c f g h hfg]
      rfl
    have h2 := (hx.map h).sub (((hx.map f).smul c).add (hx.map g))
    rw [h1, sub_self] at h2
    exact sub_eq_zero.1 (h2.eq_zero_iff.2 ⟨0, map_zero _⟩)
  exists_eq {A B} ρ hρ y := by
    obtain ⟨z, hz⟩ := exists_hasClass y
    obtain ⟨A', k, x, hk, hx⟩ := h₂.exists_eq hρ z
    obtain ⟨w, ρ', g', hsq, hρ', -⟩ := hk.exists_square ρ
    have h0 : S.X₃.map ρ' (S.g.app A' x) = 0 := by
      rw [← app_map, hx ρ' g' hsq, app_map, hz.g_eq_zero, map_zero]
    obtain ⟨A'', k', hk', h1⟩ := h₃.exists_map_eq_zero (hρ'.trans hρ) h0
    rw [← app_map] at h1
    obtain ⟨y', hy'⟩ := exists_hasClass_of_eq_zero h1
    refine ⟨A'', k ≫ k', y', hk.comp hk', fun f g h => ?_⟩
    have h2 := (hy'.map f).sub (hz.map g)
    rw [map_map, hx (k' ≫ f) g (by rw [← h, Category.assoc]), sub_self] at h2
    exact sub_eq_zero.1 (h2.eq_zero_iff.2 ⟨0, map_zero _⟩)
  exists_map_eq_zero {A B} ρ hρ y hy := by
    obtain ⟨z, hz⟩ := exists_hasClass y
    obtain ⟨t, ht⟩ := (hz.map ρ).eq_zero_iff.1 hy
    obtain ⟨A', k, x, hk, hx⟩ := h₁.exists_eq hρ t
    obtain ⟨w, ρ', g', hsq, hρ', -⟩ := hk.exists_square ρ
    have h0 : S.X₂.map ρ' (S.X₂.map k z - S.f.app A' x) = 0 := by
      rw [map_sub, ← app_map, hx ρ' g' hsq, app_map, ht, map_map, map_map, hsq, sub_self]
    obtain ⟨A'', k', hk', h1⟩ := h₂.exists_map_eq_zero (hρ'.trans hρ) h0
    refine ⟨A'', k ≫ k', hk.comp hk', (hz.map (k ≫ k')).eq_zero_iff.2 ⟨S.X₁.map k' x, ?_⟩⟩
    rw [map_sub, sub_eq_zero, map_map] at h1
    rw [h1, app_map]

/-- Finitely many multiplications have a common multiple. -/
theorem exists_common_of_finite {ι : Type} [Finite ι] (hAB : A.chart ⊆ B.chart)
    {A' : ι → Site s} {k : ∀ i, A ⟶ A' i} (hk : ∀ i, InvertibleOn (k i) B) :
    ∃ (C : Site s) (k' : A ⟶ C), InvertibleOn k' B ∧ ∀ i, ∃ l : A' i ⟶ C, k i ≫ l = k' := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨C, k', hk', hl⟩ := ih fun i => hk (e i)
    refine ⟨C, k', hk', fun i => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    exact hl i
  | h_empty => exact ⟨A, 𝟙 A, ⟨subset_refl _, hAB, by simp⟩, fun i => i.elim⟩
  | h_option ih =>
    obtain ⟨C, k', hk', hl⟩ := ih fun i => hk (some i)
    obtain ⟨D, m, m', h, hm, -⟩ := hk'.exists_common (hk none)
    refine ⟨D, k' ≫ m, hk'.comp hm, fun i => ?_⟩
    cases i with
    | none => exact ⟨m', h.symm⟩
    | some i =>
      obtain ⟨l, hl⟩ := hl i
      exact ⟨l ≫ m, by rw [← Category.assoc, hl]⟩

/-- A finite product of quasi-coherent sheaves is quasi-coherent. -/
theorem IsQuasiCoherent.pi {ι : Type} [Finite ι] {F : ι → Site s ⥤ ModuleCat.{0} ℂ}
    (h : ∀ i, IsQuasiCoherent (F i)) : IsQuasiCoherent (∏ᶜ F) where
  linear {A B} c f g k hfg := ModuleCat.hom_ext <| LinearMap.ext fun x => pi_app_ext fun i => by
    have h1 : (F i).map k ((Pi.π F i).app A x) = c • (F i).map f ((Pi.π F i).app A x) +
        (F i).map g ((Pi.π F i).app A x) := by
      rw [(h i).linear c f g k hfg]
      rfl
    rw [← app_map, ← app_map, ← app_map] at h1
    rw [h1]
    exact (congrArg (· + _) (map_smul ((Pi.π F i).app B).hom c _)).symm.trans (map_add _ _ _).symm
  exists_eq {A B} ρ hρ y := by
    choose A' k x hk hx using fun i => (h i).exists_eq hρ ((Pi.π F i).app B y)
    obtain ⟨C, k', hk', hl⟩ := exists_common_of_finite (Hom.le ρ) hk
    choose l hl using hl
    obtain ⟨z, hz⟩ := exists_pi_app_eq F fun i => (F i).map (l i) (x i)
    refine ⟨C, k', z, hk', fun f g hfg => pi_app_ext fun i => ?_⟩
    rw [app_map, app_map, hz, map_map]
    exact hx i _ _ (by rw [← hfg, ← hl i, Category.assoc])
  exists_map_eq_zero {A B} ρ hρ y hy := by
    choose A' k hk hx using fun i => (h i).exists_map_eq_zero hρ (x := (Pi.π F i).app A y) <| by
      rw [← app_map, hy, map_zero]
    obtain ⟨C, k', hk', hl⟩ := exists_common_of_finite (Hom.le ρ) hk
    choose l hl using hl
    refine ⟨C, k', hk', pi_app_ext fun i => ?_⟩
    rw [app_map, ← hl i, ← map_map, hx, map_zero, map_zero]

end Supplements.HilbertKTheory

end
