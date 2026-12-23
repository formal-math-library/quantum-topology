/-
Additive functions on the equivariant coherent sheaves on the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.Subsheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Additive functions on coherent sheaves

A function on the equivariant coherent sheaves that is additive in short exact sequences and
multiplied with a character by a twist is a linear function of the classes in the K-theory.

## Main definitions and results

* `Supplements.HilbertKTheory.IsAdditive q t e`: the function `e` is additive.
* `Supplements.HilbertKTheory.IsAdditive.exists_linearMap`: it is a linear function of the
  classes.
* `Supplements.HilbertKTheory.IsAdditive.eq_add_quotient`,
  `Supplements.HilbertKTheory.IsAdditive.eq_ker_add_range`: its values at subsheaves and along
  maps.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {F G H : Site s ⥤ ModuleCat.{0} ℂ} {A B : Site s}

/-- A sequence of sheaves is exact if the sequences of sections are. -/
theorem exists_shortExact (f : F ⟶ G) (g : G ⟶ H) (hf : ∀ A, Function.Injective (f.app A))
    (hg : ∀ A, Function.Surjective (g.app A))
    (hfg : ∀ A x, g.app A x = 0 ↔ ∃ y, f.app A y = x) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact := by
  have w : f ≫ g = 0 := NatTrans.ext <| funext fun A => ModuleCat.hom_ext <| LinearMap.ext fun x =>
    (hfg A _).2 ⟨x, rfl⟩
  refine ⟨w, ?_⟩
  have : Mono f := by
    have := fun A => (ModuleCat.mono_iff_injective (f.app A)).2 (hf A)
    exact NatTrans.mono_of_mono_app f
  have : Epi g := by
    have := fun A => (ModuleCat.epi_iff_surjective (g.app A)).2 (hg A)
    exact NatTrans.epi_of_epi_app g
  exact .mk' (WebsterWilliamson.exact_of_evaluation fun A =>
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx => (hfg A x).1 hx) ‹_› ‹_›

/-- The kernel of a map of coherent sheaves. -/
theorem isSubsheaf_ker (hG : IsCoherent G) (f : F ⟶ G) :
    IsSubsheaf F fun A => LinearMap.ker (f.app A).hom where
  map_mem k x hx := by
    have h : f.app _ x = 0 := hx
    show f.app _ (F.map k x) = 0
    rw [app_map, h, map_zero]
  exists_map_mem ρ hρ x hx := by
    have h : f.app _ (F.map ρ x) = 0 := hx
    rw [app_map] at h
    obtain ⟨A', k, hk, h0⟩ := hG.exists_map_eq_zero hρ h
    exact ⟨A', k, hk, by rwa [← app_map] at h0⟩

/-- The range of a map of coherent sheaves. -/
theorem isSubsheaf_range (hF : IsCoherent F) (hG : IsCoherent G) (f : F ⟶ G) :
    IsSubsheaf G fun A => LinearMap.range (f.app A).hom where
  map_mem := by
    rintro A B k _ ⟨y, rfl⟩
    exact ⟨F.map k y, app_map k y⟩
  exists_map_mem {A B} ρ hρ x hx := by
    obtain ⟨y, hy⟩ : ∃ y, f.app B y = G.map ρ x := hx
    obtain ⟨A₁, k₁, y₁, hk₁, h₁⟩ := hF.exists_eq hρ y
    obtain ⟨w, ρ₁, g, hsq, hρ₁, hg⟩ := hk₁.exists_square ρ
    have h2 : G.map ρ₁ (G.map k₁ x - f.app A₁ y₁) = 0 := by
      rw [map_sub, map_map, hsq, ← map_map, ← hy, ← app_map, ← app_map, h₁ ρ₁ g hsq, sub_self]
    obtain ⟨A₂, k₂, hk₂, h0⟩ := hG.exists_map_eq_zero (hρ₁.trans hρ) h2
    rw [map_sub, sub_eq_zero, map_map, ← app_map] at h0
    exact ⟨A₂, k₁ ≫ k₂, hk₁.comp hk₂, _, h0.symm⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An **additive function** on the equivariant coherent sheaves. -/
structure IsAdditive (q t : K) (e : (Site s ⥤ ModuleCat.{0} ℂ) → V) : Prop where
  eq_add {F G H : Site s ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F) (hG : IsCoherent G)
    (hH : IsCoherent H) (f : F ⟶ G) (g : G ⟶ H) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).ShortExact) : e G = e F + e H
  eq_smul {F G : Site s ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F) (hG : IsCoherent G) (w : ℤ × ℤ)
    (i : G ≅ shift w ⋙ F) : e G = (q ^ w.1 * t ^ w.2) • e F

variable {q t : K} {e : (Site s ⥤ ModuleCat.{0} ℂ) → V}

/-- The class of a sheaf is an additive function. -/
theorem isAdditive_sheafClass (s : Finset ℕ) : IsAdditive q t (sheafClass q t (s := s)) where
  eq_add {F G H} hF hG hH f g w h := by
    rw [sheafClass, sheafClass, sheafClass, dif_pos hF, dif_pos hG, dif_pos hH, ← sub_eq_zero,
      ← sub_sub, ← map_sub, ← map_sub]
    exact KTheory.mk_eq_zero (.shortExact ⟨F, hF⟩ ⟨G, hG⟩ ⟨H, hH⟩ f g w h)
  eq_smul {F G} hF hG w i := by
    rw [sheafClass, sheafClass, dif_pos hF, dif_pos hG, ← sub_eq_zero, ← map_smul, ← map_sub,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    exact KTheory.mk_eq_zero (.twist ⟨F, hF⟩ ⟨G, hG⟩ w i)

/-- An additive function is one of the classes. -/
theorem IsAdditive.exists_linearMap (he : IsAdditive q t e) :
    ∃ φ : KTheory q t s →ₗ[K] V, ∀ F, IsCoherent F → φ (sheafClass q t F) = e F := by
  refine ⟨KTheory.lift (Finsupp.linearCombination K fun F => e F.1) ?_, fun F hF => ?_⟩
  · rintro _ (⟨F, G, H, f, g, w, h, rfl⟩ | ⟨F, G, w, ⟨i⟩, rfl⟩)
    · simp [he.eq_add F.2 G.2 H.2 f g w h]
    · simp [he.eq_smul F.2 G.2 w i]
  · rw [sheafClass, dif_pos hF, KTheory.lift_mk]
    simp

/-- An additive function at a subsheaf. -/
theorem IsAdditive.eq_add_quotient (he : IsAdditive q t e) (hF : IsCoherent F)
    {p : ∀ A, Submodule ℂ (F.obj A)} (hp : IsSubsheaf F p) :
    e F = e hp.functor + e hp.quotient := by
  obtain ⟨w, h⟩ := exists_shortExact hp.incl hp.proj hp.incl_injective hp.proj_surjective
    fun A x => hp.proj_eq_zero.trans ⟨hp.exists_incl_eq, fun ⟨y, hy⟩ => hy ▸ hp.incl_mem y⟩
  exact he.eq_add (hp.isCoherent hF) hF (hp.isCoherent_quotient hF) _ _ w h

/-- An additive function vanishes at zero. -/
theorem IsAdditive.eq_zero (he : IsAdditive q t e) (hF : IsCoherent F)
    (h : ∀ (A : Site s) (x : F.obj A), x = 0) : e F = 0 := by
  obtain ⟨w, h1⟩ := exists_shortExact (𝟙 F) (𝟙 F) (fun A x y _ => (h A x).trans (h A y).symm)
    (fun A x => ⟨0, (map_zero _).trans (h A x).symm⟩) fun A x =>
      ⟨fun _ => ⟨0, (map_zero _).trans (h A x).symm⟩, fun _ => h A _⟩
  exact left_eq_add.1 (he.eq_add hF hF hF _ _ w h1)

/-- An additive function along a surjective map. -/
theorem IsAdditive.eq_ker_add (he : IsAdditive q t e) (hF : IsCoherent F) (hG : IsCoherent G)
    (f : F ⟶ G) (hf : ∀ A, Function.Surjective (f.app A)) :
    e F = e (isSubsheaf_ker hG f).functor + e G := by
  let hp := isSubsheaf_ker hG f
  obtain ⟨w, h⟩ := exists_shortExact hp.incl f hp.incl_injective hf fun A x =>
    ⟨fun hx => hp.exists_incl_eq hx, fun ⟨y, hy⟩ => hy ▸ hp.incl_mem y⟩
  exact he.eq_add (hp.isCoherent hF) hF hG _ _ w h

/-- An additive function along a map. -/
theorem IsAdditive.eq_ker_add_range (he : IsAdditive q t e) (hF : IsCoherent F)
    (hG : IsCoherent G) (f : F ⟶ G) :
    e F = e (isSubsheaf_ker hG f).functor + e (isSubsheaf_range hF hG f).functor := by
  let hp := isSubsheaf_ker hG f
  let hr := isSubsheaf_range hF hG f
  let g : F ⟶ hr.functor :=
    { app := fun A => ModuleCat.ofHom (f.app A).hom.rangeRestrict
      naturality := fun A B k => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        hr.incl_injective _ (app_map (f := f) k x) }
  obtain ⟨w, h1⟩ := exists_shortExact hp.incl g hp.incl_injective
    (fun A => (f.app A).hom.surjective_rangeRestrict) fun A x => by
      refine ⟨fun hx => hp.exists_incl_eq (congrArg Subtype.val hx), ?_⟩
      rintro ⟨y, rfl⟩
      exact Subtype.ext (hp.incl_mem y)
  exact he.eq_add (hp.isCoherent hF) hF (hr.isCoherent hG) _ _ w h1

end Supplements.HilbertKTheory

end
