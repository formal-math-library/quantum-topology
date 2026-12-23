/-
Sections of line bundles on a stack and open covers.
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Pieces

/-!
# Sections of line bundles on a stack and open covers

## Main results

* `AlgebraicGeometry.StackModule.eq_of_openCover`: sections that agree on an open cover are equal.
* `AlgebraicGeometry.StackModule.existsUnique_of_openCover`: compatible sections glue.
-/

universe u w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.StackModule

open Functor Functor.IsFiberedInGroupoids StatementNotions
open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{u} Y] {p : Y ⥤ Over B} {y : Y}
  {L : StackModule p} (hL : L.IsLineBundle)

/-- Inverse images along open immersions are the restrictions to their images. -/
theorem bijective_pullSection {z : Y} (k : z ⟶ y) [IsOpenImmersion (p.map k).left]
    (hV : ⊤ ≤ (p.map k).left ⁻¹ᵁ (p.map k).left.opensRange) :
    Function.Bijective (L.pullSection k hV) := by
  have : IsIso ((L.map k).app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
  exact (ConcreteCategory.bijective_of_isIso ((L.map k).app ⊤)).comp
    (bijective_pullbackSection_of_isOpenImmersion _ _ hV (Scheme.Hom.image_top_eq_opensRange _))

/-- Sections with the same inverse images on an open cover are equal. -/
theorem pullSection_eq_of_openCover {U : (p.obj y).left.Opens} {a b : Γ(L.obj y, U)}
    (h : ∀ q ∈ U, ∃ (z : Y) (k : z ⟶ y) (hk : ⊤ ≤ (p.map k).left ⁻¹ᵁ U),
      IsOpenImmersion (p.map k).left ∧ q ∈ Set.range (p.map k).left ∧
        L.pullSection k hk a = L.pullSection k hk b) : a = b := by
  refine eq_of_nhds_res_eq fun q hq => ?_
  obtain ⟨z, k, hk, hk', hqk, hab⟩ := h q hq
  have hV : ⊤ ≤ (p.map k).left ⁻¹ᵁ (p.map k).left.opensRange := fun t _ => ⟨t, rfl⟩
  have hVU : (p.map k).left.opensRange ≤ U := by
    rintro _ ⟨t, rfl⟩
    exact hk trivial
  refine ⟨_, hVU, hqk, (bijective_pullSection k hV).1 ?_⟩
  rwa [pullSection_res, pullSection_res]

/-- Global sections that agree on an open cover are equal. -/
theorem eq_of_openCover {a b : Γ(L.obj y, ⊤)}
    (h : ∀ q : (p.obj y).left, ∃ (z : Y) (k : z ⟶ y), IsOpenImmersion (p.map k).left ∧
      q ∈ Set.range (p.map k).left ∧ restrictSection L k a = restrictSection L k b) : a = b :=
  pullSection_eq_of_openCover fun q _ =>
    let ⟨z, k, hk, hq, hab⟩ := h q
    ⟨z, k, le_top, hk, hq, hab⟩

include hL

/-- **Compatible sections on an open cover glue.** -/
theorem existsUnique_of_openCover [p.IsFiberedInGroupoids] {I : Type u} {x : I → Y}
    (m : ∀ i, x i ⟶ y) [∀ i, IsOpenImmersion (p.map (m i)).left]
    (hm : ∀ q : (p.obj y).left, ∃ i, q ∈ Set.range (p.map (m i)).left) (t : ∀ i, Γ(L.obj (x i), ⊤))
    (ht : ∀ {i j : I} {z : Y} (f : z ⟶ x i) (g : z ⟶ x j), IsOpenImmersion (p.map f).left →
      f ≫ m i = g ≫ m j → restrictSection L f (t i) = restrictSection L g (t j)) :
    ∃! t₀ : Γ(L.obj y, ⊤), ∀ i, restrictSection L (m i) t₀ = t i := by
  have hV (i : I) : ⊤ ≤ (p.map (m i)).left ⁻¹ᵁ (p.map (m i)).left.opensRange := fun t _ => ⟨t, rfl⟩
  choose s hs using fun i => (bijective_pullSection (m i) (hV i)).2 (t i)
  obtain ⟨t₀, ht₀, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨(L.obj y).presheaf, (L.obj y).isSheaf⟩
    (fun i => (p.map (m i)).left.opensRange) ⊤ (fun i => homOfLE le_top)
    (fun q _ => Opens.mem_iSup.2 (hm q)) s fun i j => by
      refine pullSection_eq_of_openCover (a := (L.obj y).res inf_le_left (s i))
        (b := (L.obj y).res inf_le_right (s j)) fun q hq => ?_
      obtain ⟨z, k, -, hk, hqk, hkU⟩ := exists_isAffine_mem y hq
      obtain ⟨f, hf⟩ := exists_lift_of_range_subset (m i) k fun r hr => (hkU hr).1
      obtain ⟨g, hg⟩ := exists_lift_of_range_subset (m j) k fun r hr => (hkU hr).2
      have hkV : ⊤ ≤ (p.map k).left ⁻¹ᵁ ((p.map (m i)).left.opensRange ⊓
          (p.map (m j)).left.opensRange) := fun r _ => hkU ⟨r, rfl⟩
      refine ⟨z, k, hkV, hk, hqk, (pullSection_res hkV inf_le_left (s i)).trans
        (Eq.trans ?_ (pullSection_res hkV inf_le_right (s j)).symm)⟩
      have : IsOpenImmersion (p.map f).left := by
        have : IsOpenImmersion ((p.map f).left ≫ (p.map (m i)).left) := by
          rw [← Over.comp_left, ← p.map_comp, hf]
          exact hk
        exact .of_comp _ (p.map (m i)).left
      have h1 := ht f g this (hf.trans hg.symm)
      rw [← hs, ← hs] at h1
      refine (pullSection_comp (hV i) hL hf.symm le_top _ _).trans (h1.trans
        (pullSection_comp (hV j) hL hg.symm le_top _ _).symm)
  have key (i : I) : restrictSection L (m i) t₀ = t i := by
    rw [← hs i, ← show (L.obj y).res le_top t₀ = s i from ht₀ i]
    exact (pullSection_res (hV i) le_top t₀).symm
  refine ⟨t₀, key, fun t' ht' => eq_of_openCover fun q => ?_⟩
  obtain ⟨i, hi⟩ := hm q
  exact ⟨x i, m i, inferInstance, hi, (ht' i).trans (key i).symm⟩

end AlgebraicGeometry.StackModule
