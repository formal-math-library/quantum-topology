import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Colours of the values of operations

For a map `colours : A ⟶ R` over a map of bases that carries coCartesian edges to coCartesian
edges, the colours of the values of objects with a fixed colour `w` along an edge are the target
of the coCartesian edge of `R` at `w` over its image.

## Main definitions

* `LanglandsTheory.colourMap`: the colours of the objects over a vertex, in the fibre of colours.

## Main results

* `LanglandsTheory.areNaturallyEquivalent_colourMap_transport`: the colours of values.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace LanglandsTheory

variable {A R S T : SSet.{w}} {q : A ⟶ S} {qR : R ⟶ T} {π : S ⟶ T} {colours : A ⟶ R}

/-- The colours of the objects over `s`, in the fibre of colours over the image of `s`. -/
noncomputable def colourMap (hcol : colours ≫ qR = q ≫ π) (s : S _⦋0⦌) :
    (fibre q s : SSet.{w}) ⟶ fibre qR (π.app _ s) :=
  Subcomplex.lift ((fibre q s).ι ≫ colours) (range_le_fibre qR _ _ (by
    rw [Category.assoc, hcol, ← Category.assoc, fibre_ι_comp, const_comp]))

@[reassoc (attr := simp)]
theorem colourMap_ι (hcol : colours ≫ qR = q ≫ π) (s : S _⦋0⦌) :
    colourMap hcol s ≫ (fibre qR (π.app _ s)).ι = (fibre q s).ι ≫ colours :=
  Subcomplex.lift_ι _ _

/-- If the colour of `h` is `w` and `e` is a coCartesian edge from `w` to `v` over the image of
`f`, then the colour of the value of `h` along `f` is `v`. -/
theorem areNaturallyEquivalent_colourMap_transport (hqR : IsCoCartesianFibration qR)
    (hcol : colours ≫ qR = q ≫ π)
    (hc : ∀ e : A _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge qR (colours.app _ e))
    {s t : S _⦋0⦌} {f : Edge s t} {F : (fibre q s : SSet.{w}) ⟶ fibre q t}
    (hF : IsAssociatedFunctor q f F) {K : SSet.{w}} {h : K ⟶ fibre q s}
    {w₀ : (fibre qR (π.app _ s) : SSet.{w}) _⦋0⦌} {v : (fibre qR (π.app _ t) : SSet.{w}) _⦋0⦌}
    (hw : AreNaturallyEquivalent (h ≫ colourMap hcol s) (SSet.const w₀))
    {e : R _⦋1⦌} (he : IsCoCartesianEdge qR e) (hef : qR.app _ e = π.app _ f.edge)
    (hs : R.δ 1 e = w₀.1) (ht : R.δ 0 e = v.1) :
    AreNaturallyEquivalent (h ≫ F ≫ colourMap hcol t) (SSet.const v) := by
  have := hqR.1
  have : Quasicategory (fibre qR (π.app _ t) : SSet.{w}) := InfinityCat.quasicategory_fibre _ _
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hqR (f.map π)
  obtain ⟨m, ⟨hmp, hmc⟩, hm₀, hm₁⟩ := hF
  obtain ⟨n, ⟨hnp, hnc⟩, hn₀, hn₁⟩ := hG
  have hnat : AreNaturallyEquivalent (F ≫ colourMap hcol t) (colourMap hcol s ≫ G) := by
    refine Straightening.areNaturallyEquivalent_of_transformations hqR (f.map π).tgt_eq
      (G := m ≫ colours) (G' := colourMap hcol s ▷ Δ[1] ≫ n) ⟨?_, fun k => ?_⟩ ⟨?_, fun k => ?_⟩
      ?_ ?_ ?_
    · rw [Category.assoc, hcol, ← Category.assoc, hmp, Category.assoc, yonedaEquiv_symm_comp]
      rfl
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hc _ (hmc k)
    · rw [Category.assoc, hnp, whiskerRight_snd_assoc]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hnc _
    · rw [ι₀_comp_assoc, hn₀, colourMap_ι, ← Category.assoc ι₀, hm₀]
    · rw [← Category.assoc, hm₁, Category.assoc, Category.assoc, colourMap_ι]
    · rw [ι₁_comp_assoc, hn₁, Category.assoc]
  have hconst : AreNaturallyEquivalent ((SSet.const w₀ : K ⟶ _) ≫ G) (SSet.const v) := by
    refine Straightening.areNaturallyEquivalent_of_transformations hqR (f.map π).tgt_eq
      (G := (SSet.const w₀ : K ⟶ _) ▷ Δ[1] ≫ n) (G' := snd K Δ[1] ≫ SSet.yonedaEquiv.symm e)
      ⟨?_, fun k => ?_⟩ ⟨?_, fun k => ?_⟩ ?_ ?_ ?_
    · rw [Category.assoc, hnp, whiskerRight_snd_assoc]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hnc _
    · rw [Category.assoc, yonedaEquiv_symm_comp, hef]
      rfl
    · rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact he
    · rw [ι₀_comp_assoc, hn₀, const_comp, ← Category.assoc, ι₀_snd, const_comp,
        yonedaEquiv_symm_app_zero, hs]
      rfl
    · rw [ι₁_comp_assoc, hn₁, Category.assoc]
    · rw [← Category.assoc, ι₁_snd, const_comp, const_comp, yonedaEquiv_symm_app_one, ht]
      rfl
  have h₁ := (hnat.comp_left h).trans (by simpa only [Category.assoc] using hw.comp_right G)
  exact h₁.trans hconst

end LanglandsTheory
