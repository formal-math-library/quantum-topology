/-
Composites of morphisms of linked balls from stacked readings.
-/
import Canon.Lemmas.FloerLinks.Ball.Proofs.CompositeUnique
import Canon.Lemmas.FloerLinks.Ball.Readings

/-!
# Composites from stacked readings

If two morphisms have some composite, with a reading that is isotopic to a stack of readings of
the two, then every composite of them has the composite of their maps, in any charts: equivalent
morphisms have one map, and a stack has the composite.

## Main results

* `FloerLinks.Ball.respectsComposites_of_stacked`: the reduction to stacked readings.
-/

open FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

variable {N : ℕ} {k : Type} [CommRing k]

/-- **Composites from stacked readings.**  It is enough that of any two morphisms in succession
some composite has a reading isotopic to the stack of readings of the two. -/
theorem respectsComposites_of_stacked (hM : HasLinkMaps N k) (hP : HasChartPaths)
    (hind : IsPathIndependent N k) (hE : RespectsEquivalence N k)
    (hS : ∀ (X Y Z : BallLink) (f : BallCobordism X Y) (f' : BallCobordism Y Z),
      ∃ (h : BallCobordism X Z) (c : LinkChart X) (a : LinkChart Y) (e : LinkChart Z)
        (S : LinkCobordism c.link a.link) (T : LinkCobordism a.link e.link)
        (U : LinkCobordism c.link e.link),
        BallCobordism.IsComposite h f f' ∧ IsReading f c a S ∧ IsReading f' a e T ∧
          IsReading h c e U ∧ U.IsotopicB (S.stack T)) :
    RespectsComposites N k := by
  intro X Y Z f f' fg c d a b e e' S T U u v w g g' h hfg hS' hT' hU' hu hv hw hg hg' hh
  obtain ⟨fg₀, c₀, a₀, e₀, S₀, T₀, U₀, hfg₀, hS₀, hT₀, hU₀, hiso⟩ := hS X Y Z f f'
  obtain ⟨g₀, hg₀, -⟩ := hM.existsUnique S₀
  obtain ⟨g₀', hg₀', -⟩ := hM.existsUnique T₀
  obtain ⟨h₀, hh₀, -⟩ := hM.existsUnique U₀
  -- the map of the composite of the two readings is the composite
  have hh₀e : h₀ = g₀'.comp g₀ :=
    (hM.existsUnique (S₀.stack T₀)).unique (hM.isotopic hiso hh₀) (hM.stack hg₀ hg₀')
  obtain ⟨u₀, hu₀, -⟩ := exists_unique_isComparison hM hP hind d c₀
  obtain ⟨u₁, hu₁, -⟩ := exists_unique_isComparison hM hP hind c₀ c
  obtain ⟨v₀, hv₀, -⟩ := exists_unique_isComparison hM hP hind a₀ a
  obtain ⟨v₁, hv₁, -⟩ := exists_unique_isComparison hM hP hind a₀ b
  obtain ⟨w₀, hw₀, -⟩ := exists_unique_isComparison hM hP hind e' e₀
  obtain ⟨w₁, hw₁, -⟩ := exists_unique_isComparison hM hP hind e₀ e
  have k₁ := hE X Y f f c₀ c a₀ a S₀ S u₁ v₀ g₀ g (equivalent_refl f) hS₀ hS' hu₁ hv₀ hg₀ hg
  have k₂ := hE Y Z f' f' a₀ b e₀ e T₀ T v₁ w₁ g₀' g' (equivalent_refl f') hT₀ hT' hv₁ hw₁ hg₀'
    hg'
  have k₃ := hE X Z fg fg₀ d c₀ e' e₀ U U₀ u₀ w₀ h h₀
    (LinkedBall.isCarriedTo_of_isComposite (.refl f) (.refl f') hfg hfg₀).equivalent
    hU' hU₀ hu₀ hw₀ hh hh₀
  have eu : u = u₁.comp u₀ :=
    (exists_unique_isComparison hM hP hind d c).unique hu (hu₀.trans hM hP hu₁)
  have ev : v.comp v₀ = v₁ :=
    (exists_unique_isComparison hM hP hind a₀ b).unique (hv₀.trans hM hP hv) hv₁
  have ew : (w.comp w₁).comp w₀ = LinearMap.id :=
    (exists_unique_isComparison hM hP hind e' e').unique
      (hw₀.trans hM hP (hw₁.trans hM hP hw)) (isComparison_refl hM e')
  calc h = ((w.comp w₁).comp w₀).comp h := by rw [ew, LinearMap.id_comp]
    _ = (w.comp w₁).comp ((g₀'.comp g₀).comp u₀) := by
      rw [LinearMap.comp_assoc, k₃, hh₀e]
    _ = w.comp ((w₁.comp g₀').comp (g₀.comp u₀)) := by simp only [LinearMap.comp_assoc]
    _ = w.comp (g'.comp (v.comp ((v₀.comp g₀).comp u₀))) := by
      rw [k₂, ← ev]; simp only [LinearMap.comp_assoc]
    _ = w.comp (g'.comp (v.comp (g.comp u))) := by rw [k₁, eu]; simp only [LinearMap.comp_assoc]

end FloerLinks.Ball

end
