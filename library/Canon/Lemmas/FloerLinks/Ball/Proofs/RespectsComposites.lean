/-
Readings of composites of morphisms of linked balls have the composites of the maps.
-/
import Canon.Lemmas.FloerLinks.Ball.Assembly
import Canon.Lemmas.FloerLinks.Ball.Proofs.CompositeReading.Algebra
import Canon.Lemmas.FloerLinks.Ball.CompositeReading.Matching
import Canon.Lemmas.FloerLinks.Ball.Proofs.CompositeReading.StackReading
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Agree
import Canon.Lemmas.FloerLinks.BallCoordinates.PointOffSurface
import Canon.Lemmas.FloerLinks.BallCoordinates.SphereCharts

/-!
# Readings respect composites

Product coordinates of the second of two morphisms can be matched to given ones of the first, and
glue to coordinates of a composite.  In a chart of the sphere off the surface of this composite the
two morphisms and the composite have readings, and the third is isotopic to the stack of the first
two.  So any reading of any composite has the composite of the maps.

## Main results

* `FloerLinks.Ball.exists_stacked_readings`: a composite with stacked readings.
* `FloerLinks.Ball.respectsComposites`: readings respect composites.
-/

open FoamCat Knot Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Ball

open LinkedBall

/-- **Stacked readings.**  Two morphisms in succession have a composite with a reading that is
isotopic to the stack of readings of the two. -/
theorem exists_stacked_readings (hK : HasCoordinates) {X Y Z : BallLink} (f : BallCobordism X Y)
    (g : BallCobordism Y Z) :
    ∃ (h : BallCobordism X Z) (c : LinkChart X) (a : LinkChart Y) (e : LinkChart Z)
      (S : LinkCobordism c.link a.link) (T : LinkCobordism a.link e.link)
      (U : LinkCobordism c.link e.link),
      BallCobordism.IsComposite h f g ∧ IsReading f c a S ∧ IsReading g a e T ∧
        IsReading h c e U ∧ U.IsotopicB (S.stack T) := by
  obtain ⟨Θ, hΘ⟩ := (hK X Y f).1
  obtain ⟨Θ', hΘ', hmatch⟩ := exists_matched_chart g hΘ
  obtain ⟨h, φ, hcomp, hemb, hcar, hfr, hbd, hfix, hagree, hG⟩ :=
    exists_isComposite_gluedCoordinates hΘ hΘ' hmatch
  set G := gluedCoordinates (fun x => g.embedding (φ (Θ x))) Θ' with hGdef
  -- one point of the sphere serves all three morphisms
  obtain ⟨q, hqh⟩ := exists_point_off_surface hG
  obtain ⟨τ, hτ⟩ := exists_isSphereChart q
  have hqf : ∀ t ∈ Icc (0 : ℝ) 1, Θ (q, t) ∉ f.surface.carrier := fun t ht hm =>
    hqh (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ <| by
      rw [hGdef, gluedCoordinates_lower _ _ (show t / 2 ≤ 1 / 2 by linarith [ht.2]),
        mem_composite_lower hbd hcar, show 2 * (t / 2) = t by ring]
      exact hm
  have hqg : ∀ t ∈ Icc (0 : ℝ) 1, Θ' (q, t) ∉ g.surface.carrier := fun t ht hm =>
    hqh ((t + 1) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ <| by
      rw [hGdef, gluedCoordinates_upper hagree (show 1 / 2 ≤ (t + 1) / 2 by linarith [ht.1])]
      simp only [show 2 * ((t + 1) / 2) - 1 = t by ring]
      exact (mem_composite_upper hbd hcar
        (hΘ'.2.2.2.1.le (mem_image_of_mem Θ' ⟨mem_univ _, ht⟩))).2 hm
  obtain ⟨c, a, hf1, hf2, hf3, hf4, S, hS⟩ := ((hK X Y f).2.2 Θ hΘ).2.2 q τ hτ hqf
  obtain ⟨b, e, hg1, hg2, hg3, hg4, T, hT⟩ := ((hK Y Z g).2.2 Θ' hΘ').2.2 q τ hτ hqg
  obtain ⟨c', e', hh1, hh2, hh3, hh4, U, hU⟩ := ((hK X Z h).2.2 G hG).2.2 q τ hτ hqh
  -- the charts at common ends are the same
  obtain rfl : a = b := linkChart_ext
    (g.injective_embedding' (by rw [hf3, hmatch, hg1]))
    (funext fun x => g.injective_embedding' (by rw [hf4, hmatch, hg2]))
  have hG0 : ∀ x, G (x, 0) = g.embedding (φ (Θ (x, 0))) := fun x => by
    rw [hGdef, gluedCoordinates_lower _ _ (by norm_num), mul_zero]
  have hG1 : ∀ x, G (x, 1) = Θ' (x, 1) := fun x => by
    rw [hGdef, gluedCoordinates_upper hagree (by norm_num)]
    norm_num
  obtain rfl : c' = c := linkChart_ext
    (h.injective_embedding' (by rw [hh1, hG0, ← hf1, hfix, hemb]))
    (funext fun x => h.injective_embedding' (by rw [hh2, hG0, ← hf2, hfix, hemb]))
  obtain rfl : e' = e := linkChart_ext (by rw [hh3, hG1, hg3])
    (funext fun x => by rw [hh4, hG1, hg4])
  refine ⟨h, c', a, e', S, T, U, hcomp, ⟨Θ, τ, q, hτ, hqf, hf1, hf2, hf3, hf4, hS⟩,
    ⟨Θ', τ, q, hτ, hqg, hg1, hg2, hg3, hg4, hT⟩, ⟨G, τ, q, hτ, hqh, hh1, hh2, hh3, hh4, hU⟩, ?_⟩
  exact isotopicB_of_eqOn_slab hU
    (isCobordismInCoordinates_stack hS hT hmatch hemb hcar hfr hbd hfix hG hτ hqf hqg)
    fun _ _ _ => rfl

variable {N : ℕ} {k : Type} [CommRing k]

/-- **Readings respect composites.**  A reading of a composite has the composite of the maps of
readings of the two morphisms, compared through the charts. -/
theorem respectsComposites (hM : HasLinkMaps N k) (hP : HasChartPaths)
    (hind : IsPathIndependent N k) (hK : HasCoordinates) (hE : RespectsEquivalence N k) :
    RespectsComposites N k :=
  respectsComposites_of_stacked hM hP hind hE fun _ _ _ f g => exists_stacked_readings hK f g

end FloerLinks.Ball

end
