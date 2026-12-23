/-
Readings of isotopic morphisms of linked balls and of cylinders, and their maps.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Agree
import Canon.Lemmas.FoamCategories.Ball.Unframed

/-!
# Readings of isotopic morphisms and of cylinders

Morphisms of linked balls that are isotopic relative to both spheres have the same readings, so
they have one map between the homologies in two charts.  A cylinder is read with one chart at both
ends, as the track of the link at rest, so its map is the identity.

## Main results

* `FurtherNotions.LinkedBalls.morphismMap_eq_of_equivalent_rel`: isotopic morphisms have one map.
* `FurtherNotions.LinkedBalls.IsCylinder.exists_isReading`: readings of cylinders.
* `FurtherNotions.LinkedBalls.IsCylinder.morphismMap_eq_id`: the map of a cylinder is the identity.
-/

open FoamCat Knot FloerLinks.Ball
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkedBalls

variable {X Y : BallLink}

/-- **Readings of cylinders.**  A cylinder is read with one chart at both ends, as a track of the
link at rest. -/
theorem IsCylinder.exists_isReading (hK : HasCoordinates) {c : BallCobordism X X}
    (hc : IsCylinder c) : ∃ (a : LinkChart X) (S : LinkCobordism a.link a.link),
      IsReading c a a S ∧ S.IsTrackOf (Link.Isotopy.refl a.link) := by
  obtain ⟨Θ, hsmooth, hinj, hbij, himg, hbd, hbot, hprod, -⟩ := hc
  have hi : Function.Injective c.embedding := c.injective_embedding'
  have hΘ : c.IsAnnulusChart Θ := by
    refine ⟨hsmooth, hinj, hbij, himg, hbd, ?_, 1, one_pos, fun p t ht => ⟨fun _ => ?_, fun _ =>
      hprod p t ht⟩⟩
    · rw [← hbd.2.2.1, ← Set.range_comp]
      ext y
      simp [hbot]
    · rw [hprod p t ht, hbot, hi.mem_set_image]
  obtain ⟨-, hτ, h⟩ := hK X X c
  obtain ⟨-, ⟨q, hq⟩, h⟩ := h Θ hΘ
  obtain ⟨τ, hτ⟩ := hτ q
  obtain ⟨a, b, h1, h2, h3, h4, S, hS⟩ := h q τ hτ hq
  obtain rfl : a = b := linkChart_ext (hi (h1.trans ((hbot q).trans (congrArg _ h3.symm))))
    (funext fun x => hi ((h2 x).trans ((hbot _).trans (congrArg _ (h4 x).symm))))
  refine ⟨a, S, ⟨Θ, τ, q, hτ, hq, h1, h2, h3, h4, hS⟩, ⟨Equiv.refl _, fun _ _ => rfl⟩,
    fun t x => ?_⟩
  obtain ⟨ε, hε, hlow⟩ := S.bottom'
  obtain ⟨δ, hδ, hhigh⟩ := S.top'
  rcases lt_or_ge t 0 with ht | ht
  · exact (hlow t (ht.trans hε)).1 x
  rcases lt_or_ge 1 t with ht' | ht'
  · exact (hhigh t (by linarith)).1 x
  rw [hS.2.2.2.2.1 x t ⟨ht, ht'⟩, hprod _ t ⟨ht, ht'⟩, ← h4]
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  exact exists_congr fun i => exists_congr fun s => by
    rw [← a.isLinkInChart'.2 i s, a.isChart'.2.2.2.1.eq_iff]
    rfl

variable {N : ℕ} {k : Type} [CommRing k] (hM : HasLinkMaps N k) (hP : HasChartPaths)
  (hind : IsPathIndependent N k)

/-- **Isotopic morphisms have one map.** -/
theorem morphismMap_eq_of_equivalent_rel {f g : BallCobordism X Y} (h : f.Equivalent g true)
    (hR : HasReadings) (hE : RespectsEquivalence N k) (a : LinkChart X) (b : LinkChart Y) :
    morphismMap hM hP hind hR f a b = morphismMap hM hP hind hR g a b := by
  obtain ⟨c, c', S, hS⟩ := hR X Y f
  obtain ⟨m, hm, -⟩ := hM.existsUnique S
  rw [FloerLinks.Ball.morphismMap_eq hM hP hind hR hE (equivalent_refl f) hS hm,
    FloerLinks.Ball.morphismMap_eq hM hP hind hR hE (equivalent_refl g)
      (hS.of_equivalent h) hm]

/-- **The map of a cylinder is the identity.** -/
theorem IsCylinder.morphismMap_eq_id {c : BallCobordism X X} (hc : IsCylinder c)
    (hK : HasCoordinates) (hR : HasReadings) (hE : RespectsEquivalence N k) (b : LinkChart X) :
    morphismMap hM hP hind hR c b b = LinearMap.id := by
  obtain ⟨a, S, hS, htrack⟩ := hc.exists_isReading hK
  have hm : IsKhRMap N k S (LinearMap.id : LinkKhR N k a.link →ₗ[k] LinkKhR N k a.link) :=
    (isComparison_refl hM a).isKhRMap hind (isChartPath_refl a) (fun _ => a.isLinkInChart') htrack
  rw [FloerLinks.Ball.morphismMap_eq hM hP hind hR hE (equivalent_refl c) hS hm,
    LinearMap.comp_id, comparison_trans, comparison_self]

end FurtherNotions.LinkedBalls

end
