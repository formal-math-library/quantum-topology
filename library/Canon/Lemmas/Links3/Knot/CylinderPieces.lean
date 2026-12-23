/-
Isotopies whose slices are those of a cylinder over a link.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Published3.LinkCobordism.Slice

/-!
# Isotopies through one link

The slices of the cylinder over a link are all the same link.  An isotopy through these slices may
slide the link along itself, but it moves no component to another one and no crossing at all.

## Main results

* `Knot.eq_of_isIsotopyPiece_cylinder`: every component remains itself.
* `Knot.eq_of_carriesDart_cylinder`: every crossing, and every dart, remains itself.
-/

open Diagram Published3.LinkCobordism

open scoped Manifold

namespace Knot

variable {n : ℕ} {a b : ℝ}

/-- In an isotopy through the slices of the cylinder over a link, from that link to itself with its
components renumbered, every component remains itself. -/
theorem eq_of_isIsotopyPiece_cylinder
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {e : Fin n ≃ Fin n}
    (hI : IsIsotopyPiece (LinkCobordism.cylinder K) a b Φ) (ha : Φ a = K)
    (hb : ∀ i s, Φ b i s = K (e i) s) (i : Fin n) : e i = i := by
  obtain ⟨hab, hc, hs⟩ := hI
  have hc' : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 i p.2) (Set.Icc a b ×ˢ Set.univ) :=
    continuous_fst.comp_continuousOn (hc i)
  have hne : (Set.Icc a b ×ˢ (Set.univ : Set ℝ)).Nonempty := ⟨(a, 0), ⟨le_rfl, hab⟩, trivial⟩
  obtain ⟨j, hj⟩ := K.exists_subset_range_of_subset_carrier
    ((isPreconnected_Icc.prod isPreconnected_univ).image _ hc') (hne.image _) (by
      rintro _ ⟨p, hp, rfl⟩
      exact ((hs p.1 hp.1).1 _).2 (Link.apply_mem_carrier _ i p.2))
  obtain ⟨s, h1⟩ := hj ⟨(a, 0), ⟨⟨le_rfl, hab⟩, trivial⟩, rfl⟩
  obtain ⟨s', h2⟩ := hj ⟨(b, 0), ⟨⟨hab, le_rfl⟩, trivial⟩, rfl⟩
  simp only [ha] at h1
  simp only [hb] at h2
  exact (K.injective h2).1.symm.trans (K.injective h1).1

/-- In an isotopy through the slices of the cylinder over the link of a frame, from that link to
itself with its components renumbered, every dart remains itself. -/
theorem eq_of_carriesDart_cylinder {X : Σ P : PD, P.Orientation} {F : Frame X}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin F.n} (hI : IsIsotopyPiece (LinkCobordism.cylinder F.link) a b Φ)
    (ha : Φ a = F.link) (hb : ∀ i s, Φ b i s = F.link (e i) s) {x y : X.1.Dart}
    (h : CarriesDart F F (fun u => Φ (a + u * (b - a))) e x y) : y = x := by
  have hab : a ≤ b := hI.1
  obtain ⟨h1, -, h3, u, v, hu, -, hu0, -, hu1, -, huv⟩ := h
  have hτ : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t * (b - a) ∈ Set.Icc a b := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  -- the point of the dart runs through the finitely many points above the crossings
  have hmem : Set.MapsTo (fun t => Φ (a + t * (b - a)) (F.comp x) (u t)) (Set.Icc (0 : ℝ) 1)
      (Set.range fun z : X.1.Dart => F.link (F.comp z) (F.par z)) := by
    intro t ht
    have hproj := (huv t ht).1
    obtain ⟨i, s, his⟩ := Link.mem_carrier.1 (((hI.2.2 _ (hτ t ht)).1 _).2
      (Link.mem_carrier.2 ⟨F.comp x, u t, rfl⟩))
    obtain ⟨j, s', hjs⟩ := Link.mem_carrier.1 (((hI.2.2 _ (hτ t ht)).1 _).2
      (Link.mem_carrier.2 ⟨F.comp (X.1.rot x), v t, rfl⟩))
    have hcr : F.diagram i s ∈ F.diagram.crossings := by
      refine ⟨i, j, s, s', rfl, ?_, fun hs => (huv t ht).2 ((Φ (a + t * (b - a))).injective ?_)⟩
      · rw [F.isProjectionOf.1, F.isProjectionOf.1, his, hjs]
        exact hproj.symm
      · exact his.symm.trans ((PlaneDiagram.link_apply_eq_of_sameParam F.link hs).trans hjs)
    obtain ⟨z, ⟨hz, -⟩, -⟩ := F.isMarking.existsUnique_dart hcr true
    exact ⟨z, (PlaneDiagram.link_apply_eq_of_sameParam F.link hz).trans his⟩
  have hcont : ContinuousOn (fun t => Φ (a + t * (b - a)) (F.comp x) (u t)) (Set.Icc 0 1) :=
    (continuous_fst.comp_continuousOn (hI.2.1 (F.comp x))).comp
      ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).prodMk hu)
      fun t ht => ⟨hτ t ht, Set.mem_univ _⟩
  have hconst := isPreconnected_Icc.constant_of_mapsTo (Set.finite_range _).isDiscrete hcont hmem
    (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have h4 : F.link (e (F.comp x)) (u 1) = F.link (F.comp x) (F.par x) := by
    simpa only [one_mul, add_sub_cancel, zero_mul, add_zero, hb, ha, hu0] using hconst
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hu1
  obtain ⟨-, m, hm⟩ := F.link.injective h4
  refine F.isMarking.dart_ext ⟨h1.trans (eq_of_isIsotopyPiece_cylinder hI ha hb _), m - k, ?_⟩ h3
  show F.par y - F.par x = _
  push_cast
  linear_combination hm - hk

end Knot
