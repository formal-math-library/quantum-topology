/-
The `gl₂` homology of the cables of the unknot of framing zero.
-/
import Canon.Lemmas.FoamCategories.Kirby.FramedUnknot
import Canon.Lemmas.KhovanovStudies.CrossinglessRanks
import Canon.Lemmas.KhovanovStudies.UnknotCable
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.FurtherNotions.CableSpaces
import Canon.Lemmas.FurtherNotions.UnknotCables

/-!
# The homology of the cables of the unknot

The cables of the round unknot along its tube of framing zero have diagrams without crossings, and
those along the other tubes of framing zero of an unknot have the same homology.  So every cabling
functor of `gl₂` Khovanov–Rozansky homology has the graded ranks `q^t (q + q⁻¹)^m` there, and the
results on such functors apply to the homology of the coloured unknot.

## Main results

* `FurtherNotions.KirbyColour.hasUnknotRanks_of_isKhovanovCablingFunctor`: the ranks.
* `FurtherNotions.KirbyColour.exists_hasUnknotRanks`: the homology of the coloured unknot is a value of
  a functor with these ranks.
-/

noncomputable section

open CategoryTheory FoamCat FoamCat.KirbyColour
open scoped Manifold

namespace FurtherNotions.KirbyColour

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}

/-- The exponential tube of the round circle has framing zero. -/
theorem linkingNumber_corePair_unknotTube (i : Fin 1) :
    (HandledUnknot.unknotTube.corePair i).linkingNumber 0 1 = 0 := by
  have e : ∀ (T : Knot.Tube Knot.unknot) (t : ℝ) (w : ℂ), (T.twist 0) i (t, w) = T i (t, w) :=
    fun T t w => by simp [Knot.Tube.twist_apply]
  have h := linkingNumber_corePair_unknotTube_twist 0 i
  rw [neg_zero] at h
  rw [← h]
  exact congrArg (fun K : Knot.Link _ _ 2 => K.linkingNumber 0 1)
    (Knot.Link.ext fun j t => (e HandledUnknot.unknotTube t _).symm)

/-- Without crossings `KhR₂` is finite-dimensional in each bidegree. -/
theorem finite_khRTwoPart_of_crossingless (k : Type) [Field k] [CharZero k]
    (so : Lasagna.StateOrders) {D : BarNatan.OrientedTangleDiagram []} (hD : D.numCrossings = 0)
    (p : ℤ × ℤ) : Module.Finite k ((Lasagna.khRTwoPart so D p).baseChange k) := by
  obtain ⟨h, q⟩ := p
  rw [Lasagna.DeathMovie.khRTwoPart_of_crossingless so hD]
  rcases eq_or_ne h 0 with rfl | hh
  · obtain ⟨e, -⟩ := Lasagna.DeathMovie.exists_linearEquiv_part hD Fin.instLinearOrder (so D)
    have := Module.Finite.equiv e.symm
    infer_instance
  · rw [Lasagna.DeathMovie.part_eq_bot hD _ _ hh, Submodule.baseChange_bot]
    infer_instance

/-- **The cables of an unknot of framing zero** have the graded ranks `q^t (q + q⁻¹)^m` in `gl₂`
Khovanov–Rozansky homology, whatever its tube. -/
theorem hasUnknotRanks_of_isKhovanovCablingFunctor (hA : A.IsKhRTwo)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {T : Knot.Tube K}
    (hK : K.IsotopicB Knot.unknot) (hT : (T.corePair 0).linkingNumber 0 1 = 0)
    {Φ : MultilinearFunctor k 1} (hΦ : IsKhovanovCablingFunctor A T Φ) : HasUnknotRanks Φ := by
  classical
  obtain ⟨η, -⟩ := hΦ.exists_cableIso
  have hlk : ∀ i, (T.corePair i).linkingNumber 0 1 =
      (HandledUnknot.unknotTube.corePair i).linkingNumber 0 1 := fun i => by
    rw [linkingNumber_corePair_unknotTube, Subsingleton.elim i 0, hT]
  let so : Lasagna.StateOrders := fun Z =>
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨e, -⟩ := hA.shellLaw so
  have key : ∀ (t : ℤ) (m : ℕ) (p : ℤ × ℤ), ∃ D : BarNatan.OrientedTangleDiagram [],
      D.numCrossings = 0 ∧ D.arcs.loops = m ∧
      Nonempty (Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) p ≃ₗ[k]
        (Lasagna.khRTwoPart so D (p.1, p.2 - t)).baseChange k) := fun t m p => by
    obtain ⟨D, F, hD, hl, hF, hc⟩ := HandledUnknot.exists_isPlaneRecord_framedCable (fun _ => m)
      (BarNatan.OrientedTangleDiagram.circles (Fintype.card (Parallel fun _ : Fin 1 => m))
        fun _ => true) rfl rfl
    refine ⟨D, hD, hl.trans (by simp [Parallel]), ?_⟩
    obtain ⟨f⟩ := nonempty_space_framedCable_equiv A hK T HandledUnknot.unknotTube hlk
      (fun _ => m) (p.1, p.2 - ∑ _ : Fin 1, t)
    have h := ((η (fun _ => t) (fun _ => m) p).trans f).trans (e D F hF _ hc _)
    rw [Fin.sum_univ_one] at h
    exact ⟨h⟩
  refine ⟨fun t m p => ?_, fun t m p => ?_⟩
  · obtain ⟨D, hD, -, ⟨E⟩⟩ := key t m p
    have := finite_khRTwoPart_of_crossingless k so hD (p.1, p.2 - t)
    exact Module.Finite.equiv E.symm
  · obtain ⟨D, hD, hl, ⟨E⟩⟩ := key t m p
    rw [E.finrank_eq, KhovanovStudies.finrank_khRTwoPart_of_crossingless k so hD, hl]
    split_ifs with hp
    · rw [show ((LaurentPolynomial.T t : LaurentPolynomial ℤ) * _).coeff p.2 = _ from
        (congrArg _ (add_sub_cancel t p.2).symm).trans
          (AddMonoidAlgebra.coeff_single_mul_add _ _ _ _), one_mul]
    · rfl

/-- **The coloured unknot of framing zero** has as its `gl₂` homology the value at its colour of a
functor with the ranks `q^t (q + q⁻¹)^m`. -/
theorem exists_hasUnknotRanks (hA : A.IsKhRTwo)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {X : Fin 1 → AnnularColour k} {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hH : IsColouredKhR A L X H) (hL : L.toLink.IsotopicB Knot.unknot.toSphere)
    (hf : L.framing 0 = 0) :
    ∃ (Φ : MultilinearFunctor k 1)
      (Ψ : (Fin 1 → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)),
      HasUnknotRanks Φ ∧ IsColourExtension Φ.toFunctor Ψ ∧ ∀ p, Nonempty (H p ≅ Ψ.obj X p) := by
  obtain ⟨K, T, hK, hT, Φ, Ψ, hΦ, -, hΨ, hp⟩ := hH
  exact ⟨Φ, Ψ, hasUnknotRanks_of_isKhovanovCablingFunctor hA
    (Knot.Link.isotopic_toSphere_iff.1 (hK.trans hL)) ((hT 0).trans hf) hΦ, hΨ, hp⟩

end FurtherNotions.KirbyColour

end
