import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgeExtension
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgePushout
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SliceFinal

/-!
# Base change for restriction of sections from base change over slices

Suppose that every vertex of `K` is the image of a strongly initial vertex of a left fibration
`U → K`, a slice, over which restriction along the base change of `z` has pointwise final
objects.  Then every edge of `K` lifts to a slice, so restriction along `z` has a right adjoint,
computed pointwise, and it commutes with restriction along left fibrations.  Over a slice pointwise
finality of the values of a right adjoint is base change along the slices over it.  For sheaves
this reduces base change for a map of stacks to base change along the maps of affines between the
points of its target (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `InfinityCat.LocalComma.HasSliceFinals`: the hypothesis.
* `InfinityCat.LocalComma.HasSliceFinals.exists_adjunction`: the right adjoint exists.
* `InfinityCat.LocalComma.HasSliceFinals.isExchangeEquivalence`: base change along left fibrations.
* `InfinityCat.LocalComma.isPointwiseFinal_toComma_of_exchange`: the hypothesis over a slice.
-/

universe u

open CategoryTheory SSet Simplicial Limits MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open MarkedPair

namespace LocalComma

variable {X S K Z : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}

/-- Every vertex of `K` lifts to a strongly initial vertex of a left fibration over `K` over
which restriction along the base change of `z` has pointwise final objects. -/
def HasSliceFinals (q : X ⟶ S) (v : K ⟶ S) (z : Z ⟶ K) : Prop :=
  ∀ p : K _⦋0⦌, ∃ (U Z' : SSet.{u}) (g : U ⟶ K) (z' : Z' ⟶ U) (gZ : Z' ⟶ Z)
    (_ : IsPullback gZ z' z g) (x : U _⦋0⦌),
    leftFibrations g ∧ g.app _ x = p ∧ IsStronglyInitial x ∧
      ∀ d' : (sectionsOver q (z' ≫ g ≫ v)) _⦋0⦌,
        ∃ u : (restrictionComma q (g ≫ v) z' d') _⦋0⦌,
          IsPointwiseFinal ((toComma q (g ≫ v) z' d').app _ u)

namespace HasSliceFinals

variable [Quasicategory S] (hq : IsCoCartesianFibration q) (h : HasSliceFinals q v z)
  (d : (sectionsOver q (z ≫ v)) _⦋0⦌)
include hq h

/-- Pointwise final objects exist over maps that start at a vertex. -/
theorem exists_isPointwiseFinal {L : SSet.{u}} {k₀ : (Δ[0] : SSet.{u}) ⟶ L}
    (hk₀ : leftAnodyne k₀) (σ : L ⟶ K) :
    ∃ w : (comma q v z d σ) _⦋0⦌, IsPointwiseFinal w := by
  obtain ⟨U, Z', g, z', gZ, hz, x, hg, hgx, -, hu⟩ := h (SSet.yonedaEquiv (k₀ ≫ σ))
  have := hk₀ g hg
  have sq : CommSq (SSet.yonedaEquiv.symm x) k₀ g σ :=
    ⟨by rw [SSet.yonedaEquiv_symm_comp, hgx, Equiv.symm_apply_apply]⟩
  obtain ⟨u, hu⟩ := hu ((restriction q gZ
    (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)).app _ d)
  rw [← sq.fac_right]
  exact exists_isPointwiseFinal_of_restriction hq hg hz hu sq.lift

variable [Quasicategory K]

/-- The pointwise right Kan extension exists. -/
theorem exists_isPointwiseFinal_toComma :
    ∃ u : (restrictionComma q v z d) _⦋0⦌,
      IsStronglyFinal u ∧ IsPointwiseFinal ((toComma q v z d).app _ u) := by
  refine exists_isPointwiseFinal_of_edges hq (fun y => ?_)
    fun σ => h.exists_isPointwiseFinal hq d leftAnodyne_start σ
  obtain ⟨w, hw⟩ := h.exists_isPointwiseFinal hq d
    (fun _ p _ => inferInstance : leftAnodyne (𝟙 (Δ[0] : SSet.{u}))) y
  exact ⟨w, hw.isStronglyFinal hq⟩

/-- Strongly final objects are pointwise final. -/
theorem isPointwiseFinal {u : (restrictionComma q v z d) _⦋0⦌} (hu : IsStronglyFinal u) :
    IsPointwiseFinal ((toComma q v z d).app _ u) := by
  obtain ⟨u', hu', hpw⟩ := h.exists_isPointwiseFinal_toComma hq d
  obtain ⟨e⟩ := hu.nonempty_edge u'
  exact hpw.of_invertible hq.1 (IsInvertibleEdge.map (hu'.isInvertibleEdge hu e) _)

omit d

/-- **Restriction has a right adjoint.** -/
theorem exists_adjunction :
    ∃ G, Nonempty (InfinityCat.Adjunction
      (ObjectProperty.homMk (restriction q z (rfl : z ≫ v = z ≫ v)) :
        (⟨sectionsOver q v, quasicategory_sectionsOver hq.1 v⟩ : SSet.QCat.{u}) ⟶
          ⟨sectionsOver q (z ≫ v), quasicategory_sectionsOver hq.1 _⟩) G) :=
  exists_adjunction_of_overObjects _ fun d =>
    ⟨_, (h.exists_isPointwiseFinal_toComma hq d).choose_spec.1⟩

/-- **Base change.**  The right adjoint of restriction along `z` commutes with restriction along
left fibrations. -/
theorem isExchangeEquivalence {K' Z' : SSet.{u}} [Quasicategory K'] {g : K' ⟶ K} {z' : Z' ⟶ K'}
    {gZ : Z' ⟶ Z} (hg : leftFibrations g) (hz : IsPullback gZ z' z g)
    {G : (⟨sectionsOver q (z ≫ v), quasicategory_sectionsOver hq.1 _⟩ : SSet.QCat.{u}) ⟶
      ⟨sectionsOver q v, quasicategory_sectionsOver hq.1 v⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (restriction q z rfl)) G)
    {G' : (⟨sectionsOver q (z' ≫ g ≫ v), quasicategory_sectionsOver hq.1 _⟩ : SSet.QCat.{u}) ⟶
      ⟨sectionsOver q (g ≫ v), quasicategory_sectionsOver hq.1 _⟩}
    (adj' : InfinityCat.Adjunction (ObjectProperty.homMk (restriction q z' rfl)) G') :
    IsExchangeEquivalence adj adj' (ObjectProperty.homMk (restriction q g rfl))
      (ObjectProperty.homMk (restriction q gZ
        (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)))
      (fst _ Δ[1] ≫ restriction q g rfl ≫ restriction q z' rfl) :=
  isExchangeEquivalence_restriction q v hq hg hz adj adj' fun d =>
    h.isPointwiseFinal hq d (adj.isStronglyFinal_counitObject d)

end HasSliceFinals

variable [Quasicategory S]

/-- **Base change over slices makes the values of a right adjoint pointwise final.** -/
theorem isPointwiseFinal_toComma_of_exchange (hq : IsCoCartesianFibration q)
    {G : (⟨sectionsOver q (z ≫ v), quasicategory_sectionsOver hq.1 _⟩ : SSet.QCat.{u}) ⟶
      ⟨sectionsOver q v, quasicategory_sectionsOver hq.1 v⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (restriction q z rfl)) G)
    (h : ∀ p : K _⦋0⦌, ∃ (K' Z' : SSet.{u}) (g : K' ⟶ K) (z' : Z' ⟶ K') (gZ : Z' ⟶ Z)
      (hz : IsPullback gZ z' z g) (x : K' _⦋0⦌)
      (G' : (⟨sectionsOver q (z' ≫ g ≫ v), quasicategory_sectionsOver hq.1 _⟩ : SSet.QCat.{u}) ⟶
        ⟨sectionsOver q (g ≫ v), quasicategory_sectionsOver hq.1 _⟩)
      (adj' : InfinityCat.Adjunction (ObjectProperty.homMk (restriction q z' rfl)) G'),
      leftFibrations g ∧ g.app _ x = p ∧ IsStronglyInitial x ∧
        IsExchangeEquivalence adj adj' (ObjectProperty.homMk (restriction q g rfl))
          (ObjectProperty.homMk (restriction q gZ
            (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)))
          (fst _ Δ[1] ≫ restriction q g rfl ≫ restriction q z' rfl))
    (d : (sectionsOver q (z ≫ v)) _⦋0⦌) :
    IsPointwiseFinal ((toComma q v z d).app _ (adj.counitObject d)) := by
  refine isPointwiseFinal_toComma_of_restrictions hq fun p => ?_
  obtain ⟨K', Z', g, z', gZ, hz, x, G', adj', hg, hgx, hx, he⟩ := h p
  exact ⟨K', Z', g, z', gZ, hz, x, hg, hgx, hx,
    Adjunction.isStronglyFinal_mapSquare_counitObject adj adj'
      (ObjectProperty.homMk (restriction q g rfl))
      (ObjectProperty.homMk (restriction q gZ
        (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)))
      ((restriction_comp (rfl : z ≫ v = z ≫ v)
          (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)).trans
        ((restriction_congr _ _ hz.w).trans
          (restriction_comp (rfl : g ≫ v = g ≫ v) (rfl : z' ≫ g ≫ v = z' ≫ g ≫ v)).symm)) he d⟩

end LocalComma

end InfinityCat
