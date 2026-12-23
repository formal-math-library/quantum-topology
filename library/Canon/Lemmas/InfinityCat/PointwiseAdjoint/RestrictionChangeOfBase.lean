import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ChangeOfBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Pointwise right Kan extensions restrict along left fibrations

Let `g : K' ⟶ K` be a left fibration and `z' : Z' ⟶ K'` the base change of `z : Z ⟶ K` along it.
A section over `K` with an arrow of its restriction to `d` restricts to a section over `K'` with
an arrow of its restriction to the restriction `d'` of `d`, and this is compatible with the change
of base of the local commas.  So pointwise final objects go to pointwise final ones, and the value
of the right adjoint of restriction along `z` restricts to that of the one along `z'`: base change
for restriction of sections (Lurie, *Higher topos theory*, Lemma 4.3.2.13).

## Main definitions and results

* `InfinityCat.LocalComma.restrictionBaseMap`: the map of the categories of extensions.
* `InfinityCat.LocalComma.isPointwiseFinal_toComma_restrictionBaseMap`.
* `InfinityCat.LocalComma.isStronglyFinal_restrictionBaseMap`.
* `InfinityCat.LocalComma.isExchangeEquivalence_restriction`: base change for restriction.
-/

universe u

open CategoryTheory SSet Simplicial Limits MonoidalCategory CartesianMonoidalCategory
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

open MarkedPair

namespace LocalComma

variable {X S K K' Z Z' : SSet.{u}} {g : K' ⟶ K} {z : Z ⟶ K} {z' : Z' ⟶ K'} {gZ : Z' ⟶ Z}
  (w : gZ ≫ z = z' ≫ g) (q : X ⟶ S) (v : K ⟶ S) {d : (sectionsOver q (z ≫ v)) _⦋0⦌}
  {d' : (sectionsOver q (z' ≫ g ≫ v)) _⦋0⦌}
  (hd : (restriction q gZ (by rw [← Category.assoc, w, Category.assoc] :
    gZ ≫ z ≫ v = z' ≫ g ≫ v)).app _ d = d')

/-- The change of base of sections with an arrow of their restriction to `d`. -/
def restrictionBaseMap : restrictionComma q v z d ⟶ restrictionComma q (g ≫ v) z' d' :=
  restrictionSquare g gZ rfl (by rw [← Category.assoc, w, Category.assoc]) w hd

/-- Restriction to the arrows of the base commutes with the change of base. -/
theorem restrictionBaseMap_toComma :
    restrictionBaseMap w q v hd ≫ toComma q (g ≫ v) z' d' =
      toComma q v z d ≫ map q v z d g
          ((Category.comp_id g).trans (Category.id_comp g).symm :
            g ≫ 𝟙 K = 𝟙 K' ≫ g) ≫
        baseMap w q v hd (𝟙 K') := by
  have w₁ : g ≫ 𝟙 K = 𝟙 K' ≫ g := (Category.comp_id g).trans (Category.id_comp g).symm
  have e₁ : (pushTriples w₁ (𝟙 K') ≫ arrowTriplesMap g w₁ (𝟙 K)) ≫ tripleEnd (𝟙 K) (𝟙 K) =
      tripleEnd (𝟙 K') (𝟙 K') ≫ g := by
    rw [Category.assoc, arrowTriplesMap_end, pushTriples_end]
  have e₂ : (pushTriples w (𝟙 K') ≫ arrowTriplesMap g w₁ z) ≫ tripleEnd (𝟙 K) z =
      tripleEnd (𝟙 K') z' ≫ gZ := by
    rw [Category.assoc, arrowTriplesMap_end, pushTriples_end]
  have hv₁ : (pushTriples w₁ (𝟙 K') ≫ arrowTriplesMap g w₁ (𝟙 K)) ≫ tripleEnd (𝟙 K) (𝟙 K) ≫ v =
      tripleEnd (𝟙 K') (𝟙 K') ≫ g ≫ v := by rw [← Category.assoc, e₁, Category.assoc]
  have hv₂ : (pushTriples w (𝟙 K') ≫ arrowTriplesMap g w₁ z) ≫ tripleEnd (𝟙 K) z ≫ z ≫ v =
      tripleEnd (𝟙 K') z' ≫ z' ≫ g ≫ v := by
    rw [← Category.assoc, e₂, Category.assoc, ← Category.assoc gZ, w, Category.assoc]
  have ht : (pushTriples w (𝟙 K') ≫ arrowTriplesMap g w₁ z) ≫ toSlice (𝟙 K) z =
      toSlice (𝟙 K') z' ≫ pushTriples w₁ (𝟙 K') ≫ arrowTriplesMap g w₁ (𝟙 K) := by
    rw [Category.assoc, toSlice_naturality, ← Category.assoc, pushTriples_toSlice, Category.assoc]
  have hc : (restriction q (pushTriples w (𝟙 K') ≫ arrowTriplesMap g w₁ z) hv₂).app _
      (localValue q v z d (𝟙 K)) = localValue q (g ≫ v) z' d' (𝟙 K') := by
    subst hd
    exact (restriction_app_app _ _ (r'' := tripleEnd (𝟙 K') z' ≫ gZ)
      (by rw [Category.assoc, ← Category.assoc gZ, w, Category.assoc]) e₂ d).trans
      (restriction_app_app _ _ (r'' := tripleEnd (𝟙 K') z' ≫ gZ)
      (by rw [Category.assoc, ← Category.assoc gZ, w, Category.assoc]) rfl d).symm
  have hmid : map q v z d g w₁ ≫ baseMap w q v hd (𝟙 K') =
      restrictionSquare (pushTriples w₁ (𝟙 K') ≫ arrowTriplesMap g w₁ (𝟙 K))
        (pushTriples w (𝟙 K') ≫ arrowTriplesMap g w₁ z) hv₁ hv₂ ht hc :=
    overObjects.mapSquare_comp _ _ _ _ (restriction_comp_eq _ _ _ rfl)
      (restriction_comp_eq _ _ _ rfl)
  refine Eq.trans ?_ (congrArg (toComma q v z d ≫ ·) hmid.symm)
  unfold restrictionBaseMap toComma restrictionSquare
  exact overObjects.mapSquare_comp_eq
    ((restriction_comp _ _).trans ((restriction_congr _ _ e₁.symm).trans
      (restriction_comp _ _).symm))
    ((restriction_comp _ _).trans ((restriction_congr _ _ e₂.symm).trans
      (restriction_comp _ _).symm))

variable [Quasicategory S]

/-- **Pointwise final extensions restrict to pointwise final extensions.** -/
theorem isPointwiseFinal_toComma_restrictionBaseMap (hq : IsCoCartesianFibration q)
    (hg : leftFibrations g) (hz : IsPullback gZ z' z g) {u : (restrictionComma q v z d) _⦋0⦌}
    (hu : IsPointwiseFinal ((toComma q v z d).app _ u)) :
    IsPointwiseFinal
      ((toComma q (g ≫ v) z' d').app _ ((restrictionBaseMap w q v hd).app _ u)) := by
  rw [← NatTrans.comp_app_apply, restrictionBaseMap_toComma, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply]
  exact (isPointwiseFinal_baseMap_iff hq hg hz hd _).2 (hu.map g _)

/-- **The right adjoint of restriction commutes with restriction along left fibrations**, as a
pointwise final extension restricts to a strongly final one. -/
theorem isStronglyFinal_restrictionBaseMap [Quasicategory K'] (hq : IsCoCartesianFibration q)
    (hg : leftFibrations g) (hz : IsPullback gZ z' z g) {u : (restrictionComma q v z d) _⦋0⦌}
    (hu : IsPointwiseFinal ((toComma q v z d).app _ u)) :
    IsStronglyFinal ((restrictionBaseMap w q v hd).app _ u) :=
  isStronglyFinal_of_toComma hq
    (isPointwiseFinal_toComma_restrictionBaseMap w q v hd hq hg hz hu)

/-- **Base change for restriction of sections.**  If the counits of a right adjoint of restriction
along `z` are pointwise final, then the exchange map of the square of restrictions given by the
base change of `z` along a left fibration is invertible. -/
theorem isExchangeEquivalence_restriction [Quasicategory K'] (hq : IsCoCartesianFibration q)
    (hg : leftFibrations g) (hz : IsPullback gZ z' z g)
    {G : (⟨sectionsOver q (z ≫ v), quasicategory_sectionsOver hq.1 _⟩ : SSet.QCat.{u}) ⟶
      ⟨sectionsOver q v, quasicategory_sectionsOver hq.1 v⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (restriction q z rfl)) G)
    {G' : (⟨sectionsOver q (z' ≫ g ≫ v), quasicategory_sectionsOver hq.1 _⟩ : SSet.QCat.{u}) ⟶
      ⟨sectionsOver q (g ≫ v), quasicategory_sectionsOver hq.1 _⟩}
    (adj' : InfinityCat.Adjunction (ObjectProperty.homMk (restriction q z' rfl)) G')
    (hfin : ∀ d, IsPointwiseFinal ((toComma q v z d).app _ (adj.counitObject d))) :
    IsExchangeEquivalence adj adj' (ObjectProperty.homMk (restriction q g rfl))
      (ObjectProperty.homMk (restriction q gZ
        (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)))
      (fst _ Δ[1] ≫ restriction q g rfl ≫ restriction q z' rfl) :=
  Adjunction.isExchangeEquivalence_of_isStronglyFinal adj adj'
    (ObjectProperty.homMk (restriction q g rfl))
    (ObjectProperty.homMk (restriction q gZ
      (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)))
    (((restriction_comp (rfl : z ≫ v = z ≫ v)
      (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)).trans
        (restriction_congr _ _ hz.w)).trans
          (restriction_comp (rfl : g ≫ v = g ≫ v) (rfl : z' ≫ g ≫ v = z' ≫ g ≫ v)).symm)
    fun d => isStronglyFinal_restrictionBaseMap hz.w q v rfl hq hg hz (hfin d)

end LocalComma

end InfinityCat
