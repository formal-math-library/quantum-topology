import Canon.Lemmas.InfinityCat.PointwiseAdjoint.NerveCriterion
import Canon.Lemmas.InfinityCat.Proofs.TowerSectionsLimit
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# The pointwise criterion over towers

Let a tower in the comma of a functor `j` under an object `y` compute sections, with maps on the
values at its vertices that identify the sections over each stage with a finite power of a Kan
complex.  Then composition with a map out of pairs satisfies the pointwise criterion at `y` as
soon as its coefficients at the vertices identify the arrows out of `y` with the countable power.
Coefficients only matter up to homotopy, one at a time, and each is composition at one arrow out
of `y`.

## Main results

* `InfinityCat.TowerSections.isWeakEquivalence_coefficient_lift`: coefficients up to homotopy.
* `InfinityCat.pairsPush_precomp_pairs`: composition read on one family of pairs.
* `InfinityCat.isWeakEquivalence_pairsPush_structuredArrow_tower`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- A map to a power of a Kan complex that is, factor by factor, homotopic to a weak equivalence
is a weak equivalence. -/
theorem TowerSections.isWeakEquivalence_coefficient_lift {X A : SSet.{u}} [KanComplex A]
    {J : Type} (f g : J → (X ⟶ A))
    (h : ∀ i, HigherCat.HomotopyClass.mk (f i) = HigherCat.HomotopyClass.mk (g i))
    (hg : HigherCat.IsWeakEquivalence (Pi.lift g)) : HigherCat.IsWeakEquivalence (Pi.lift f) := by
  have H := fun i ↦ (HigherCat.nonempty_homotopy_of_mk_eq (h i).symm).some
  refine hg.of_homotopyClass_eq (HigherCat.HomotopyClass.mk_eq_of_homotopy
    { h := Pi.lift fun i ↦ (H i).h
      h₀ := Pi.hom_ext _ _ fun i ↦ by
        rw [Category.assoc, Pi.lift_π]
        exact (H i).h₀.trans (Pi.lift_π g i).symm
      h₁ := Pi.hom_ext _ _ fun i ↦ by
        rw [Category.assoc, Pi.lift_π]
        exact (H i).h₁.trans (Pi.lift_π f i).symm
      rel := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.1.2 : False).elim })

/-- The vertex `l` of the tower index. -/
abbrev TowerSections.point (l : ℕ) : Δ[0] ⟶ TowerSections.index.{u} :=
  SSet.yonedaEquiv.symm (TowerSections.top l) ≫ (TowerSections.stage l).ι

/-- Composition with a map out of pairs, read on a family `s` of pairs, is the restriction to the
arrows of `s` followed by composition with it on the ends of `s`. -/
theorem pairsPush_precomp_pairs {K Z M W T : SSet.{u}} {z : Z ⟶ K} {m : M ⟶ K} {p : W ⟶ Z}
    (c₀ : pullback m z ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m z) {P : Over K}
    (s : T ⟶ pullback P.hom z) {b : T ⟶ Z} (hs : s ≫ pullback.snd P.hom z = b) :
    pairsPush c₀ hc₀ P ≫ mapOver.precomp s hs p =
      mapOver.precomp (s ≫ pullback.fst P.hom z) (p := b ≫ z)
          (by rw [Category.assoc, pullback.condition, reassoc_of% hs]) m ≫
        pairsPush c₀ hc₀ (Over.mk (b ≫ z)) ≫
          mapOver.precomp (pullback.lift (𝟙 T) b (Category.id_comp _) :
            T ⟶ pullback (Over.mk (b ≫ z)).hom z) (pullback.lift_snd _ _ _) p := by
  have hw : (s ≫ pullback.fst P.hom z) ≫ P.hom = b ≫ z := by
    rw [Category.assoc, pullback.condition, reassoc_of% hs]
  let i : Over.mk (b ≫ z) ⟶ P := Over.homMk (s ≫ pullback.fst P.hom z) hw
  have hk : pullback.lift (𝟙 T) b (Category.id_comp _) ≫ pairsMap i.left (Over.w i) z = s := by
    refine pullback.hom_ext ?_ ?_
    · simp only [i, pairsMap, Over.homMk_left, Category.assoc, pullback.lift_fst]
      exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)
    · simp only [pairsMap, Category.assoc, pullback.lift_snd, hs]
      exact pullback.lift_snd _ _ _
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (pairsPush_naturality c₀ hc₀ i).symm)
  refine Eq.trans (congrArg (pairsPush c₀ hc₀ P ≫ ·) ?_) (Category.assoc _ _ _).symm
  rw [mapOver.precomp_comp]
  exact SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    (congrArg (fun f => (f ▷ _) ≫ x.1) hk).symm

variable {C U : Type max u v} [Category.{v} C] [Category.{v} U] {j : U ⥤ C}
variable {M W : SSet.{max u v}} {m : M ⟶ nerve C} {p : W ⟶ nerve U}

/-- **The criterion over a tower.**  Let a tower `t` in the structured arrows from `y` compute
sections, and let the maps `θ` on the values at its vertices identify the sections over each stage
with a finite power.  If the coefficients of the composites out of the arrows from `y` identify
these with the countable power, the pointwise criterion holds at `y`. -/
theorem isWeakEquivalence_pairsPush_structuredArrow_tower (hp : SSet.leftFibrations p)
    (c₀ : pullback m (nerveMap j) ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m (nerveMap j)) (y : C)
    (t : TowerSections.index.{max u v} ⟶ nerve (StructuredArrow y j))
    (ht : HigherCat.IsWeakEquivalence (mapOver.precomp t
      (p := t ≫ nerveMap (StructuredArrow.proj y j)) rfl p))
    {A : SSet.{max u v}} [KanComplex A]
    (θ : ∀ i : ℕ,
      mapOver (TowerSections.point (i + 1) ≫ t ≫ nerveMap (StructuredArrow.proj y j)) p ⟶ A)
    (hc : ∀ n, HigherCat.IsWeakEquivalence (Pi.lift fun i : Fin n ↦
      TowerSections.restrict (t ≫ nerveMap (StructuredArrow.proj y j)) p
          (m := i + 1) (n := n) i.2 ≫
        mapOver.precomp (SSet.yonedaEquiv.symm (TowerSections.top (i.1 + 1)))
          (Category.assoc _ _ _).symm p ≫ θ i))
    (hcomp : HigherCat.IsWeakEquivalence (Pi.lift fun i : ℕ ↦
      pairsPush c₀ hc₀ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)) ≫
        mapOver.precomp (TowerSections.point (i + 1) ≫ t ≫ structuredArrowToPairs y j)
          (p := TowerSections.point (i + 1) ≫ t ≫ nerveMap (StructuredArrow.proj y j))
          ((Category.assoc _ _ _).trans (congrArg (TowerSections.point (i + 1) ≫ ·)
            ((Category.assoc _ _ _).trans
              (congrArg (t ≫ ·) (structuredArrowToPairs_snd y j))))) p ≫ θ i)) :
    HigherCat.IsWeakEquivalence
      (pairsPush c₀ hc₀ (outArrows (SSet.const (nerveEquiv.symm y) : Δ[0] ⟶ nerve C)) ≫
        mapOver.precomp (structuredArrowToPairs y j) (structuredArrowToPairs_snd y j) p) := by
  refine ht.of_comp_right ((TowerSections.isWeakEquivalence_coefficients (A := A)
    (t ≫ nerveMap (StructuredArrow.proj y j)) hp
    (fun i ↦ mapOver.precomp (SSet.yonedaEquiv.symm (TowerSections.top (i + 1)))
      (Category.assoc _ _ _).symm p ≫ θ i) hc).of_comp_right ?_)
  refine Eq.mp (congrArg HigherCat.IsWeakEquivalence (Pi.hom_ext _ _ fun i ↦ ?_)) hcomp
  simp only [Category.assoc, Pi.lift_π]
  simp only [← Category.assoc, mapOver.precomp_comp]

end InfinityCat
