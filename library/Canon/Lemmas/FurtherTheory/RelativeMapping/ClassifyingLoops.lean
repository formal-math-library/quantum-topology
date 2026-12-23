import Canon.DerivedGeometry.MappingStack
import Canon.Lemmas.DerivedGeometry.RelativeMappingExamples
import Canon.Lemmas.FurtherTheory.RelativeMapping.Gluing
import Canon.Lemmas.FurtherTheory.RelativeMapping.KernelConjugation
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst

/-!
# Loops of classifying prestacks

An equivalence of left fibrations over a quasicategory is a weak homotopy equivalence on the fibres.
Over an algebra the loop stack of the classifying prestack of a group `G` is the groupoid of `G`
acting on itself by conjugation.  So it has several components when `G` is not trivial, and its
base point is no equivalence to the classifying prestack.

## Main results

* `FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt`
* `FurtherTheory.RelativeMapping.exists_weakEquivalence_loopStack`: `LBG = G/G`.
* `FurtherTheory.RelativeMapping.not_isEquivalenceOver_basePoint`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Opposite
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory.RelativeMapping

/-- An equivalence of left fibrations over a quasicategory is a weak homotopy equivalence on the
fibres. -/
theorem isWeakEquivalence_fibreMapAt {B : SSet.{u}} [Quasicategory B] {X Y : Over B}
    (hY : leftFibrations Y.hom) (e : X ⟶ Y)
    (he : InfinityCat.IsEquivalenceOver X.hom Y.hom e.left) (A : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreMapAt e A) := by
  obtain ⟨ha, g, hg, hΦ, hΨ⟩ := he
  obtain ⟨-, Φ, hΦ₀, hΦ₁, hΦ, -⟩ := hΦ
  obtain ⟨-, Ψ, hΨ₀, hΨ₁, hΨ, -⟩ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm
    (leftFibrations.isCoCartesianFibration hY) hΨ
  rw [Category.id_comp] at hΦ hΨ
  exact InfinityCat.isWeakEquivalence_fibre_of_homotopyInverse e.left ha g hg
    Φ hΦ₀ hΦ₁ hΦ Ψ hΨ₀ hΨ₁ hΨ A

/-- The fibre of a product over a vertex of the first factor is the second factor. -/
def constantFibreIso {B : SSet.{u}} (W : SSet.{u}) (A : B _⦋0⦌) :
    fibreAt (Over.mk (fst B W)) A ≅ W where
  hom := pullback.fst _ _ ≫ snd B W
  inv := pullback.lift (lift (SSet.const A) (𝟙 W)) (stdSimplex.isTerminalObj₀.from W)
    ((lift_fst _ _).trans (SSet.comp_const _ _).symm)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · refine (Category.assoc _ _ _).trans ((whisker_eq _ (lift_fst _ _)).trans ?_)
        exact (SSet.comp_const _ _).trans
          ((pullback.condition (f := fst B W) (g := SSet.const (X := Δ[0]) A)).trans
            (SSet.comp_const _ _)).symm
      · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    rw [pullback.lift_fst_assoc, lift_snd]

variable {k : Type u} [CommRing k]

/-- **`LBG = G/G`.** Over an algebra the loop stack of the classifying prestack of `G` is, up to weak
homotopy equivalence, the groupoid of `G` acting on itself by conjugation. -/
theorem exists_weakEquivalence_loopStack (G : Type (u + 1)) [Group G]
    (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ r : fibreAt (loopStack (classifyingPrestack k G)).obj A ⟶
        nerve (ActionCategory (ConjAct G) G), HigherCat.IsWeakEquivalence r := by
  let φ : G →* PUnit.{u + 2} := 1
  have hpt : ∀ {W : SSet.{u + 1}} (a b : W ⟶ nerve (SingleObj PUnit.{u + 2})), a = b := by
    intro W a b
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := Unit) _ _)
      fun _ _ _ => Subsingleton.elim (α := PUnit.{u + 2}) _ _
  let b : fibreAt (point k).obj A ≅ nerve (SingleObj PUnit.{u + 2}) :=
    { hom := SSet.const (nerveEquiv.symm (SingleObj.star _))
      inv := pullback.lift (SSet.const A) (stdSimplex.isTerminalObj₀.from _)
        ((Category.comp_id _).trans (SSet.comp_const _ _).symm)
      hom_inv_id := by
        apply pullback.hom_ext
        · refine (Category.assoc _ _ _).trans ((whisker_eq _ (pullback.lift_fst _ _ _)).trans ?_)
          refine (SSet.comp_const _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          exact ((Category.comp_id _).symm.trans
            ((pullback.condition (f := (point k).obj.hom)).trans (SSet.comp_const _ _))).symm
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := hpt _ _ }
  obtain ⟨r, hr⟩ := exists_isWeakEquivalence_selfIntersection φ
    (fibreMapAt (toPoint (classifyingPrestack k G)).hom A) (constantFibreIso _ A) b (hpt _ _)
  obtain ⟨e, -⟩ := nonempty_iso_loopsFibre (toPoint (classifyingPrestack k G)).hom A
  let F : ActionCategory (ConjAct G) φ.ker ⥤ ActionCategory (ConjAct G) G :=
    { obj := fun t => ((t.back : G) : ActionCategory (ConjAct G) G)
      map := fun f => ⟨f.1, congrArg Subtype.val f.2⟩ }
  have : F.Faithful := ⟨fun h => Subtype.ext (congrArg Subtype.val h :)⟩
  have : F.Full := ⟨fun g => ⟨⟨g.1, Subtype.ext g.2⟩, rfl⟩⟩
  have : F.EssSurj := ⟨fun t => ⟨(⟨t.back, rfl⟩ : φ.ker), ⟨eqToIso (ActionCategory.back_coe t)⟩⟩⟩
  have : F.IsEquivalence := {}
  have he : HigherCat.IsWeakEquivalence e.hom := HigherCat.isWeakEquivalence_of_isIso _
  exact ⟨e.hom ≫ r ≫ nerveMap F, he.comp
    (hr.comp (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence F))⟩

/-- The classifying prestack of a group that is not trivial has loops that are not constant: the
base point is no equivalence from its loop stack. -/
theorem not_isEquivalenceOver_basePoint (G : Type (u + 1)) [Group G] [Nontrivial G] :
    ¬ InfinityCat.IsEquivalenceOver (loopStack (classifyingPrestack k G)).obj.hom
      (classifyingPrestack k G).obj.hom
      (loopStack.basePoint (classifyingPrestack k G)).hom.left := by
  intro h
  have := animatedAlgebras.quasicategory k
  let A : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra (k := k) k
  have hb := (isWeakEquivalence_fibreMapAt (classifyingPrestack k G).property
    (loopStack.basePoint (classifyingPrestack k G)).hom h A).bijective_mapπ₀
  obtain ⟨r, hr⟩ := exists_weakEquivalence_loopStack (k := k) G A
  have hc : Subsingleton (SSet.π₀ (fibreAt (classifyingPrestack k G).obj A)) := by
    let e := constantFibreIso (B := animatedAlgebras k) (nerve (SingleObj G)) A
    have he : HigherCat.IsWeakEquivalence e.hom := HigherCat.isWeakEquivalence_of_isIso _
    have hn : Subsingleton (SSet.π₀ (nerve (SingleObj G))) := ⟨fun x y => by
      obtain ⟨x, rfl⟩ := x.mk_surjective
      obtain ⟨y, rfl⟩ := y.mk_surjective
      exact congrArg _ (nerveEquiv.injective (Subsingleton.elim (α := Unit) _ _))⟩
    exact ⟨fun x y => he.bijective_mapπ₀.1 (hn.elim _ _)⟩
  have hs : Subsingleton (SSet.π₀ (nerve (ActionCategory (ConjAct G) G))) :=
    ⟨fun x y => by
      obtain ⟨x, rfl⟩ := hr.bijective_mapπ₀.2 x
      obtain ⟨y, rfl⟩ := hr.bijective_mapπ₀.2 y
      exact congrArg _ (hb.1 (hc.elim _ _))⟩
  -- being the unit is kept by conjugation
  let isOne : SSet.π₀ (nerve (ActionCategory (ConjAct G) G)) → Prop :=
    SSet.π₀.lift (fun x => (nerveEquiv x).back = 1) fun x y e => by
      let a : ConjAct G := (nerve.homEquiv e).1
      have h : a • (nerveEquiv x).back = (nerveEquiv y).back := (nerve.homEquiv e).2
      rw [← h, ConjAct.smul_def]
      exact propext conj_eq_one_iff.symm
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := congrArg isOne (hs.elim (.mk (nerveEquiv.symm ((g : G) : ActionCategory (ConjAct G) G)))
    (.mk (nerveEquiv.symm ((1 : G) : ActionCategory (ConjAct G) G))))
  exact hg (this.mpr rfl)

end FurtherTheory.RelativeMapping

end
