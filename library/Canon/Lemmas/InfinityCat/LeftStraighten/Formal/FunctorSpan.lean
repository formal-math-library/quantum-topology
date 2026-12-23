/-
The span between a functor category and a category of families.
-/
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The span between a functor category and a category of families

Let `p₀ : Q ⟶ P` and `r₀ : Q ⟶ U` be trivial fibrations, where `U` classifies families over a
point, and for a simplicial set `K` let `a : R ⟶ Fun(K, U)` and `b : R ⟶ N` be trivial
fibrations.  Then `Fun(K, P) ⟵ Fun(K, Q) ×_{Fun(K, U)} R ⟶ N` is a span of trivial fibrations,
so it gives an equivalence `Fun(K, P) ⟶ N`.  It is natural in `K` up to natural equivalence, and
is naturally equivalent to a given map as soon as that map lifts to `Fun(K, Q) ⟶ R`.

## Main results

* `InfinityCat.isEquivalence_functorSpanMap`: the map is an equivalence.
* `InfinityCat.areNaturallyEquivalent_functorSpanMap_square`: naturality in `K`.
* `InfinityCat.areNaturallyEquivalent_functorSpanMap`: the comparison with a given map.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace InfinityCat

variable {P Q U K R N : SSet.{u}} {p₀ : Q ⟶ P} {r₀ : Q ⟶ U} {a : R ⟶ (ihom K).obj U}

/-- The left leg of the span between functors into `P` and families over `K`. -/
noncomputable def functorSpanLeft (p₀ : Q ⟶ P) (r₀ : Q ⟶ U) (a : R ⟶ (ihom K).obj U) :
    pullback ((ihom K).map r₀) a ⟶ (ihom K).obj P :=
  pullback.fst _ _ ≫ (ihom K).map p₀

/-- The left leg of the span is a trivial fibration. -/
theorem trivialFibrations_functorSpanLeft (hp₀ : trivialFibrations p₀)
    (ha : trivialFibrations a) : trivialFibrations (functorSpanLeft p₀ r₀ a) :=
  trivialFibrations_comp
    (trivialFibrations_of_isPullback (IsPullback.of_hasPullback ((ihom K).map r₀) a).flip ha)
    (trivialFibrations_ihom_map hp₀ K)

/-- The right leg of the span is a trivial fibration. -/
theorem trivialFibrations_functorSpanRight (hr₀ : trivialFibrations r₀) {b : R ⟶ N}
    (hb : trivialFibrations b) :
    trivialFibrations (pullback.snd ((ihom K).map r₀) a ≫ b) :=
  trivialFibrations_comp
    (trivialFibrations_of_isPullback (IsPullback.of_hasPullback ((ihom K).map r₀) a)
      (trivialFibrations_ihom_map hr₀ K))
    hb

/-- The map from functors into `P` to `N` given by the span. -/
noncomputable def functorSpanMap (hp₀ : trivialFibrations p₀) (r₀ : Q ⟶ U)
    (ha : trivialFibrations a) (b : R ⟶ N) : (ihom K).obj P ⟶ N :=
  spanMap (trivialFibrations_functorSpanLeft (r₀ := r₀) hp₀ ha)
    (pullback.snd ((ihom K).map r₀) a ≫ b)

/-- The map from functors into `P` to `N` given by the span is an equivalence. -/
theorem isEquivalence_functorSpanMap [Quasicategory P] (hp₀ : trivialFibrations p₀)
    (hr₀ : trivialFibrations r₀) (ha : trivialFibrations a) {b : R ⟶ N}
    (hb : trivialFibrations b) : IsEquivalence (functorSpanMap hp₀ r₀ ha b) :=
  isEquivalence_spanMap _ (trivialFibrations_functorSpanRight hr₀ hb)

/-- The map given by the span commutes with restriction along `k : K' ⟶ K` up to natural
equivalence. -/
theorem areNaturallyEquivalent_functorSpanMap_square {K' R' N' : SSet.{u}}
    {a' : R' ⟶ (ihom K').obj U} {b' : R' ⟶ N'} {b : R ⟶ N} (hp₀ : trivialFibrations p₀)
    (ha : trivialFibrations a) (ha' : trivialFibrations a') (k : K' ⟶ K) {w : R ⟶ R'}
    {n : N ⟶ N'} (hwa : w ≫ a' = a ≫ (pre k).app U) (hwb : w ≫ b' = b ≫ n) :
    AreNaturallyEquivalent (functorSpanMap hp₀ r₀ ha b ≫ n)
      ((pre k).app P ≫ functorSpanMap hp₀ r₀ ha' b') :=
  areNaturallyEquivalent_spanMap_square _ _
    (w := pullback.lift (pullback.fst ((ihom K).map r₀) a ≫ (pre k).app Q)
      (pullback.snd ((ihom K).map r₀) a ≫ w) (by
        rw [Category.assoc, Category.assoc, hwa, ← pullback.condition_assoc, (pre k).naturality r₀]))
    (by
      rw [functorSpanLeft, functorSpanLeft, pullback.lift_fst_assoc, Category.assoc,
        Category.assoc, (pre k).naturality p₀])
    (by rw [pullback.lift_snd_assoc, Category.assoc, hwb, Category.assoc])

/-- If `φ : Fun(K, P) ⟶ N` lifts to a map `c : Fun(K, Q) ⟶ R` over `Fun(K, U)`, then the map
given by the span is naturally equivalent to `φ`. -/
theorem areNaturallyEquivalent_functorSpanMap {b : R ⟶ N} (hp₀ : trivialFibrations p₀)
    (ha : trivialFibrations a) {φ : (ihom K).obj P ⟶ N} (c : (ihom K).obj Q ⟶ R)
    (hca : c ≫ a = (ihom K).map r₀) (hcb : c ≫ b = (ihom K).map p₀ ≫ φ) :
    AreNaturallyEquivalent (functorSpanMap hp₀ r₀ ha b) φ := by
  let l : (ihom K).obj Q ⟶ pullback ((ihom K).map r₀) a :=
    pullback.lift (𝟙 _) c (by rw [Category.id_comp, hca])
  let s := trivialFibrationSection (trivialFibrations_ihom_map hp₀ K)
  have h := areNaturallyEquivalent_spanMap
    (q := pullback.snd ((ihom K).map r₀) a ≫ b)
    (trivialFibrations_functorSpanLeft (r₀ := r₀) hp₀ ha)
    (s ≫ l) (by
      rw [functorSpanLeft, Category.assoc, pullback.lift_fst_assoc, Category.id_comp]
      exact trivialFibrationSection_comp _)
  rw [Category.assoc, pullback.lift_snd_assoc, hcb] at h
  rwa [← Category.assoc, trivialFibrationSection_comp, Category.id_comp] at h

end InfinityCat
