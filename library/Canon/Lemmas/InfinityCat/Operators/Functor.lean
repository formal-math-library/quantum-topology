import Canon.InfinityCat.Dualisable
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Symmetric monoidal functors preserve dualisable objects

A functor between categories of operators that lies over pointed finite sets and preserves
coCartesian arrows sends a dual pair to a dual pair: the whole witness is carried along.  The
functor of homotopy categories of a symmetric monoidal functor is of this kind.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `InfinityCat.Operators.isDualPair_map`: functors of categories of operators and dual pairs.
* `InfinityCat.Operators.isDualisable_map`: symmetric monoidal functors and dualisable objects.
-/

universe w u v u' v'

open CategoryTheory SSet Simplicial

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {E' : Type u'} [Category.{v'} E']
  {P' : E' ⥤ FinPtd.{w}} (Φ : E ⥤ E')

/-- The image of a pair of arrows into the members of a pair. -/
def mapPair {p x y : E} (π : ∀ i : Fin 2, p ⟶ ![x, y] i) :
    ∀ i : Fin 2, Φ.obj p ⟶ ![Φ.obj x, Φ.obj y] i :=
  Fin.cons (Φ.map (π 0)) (Fin.cons (Φ.map (π 1)) finZeroElim)

theorem mapPair_zero {p x y : E} (π : ∀ i : Fin 2, p ⟶ ![x, y] i) :
    mapPair Φ π 0 = Φ.map (π 0) := rfl

theorem mapPair_one {p x y : E} (π : ∀ i : Fin 2, p ⟶ ![x, y] i) :
    mapPair Φ π 1 = Φ.map (π 1) := rfl

variable (hΦ : ∀ {R S : FinPtd.{w}} (f : R ⟶ S) {a b : E} (φ : a ⟶ b),
  (Φ ⋙ P').IsStronglyCocartesian f φ → P'.IsStronglyCocartesian f (Φ.map φ))

include hΦ

theorem isOperatorTuple_mapPair {p x y : E} {π : ∀ i : Fin 2, p ⟶ ![x, y] i}
    (h : IsOperatorTuple (Φ ⋙ P') π) : IsOperatorTuple P' (mapPair Φ π) := by
  intro i
  fin_cases i <;> exact hΦ _ _ (h _)

/-- A functor over pointed finite sets that preserves coCartesian arrows sends a zigzag to a
zigzag. -/
theorem isZigzag_map {x y z u t p q : E} {h : z ⟶ u} {π : ∀ i : Fin 2, p ⟶ ![x, y] i}
    {κ : ∀ i : Fin 2, q ⟶ ![y, x] i} {c : p ⟶ t} {η : z ⟶ t} {ε : q ⟶ u}
    (H : IsZigzag (Φ ⋙ P') h π κ c η ε) :
    IsZigzag P' (Φ.map h) (mapPair Φ π) (mapPair Φ κ) (Φ.map c) (Φ.map η) (Φ.map ε) := by
  obtain ⟨w, tx, xu, ω, τ, σ, e, e', a, b, o, ι, j, r, k, ⟨hω, hτ, hσ⟩, ⟨he, he₀, he₁⟩,
    ⟨he', he'₀, he'₁⟩, ⟨ha, ha₀, ha₁⟩, ⟨hb, hb₀, hb₁⟩, ho, ⟨hι, hι₀, hι₁⟩, ⟨hj, hj₀, hj₁⟩,
    ⟨hr, hιr⟩, ⟨hk, hak, hjk⟩⟩ := H
  have lift : ∀ {R S : FinPtd.{w}} (f : R ⟶ S) {a b : E} (φ : a ⟶ b),
      (Φ ⋙ P').IsHomLift f φ → P'.IsHomLift f (Φ.map φ) :=
    fun {_ _} f {_ _} φ _ => isHomLift_map_of_comp Φ P' f φ
  refine ⟨Φ.obj w, Φ.obj tx, Φ.obj xu,
    Fin.cons (Φ.map (ω 0)) (Fin.cons (Φ.map (ω 1)) (Fin.cons (Φ.map (ω 2)) finZeroElim)),
    mapPair Φ τ, mapPair Φ σ, Φ.map e, Φ.map e', Φ.map a, Φ.map b, Φ.map o, Φ.map ι, Φ.map j,
    Φ.map r, Φ.map k,
    ⟨?_, isOperatorTuple_mapPair Φ hΦ hτ, isOperatorTuple_mapPair Φ hΦ hσ⟩,
    ⟨lift _ _ he, ?_, ?_⟩, ⟨lift _ _ he', ?_, ?_⟩, ⟨lift _ _ ha, ?_, ?_⟩, ⟨lift _ _ hb, ?_, ?_⟩,
    lift _ _ ho, ⟨lift _ _ hι, ?_, ?_⟩, ⟨lift _ _ hj, ?_, ?_⟩, ⟨lift _ _ hr, ?_⟩,
    ⟨lift _ _ hk, ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> exact hΦ _ _ (hω _)
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map he₀)
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map he₁)
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map he'₀)
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map he'₁)
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map ha₀).trans (Φ.map_comp _ _))
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map ha₁)
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map hb₀)
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hb₁).trans (Φ.map_comp _ _))
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hι₀).trans (Φ.map_id _))
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hι₁).trans (Φ.map_comp _ _))
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hj₀).trans (Φ.map_comp _ _))
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hj₁).trans (Φ.map_id _))
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hιr).trans (Φ.map_id _))
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hak).trans (Φ.map_comp _ _))
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map hjk).trans (Φ.map_id _))

/-- A functor over pointed finite sets that preserves coCartesian arrows sends a dual pair to a
dual pair. -/
theorem isDualPair_map {x y : E} (H : IsDualPair (Φ ⋙ P') x y) :
    IsDualPair P' (Φ.obj x) (Φ.obj y) := by
  obtain ⟨hx, hy, z, u, q, h, κ, ε, t, p, π, c, η, s, s', ⟨hπ, hκ⟩, hh, hc, hη, hε,
    ⟨hs, hs₀, hs₁⟩, ⟨hs', hs'₀, hs'₁⟩, hz, hz'⟩ := H
  have lift : ∀ {R S : FinPtd.{w}} (f : R ⟶ S) {a b : E} (φ : a ⟶ b),
      (Φ ⋙ P').IsHomLift f φ → P'.IsHomLift f (Φ.map φ) :=
    fun {_ _} f {_ _} φ _ => isHomLift_map_of_comp Φ P' f φ
  refine ⟨hx, hy, Φ.obj z, Φ.obj u, Φ.obj q, Φ.map h, mapPair Φ κ, Φ.map ε, Φ.obj t, Φ.obj p,
    mapPair Φ π, Φ.map c, Φ.map η, Φ.map s, Φ.map s',
    ⟨isOperatorTuple_mapPair Φ hΦ hπ, isOperatorTuple_mapPair Φ hΦ hκ⟩, hΦ _ _ hh, hΦ _ _ hc,
    lift _ _ hη, lift _ _ hε, ⟨lift _ _ hs, ?_, ?_⟩, ⟨lift _ _ hs', ?_, ?_⟩,
    isZigzag_map Φ hΦ hz, ?_⟩
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map hs₀)
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map hs₁)
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map hs'₀)
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map hs'₁)
  · rw [← Φ.map_comp, ← Φ.map_comp]
    exact isZigzag_map Φ hΦ hz'

omit hΦ

/-- A symmetric monoidal functor sends dualisable objects to dualisable objects. -/
theorem isDualisable_map {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
    (hF : IsSymMonFunctor C.proj D.proj F) {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : IsDualisable C.proj x) : IsDualisable D.proj ((underlyingMap F hF.1).app _ x) := by
  obtain ⟨y, hy⟩ := hx
  let Φ := Truncated.mapHomotopyCategory ((truncation 2).map F)
  have hind : Φ ⋙ (homotopyIndex D.proj) = (homotopyIndex C.proj) :=
    (mapHomotopyCategory_comp_indexFunctor (projNerve D) F).trans
      (congrArg (fun g => indexFunctor (D := FinPtd.{u}) g) hF.1)
  refine ⟨(underlyingMap F hF.1).app _ y, isDualPair_map Φ ?_ (hind.symm ▸ hy)⟩
  intro R S f a b φ hφ
  rw [hind] at hφ
  exact isStronglyCocartesian_map (p := projNerve C) (p' := projNerve D)
    C.isSymmetricMonoidal.isCoCartesianFibration F hF.1 hF.2 f φ hφ

end Operators

end InfinityCat
