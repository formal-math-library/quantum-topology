import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SquareRootGerbe
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbePointsDescend

/-!
# Forgetting square roots of finitely many lines

Let the points of a prestack `W` over `X` carry square roots of lines `L i` on `X`, functorially.
Suppose that for every point of `X` over a reduced algebra of finite type and every choice of
square roots of the lines there, the points of `W` with these roots have an initial one on reduced
algebras, finite over the point.  Then `W ⟶ X` has universally left adjointable de Rham map: it is
a map with finite initial slices followed by the projections of gerbes of square roots.

## Main definitions

* `LanglandsTheory.Hecke.RootAt`: a square root of a line at a point;
* `LanglandsTheory.Hecke.RootFamily`: square roots of lines at the points of a prestack over `X`.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_of_rootFamily`
-/

universe u

open CategoryTheory SSet DerivedGeometry LanglandsStatement LanglandsSpectral InfinityCat

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {W X : ClassicalPrestack k}

/-- A square root of a line at a given point. -/
structure RootAt (L : StackLine X) (a : X.obj) : Type (u + 1) where
  /-- The module. -/
  root : ModuleCat.{u} (X.p.obj a)
  invertible : Module.Invertible (X.p.obj a) root
  /-- The pairing to the line. -/
  square : root →ₗ[X.p.obj a] root →ₗ[X.p.obj a] L.module a
  square_surjective : Function.Surjective (TensorProduct.lift square)

/-- A square root at a point, as a point of the gerbe. -/
@[reducible] def RootAt.point {L : StackLine X} {a : X.obj} (P : RootAt L a) : SquareRootPoint L :=
  ⟨a, P.root, P.invertible, P.square, P.square_surjective⟩

/-- Square roots of lines at the images of the points of a prestack, functorially. -/
structure RootFamily (Φ : W.toBasedCategory ⥤ᵇ X.toBasedCategory) {ι : Type*}
    (L : ι → StackLine X) where
  /-- The root of a line at a point. -/
  root : ∀ i w, RootAt (L i) (Φ.obj w)
  /-- The map of roots along a morphism. -/
  map : ∀ i {w w' : W.obj}, (w ⟶ w') → ((root i w).root →+ (root i w').root)
  map_smul : ∀ i {w w' : W.obj} (φ : w ⟶ w') (r : X.p.obj (Φ.obj w)) (x : (root i w).root),
    map i φ (r • x) = (X.p.map (Φ.map φ)).hom r • map i φ x
  map_square : ∀ i {w w' : W.obj} (φ : w ⟶ w') (x y : (root i w).root),
    (L i).map (Φ.map φ) ((root i w).square x y) = (root i w').square (map i φ x) (map i φ y)
  map_id : ∀ i (w : W.obj) (x : (root i w).root), map i (𝟙 w) x = x
  map_comp : ∀ i {w w' w'' : W.obj} (φ : w ⟶ w') (ψ : w' ⟶ w'') (x : (root i w).root),
    map i (φ ≫ ψ) x = map i ψ (map i φ x)

namespace RootFamily

variable {Φ : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {ι : Type*} {L : ι → StackLine X}
  (P : RootFamily Φ L)

/-- The map of roots along a morphism spans. -/
theorem span_range_map (i : ι) {w w' : W.obj} (φ : w ⟶ w') :
    Submodule.span (X.p.obj (Φ.obj w')) (Set.range (P.map i φ)) = ⊤ := by
  obtain ⟨m, -, hm⟩ := exists_squareRootPoint_hom (P := (P.root i w).point)
    (Q := (P.root i w').point) (Φ.map φ) (P.map i φ) (P.map_smul i φ) (P.map_square i φ)
  exact hm ▸ m.span_range_root

/-- The morphism of the gerbe along a morphism. -/
@[reducible] def hom (i : ι) {w w' : W.obj} (φ : w ⟶ w') :
    (P.root i w).point ⟶ (P.root i w').point :=
  ⟨Φ.map φ, P.map i φ, P.map_smul i φ, P.span_range_map i φ, P.map_square i φ⟩

/-- The roots of one line, as a morphism to its gerbe. -/
def toGerbe (i : ι) : W.toBasedCategory ⥤ᵇ (squareRootGerbe (L i)).toBasedCategory where
  obj w := (P.root i w).point
  map φ := P.hom i φ
  map_id w := SquareRootPoint.Hom.ext (Φ.map_id w) (AddMonoidHom.ext (P.map_id i w))
  map_comp φ ψ := SquareRootPoint.Hom.ext (Φ.map_comp φ ψ) (AddMonoidHom.ext (P.map_comp i φ ψ))
  w := Φ.w

/-- The points with given square roots of the lines at `y` have an initial one on reduced
algebras, finite over `y`. -/
def IsFiniteAt (y : X.obj) (Q : ∀ i, RootAt (L i) y) : Prop :=
  ∃ (w : W.obj) (g : y ⟶ Φ.obj w) (ν : ∀ i, (Q i).point ⟶ (P.root i w).point),
    (∀ i, (ν i).point = g) ∧ (X.p.map g).hom.toRingHom.Finite ∧
      ∀ w' : W.obj, IsReduced (W.p.obj w') → ∀ (g' : y ⟶ Φ.obj w')
        (ν' : ∀ i, (Q i).point ⟶ (P.root i w').point), (∀ i, (ν' i).point = g') →
          ∃! χ : w ⟶ w', g ≫ Φ.map χ = g' ∧ ∀ i, ν i ≫ P.hom i χ = ν' i

end RootFamily

/-- The de Rham map of a composite. -/
theorem deRhamMap_comp {V : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : X.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    ClassicalPrestack.deRhamMap (F.comp G) =
      ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap G :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

variable {k : Type u} [Field k] [CharZero k]

/-- **Forgetting square roots of finitely many lines** gives a universally left adjointable de
Rham map, when points with given roots are finite over points over reduced algebras of finite
type. -/
theorem isUniversallyLeftAdjointable_deRhamMap_of_rootFamily {n : ℕ} {W : ClassicalPrestack k} :
    ∀ {X : ClassicalPrestack k} {Φ : W.toBasedCategory ⥤ᵇ X.toBasedCategory}
      {L : Fin n → StackLine X} (P : RootFamily Φ L),
      (∀ x : X.obj, IsReduced (X.p.obj x) → ∃ v : X.obj, Nonempty (v ⟶ x) ∧
        Algebra.FiniteType k (X.p.obj v) ∧ IsReduced (X.p.obj v)) →
      (∀ y : X.obj, Algebra.FiniteType k (X.p.obj y) → IsReduced (X.p.obj y) →
        ∀ Q : ∀ i, RootAt (L i) y, P.IsFiniteAt y Q) →
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap Φ) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  induction n with
  | zero =>
    intro X Φ L P hX hfin
    refine isUniversallyLeftAdjointable_deRhamMap_of_slices Φ fun x hx => ?_
    obtain ⟨v, hvx, hv, hv'⟩ := hX x hx
    obtain ⟨w, g, ν, -, hg, huniv⟩ := hfin v hv hv' fun i => i.elim0
    let z : (sliceTotal Φ v).obj := (⟨w, g⟩ : (Φ.toFunctor ⋙ coyoneda.obj (Opposite.op v)).Elements)
    refine ⟨v, hvx, isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_finite Φ v hv hv' z
      (fun t ht => ?_) hg⟩
    obtain ⟨w', g'⟩ := t
    obtain ⟨χ, ⟨hχ, -⟩, hu⟩ := huniv w' ht g' (fun i => i.elim0) fun i => i.elim0
    refine ⟨⟨CategoryOfElements.homMk _ _ χ hχ⟩, ⟨fun a b => CategoryOfElements.ext _ _ _ ?_⟩⟩
    exact (hu a.1 ⟨a.2, fun i => i.elim0⟩).trans (hu b.1 ⟨b.2, fun i => i.elim0⟩).symm
  | succ n ih =>
    intro X Φ L P hX hfin
    let pr := squareRootGerbeProj (L 0)
    let P₁ : RootFamily (P.toGerbe 0) (fun i : Fin n => (L i.succ).pullback pr) :=
      { root := fun i w => ⟨(P.root i.succ w).root, (P.root i.succ w).invertible,
          (P.root i.succ w).square, (P.root i.succ w).square_surjective⟩
        map := fun i {_ _} φ => P.map i.succ φ
        map_smul := fun i {_ _} φ => P.map_smul i.succ φ
        map_square := fun i {_ _} φ => P.map_square i.succ φ
        map_id := fun i w => P.map_id i.succ w
        map_comp := fun i {_ _ _} φ ψ => P.map_comp i.succ φ ψ }
    have h₁ : Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (P.toGerbe 0)) := by
      refine ih P₁ (fun (x : SquareRootPoint (L 0)) (hx : IsReduced (X.p.obj x.point)) => ?_)
        fun (y : SquareRootPoint (L 0)) hy hy' Q => ?_
      · obtain ⟨v, ⟨χ⟩, hv, -⟩ := hX x.point hx
        obtain ⟨T, hT⟩ := (Module.Finite.fg_top : (⊤ : Submodule (X.p.obj x.point) x.root).FG)
        obtain ⟨V, μ, -, hV, hμ, -⟩ := x.exists_descend_families χ hv T T hT hT
        have : IsReduced (X.p.obj x.point) := hx
        exact ⟨V, ⟨μ⟩, hV, isReduced_of_injective (X.p.map μ.point).hom.toRingHom hμ⟩
      let Q₁ : ∀ i, RootAt (L i) y.point := Fin.cases
        ⟨y.root, y.invertible, y.square, y.square_surjective⟩
        fun i => ⟨(Q i).root, (Q i).invertible, (Q i).square, (Q i).square_surjective⟩
      obtain ⟨w, g, ν, hν, hg, huniv⟩ := hfin y.point hy hy' Q₁
      let g₁ : y ⟶ (P.toGerbe 0).obj w := ν 0
      have hsucc : ∀ {w : W.obj} (g₁ : y ⟶ (P.toGerbe 0).obj w)
          (ν : ∀ i, (Q i).point ⟶ (P₁.root i w).point) (_ : ∀ i, (ν i).point = g₁) (i : Fin n),
          ∃ f : (Q₁ i.succ).point ⟶ (P.root i.succ w).point,
            f.point = SquareRootPoint.Hom.point (P := y) (Q := (P.toGerbe 0).obj w) g₁ ∧
              f.root = (ν i).root := fun {w} g₁ ν hν i =>
        exists_squareRootPoint_hom (P := (Q₁ i.succ).point) (Q := (P.root i.succ w).point)
          (SquareRootPoint.Hom.point (P := y) (Q := (P.toGerbe 0).obj w) g₁) (ν i).root
          (fun r x => hν i ▸ (ν i).root_smul r x) fun x y => hν i ▸ (ν i).map_square x y
      refine ⟨w, g₁, fun i => ⟨g₁, (ν i.succ).root, fun r x => ?_, (ν i.succ).span_range_root,
        fun x z => ?_⟩, fun _ => rfl, ?_, fun w' hw' g' ν' hν' => ?_⟩
      · change (ν i.succ).root (r • x) = (X.p.map (ν 0).point).hom r • (ν i.succ).root x
        rw [hν 0, ← hν i.succ]
        exact (ν i.succ).root_smul r x
      · change (L i.succ).map (ν 0).point ((Q i).square x z) = _
        rw [hν 0, ← hν i.succ]
        exact (ν i.succ).map_square x z
      · change (X.p.map (ν 0).point).hom.toRingHom.Finite
        rw [hν 0]
        exact hg
      choose f hf hf' using hsucc g' ν' hν'
      obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := huniv w' hw'
        (SquareRootPoint.Hom.point (P := y) (Q := (P.toGerbe 0).obj w') g')
        (Fin.cases g' f) (Fin.cases rfl hf)
      refine ⟨χ, ⟨hχ' 0, fun i => SquareRootPoint.Hom.ext ((hχ' 0).trans (hν' i).symm)
        ((congrArg SquareRootPoint.Hom.root (hχ' i.succ)).trans (hf' i))⟩, fun χ' h' => hu χ'
        ⟨?_, fun i => ?_⟩⟩
      · refine Eq.trans ?_ (congrArg SquareRootPoint.Hom.point h'.1)
        exact congrArg (· ≫ Φ.map χ') (hν 0).symm
      · induction i using Fin.cases with
        | zero => exact h'.1
        | succ i =>
          refine SquareRootPoint.Hom.ext ?_ ((congrArg SquareRootPoint.Hom.root (h'.2 i)).trans
            (hf' i).symm)
          change (ν i.succ).point ≫ Φ.map χ' = (f i).point
          rw [hf, hν, ← hν 0]
          exact congrArg SquareRootPoint.Hom.point h'.1
    have h₂ := isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj (L 0) hX
    have e : (P.toGerbe 0).comp pr = Φ := rfl
    rw [← e, deRhamMap_comp]
    exact Prestack.IsUniversallyLeftAdjointable.comp
      (fun A t => h₁.isLeftAdjointableAt_field _) h₂

end LanglandsTheory.Hecke
