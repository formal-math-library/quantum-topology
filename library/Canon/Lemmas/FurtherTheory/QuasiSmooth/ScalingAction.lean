import Canon.Lemmas.FurtherTheory.QuasiSmooth.SheafPairs
import Canon.Lemmas.FurtherTheory.QuasiSmooth.SingularFibre

/-!
# The action of scalars on the scheme of singularities

Over every algebra `S` the monoid of `S` acts on the `S`-points of the scheme of singularities,
naturally in `S` and over the classical scheme, by multiplying the values on classes.  The units
so give an action of the multiplicative group along the fibres of the projection.

## Main results

* `FurtherTheory.QuasiSmooth.scaleSection`: the action, with its value `scaleSection_chart` on the
  points in charts and its naturality `map_scaleSection`.
* `FurtherTheory.QuasiSmooth.scaleSection_projection`: it lies over the classical scheme.
* `FurtherTheory.QuasiSmooth.bijective_scaleSection`: units act by bijections.
-/

universe u

open CategoryTheory Opposite CommDGAlgCat

namespace FurtherTheory.QuasiSmooth

open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

variable {k : Type u} [CommRing k]

/-- The elements of an algebra, as a presheaf of large sets on affine schemes. -/
abbrev scalarPresheaf : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1) where
  obj T := ULift.{u + 1} T.unop.unop
  map {T T'} g := ↾fun (z : ULift.{u + 1} T.unop.unop) =>
    (ULift.up (g.unop.unop.hom z.down) : ULift.{u + 1} T'.unop.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (Y : Prestack k)

/-- An element of `S` multiplies the values of the `S`-points in the charts. -/
def scaleChartPoint {S : CommAlgCat.{u} k} (z : S) (x : (singularityChartPoints Y).obj S) :
    (singularityChartPoints Y).obj S :=
  Quot.map (ra := fun p q : Σ y : AffineChart Y, (y.singularityAlgebra ⟶ S) =>
      SingularityStep p.2 q.2)
    (rb := fun p q : Σ y : AffineChart Y, (y.singularityAlgebra ⟶ S) => SingularityStep p.2 q.2)
    (fun q => ⟨q.1, scalePoint z q.2⟩) (fun p q h => singularityStep_scalePoint (a := p.2) (b := q.2) h z) x

/-- Scaling in the charts is natural in the algebra of values. -/
theorem map_scaleChartPoint {S S' : CommAlgCat.{u} k} (g : S ⟶ S') (z : S)
    (x : (singularityChartPoints Y).obj S) :
    (singularityChartPoints Y).map g (scaleChartPoint Y z x) =
      scaleChartPoint Y (g.hom z) ((singularityChartPoints Y).map g x) := by
  induction x using Quot.ind with
  | mk q =>
    exact congrArg (fun m => (Quot.mk _ ⟨q.1, m⟩ : (singularityChartPoints Y).obj S'))
      (scalePoint_comp g z q.2)

/-- Scaling on the points in the charts, as a map of presheaves. -/
def scaleChart :
    pairPresheaf scalarPresheaf (unopUnop _ ⋙ singularityChartPoints Y) ⟶
      unopUnop _ ⋙ singularityChartPoints Y where
  app T := ↾fun (p : ULift.{u + 1} T.unop.unop × (singularityChartPoints Y).obj T.unop.unop) =>
    scaleChartPoint Y p.1.down p.2
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun p =>
    (map_scaleChartPoint Y g.unop.unop p.1.down p.2).symm

variable [Algebra ℚ k] (hstack : IsDerivedStack Y.obj) (hcover : HasAffineOpenCover Y)
  (hqs : IsQuasiSmooth Y)

/-- The scheme of singularities is a sheaf. -/
theorem isSheaf_singularityScheme' :
    Presheaf.IsSheaf (zariskiTopology k) (singularityScheme Y hstack hcover hqs) :=
  ((presheafToSheaf (zariskiTopology k) (Type (u + 1))).obj _).property

/-- The action on all sections, as a map of presheaves. -/
def scalePair :
    pairPresheaf scalarPresheaf (singularityScheme Y hstack hcover hqs) ⟶
      singularityScheme Y hstack hcover hqs :=
  pairLift (isSheaf_singularityScheme' Y hstack hcover hqs)
    (scaleChart Y ≫ toSheafify (zariskiTopology k) _)

variable {T : (CommAlgCat.{u} k)ᵒᵖᵒᵖ}

/-- An element of `S` acts on the `S`-points of the scheme of singularities. -/
def scaleSection (z : T.unop.unop) (y : (singularityScheme Y hstack hcover hqs).obj T) :
    (singularityScheme Y hstack hcover hqs).obj T :=
  (scalePair Y hstack hcover hqs).app T ((ULift.up z, y) :
    ULift.{u + 1} T.unop.unop × (singularityScheme Y hstack hcover hqs).obj T)

/-- The action is natural in the algebra of values. -/
theorem map_scaleSection {T' : (CommAlgCat.{u} k)ᵒᵖᵒᵖ} (g : T ⟶ T') (z : T.unop.unop)
    (y : (singularityScheme Y hstack hcover hqs).obj T) :
    (singularityScheme Y hstack hcover hqs).map g (scaleSection Y hstack hcover hqs z y) =
      scaleSection Y hstack hcover hqs (g.unop.unop.hom z)
        ((singularityScheme Y hstack hcover hqs).map g y) :=
  (NatTrans.naturality_apply (scalePair Y hstack hcover hqs) g ((ULift.up z, y) :
    ULift.{u + 1} T.unop.unop × (singularityScheme Y hstack hcover hqs).obj T)).symm

/-- On the points in a chart the action multiplies the values on classes. -/
theorem scaleSection_chart (z : T.unop.unop) (y : AffineChart Y)
    (a : y.singularityAlgebra ⟶ T.unop.unop) :
    scaleSection Y hstack hcover hqs z
        ((toSheafify (zariskiTopology k) (unopUnop _ ⋙ singularityChartPoints Y)).app T
          (Quot.mk _ ⟨y, a⟩)) =
      (toSheafify (zariskiTopology k) (unopUnop _ ⋙ singularityChartPoints Y)).app T
        (Quot.mk _ ⟨y, scalePoint z a⟩) :=
  pairLift_apply (isSheaf_singularityScheme' Y hstack hcover hqs)
    (scaleChart Y ≫ toSheafify (zariskiTopology k) _) (ULift.up z) (Quot.mk _ ⟨y, a⟩)

/-- One acts as the identity. -/
theorem scaleSection_one (y : (singularityScheme Y hstack hcover hqs).obj T) :
    scaleSection Y hstack hcover hqs 1 y = y := by
  let F := singularityScheme Y hstack hcover hqs
  let f : F ⟶ F :=
    { app := fun T => ↾fun y => scaleSection Y hstack hcover hqs (1 : T.unop.unop) y
      naturality := fun T T' g => ConcreteCategory.hom_ext _ _ fun y => by
        refine Eq.trans ?_ (map_scaleSection Y hstack hcover hqs g 1 y).symm
        exact congrArg (fun z => scaleSection Y hstack hcover hqs z (F.map g y))
          (map_one g.unop.unop.hom).symm }
  have h : f = 𝟙 F := by
    refine sheafify_hom_ext (zariskiTopology k) _ _
      (isSheaf_singularityScheme' Y hstack hcover hqs) (NatTrans.ext (funext fun T =>
        ConcreteCategory.hom_ext _ _ fun x => ?_))
    induction x using Quot.ind with
    | mk q =>
      exact (scaleSection_chart Y hstack hcover hqs 1 q.1 q.2).trans
        (congrArg _ (congrArg (Quot.mk _) (congrArg (Sigma.mk q.1) (scalePoint_one q.2))))
  exact congrArg (fun η : F ⟶ F => η.app T y) h

/-- The action is one of the multiplicative monoid. -/
theorem scaleSection_mul (z z' : T.unop.unop)
    (y : (singularityScheme Y hstack hcover hqs).obj T) :
    scaleSection Y hstack hcover hqs (z * z') y =
      scaleSection Y hstack hcover hqs z (scaleSection Y hstack hcover hqs z' y) := by
  let G := singularityScheme Y hstack hcover hqs
  let A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1) := pairPresheaf scalarPresheaf scalarPresheaf
  let F₀ := unopUnop _ ⋙ singularityChartPoints Y
  let f : pairPresheaf A (sheafify (zariskiTopology k) F₀) ⟶ G :=
    { app := fun T => ↾fun (p : (ULift.{u + 1} T.unop.unop × ULift.{u + 1} T.unop.unop) ×
          G.obj T) => scaleSection Y hstack hcover hqs (p.1.1.down * p.1.2.down) p.2
      naturality := fun T T' g => ConcreteCategory.hom_ext _ _ fun p => by
        refine Eq.trans ?_ (map_scaleSection Y hstack hcover hqs g _ p.2).symm
        exact congrArg (fun z => scaleSection Y hstack hcover hqs z (G.map g p.2))
          (map_mul g.unop.unop.hom _ _).symm }
  let f' : pairPresheaf A (sheafify (zariskiTopology k) F₀) ⟶ G :=
    { app := fun T => ↾fun (p : (ULift.{u + 1} T.unop.unop × ULift.{u + 1} T.unop.unop) ×
          G.obj T) => scaleSection Y hstack hcover hqs p.1.1.down
            (scaleSection Y hstack hcover hqs p.1.2.down p.2)
      naturality := fun T T' g => ConcreteCategory.hom_ext _ _ fun p => by
        refine Eq.trans ?_ (map_scaleSection Y hstack hcover hqs g _ _).symm
        exact congrArg (scaleSection Y hstack hcover hqs (g.unop.unop.hom p.1.1.down))
          (map_scaleSection Y hstack hcover hqs g _ p.2).symm }
  have h : f = f' := by
    refine pair_ext (isSheaf_singularityScheme' Y hstack hcover hqs) fun T a x => ?_
    induction x using Quot.ind with
    | mk q =>
      refine (scaleSection_chart Y hstack hcover hqs _ q.1 q.2).trans ?_
      refine Eq.trans ?_ (congrArg (scaleSection Y hstack hcover hqs a.1.down)
        (scaleSection_chart Y hstack hcover hqs a.2.down q.1 q.2)).symm
      refine Eq.trans ?_ (scaleSection_chart Y hstack hcover hqs _ q.1 _).symm
      exact congrArg _ (congrArg (Quot.mk _) (congrArg (Sigma.mk q.1) (scalePoint_mul _ _ q.2)))
  exact congrArg (fun η : pairPresheaf A (sheafify (zariskiTopology k) F₀) ⟶ G =>
    η.app T ((ULift.up z, ULift.up z'), y)) h

/-- The action lies over the classical scheme. -/
theorem scaleSection_projection (z : T.unop.unop)
    (y : (singularityScheme Y hstack hcover hqs).obj T) :
    (singularityProjection Y hstack hcover hqs).app T (scaleSection Y hstack hcover hqs z y) =
      (singularityProjection Y hstack hcover hqs).app T y := by
  let π := singularityProjection Y hstack hcover hqs
  let B := classicalSchemePoints Y hstack hcover
  let F₀ := unopUnop _ ⋙ singularityChartPoints Y
  let f : pairPresheaf scalarPresheaf (sheafify (zariskiTopology k) F₀) ⟶ B :=
    { app := fun T => ↾fun (p : ULift.{u + 1} T.unop.unop ×
          (singularityScheme Y hstack hcover hqs).obj T) => π.app T p.2
      naturality := fun T T' g => ConcreteCategory.hom_ext _ _ fun p =>
        NatTrans.naturality_apply π g p.2 }
  have hπ : toSheafify (zariskiTopology k) F₀ ≫ π = Functor.whiskerLeft _ (chartProjection Y) ≫
      toSheafify (zariskiTopology k) (unopUnop _ ⋙ chartPoints Y) :=
    (toSheafify_naturality (zariskiTopology k) _).symm
  have h : scalePair Y hstack hcover hqs ≫ π = f := by
    refine pair_ext ((presheafToSheaf (zariskiTopology k) (Type (u + 1))).obj _).property
      fun T a x => ?_
    induction x using Quot.ind with
    | mk q =>
      refine (congrArg (π.app T) (scaleSection_chart Y hstack hcover hqs a.down q.1 q.2)).trans ?_
      refine (congrArg (fun η : F₀ ⟶ B => η.app T (Quot.mk _ ⟨q.1, scalePoint a.down q.2⟩)) hπ).trans
        (Eq.trans ?_ (congrArg (fun η : F₀ ⟶ B => η.app T (Quot.mk _ ⟨q.1, q.2⟩)) hπ).symm)
      exact congrArg ((toSheafify (zariskiTopology k) (unopUnop _ ⋙ chartPoints Y)).app T)
        (congrArg (fun m => (Quot.mk _ ⟨q.1, m⟩ : (chartPoints Y).obj T.unop.unop))
          (baseHom_scalePoint a.down q.2))
  exact congrArg (fun η : pairPresheaf scalarPresheaf (sheafify (zariskiTopology k) F₀) ⟶ B =>
    η.app T (ULift.up z, y)) h

/-- Units act by bijections of the fibres of the projection. -/
theorem bijective_scaleSection (z : T.unop.unopˣ) :
    Function.Bijective (scaleSection Y hstack hcover hqs (T := T) z) := by
  have h : ∀ (v w : T.unop.unop), v * w = 1 →
      ∀ y, scaleSection Y hstack hcover hqs v (scaleSection Y hstack hcover hqs w y) = y :=
    fun v w hvw y => ((scaleSection_mul Y hstack hcover hqs v w y).symm.trans
      (congrArg (fun c => scaleSection Y hstack hcover hqs c y) hvw)).trans
        (scaleSection_one Y hstack hcover hqs y)
  exact Function.bijective_iff_has_inverse.2 ⟨scaleSection Y hstack hcover hqs (z⁻¹).1,
    h _ _ z.inv_val, h _ _ z.val_inv⟩

end

end FurtherTheory.QuasiSmooth
