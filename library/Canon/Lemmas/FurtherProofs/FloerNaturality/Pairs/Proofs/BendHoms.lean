/-
Morphisms to the complexes of families of circles with one more circle on a torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CircleSystem

/-!
# Bend morphisms

A system of families of circles is carried to one on the surface with a torus in the place of a
disc.  The complex of a vertex off the disc is compared with those of the vertices of the other
system: over short necks the map is `x ↦ x × {c}`.

## Main definitions

* `FurtherProofs.FloerNaturality.CircleVertex.IsGood`: vertices that are standard on the disc.
* `FurtherProofs.FloerNaturality.CircleVertex.IsGood.bend`: the circles with one more each.
* `FurtherProofs.FloerNaturality.IsBendHom`: the morphisms.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The identity is an isotopy of the torus. -/
theorem isTorusMotion_refl : IsTorusMotion (.refl _ _ _) :=
  ⟨fun _ => .refl _ _ _, contMDiff_snd, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)}

variable (hc) in
/-- Circles off the disc, with one more on the torus each, are the circles of a diagram. -/
theorem NeckPlace.isDiagramFamily_addCircle {a b : CircleFamily E} (ha : IsDiagramFamily E a)
    (hb : IsDiagramFamily E b) (hx : CurveFamily.Crosses a b) (ha' : N.Misses a)
    (hb' : N.Misses b) : IsDiagramFamily (N.model hc) (N.addCircle hc a torusLower) ∧
      IsDiagramFamily (N.model hc) (N.addCircle hc b torusUpper) ∧
        CurveFamily.Crosses (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper) :=
  let D := (N.ofCircles ha hb hx ha' hb').model hc
  ⟨⟨D.lower_isSmoothEmbedding, D.lower_disjoint, fun k h => D.w_notMem k (.inl h),
    D.lower_component⟩, ⟨D.upper_isSmoothEmbedding, D.upper_disjoint,
      fun k h => D.w_notMem k (.inr h), D.upper_component⟩, D.transverse⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)}

namespace CircleVertex

/-- The circles of the vertex miss the disc, its surface and its data are standard there, and it is
a strong setting. -/
structure IsGood (N : NeckPlace E) (u : CircleVertex m f S Q a₀ b₀) : Prop where
  /-- The lower circles miss the disc. -/
  lower : N.Misses u.lower
  /-- The upper circles miss the disc. -/
  upper : N.Misses u.upper
  /-- The circles are a strong setting. -/
  strong : Q .minus ![u.lower, u.upper] {0} {1}
  /-- The marking is holomorphic on the disc. -/
  isKeptBy : N.IsKeptBy u.surface
  /-- The data are standard over the disc. -/
  isQuiet : (N.ofCircles u.isLower u.isUpper u.crosses lower upper).IsQuiet u.path.1

namespace IsGood

variable {u : CircleVertex m f S Q a₀ b₀} (hu : u.IsGood N)

/-- The disc, for the circles of the vertex. -/
abbrev place : NeckPlace (withCircles u.isLower u.isUpper u.crosses) :=
  N.ofCircles u.isLower u.isUpper u.crosses hu.lower hu.upper

variable (S') in
/-- The generators with one more point on the torus. -/
abbrev gens : Set (hu.place.model hc).Generator :=
  {x | x.1 ∈ S' (N.addCircle hc u.lower torusLower) (N.addCircle hc u.upper torusUpper)}

variable (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')

/-- The circles with one more on the torus each, with a path. -/
def bend {X : MarkedSurface (N.model hc).Surface}
    (q : CirclePath (E := N.model hc) S'
      (N.isDiagramFamily_addCircle hc u.isLower u.isUpper u.crosses hu.lower hu.upper).1
      (N.isDiagramFamily_addCircle hc u.isLower u.isUpper u.crosses hu.lower hu.upper).2.1
      (N.isDiagramFamily_addCircle hc u.isLower u.isUpper u.crosses hu.lower hu.upper).2.2 X) :
    CircleVertex (E := N.model hc) m f S' Q' a₀' b₀' where
  lower := N.addCircle hc u.lower torusLower
  upper := N.addCircle hc u.upper torusUpper
  isLower := _
  isUpper := _
  crosses := _
  related_lower := hB.lower hu.lower u.isLower isTorusMotion_refl u.related_lower
  related_upper := hB.upper hu.upper u.isUpper isTorusMotion_refl u.related_upper
  isSetting := hB.pair hu.lower hu.upper u.isSetting
  surface := X
  path := q

/-- The generators of the vertex and those with the crossing of the torus. -/
def equiv : {x : (withCircles u.isLower u.isUpper u.crosses).Generator | x.1 ∈ S u.lower u.upper} ≃
    hu.gens S' :=
  (modelGenerator (D := withCircles u.isLower u.isUpper u.crosses) hc.target
    (disjoint_source_of_shrunk hc hu.place.disjoint)).subtypeEquiv fun x =>
    (hB.mem_iff hu.lower hu.upper u.isLower u.isUpper u.crosses isTorusMotion_refl
      isTorusMotion_refl isTorusMotion_refl (image_id _) (image_id _) u.related_lower
      u.related_upper x.1 x.2 (AngleTorus.mk 1 1) ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩).symm

end IsGood

end CircleVertex

variable (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀') {u : CircleVertex m f S Q a₀ b₀}
  (hu : u.IsGood N)

/-- For the regular paths near the path `R` of the data `A` the morphism `g` from the complex of `u`
to that of `v` is the map `x ↦ x × {c}`, followed by the identification. -/
abbrev IsBendNear (A : AnalyticData (hu.place.model hc)) {X : MarkedSurface (N.model hc).Surface}
    (R : EndomorphismPath 𝓘(ℝ, Fin (N.model hc).d → ℂ)
      (SymmetricProductSpace X.Carrier (N.model hc).d))
    (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') (g : u.complex ⟶ v.complex) : Prop :=
  ∃ O ∈ 𝓝 R, ∀ q : LowPath A 3 (hu.gens S') X, q.1 ∈ O →
    ∃ h, g = VariableComplex.homMk (C := u.complex) (C' := (hu.bend hB ⟨A, q⟩).complex)
      (relabel (ZMod 2) f.levels (hu.equiv hB)) h ≫
        (vertexIso hQ' hR' (hu.bend hB ⟨A, q⟩) v).hom

/-- For all short necks over the path `J` on the marked surface `Z`, the morphism `g` from the
complex of `u` to that of `v` is the map `x ↦ x × {c}`, followed by the identification. -/
def IsBendOver (Z : MarkedSurface E.Surface)
    (J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Z.Carrier E.d))
    (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') (g : u.complex ⟶ v.complex) : Prop :=
  ∀ U ∈ 𝓝 (AngleTorus.mk 1 1), ∀ (K : ℝ≥0), ∀ l ∈ Ioc (0 : ℝ) 1, ∀ P, IsTorusStructure P →
    ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ (X : MarkedSurface (N.model hc).Surface) R,
      IsNeckOver (Z := Z) hu.place hc u.path.1 J U K l P b X R →
        ∀ A : AnalyticData (hu.place.model hc),
          (markedData (D := hu.place.model hc) X A).IsPath R → IsBendNear hB hQ' hR' hu A R v g

/-- **Bend morphisms**: the morphism `g` to the complex of the vertex `v` is the map `x ↦ x × {c}`
for all short necks over the vertex `u`, followed by the identification. -/
def IsBendHom (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') (g : u.complex ⟶ v.complex) :
    Prop :=
  IsBendOver hB hQ' hR' hu u.surface u.path.2.1 v g

end FurtherProofs.FloerNaturality
