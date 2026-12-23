import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.LanglandsSatake.AmbientVariety
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyChartProduct
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyMaps

/-!
# The maps of the family as maps of smooth varieties

The ambients, the graphs and the spectrum of a smooth algebra are smooth varieties, so the maps of
the family of twisted products are maps of such: `pr`, `e`, `q`, the map to pairs, its projections
to the parameters and to the first lattice, and the inclusion of the smaller ambient, which is a
closed immersion.  The first lattice of a pair of the family is the lattice of its graph.

## Main definitions

* `LanglandsSatake.graphVariety`,
  `LanglandsSatake.parameterVariety`.
* `LanglandsSatake.familyQMap`, `LanglandsSatake.familyEMap`, `LanglandsSatake.familyPairMap`,
  `LanglandsSatake.familyFirstMap`, `LanglandsSatake.familyInclusionMap`.

## Main results

* `LanglandsSatake.familyPairMap_first`: the first lattice of a pair.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry Polynomial
  ClassicalLanglands.ProperComparison LanglandsStatement

noncomputable section

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (R : Type u) [CommRing R] [Algebra k R]

omit [Field k] [Algebra k R] in
/-- Forgetting the last factor of a pair with a parameter. -/
theorem lift_lift_map_fst {C : Type*} [Category C] [HasBinaryProducts C] {W Y Z S : C}
    (u : W ⟶ Y) (v : W ⟶ Z) (w : W ⟶ S) :
    prod.lift (prod.lift u v) w ≫ prod.map prod.fst (𝟙 S) = prod.lift u w := by
  rw [prod.lift_map, prod.lift_fst, Category.comp_id]

/-- A further factor is forgotten by the first projections. -/
theorem insertFactor_map_fst {X Y : Over (Spec (CommRingCat.of k))}
    (Z : Over (Spec (CommRingCat.of k))) (e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R)
    (he : e ≫ prod.snd = prod.snd) :
    insertFactor Z e ≫ prod.map prod.fst (𝟙 _) = prod.map prod.fst (𝟙 _) ≫ e := by
  have hl : prod.lift ((prod.fst : (X ⨯ Z) ⨯ baseOver k R ⟶ _) ≫ prod.fst) prod.snd =
      prod.map prod.fst (𝟙 _) := by
    apply Limits.prod.hom_ext
    · rw [prod.lift_fst, prod.map_fst]
    · rw [prod.lift_snd, prod.map_snd, Category.comp_id]
  rw [insertFactor, lift_lift_map_fst, hl]
  apply Limits.prod.hom_ext
  · rw [prod.lift_fst, Category.assoc]
  · rw [prod.lift_snd, Category.assoc, he, prod.map_snd, Category.comp_id]

/-- The graphs form a separated scheme. -/
theorem isSeparated_graphAmbient (a b : ℕ) : IsSeparated (graphAmbient ρ a b).hom := by
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsSeparated
  refine ObjectProperty.prop_product (P := MorphismProperty.overObj @IsSeparated) fun j => ?_
  have : IsProper (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).hom :=
    isProper_sigmaDesc _ _ fun d => Grassmannian.isProper_toBase k _ d
  exact inferInstanceAs (IsSeparated ((graphOpens k (ρ.Slots j a) (ρ.Slots j b)).ι ≫
    (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).hom))

/-- The graphs as a smooth variety. -/
def graphVariety (a b : ℕ) : SmoothVariety k :=
  ⟨graphAmbient ρ a b, smooth_graphAmbient ρ a b, isSeparated_graphAmbient ρ a b,
    quasiCompact_graphAmbient ρ a b⟩

variable (k) in
/-- The spectrum of a smooth algebra as a smooth variety. -/
def parameterVariety [Algebra.Smooth k R] : SmoothVariety k :=
  ⟨baseOver k R,
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 ‹_›),
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩

variable {R} [Algebra.Smooth k R] (N a B : ℕ)

/-- The source of `pr`: pairs of lattices of levels `N`, `a` with the parameter. -/
abbrev familySources : SmoothVariety k :=
  prodVariety (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) (parameterVariety k R)

/-- Graphs, lattices and the parameter. -/
abbrev familyGraphs : SmoothVariety k :=
  prodVariety (prodVariety (graphVariety ρ a B) (ambientVariety ρ a)) (parameterVariety k R)

variable (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a)

/-- The map `q` of the family. -/
def familyQMap : familyGraphs (R := R) ρ a B ⟶ familySources (R := R) ρ B a :=
  ObjectProperty.homMk (familyQ ρ B f hf hfa)

/-- The map to pairs of the family. -/
def familyPairMap : familyGraphs (R := R) ρ a B ⟶ familySources (R := R) ρ B B :=
  ObjectProperty.homMk (familyPair ρ B f hf hfa)

/-- The projection of a pair to its first lattice and the parameter. -/
def familyFirstMap : familySources (R := R) ρ N a ⟶
    prodVariety (ambientVariety ρ N) (parameterVariety k R) :=
  prodVarietyMap (prodVarietyFst _ _) _

variable {N a B} {f} (hB : N + a = B) (h : R[X]) (hh : h.Monic) (hhN : h.natDegree = N)

/-- The map `e` of the family. -/
def familyEMap : familySources (R := R) ρ N a ⟶ familySources (R := R) ρ B a :=
  ObjectProperty.homMk (familyInclusionProd ρ hB h f hh hhN hf hfa)

/-- The windows of `h` inside those of `h f`. -/
def familyInclusionMap : prodVariety (ambientVariety ρ N) (parameterVariety k R) ⟶
    prodVariety (ambientVariety ρ B) (parameterVariety k R) :=
  ObjectProperty.homMk (familyInclusion ρ hB h f hh hhN hf hfa)

instance : IsClosedImmersion (toSchemeHom (familyEMap ρ hf hfa hB h hh hhN)) :=
  isClosedImmersion_familyInclusionProd ρ hB h f hh hhN hf hfa

instance : IsClosedImmersion (toSchemeHom (familyInclusionMap ρ hf hfa hB h hh hhN)) :=
  isClosedImmersion_familyInclusion ρ hB h f hh hhN hf hfa

/-- The map `e` lies over the inclusion of the first lattices. -/
theorem familyEMap_first :
    familyEMap ρ hf hfa hB h hh hhN ≫ familyFirstMap ρ B a =
      familyFirstMap ρ N a ≫ familyInclusionMap ρ hf hfa hB h hh hhN :=
  ObjectProperty.hom_ext _
    (insertFactor_map_fst (R := R) (ρ.latticeAmbient a k) (familyInclusion ρ hB h f hh hhN hf hfa) (familyActHom_snd ρ _ _))

/-- **The first lattice of a pair** of the family is the lattice of its graph. -/
theorem familyPairMap_first :
    familyPairMap ρ a B f hf hfa ≫ familyFirstMap ρ B B =
      familyQMap ρ a B f hf hfa ≫ familyFirstMap ρ B a :=
  ObjectProperty.hom_ext _ ((lift_lift_map_fst _ _ _).trans (lift_lift_map_fst _ _ _).symm)

end LanglandsSatake

end
