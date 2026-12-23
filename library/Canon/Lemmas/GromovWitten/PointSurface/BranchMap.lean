/-
The branches of a nodal curve.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Topology
import Canon.Lemmas.GromovWitten.PointSurface.OpenSets
import Canon.Lemmas.GromovWitten.PointSurface.PlacesOver
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Morphisms
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions

/-!
# The branches of a nodal curve

The places of the function fields of the components of a curve with at most nodes are its branches.
There are one or two at each complex point, two at finitely many, and the regular functions are the
families of rational functions on the components that have one value at the branches of a point.

## Main definitions and results

* `GromovWitten.IsBranchMap`: the branches of a curve, with the map to its complex points.
* `GromovWitten.exists_isBranchMap`: the branches of a proper curve with at most nodes.
-/

open CategoryTheory AlgebraicGeometry Function Set TopologicalSpace IsLocalRing AlgebraicSet
open CurveField CurveField.Complex ClassicalLanglands.CurveBridge
open FurtherNotions FurtherNotions.ComplexVariety FurtherNotions.StableMap
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open StatementNotions (evalOrZero_of_mem)
open StatementNotions.SchemePoints

noncomputable section

namespace GromovWitten

variable {X : Over (Spec (CommRingCat.of ℂ))}

/-- The *branches* of a curve over `ℂ`: finitely many function fields `K k` with a map `q` of their
places to the points of the curve.  There are one or two branches at each point, two at finitely
many, and the regular functions are the families of elements of the fields that are regular, with
equal values at the branches of a point. -/
structure IsBranchMap {ι : Type} {K : ι → Type} [∀ k, Field (K k)] [∀ k, Algebra ℂ (K k)]
    [∀ k, IsCurveField ℂ (K k)] (q : (Σ k, Surface (K k)) → analyticPoints X) : Prop where
  surjective : Surjective q
  encard_le (p : analyticPoints X) : (q ⁻¹' {p}).encard ≤ 2
  finite_nodes : {p | (q ⁻¹' {p}).encard = 2}.Finite
  exists_element {U : X.left.Opens} (s : Γ(X.left, U)) : ∃ z : ∀ k, K k, ∀ b, q b ∈ pointsIn U →
    z b.1 ∈ b.2.place.ring ∧ value b.2 (z b.1) = evalOrZero s (q b)
  exists_section {U : X.left.Opens} {z : ∀ k, K k}
    (hz : ∀ b, q b ∈ pointsIn U → z b.1 ∈ b.2.place.ring)
    (hn : ∀ b b', q b ∈ pointsIn U → q b = q b' → value b.2 (z b.1) = value b'.2 (z b'.1)) :
    ∃ s : Γ(X.left, U), ∀ b, q b ∈ pointsIn U → value b.2 (z b.1) = evalOrZero s (q b)

variable {U : X.left.Opens}

/-- A regular function with value zero at a complex point is not invertible there. -/
theorem germ_mem_maximalIdeal {p : analyticPoints X} (hp : p ∈ pointsIn U) {s : Γ(X.left, U)}
    (hs : evalHom p hp s = 0) {x : X.left} (hx : x = basePoint p) (hxU : x ∈ U) :
    X.left.presheaf.germ U x hxU s ∈ maximalIdeal _ := fun h => by
  rw [← Scheme.mem_basicOpen] at h
  have h1 := (X.left.toRingedSpace.isUnit_res_basicOpen s).map
    (evalHom p (mem_pointsIn_iff.2 (hx ▸ h)))
  exact h1.ne_zero ((evalHom_res (X.left.basicOpen_le s) p _ s).trans hs)

section Component

variable {E : Scheme.{0}} [IsIntegral E] (i : E ⟶ X.left) [Nonempty (i ⁻¹ᵁ U)]

/-- The constants as rational functions on a component. -/
theorem germToFunctionField_app_constHom (c : ℂ) :
    letI := functionFieldAlgebra (i ≫ X.hom)
    E.germToFunctionField (i ⁻¹ᵁ U) (i.app U (constHom U c)) = algebraMap ℂ E.functionField c := by
  rw [← germToFunctionField_constants (i ≫ X.hom) (i ⁻¹ᵁ U)]
  have h : X.hom.appLE ⊤ U (le_preimage_top U) ≫ i.app U = (i ≫ X.hom).appTop ≫
      E.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ U ≤ ⊤)).op := by
    rw [Scheme.Hom.appLE, Category.assoc, i.naturality, Scheme.Hom.comp_appTop, Category.assoc]
    rfl
  exact congrArg _ congr($h ((Scheme.ΓSpecIso (.of ℂ)).inv c))

/-- The value of a regular function at a branch is its value at the point. -/
theorem value_germToFunctionField (s : Γ(X.left, U)) {p : analyticPoints X} (hp : p ∈ pointsIn U)
    {y : E} (hy : i y = basePoint p) :
    letI := functionFieldAlgebra (i ≫ X.hom)
    ∀ [IsCurveField ℂ E.functionField] (v : Surface E.functionField),
      v.place ∈ placesAt (i ≫ X.hom) y →
        E.germToFunctionField (i ⁻¹ᵁ U) (i.app U s) ∈ v.place.ring ∧
        value v (E.germToFunctionField (i ⁻¹ᵁ U) (i.app U s)) = evalHom p hp s := by
  let _ := functionFieldAlgebra (i ≫ X.hom)
  intro _ v hv
  have hyU : i y ∈ U := hy ▸ mem_pointsIn_iff.1 hp
  have h1 (t : Γ(X.left, U)) := E.algebraMap_germ_eq_germToFunctionField hyU (i.app U t) ▸ hv _
  refine ⟨(h1 s).1, (value_eq_iff (h1 s).1).2 (ValuationSubring.coe_mem_nonunits_iff.1 ?_)⟩
  have h2 := (h1 (s - constHom U (evalHom p hp s))).2 ?_
  · rwa [map_sub, map_sub, germToFunctionField_app_constHom] at h2
  · rw [← i.germ_stalkMap_apply]
    refine (map_mem_nonunits_iff (i.stalkMap y).hom _).2 (germ_mem_maximalIdeal hp ?_ hy hyU)
    rw [map_sub, sub_eq_zero]
    exact congr($(evalHom_comp_constHom p hp) _).symm

end Component

section Components

variable [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
  {E : irreducibleComponents X.left → Scheme.{0}} [∀ Z, IsIntegral (E Z)] {i : ∀ Z, E Z ⟶ X.left}
  [∀ Z, IsClosedImmersion (i Z)] (hi : ∀ Z, Set.range (i Z) = Z)

include hX hi

/-- A place of a component is a branch at exactly one complex point. -/
theorem existsUnique_mem_branchesAt :
    letI := fun Z => functionFieldAlgebra (i Z ≫ X.hom)
    ∀ b : Σ Z, Place ℂ (E Z).functionField, ∃! p, b ∈ branchesAt X.hom i (basePoint p) := by
  let _ := fun Z => functionFieldAlgebra (i Z ≫ X.hom)
  rintro ⟨Z, v⟩
  have hN := isNodalCurve_component (i Z) hX (hi Z ▸ Z.2)
  obtain ⟨y, hy, hyu⟩ := hN.existsUnique_mem_placesAt v
  have hcl := (i Z).isClosedEmbedding.isClosedMap _ (hN.isClosed_singleton_of_mem v hy)
  rw [image_singleton] at hcl
  obtain ⟨p, hp⟩ := exists_basePoint_eq hcl
  refine ⟨p, ⟨y, hp.symm, hy⟩, fun p' ⟨y', hy', hv⟩ => injective_basePoint ?_⟩
  rw [← hy', hyu y' hv, hp]

/-- The places of the components of a nodal curve are its branches. -/
theorem isBranchMap_of_mem_branchesAt :
    letI := fun Z => functionFieldAlgebra (i Z ≫ X.hom)
    haveI := fun Z => (isNodalCurve_component (i Z) hX (hi Z ▸ Z.2)).isCurveField
    ∀ q : (Σ Z, Surface (E Z).functionField) → analyticPoints X,
      (∀ b, ⟨b.1, b.2.place⟩ ∈ branchesAt X.hom i (basePoint (q b))) → IsBranchMap q := by
  let _ := fun Z => functionFieldAlgebra (i Z ≫ X.hom)
  have hN Z := isNodalCurve_component (i Z) hX (hi Z ▸ Z.2)
  have := fun Z => (hN Z).isCurveField
  have := isReduced_of_hasAxesChart hX
  intro q hq
  have hq' (b) (p) : q b = p ↔ ⟨b.1, b.2.place⟩ ∈ branchesAt X.hom i (basePoint p) :=
    ⟨fun h => h ▸ hq b, (existsUnique_mem_branchesAt hX hi _).unique (hq b)⟩
  have hfib (p) : q ⁻¹' {p} = branchesAt X.hom i (basePoint p) := Set.ext fun b => hq' b p
  have hsurj : Surjective q := fun p => by
    obtain ⟨y, hy⟩ := (hi ⟨_, irreducibleComponent_mem_irreducibleComponents (basePoint p)⟩).ge
      mem_irreducibleComponent
    obtain ⟨v, hv⟩ := (hN _).nonempty_placesAt
      (isClosed_singleton_of_apply _ (hy ▸ isClosed_singleton_basePoint p))
    exact ⟨⟨_, v⟩, (hq' _ _).2 ⟨y, hy, hv⟩⟩
  have hne {U : X.left.Opens} {p Z} {y : E Z} (hy : i Z y = basePoint p) (hp : p ∈ pointsIn U) :
      Nonempty (i Z ⁻¹ᵁ U) := ⟨⟨y, (congrArg (· ∈ U) hy).mpr (mem_pointsIn_iff.1 hp)⟩⟩
  refine ⟨hsurj, fun p => ?_, ?_, fun {U} s => ?_, fun {U z} hz hn => ?_⟩
  · exact (hfib p).symm ▸ encard_branchesAt_le hX hi (isClosed_singleton_basePoint p)
  · exact ((finite_setOf_encard_branchesAt hX i hi).preimage injective_basePoint.injOn).subset
      fun p hp => (congrArg encard (hfib p)).symm.trans hp
  · classical
    let z (Z) : (E Z).functionField := if h : Nonempty (i Z ⁻¹ᵁ U) then
      (E Z).germToFunctionField _ ((i Z).app U s) else 0
    refine ⟨z, fun b hb => ?_⟩
    obtain ⟨y, hy, hv⟩ := hq b
    have := hne hy hb
    rw [show z b.1 = _ from dif_pos this, evalOrZero_of_mem _ hb]
    exact value_germToFunctionField (i b.1) s hb hy b.2 hv
  · -- the common value at the branches of a point is regular there
    choose g hg using hsurj
    let F (p : analyticPoints X) : ℂ := value (g p).2 (z (g p).1)
    have hF (b) (hb : q b ∈ pointsIn U) : F (q b) = value b.2 (z b.1) :=
      hn _ _ ((hg _).symm ▸ hb) (hg _)
    have hreg (p) (hp : p ∈ pointsIn U) : IsSectionAt F p := by
      obtain ⟨V, s, hpV, hs⟩ := exists_section_of_branchesAt hX hi
        (isClosed_singleton_basePoint p) z (F p) fun b hb => by
          obtain rfl := (hq' b p).2 hb
          exact ValuationSubring.coe_mem_nonunits_iff.2 ((value_eq_iff (hz b hp)).1 (hF b hp).symm)
      refine ⟨V, s, mem_pointsIn_iff.2 hpV, fun p' hp' => ?_⟩
      obtain ⟨y, hy, hv⟩ := (hq' _ _).1 (hg p')
      have := hne hy hp'
      have h := (value_germToFunctionField (i (g p').1) s hp' hy _ hv).2
      rwa [hs _ this] at h
    obtain ⟨s, hs⟩ := exists_eq_evalHom hreg
    exact ⟨s, fun b hb => by rw [← hF b hb, ← hs _ hb, evalOrZero_of_mem]⟩

end Components

/-- **The branches of a proper curve with at most nodes.** -/
theorem exists_isBranchMap [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x) :
    ∃ (ι : Type) (_ : Finite ι) (K : ι → Type) (_ : ∀ k, Field (K k)) (_ : ∀ k, Algebra ℂ (K k))
      (_ : ∀ k, IsCurveField ℂ (K k)) (q : (Σ k, Surface (K k)) → analyticPoints X),
      IsBranchMap q := by
  have := noetherianSpace_of_isProper X.hom
  have h (Z : irreducibleComponents X.left) : ∃ (E : Scheme.{0}) (i : E ⟶ X.left),
      IsClosedImmersion i ∧ IsIntegral E ∧ Set.range i = Z := by
    obtain ⟨η, hη⟩ := QuasiSober.sober Z.2.1 (isClosed_of_mem_irreducibleComponents _ Z.2)
    exact hη.def ▸ Scheme.exists_isClosedImmersion_range_eq_closure η
  choose E i _ _ hi using h
  let _ := fun Z => functionFieldAlgebra (i Z ≫ X.hom)
  choose q hq _ using fun b => existsUnique_mem_branchesAt hX hi b
  exact ⟨_, NoetherianSpace.finite_irreducibleComponents, _, _, _, _, _,
    isBranchMap_of_mem_branchesAt hX hi q hq⟩

end GromovWitten
