/-
Continuous maps and excision for relative cycles and relative boundaries.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Links2.SingularHomology.IntegralChains
import Canon.Lemmas.SingularHomology.DetectionTransport

/-!
# Excision for relative cycles

A continuous map of pairs sends relative cycles to relative cycles and relative boundaries to
relative boundaries.  Let `i : U → X` be an open embedding whose image contains a closed set `F`.
By excision a relative cycle of `(X, X ∖ F)` is, up to a relative boundary, the image of one of
`(U, U ∖ i⁻¹(F))`, and the latter is unique up to a relative boundary.

## Main definitions

* `Published2.SingularHomology.mapRelativeCycles`: the map of relative cycles induced by a map of
  pairs.

## Main results

* `Published2.SingularHomology.exists_sub_map_mem_relativeBoundaries`: existence.
* `Published2.SingularHomology.mem_relativeBoundaries_of_map_mem`: uniqueness.
-/

universe v u

open CategoryTheory AlgebraicTopology Set

noncomputable section

namespace Published2.SingularHomology

section Map

variable {R : Type v} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y} {n : ℕ}

/-- A map of pairs sends chains of the first subspace to chains of the second. -/
theorem map_mem_subspaceChains (f : C(X, Y)) (h : MapsTo f A B)
    {z : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n}
    (hz : z ∈ subspaceChains R A n) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom z ∈
      subspaceChains R B n := by
  obtain ⟨w, rfl⟩ := hz
  let g : C(A, B) := ⟨h.restrict, f.continuous.restrict h⟩
  have e : (TopCat.singularChainComplexOver R).map (TopCat.ofHom g) ≫
      (TopCat.singularChainComplexOver R).map
        (TopCat.ofHom ⟨((↑) : B → Y), continuous_subtype_val⟩) =
      (TopCat.singularChainComplexOver R).map
        (TopCat.ofHom ⟨((↑) : A → X), continuous_subtype_val⟩) ≫
        (TopCat.singularChainComplexOver R).map (TopCat.ofHom f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact ⟨(((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom w,
    congrArg (fun k => (k.f n).hom w) e⟩

/-- The chain map of a continuous map respects boundaries. -/
theorem d_map (f : C(X, Y)) {m : ℕ}
    (z : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of Y)).d n m).hom
        ((((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom z) =
      (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f m).hom
        ((((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d n m).hom z) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).comm n m)) z

/-- A map of pairs sends relative cycles to relative cycles. -/
theorem map_mem_relativeCycles (f : C(X, Y)) (h : MapsTo f A B)
    {z : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n}
    (hz : z ∈ relativeCycles R A n) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom z ∈
      relativeCycles R B n := by
  refine Submodule.mem_comap.2 ?_
  rw [d_map]
  exact map_mem_subspaceChains f h hz

/-- A map of pairs sends relative boundaries to relative boundaries. -/
theorem map_mem_relativeBoundaries (f : C(X, Y)) (h : MapsTo f A B)
    {z : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n}
    (hz : z ∈ relativeBoundaries R A n) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom z ∈
      relativeBoundaries R B n := by
  obtain ⟨_, ⟨b, rfl⟩, a, ha, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add, ← d_map]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ (map_mem_subspaceChains f h ha)

/-- The map of relative cycles induced by a map of pairs. -/
def mapRelativeCycles (R : Type v) [CommRing R] (f : C(X, Y)) (h : MapsTo f A B) (n : ℕ) :
    relativeCycles R A n →ₗ[R] relativeCycles R B n :=
  ((((TopCat.singularChainComplexOver R).map (TopCat.ofHom f)).f n).hom).restrict
    fun _ hz => map_mem_relativeCycles f h hz

/-- The identity induces the identity. -/
theorem mapRelativeCycles_id (h : MapsTo (ContinuousMap.id X) A A) (z : relativeCycles R A n) :
    mapRelativeCycles R (ContinuousMap.id X) h n z = z :=
  Subtype.ext (congrArg (fun k => (k.f n).hom z.1)
    ((TopCat.singularChainComplexOver R).map_id (TopCat.of X)))

/-- The map induced by a composite is the composite of the induced maps. -/
theorem mapRelativeCycles_comp {Z : Type u} [TopologicalSpace Z] {C : Set Z} {f : C(X, Y)}
    {g : C(Y, Z)} {m : C(X, Z)} (hm : g.comp f = m) (h : MapsTo f A B) (h' : MapsTo g B C)
    (h'' : MapsTo m A C) (z : relativeCycles R A n) :
    mapRelativeCycles R g h' n (mapRelativeCycles R f h n z) = mapRelativeCycles R m h'' n z := by
  subst hm
  have e : (TopCat.singularChainComplexOver R).map (TopCat.ofHom f) ≫
      (TopCat.singularChainComplexOver R).map (TopCat.ofHom g) =
        (TopCat.singularChainComplexOver R).map (TopCat.ofHom (g.comp f)) :=
    ((TopCat.singularChainComplexOver R).map_comp _ _).symm
  exact Subtype.ext (congrArg (fun k => (k.f n).hom z.1) e)

end Map

section Excision

variable {U X : Type} [TopologicalSpace U] [TopologicalSpace X] {i : C(U, X)} {F : Set X} {n : ℕ}

/-- Every class of relative homology is the class of a relative cycle. -/
theorem exists_relChainClass {A : Set X}
    (κ : relativeHomology ℤ (univ : Set X) A (subset_univ A) n) :
    ∃ z : singularChain X n, z ∈ relativeCycles ℤ A n ∧ relChainClass A n z = κ := by
  cases n with
  | succ n =>
    obtain ⟨z, hz, h⟩ := exists_relChainClass_eq A n κ
    exact ⟨z, mem_relativeCycles_int.2 hz, h⟩
  | zero =>
    obtain ⟨x, -, rfl⟩ := exists_cycleClass ℤ 0 κ
    obtain ⟨z, rfl⟩ := toRelativeChain_surjective A 0 x
    exact ⟨z, mem_relativeCycles_int.2 (Submodule.zero_mem _), rfl⟩

/-- Two relative cycles have the same class exactly if they differ by a relative boundary. -/
theorem relChainClass_eq_iff {A : Set X} {z w : singularChain X n}
    (hz : z ∈ relativeCycles ℤ A n) (hw : w ∈ relativeCycles ℤ A n) :
    relChainClass A n z = relChainClass A n w ↔ z - w ∈ relativeBoundaries ℤ A n := by
  rw [mem_relativeCycles_int] at hz hw
  rw [sub_mem_relativeBoundaries_int]
  refine ⟨fun h => ?_, relChainClass_eq_of_homologousRel hz⟩
  obtain ⟨b, hb⟩ := (cycleClass_eq_cycleClass_iff ℤ n _ _ (isCycle_toRelativeChain hz)
    (isCycle_toRelativeChain hw)).1 h
  obtain ⟨v, rfl⟩ := toRelativeChain_surjective A (n + 1) b
  rw [← toRelativeChain_singularChainBoundary, ← map_sub, ← sub_eq_zero, ← map_sub,
    toRelativeChain_eq_zero_iff] at hb
  have key : ∀ a b c : singularChain X n, -a = c - b - (a - (b - c)) := fun a b c => by abel
  exact ⟨-v, _, hb, (map_neg _ v).trans (key _ z w)⟩

/-- Excision, for finite combinations of simplices: existence. -/
theorem exists_sub_push_mem_relativeBoundaries (hi : Topology.IsOpenEmbedding i) (hF : IsClosed F)
    (hFi : F ⊆ range i) {z : singularChain X n} (hz : z ∈ relativeCycles ℤ Fᶜ n) :
    ∃ w : singularChain U n, w ∈ relativeCycles ℤ (i ⁻¹' F)ᶜ n ∧
      z - singularChainPush n i w ∈ relativeBoundaries ℤ Fᶜ n := by
  have hm : MapsTo i (i ⁻¹' F)ᶜ Fᶜ := fun _ h => h
  have := relativeHomology.isIso_map_of_isOpenEmbedding ℤ i hi hF hFi rfl hm n
  obtain ⟨w, hw, h⟩ := exists_relChainClass ((inv (relativeHomology.map ℤ i (subset_univ _)
    (subset_univ _) (mapsTo_univ i univ) hm n)).hom (relChainClass Fᶜ n z))
  refine ⟨w, hw, (relChainClass_eq_iff hz (map_mem_relativeCycles i hm hw)).1 ?_⟩
  refine Eq.trans ?_ (map_relChainClass i hm (mem_relativeCycles_int.1 hw))
  rw [h]
  exact (ConcreteCategory.congr_hom (IsIso.inv_hom_id (relativeHomology.map ℤ i (subset_univ _)
    (subset_univ _) (mapsTo_univ i univ) hm n)) _).symm

/-- Excision, for finite combinations of simplices: uniqueness. -/
theorem mem_relativeBoundaries_of_push_mem (hi : Topology.IsOpenEmbedding i) (hF : IsClosed F)
    (hFi : F ⊆ range i) {w : singularChain U n} (hw : w ∈ relativeCycles ℤ (i ⁻¹' F)ᶜ n)
    (h : singularChainPush n i w ∈ relativeBoundaries ℤ Fᶜ n) :
    w ∈ relativeBoundaries ℤ (i ⁻¹' F)ᶜ n := by
  have hm : MapsTo i (i ⁻¹' F)ᶜ Fᶜ := fun _ h => h
  have := relativeHomology.isIso_map_of_isOpenEmbedding ℤ i hi hF hFi rfl hm n
  have h0 : relChainClass Fᶜ n (singularChainPush n i w) = relChainClass Fᶜ n 0 :=
    (relChainClass_eq_iff (map_mem_relativeCycles i hm hw) (Submodule.zero_mem _)).2
      ((sub_zero (singularChainPush n i w)).symm ▸ h)
  have h1 : relChainClass (i ⁻¹' F)ᶜ n w = relChainClass (i ⁻¹' F)ᶜ n 0 := by
    refine ((ConcreteCategory.isIso_iff_bijective (relativeHomology.map ℤ i (subset_univ _)
      (subset_univ _) (mapsTo_univ i univ) hm n)).1 this).1 ?_
    rw [relChainClass_zero, map_zero]
    exact (map_relChainClass i hm (mem_relativeCycles_int.1 hw)).trans
      (h0.trans relChainClass_zero)
  exact sub_zero w ▸ (relChainClass_eq_iff hw (Submodule.zero_mem _)).1 h1

variable {B : Set U}

/-- **Excision.** A relative cycle of `(X, X ∖ F)` is, up to a relative boundary, the image of a
relative cycle of an open subset that contains the closed set `F`. -/
theorem exists_sub_map_mem_relativeBoundaries (hi : Topology.IsOpenEmbedding i) (hF : IsClosed F)
    (hFi : F ⊆ range i) (hB : B = (i ⁻¹' F)ᶜ) (hm : MapsTo i B Fᶜ) (z : relativeCycles ℤ Fᶜ n) :
    ∃ w : relativeCycles ℤ B n,
      z.1 - (mapRelativeCycles ℤ i hm n w).1 ∈ relativeBoundaries ℤ Fᶜ n := by
  subst hB
  obtain ⟨w, hw, h⟩ := exists_sub_push_mem_relativeBoundaries hi hF hFi z.2
  exact ⟨⟨w, hw⟩, h⟩

/-- **Excision.** A relative cycle of an open subset that contains the closed set `F` is a relative
boundary if it is one in the whole space. -/
theorem mem_relativeBoundaries_of_map_mem (hi : Topology.IsOpenEmbedding i) (hF : IsClosed F)
    (hFi : F ⊆ range i) (hB : B = (i ⁻¹' F)ᶜ) (hm : MapsTo i B Fᶜ) {w : relativeCycles ℤ B n}
    (h : (mapRelativeCycles ℤ i hm n w).1 ∈ relativeBoundaries ℤ Fᶜ n) :
    w.1 ∈ relativeBoundaries ℤ B n := by
  subst hB
  exact mem_relativeBoundaries_of_push_mem hi hF hFi w.2 h

end Excision

end Published2.SingularHomology

end
