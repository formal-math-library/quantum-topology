/-
Values of the Floer complex on the diagram of genus one of the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroTriangles
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedVertex
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.HeegaardFloer.VanishingDifferential

/-!
# The Floer complex of the torus diagram of the three-sphere

The stabilised diagram of genus one of the three-sphere has one generator, and every class of
discs at it has Maslov index zero.  So its differential vanishes for each flavour: a structure
with the generator has `HF⁻ = F₂[U]` and a hat group of two elements on which `U` is zero.  The
family that stays at the complex structure makes the identity a continuation map.

## Main results

* `FloerTheory.StabilisedVertexValues.levelCount_eq_zero`, `chainDifferential_eq_zero`: no disc of
  index one.
* `FloerTheory.StabilisedVertexValues.exists_linearEquiv_floerGroup_minus`: `HF⁻ = F₂[U]`.
* `FloerTheory.StabilisedVertexValues.exists_addEquiv_floerGroup_hat`: `ĤF = F₂`.
* `FloerTheory.StabilisedVertexValues.isContinuationMap_id`: the constant family gives the identity.
-/

open scoped Manifold ContDiff Polynomial Real
open HeegaardFloer FloerAnalysis Polynomial Set Metric

noncomputable section

namespace FloerTheory.StabilisedVertexValues

open StabilisationExample (baseSphere stabilisedBase)

/-- The diagram of genus one has the basepoint of the based sphere. -/
theorem stabilisedBase_inclusion_basepoint :
    stabilisedBase.inclusion stabilisedBase.basepoint = baseSphere.basepoint := by
  show StabilisationExample.straightening (StabilisationExample.torusEmbed (AngleTorus.mk 1 1)) =
    SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)
  rw [← StabilisationExample.straightening_torusEmbed (ζ := 0) (by simp)]
  simp [StabilisationExample.torusCoordinate_symm]

/-- The vertex on the diagram of genus one at the complex structure. -/
def vertex (f : Flavour) (s : baseSphere.SpinClass) : FloerVertex baseSphere f s :=
  ⟨stabilisedBase, StabilisedVertex.path, stabilisedBase_inclusion_basepoint,
    StabilisedVertex.isAdmissibleFor f s, StabilisedVertex.mem_genericPaths⟩

/-- No class between two generators has Maslov index one. -/
theorem not_hasClassMaslovIndex_one (x y : stabilisedBase.Generator)
    (φ : WhitneyClass (torus (range ∘ stabilisedBase.lower)) (torus (range ∘ stabilisedBase.upper))
      (x : stabilisedBase.SymProduct) (y : stabilisedBase.SymProduct)) :
    ¬ HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ stabilisedBase.lower)
      (range ∘ stabilisedBase.upper) φ 1 := by
  suffices ∀ (a b : Fin 1 → Set AngleTorus) (u v : SymmetricProductSpace AngleTorus 1),
      a = TorusModel.meridian (Circle.exp π) → b = TorusModel.longitude (Circle.exp π) →
      u ∈ torus a ∩ torus b → v ∈ torus a ∩ torus b →
      ∀ ψ : WhitneyClass (torus a) (torus b) u v,
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b ψ 1 from
    this _ _ _ _ TorusSphereMaps.range_lowerCircle TorusSphereMaps.range_upperCircle x.2 y.2 φ
  rintro _ _ u v rfl rfl hu hv ψ hψ
  exact one_ne_zero ((TorusModel.isMaslovIndex_iff hu hv ψ 1).1 hψ)

/-- No disc is counted at any multiplicity, whatever the path. -/
theorem levelCount_eq_zero (J : stabilisedBase.StructurePath) (x y : stabilisedBase.Generator)
    (k : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ stabilisedBase.lower)
      (range ∘ stabilisedBase.upper) stabilisedBase.basepoint J (x : stabilisedBase.SymProduct)
      (y : stabilisedBase.SymProduct) k = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact VanishingDifferential.diskCount_eq_zero _ (not_hasClassMaslovIndex_one x y) _

/-- The differential of every flavour vanishes at the vertex of genus one. -/
theorem chainDifferential_eq_zero (f : Flavour) (s : baseSphere.SpinClass) :
    (vertex f s).chainDifferential = 0 := by
  have hc : (fun (a b : stabilisedBase.spinGenerators s) => levelCount SymmetricProductSpace.mk
      (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper) stabilisedBase.basepoint
      StabilisedVertex.path (a.1 : stabilisedBase.SymProduct) (b.1 : stabilisedBase.SymProduct)) =
      fun _ _ _ => 0 :=
    funext fun a => funext fun b => funext (levelCount_eq_zero StabilisedVertex.path a.1 b.1)
  show levelDifferential _ f.levels = 0
  exact (congrArg (fun c => levelDifferential c f.levels) hc).trans
    (Finsupp.lhom_ext fun p r => by simp [levelDifferential]; rfl)

/-- `HF⁻` at the vertex of genus one, in a structure with a generator, is `F₂[U]`. -/
theorem exists_linearEquiv_floerGroup_minus (s : baseSphere.SpinClass)
    (x : stabilisedBase.spinGenerators s) :
    Nonempty ((vertex Flavour.minus s).floerGroup ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) := by
  have := StabilisedVertex.subsingleton_spinGenerators s
  let : Unique (stabilisedBase.spinGenerators s) := uniqueOfSubsingleton x
  exact FlavourValues.exists_linearEquiv_minus (G := stabilisedBase.spinGenerators s)
    (c := fun a b => levelCount SymmetricProductSpace.mk (range ∘ stabilisedBase.lower)
      (range ∘ stabilisedBase.upper) stabilisedBase.basepoint StabilisedVertex.path
      (a.1 : stabilisedBase.SymProduct) (b.1 : stabilisedBase.SymProduct))
    fun a b k => levelCount_eq_zero StabilisedVertex.path a.1 b.1 k

/-- The hat group at the vertex of genus one, in a structure with a generator, has two elements,
and the variable acts as zero on it. -/
theorem exists_addEquiv_floerGroup_hat (s : baseSphere.SpinClass)
    (x : stabilisedBase.spinGenerators s) :
    Nonempty ((vertex Flavour.hat s).floerGroup ≃+ ZMod 2) ∧
      ∀ v : (vertex Flavour.hat s).floerGroup, (X : (ZMod 2)[X]) • v = 0 := by
  have := StabilisedVertex.subsingleton_spinGenerators s
  let : Unique (stabilisedBase.spinGenerators s) := uniqueOfSubsingleton x
  obtain ⟨Φ, -, hX⟩ := FlavourValues.exists_addEquiv (R := ZMod 2) (L := Flavour.hat.levels)
    (G := stabilisedBase.spinGenerators s)
    (c := fun a b => levelCount SymmetricProductSpace.mk (range ∘ stabilisedBase.lower)
      (range ∘ stabilisedBase.upper) stabilisedBase.basepoint StabilisedVertex.path
      (a.1 : stabilisedBase.SymProduct) (b.1 : stabilisedBase.SymProduct))
    fun a b k => levelCount_eq_zero StabilisedVertex.path a.1 b.1 k
  let : Unique Flavour.hat.levels := inferInstanceAs (Unique ({0} : Set ℤ))
  refine ⟨⟨Φ.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2)
    (default : Flavour.hat.levels)).toAddEquiv⟩,
    fun v => Φ.injective (Finsupp.ext fun i => ?_)⟩
  refine ((hX v i).2 ?_).trans (DFunLike.congr_fun (map_zero Φ) i).symm
  rintro (h : (i : ℤ) + 1 = 0)
  have hi : (i : ℤ) = 0 := i.2
  omega

/-- The family that stays at the complex structure has the identity as its map of complexes. -/
theorem continuationChainMap_eq_id (f : Flavour) (s : baseSphere.SpinClass) :
    continuationChainMap stabilisedBase f s (fun r _ => StabilisedVertex.path r) =
      LinearMap.id := by
  have := StabilisedVertex.subsingleton_spinGenerators s
  rw [continuationChainMap_eq_levelMap]
  exact GenusZeroTriangles.levelMap_eq_id f.levels fun a b k =>
    StabilisedVertex.continuationCount_eq a.1 b.1 k

/-- The identity of the Floer group is the continuation map from the complex structure to
itself, in every set of structures that contains it. -/
theorem isContinuationMap_id (f : Flavour) (s : baseSphere.SpinClass)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ)
      stabilisedBase.SymProduct))
    (hU : complexStructure stabilisedBase.SymProduct ∈ U) :
    IsContinuationMap stabilisedBase U f s StabilisedVertex.path StabilisedVertex.path
      LinearMap.id := by
  obtain ⟨_, hd, -⟩ := stabilisedBase.exists_isNearlySymmetric
  refine ⟨1, fun r _ => StabilisedVertex.path r,
    ⟨FloerAnalysis.GenericPaths.isAlmostComplexFamily_const_iff.2
      StabilisedVertex.isNearlySymmetricPathFor.1,
      fun r _ t => ⟨⟨⟨hd, StabilisedVertex.isNearlySymmetricPathFor⟩, hU⟩, fun _ => rfl,
        fun _ => rfl⟩⟩,
    StabilisedVertex.isRegularStripFamily, ?_⟩
  rw [continuationChainMap_eq_id]
  exact InducesOnHomology.id

end FloerTheory.StabilisedVertexValues
