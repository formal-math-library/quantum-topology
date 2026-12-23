import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ProjectiveLineCharts
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Rigidification

/-!
# The glued map is an equivalence when it is one after rigidifying

The map `φ` from the self-intersection of the origin to the glued families of local systems keeps,
strictly, the value at a point of the first chart.  So, when every point of the classifying stack
is locally trivial, `φ` is an equivalence as soon as the map it induces on the fibre products by
paths with the trivial torsor is: the rigidified map.  With `exists_gluedMap` the same then holds
for the map to the local systems on the projective line.

## Main results

* `LanglandsStatement.comp_fst_evalSection_of_trivial`: the glued map keeps the value at a point.
* `LanglandsStatement.isEquivalenceOver_of_rigidified`: the criterion.
* `LanglandsStatement.ProjectiveLine.isEquivalenceOver_of_rigidified_one`: the criterion at the
  point `1` of the projective line, against the arrows out of the trivial torsor.
* `LanglandsStatement.ProjectiveLine.exists_cone_of_descentCone`: descent cones supply the cones.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat InfinityCat.LeftLocalization Opposite

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X U U₁ U₂ : Over (Spec (CommRingCat.of k))} {a : U ⟶ U₁}
  {b : U ⟶ U₂} {c : U₁ ⟶ X} {Z : Prestack k} {Q : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The glued map keeps the value at a point of the first chart. -/
theorem comp_fst_evalSection_of_trivial {z : Z.obj ⟶ Q} {τ : Z.obj ⟶ (localSystems X Z).obj}
    (hτ : (mappingFibration.uncurry τ).left = pullback.fst Z.obj.hom (schemeDeRham X).obj.hom)
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham U₁).obj)
    {φ : pathFibreProduct z z ⟶ pathFibreProduct
      (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
      (mappingFibration.precomp (chartDeRhamMap b) Z.obj)}
    (hφ : φ ≫ pathFibreProduct.fst _ _ = pathFibreProduct.fst z z ≫ τ ≫
      mappingFibration.precomp (chartDeRhamMap c) Z.obj) :
    φ ≫ pathFibreProduct.fst _ _ ≫ mappingFibration.evalSection σ Z.obj =
      pathFibreProduct.fst z z := by
  have e : (τ ≫ mappingFibration.precomp (chartDeRhamMap c) Z.obj) ≫
      mappingFibration.evalSection σ Z.obj = 𝟙 Z.obj :=
    (Over.OverMorphism.ext (mappingFibration.comp_evalSection_precomp _ σ τ).symm).trans
      (comp_evalSection_of_trivial Z (σ ≫ chartDeRhamMap c) hτ)
  rw [← Category.assoc, hφ, Category.assoc, e, Category.comp_id]

/-- **The glued map is an equivalence when it is one after rigidifying.**  Here `π` is a map to
the classifying stack to which every vertex is locally joined, and the rigidified map is the one
that keeps the point of `π` and the path. -/
theorem isEquivalenceOver_of_rigidified (hQ : SSet.leftFibrations Q.hom) (z : Z.obj ⟶ Q)
    {τ : Z.obj ⟶ (localSystems X Z).obj}
    (hτ : (mappingFibration.uncurry τ).left = pullback.fst Z.obj.hom (schemeDeRham X).obj.hom)
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham U₁).obj)
    (φ : pathFibreProduct z z ⟶ pathFibreProduct
      (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
      (mappingFibration.precomp (chartDeRhamMap b) Z.obj))
    (hφ : φ ≫ pathFibreProduct.fst _ _ = pathFibreProduct.fst z z ≫ τ ≫
      mappingFibration.precomp (chartDeRhamMap c) Z.obj)
    {T : Over (animatedAlgebras k : SSet.{u + 1})} (hT : SSet.leftFibrations T.hom)
    (π : T ⟶ Z.obj)
    (hloc : ∀ w : Z.obj.left _⦋0⦌, ∃ (K K' : Over (animatedAlgebras k : SSet.{u + 1}))
      (g₀ : K ⟶ K') (_ : Mono g₀.left) (b₀ : K' ⟶ Z.obj) (t : K'.left _⦋0⦌),
        Restricts g₀ (pathFibreProduct z z) ∧
        Restricts g₀ (pathFibreProduct (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
          (mappingFibration.precomp (chartDeRhamMap b) Z.obj)) ∧
        SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ K'.left) ∧
        b₀.left.app _ t = w ∧
        ∀ s : K.left _⦋0⦌, ∃ u : T.left _⦋0⦌, AreNaturallyEquivalentOver Z.obj.hom
          (SSet.const (b₀.left.app _ (g₀.left.app _ s)) : (Δ[0] : SSet.{u + 1}) ⟶ Z.obj.left)
          (SSet.const (π.left.app _ u)))
    (hrig : ∀ m : pathFibreProduct (pathFibreProduct.fst z z) π ⟶ pathFibreProduct
        (pathFibreProduct.fst (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
          (mappingFibration.precomp (chartDeRhamMap b) Z.obj) ≫
            mappingFibration.evalSection σ Z.obj) π,
      m ≫ pathFibreProduct.fst _ π = pathFibreProduct.fst _ π ≫ φ →
      m ≫ pathFibreProduct.snd _ π = pathFibreProduct.snd _ π →
      (m.left ▷ Δ[1]) ≫ pathFibreProduct.homotopy _ π = pathFibreProduct.homotopy _ π →
      IsEquivalenceOver (pathFibreProduct (pathFibreProduct.fst z z) π).hom
        (pathFibreProduct _ π).hom m.left) :
    IsEquivalenceOver (pathFibreProduct z z).hom
      (pathFibreProduct (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
        (mappingFibration.precomp (chartDeRhamMap b) Z.obj)).hom φ.left := by
  have := animatedAlgebras.quasicategory k
  have hb := comp_fst_evalSection_of_trivial hτ σ hφ
  rw [← hb] at hrig
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := pathFibreProduct.exists_map_fst φ _ π
  exact pathFibreProduct.isEquivalenceOver_of_locally
    (pathFibreProduct.leftFibrations_hom z z Z.property Z.property hQ)
    (pathFibreProduct.leftFibrations_hom _ _
      (mappingFibration.leftFibrations_hom Z.property)
      (mappingFibration.leftFibrations_hom Z.property)
      (mappingFibration.leftFibrations_hom Z.property))
    hT Z.property φ _ π m hm₁ hm₂ hm₃ (hrig m hm₁ hm₂ hm₃) hloc

namespace ProjectiveLine

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The glued map on the projective line is an equivalence when it is one on the fibres over
the trivial torsor**: rigidified at the point `1`, with every point of the classifying stack
reached along a cone over whose base it receives an arrow from the trivial torsor. -/
theorem isEquivalenceOver_of_rigidified_one (hQ : SSet.leftFibrations Q.hom) (z : Z.obj ⟶ Q)
    (η : classifyingPoints k H ⟶ Z.obj)
    {τ : Z.obj ⟶ (localSystems (projectiveLine k) Z).obj}
    (hτ : (mappingFibration.uncurry τ).left =
      pullback.fst Z.obj.hom (schemeDeRham (projectiveLine k)).obj.hom)
    (φ : pathFibreProduct z z ⟶ pathFibreProduct
      (mappingFibration.precomp
        (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
      (mappingFibration.precomp
        (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj))
    (hφ : φ ≫ pathFibreProduct.fst _ _ = pathFibreProduct.fst z z ≫ τ ≫
      mappingFibration.precomp (chartDeRhamMap (chartIncl k 0)) Z.obj)
    (hloc : ∀ w : Z.obj.left _⦋0⦌, ∃ (K K' : Over (animatedAlgebras k : SSet.{u + 1}))
      (g₀ : K ⟶ K') (_ : Mono g₀.left) (b₀ : K' ⟶ Z.obj) (t : K'.left _⦋0⦌),
        Restricts g₀ (pathFibreProduct z z) ∧
        Restricts g₀ (pathFibreProduct
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj)) ∧
        SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ K'.left) ∧
        b₀.left.app _ t = w ∧
        ∀ s : K.left _⦋0⦌, ∃ u : (slice (torsorVertex H η)) _⦋0⦌,
          (sliceEnd (torsorVertex H η)).app _ u = b₀.left.app _ (g₀.left.app _ s))
    (hrig : ∀ m : pathFibreProduct (pathFibreProduct.fst z z)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) ⟶
        pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj),
      m ≫ pathFibreProduct.fst _ _ = pathFibreProduct.fst _ _ ≫ φ →
      m ≫ pathFibreProduct.snd _ _ = pathFibreProduct.snd _ _ →
      (m.left ▷ Δ[1]) ≫ pathFibreProduct.homotopy _ _ = pathFibreProduct.homotopy _ _ →
      IsEquivalenceOver (pathFibreProduct (pathFibreProduct.fst z z) _).hom
        (pathFibreProduct _ _).hom m.left) :
    IsEquivalenceOver (pathFibreProduct z z).hom
      (pathFibreProduct
        (mappingFibration.precomp
          (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
        (mappingFibration.precomp
          (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj)).hom φ.left := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
  refine isEquivalenceOver_of_rigidified hQ z hτ (pointSection (chartLineOne k)) φ hφ
    (T := Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom))
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (leftFibrations_sliceEnd _) Z.property) _ (fun w => ?_) hrig
  obtain ⟨K, K', g₀, hg₀, b₀, t, hP, hL, ht, hw, hbase⟩ := hloc w
  refine ⟨K, K', g₀, hg₀, b₀, t, hP, hL, ht, hw, fun s => ?_⟩
  obtain ⟨u, hu⟩ := hbase s
  refine ⟨u, ?_⟩
  change AreNaturallyEquivalentOver Z.obj.hom _ (SSet.const ((sliceEnd (torsorVertex H η)).app _ u))
  rw [hu]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- **Descent cones supply the cones of the criterion**, as the source and the target of the
glued map are derived stacks when `BG` and `Q` and the mapping objects into `BG` are. -/
theorem exists_cone_of_descentCone (hZ : IsDerivedStack Z.obj) (hQ : IsDerivedStack Q)
    (hmap : ∀ N : Over (animatedAlgebras k : SSet.{u + 1}), SSet.leftFibrations N.hom →
      IsDerivedStack (mappingFibration N Z.obj))
    {U U₁ U₂ : Over (Spec (CommRingCat.of k))} (a : U ⟶ U₁) (b : U ⟶ U₂) (z : Z.obj ⟶ Q)
    (η : classifyingPoints k H ⟶ Z.obj)
    (hcone : ∀ w : Z.obj.left _⦋0⦌, ∃ (c : DescentCone k) (b₀ : c.cone ⟶ Z.obj)
      (t : c.cone.left _⦋0⦌), SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧
        b₀.left.app _ t = w ∧
        ∀ s : c.diagram.left _⦋0⦌, ∃ u : (slice (torsorVertex H η)) _⦋0⦌,
          (sliceEnd (torsorVertex H η)).app _ u = b₀.left.app _ (c.inclusion.left.app _ s))
    (w : Z.obj.left _⦋0⦌) :
    ∃ (K K' : Over (animatedAlgebras k : SSet.{u + 1})) (g₀ : K ⟶ K') (_ : Mono g₀.left)
      (b₀ : K' ⟶ Z.obj) (t : K'.left _⦋0⦌),
        Restricts g₀ (pathFibreProduct z z) ∧
        Restricts g₀ (pathFibreProduct (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
          (mappingFibration.precomp (chartDeRhamMap b) Z.obj)) ∧
        SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ K'.left) ∧
        b₀.left.app _ t = w ∧
        ∀ s : K.left _⦋0⦌, ∃ u : (slice (torsorVertex H η)) _⦋0⦌,
          (sliceEnd (torsorVertex H η)).app _ u = b₀.left.app _ (g₀.left.app _ s) := by
  obtain ⟨c, b₀, t, ht, hw, hs⟩ := hcone w
  have hres : ∀ {Y : Over (animatedAlgebras k : SSet.{u + 1})}, IsDerivedStack Y →
      Restricts c.inclusion Y := fun {Y} hY =>
    (SSet.isLocalAlong_iff_restricts _ hY.1).1 ((isDerivedStack_iff hY.1).1 hY c)
  exact ⟨_, _, c.inclusion, inferInstance, b₀, t,
    hres (isDerivedStack_pathFibreProduct z z hZ hZ hQ),
    hres (isDerivedStack_pathFibreProduct _ _ (hmap _ (schemeDeRham U₁).property)
      (hmap _ (schemeDeRham U₂).property) (hmap _ (schemeDeRham U).property)),
    ht, hw, hs⟩

end ProjectiveLine

end LanglandsStatement
