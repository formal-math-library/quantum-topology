/-
A triangle step has at most one map, and one as soon as its generic counts agree on homology.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection

/-!
# The maps of triangle steps

The paths of the middle pair and the families over the triangle form non-empty Baire spaces.  So
two maps of one step are induced by one count, hence equal; and when the counts at generic choices
are chain maps that agree on cycles up to boundaries, one map is induced by all of them.

## Main results

* `FloerTheory.TriangleEdges.isMap_unique_upper`, `FloerTheory.TriangleEdges.isMap_unique_lower`: at
  most one map.
* `FloerTheory.TriangleEdges.exists_isMap_upper_of_agree`,
  `FloerTheory.TriangleEdges.exists_isMap_lower_of_agree`: one map, bijective with one of the counts.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.TriangleEdges

section Algebra

variable {R : Type*} [CommRing R] {G G' : Type*} {L : Set ℤ} {c : G → G → ℤ → R}
  {c' : G' → G' → ℤ → R}

/-- A chain map that agrees on cycles with an inducing one up to boundaries induces the same. -/
theorem inducesOnHomology_of_sub_mem_range {f g : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)}
    {m : levelHomology c L →ₗ[R[X]] levelHomology c' L} (hf : InducesOnHomology f m)
    (hd : g ∘ₗ levelDifferential c L = levelDifferential c' L ∘ₗ g)
    (hU : g ∘ₗ lowerLevel R G L = lowerLevel R G' L ∘ₗ g)
    (h : ∀ v, levelDifferential c L v = 0 →
      f v - g v ∈ LinearMap.range (levelDifferential c' L)) :
    InducesOnHomology g m := by
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology hd hU
  suffices m = m' from this ▸ hm'
  refine LinearMap.ext fun a => ?_
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective b
  obtain ⟨hfv, e⟩ := hf.2.2 v hb
  obtain ⟨hgv, e'⟩ := hm'.2.2 v hb
  have hv : levelDifferential c L v = 0 := by
    simpa using hb 1
  refine e.trans (((Submodule.Quotient.eq _).2 ?_).trans e'.symm)
  rw [Submodule.submoduleOf, Submodule.mem_comap]
  refine Submodule.subset_span ⟨f v - g v, h v hv, ?_⟩
  simp

/-- A predicate of chain maps whose members agree on cycles has one map. -/
theorem exists_inducesOnHomology_of_agree {ι : Sort*} (Q : ι → Prop)
    (F : ι → ((G × L →₀ R) →ₗ[R] (G' × L →₀ R))) {i₀ : ι} (hi₀ : Q i₀)
    (hd : ∀ i, Q i → F i ∘ₗ levelDifferential c L = levelDifferential c' L ∘ₗ F i)
    (hU : ∀ i, Q i → F i ∘ₗ lowerLevel R G L = lowerLevel R G' L ∘ₗ F i)
    (h : ∀ i j, Q i → Q j → ∀ v, levelDifferential c L v = 0 →
      F i v - F j v ∈ LinearMap.range (levelDifferential c' L)) :
    ∃ m : levelHomology c L →ₗ[R[X]] levelHomology c' L,
      ∀ i, Q i → InducesOnHomology (F i) m := by
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (hd i₀ hi₀) (hU i₀ hi₀)
  exact ⟨m, fun i hi => inducesOnHomology_of_sub_mem_range hm (hd i hi) (hU i hi) (h i₀ i hi₀ hi)⟩

end Algebra

section Generic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Two properties of generic families over the triangle hold for one family. -/
theorem exists_family_and (hab : ∃ F, IsNearlySymmetric a b B V g F)
    (hbc : ∃ F, IsNearlySymmetric b c B V g F)
    {P Q : (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P)
    (hQ : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac Q) : ∃ K, P K ∧ Q K := by
  obtain ⟨F, hF⟩ := hab
  obtain ⟨F', hF'⟩ := hbc
  have := baireSpace_isTriangleFamily (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := 1) hF.1 hF'.1
  obtain ⟨⟨K₀, hK₀⟩, G, hG, hGd, hGP⟩ := hP 1 le_rfl
  obtain ⟨-, G', hG', hGd', hGQ⟩ := hQ 1 le_rfl
  have : Nonempty {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac 1 J} := ⟨⟨K₀, hK₀⟩⟩
  obtain ⟨K, hK⟩ := (hGd.inter_of_Gδ hG hG' hGd').nonempty
  exact ⟨_, hGP K hK.1, hGQ K hK.2⟩

omit [CompactSpace S] in
/-- A property of generic families over the triangle holds for some family. -/
theorem exists_family {P : (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P) : ∃ K, P K := by
  obtain ⟨⟨K₀, hK₀⟩, G, -, hGd, hGP⟩ := hP 1 le_rfl
  have : Nonempty {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac 1 J} := ⟨⟨K₀, hK₀⟩⟩
  obtain ⟨K, hK⟩ := hGd.nonempty
  exact ⟨_, hGP K hK⟩

end Generic

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation} {J : D.StructurePath} {D' : AnalyticDiagram X.orientation}
  {J' : D'.StructurePath}

/-- **A change of the upper circles has at most one map.** -/
theorem isMap_unique_upper (σ : UpperTriangleStep f s D J D' J')
    {m m' : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)} (h : σ.IsMap m) (h' : σ.IsMap m') : m = m' := by
  have := INV.compactSpace_surface D.isDiagram
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, hm⟩, -, hm'⟩ := (h.and_of_compactSpace h').exists_path
  obtain ⟨K, hK, hK'⟩ := exists_family_and
    (σ.exists_isNearlySymmetric.imp fun _ h => h.1)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) (hm θ hθ) (hm' θ hθ)
  exact hK.unique hK'

/-- **A change of the lower circles has at most one map.** -/
theorem isMap_unique_lower (σ : LowerTriangleStep f s D J D' J')
    {m m' : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)} (h : σ.IsMap m) (h' : σ.IsMap m') : m = m' := by
  have := INV.compactSpace_surface D.isDiagram
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, hm⟩, -, hm'⟩ := (h.and_of_compactSpace h').exists_path
  obtain ⟨K, hK, hK'⟩ := exists_family_and
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.2)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.1) (hm θ hθ) (hm' θ hθ)
  exact hK.unique hK'

/-- **The map of a change of the upper circles**, from generic choices `Q` of a path, a top
generator and a family whose counts are chain maps that agree on cycles up to boundaries. -/
theorem exists_isMap_upper_of_agree (σ : UpperTriangleStep f s D J D' J')
    (Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) →
      (↥(torus (range ∘ D.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) →
      (ℂ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) → Prop)
    (hgen : HeegaardFloer.HoldsForGenericPath (a := range ∘ D.upper) (b := range ∘ σ.third)
      (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
      (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) fun J₂ =>
        (∃ θ, IsTopGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint J₂ θ) ∧
        ∀ θ, IsTopGenerator (range ∘ D.upper) (range ∘ σ.third) D.basepoint J₂ θ →
          HoldsForGenericTriangleFamily (range ∘ D.lower) (range ∘ D.upper) (range ∘ σ.third)
            σ.marked σ.nearDiagonal σ.metric J J₂ σ.output (Q J₂ θ))
    (hd : ∀ J₂ θ K, Q J₂ θ K →
      levelMap (σ.coefficient K θ) f.levels ∘ₗ
          levelDifferential (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
            (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1) f.levels =
        levelDifferential (fun x y : D'.spinGenerators s => levelCount SymmetricProductSpace.mk
            (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' x.1.1 y.1.1) f.levels ∘ₗ
          levelMap (σ.coefficient K θ) f.levels)
    (hU : ∀ J₂ θ K, Q J₂ θ K →
      levelMap (σ.coefficient K θ) f.levels ∘ₗ lowerLevel (ZMod 2) (D.spinGenerators s) f.levels =
        lowerLevel (ZMod 2) (D'.spinGenerators s) f.levels ∘ₗ
          levelMap (σ.coefficient K θ) f.levels)
    (hagree : ∀ J₂ θ K J₂' θ' K', Q J₂ θ K → Q J₂' θ' K' → ∀ v,
      levelDifferential (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1) f.levels v = 0 →
      levelMap (σ.coefficient K θ) f.levels v - levelMap (σ.coefficient K' θ') f.levels v ∈
        LinearMap.range (levelDifferential (fun x y : D'.spinGenerators s =>
          levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint
            J' x.1.1 y.1.1) f.levels)) :
    ∃ m, σ.IsMap m ∧ (∀ m', σ.IsMap m' → m' = m) ∧
      ∀ J₂ θ K, Q J₂ θ K → InducesOnHomology (levelMap (σ.coefficient K θ) f.levels) m := by
  obtain ⟨J₂, ⟨θ, hθ⟩, hJ₂⟩ := hgen.exists_path
  obtain ⟨K, hK⟩ := exists_family (hJ₂ θ hθ)
  obtain ⟨m, hm⟩ := exists_inducesOnHomology_of_agree
    (fun i : _ × _ × _ => Q i.1 i.2.1 i.2.2)
    (fun i => levelMap (σ.coefficient i.2.2 i.2.1) f.levels) (i₀ := (J₂, θ, K)) hK
    (fun i hi => hd _ _ _ hi) (fun i hi => hU _ _ _ hi) fun i j hi hj => hagree _ _ _ _ _ _ hi hj
  have hmap : σ.IsMap m := by
    obtain ⟨G, hG, hGd, hGP⟩ := hgen
    refine ⟨G, hG, hGd, fun P hP => ⟨(hGP P hP).1, fun θ' hθ' T hT => ?_⟩⟩
    obtain ⟨hex, G', hG', hGd', hGQ⟩ := (hGP P hP).2 θ' hθ' T hT
    exact ⟨hex, G', hG', hGd', fun L hL => hm (_, _, _) (hGQ L hL)⟩
  exact ⟨m, hmap, fun m' hm' => isMap_unique_upper σ hm' hmap, fun _ _ _ h => hm (_, _, _) h⟩

/-- **The map of a change of the lower circles**, from generic choices `Q` of a path, a top
generator and a family whose counts are chain maps that agree on cycles up to boundaries. -/
theorem exists_isMap_lower_of_agree (σ : LowerTriangleStep f s D J D' J')
    (Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) →
      (↥(torus (range ∘ σ.third) ∩ torus (range ∘ D.lower)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) →
      (ℂ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) → Prop)
    (hgen : HeegaardFloer.HoldsForGenericPath (a := range ∘ σ.third) (b := range ∘ D.lower)
      (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
      (σ.exists_isNearlySymmetric.imp fun _ h => h.2.2) fun J₂ =>
        (∃ θ, IsTopGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint J₂ θ) ∧
        ∀ θ, IsTopGenerator (range ∘ σ.third) (range ∘ D.lower) D.basepoint J₂ θ →
          HoldsForGenericTriangleFamily (range ∘ σ.third) (range ∘ D.lower) (range ∘ D.upper)
            σ.marked σ.nearDiagonal σ.metric J₂ J σ.output (Q J₂ θ))
    (hd : ∀ J₂ θ K, Q J₂ θ K →
      levelMap (σ.coefficient K θ) f.levels ∘ₗ
          levelDifferential (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
            (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1) f.levels =
        levelDifferential (fun x y : D'.spinGenerators s => levelCount SymmetricProductSpace.mk
            (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J' x.1.1 y.1.1) f.levels ∘ₗ
          levelMap (σ.coefficient K θ) f.levels)
    (hU : ∀ J₂ θ K, Q J₂ θ K →
      levelMap (σ.coefficient K θ) f.levels ∘ₗ lowerLevel (ZMod 2) (D.spinGenerators s) f.levels =
        lowerLevel (ZMod 2) (D'.spinGenerators s) f.levels ∘ₗ
          levelMap (σ.coefficient K θ) f.levels)
    (hagree : ∀ J₂ θ K J₂' θ' K', Q J₂ θ K → Q J₂' θ' K' → ∀ v,
      levelDifferential (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1) f.levels v = 0 →
      levelMap (σ.coefficient K θ) f.levels v - levelMap (σ.coefficient K' θ') f.levels v ∈
        LinearMap.range (levelDifferential (fun x y : D'.spinGenerators s =>
          levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint
            J' x.1.1 y.1.1) f.levels)) :
    ∃ m, σ.IsMap m ∧ (∀ m', σ.IsMap m' → m' = m) ∧
      ∀ J₂ θ K, Q J₂ θ K → InducesOnHomology (levelMap (σ.coefficient K θ) f.levels) m := by
  obtain ⟨J₂, ⟨θ, hθ⟩, hJ₂⟩ := hgen.exists_path
  obtain ⟨K, hK⟩ := exists_family (hJ₂ θ hθ)
  obtain ⟨m, hm⟩ := exists_inducesOnHomology_of_agree
    (fun i : _ × _ × _ => Q i.1 i.2.1 i.2.2)
    (fun i => levelMap (σ.coefficient i.2.2 i.2.1) f.levels) (i₀ := (J₂, θ, K)) hK
    (fun i hi => hd _ _ _ hi) (fun i hi => hU _ _ _ hi) fun i j hi hj => hagree _ _ _ _ _ _ hi hj
  have hmap : σ.IsMap m := by
    obtain ⟨G, hG, hGd, hGP⟩ := hgen
    refine ⟨G, hG, hGd, fun P hP => ⟨(hGP P hP).1, fun θ' hθ' T hT => ?_⟩⟩
    obtain ⟨hex, G', hG', hGd', hGQ⟩ := (hGP P hP).2 θ' hθ' T hT
    exact ⟨hex, G', hG', hGd', fun L hL => hm (_, _, _) (hGQ L hL)⟩
  exact ⟨m, hmap, fun m' hm' => isMap_unique_lower σ hm' hmap, fun _ _ _ h => hm (_, _, _) h⟩

end FloerTheory.TriangleEdges

end
