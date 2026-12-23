/-
The continuation edge and the stabilisation edge at the diagram of genus one of the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FloerTheory.StabilisedVertexValues
import Canon.Lemmas.FloerAnalysis.BP.CliffordGrading
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps

/-!
# The edges at the torus diagram of the three-sphere

All classes of strips at the one crossing of the torus diagram agree, and their multiplicity is
zero.  So whatever the family of structures, its map of complexes is zero or the identity.  Hence
the identity is the one bijective map of a continuation edge at the vertex of genus one, and the
stabilisation edges from one vertex to it have at most one bijective map, for every flavour.

## Main results

* `FloerTheory.NaturalitySystem.continuationCount_stabilisedBase_eq_zero`: no family counts a strip
  at a multiplicity other than zero.
* `FloerTheory.NaturalitySystem.eq_id_of_isContinuationEdgeMap_stabilisedBase`: a bijective
  continuation map at the vertex of genus one is the identity.
* `FloerTheory.NaturalitySystem.eq_of_isStabilisationEdgeMap_stabilisedBase`: two bijective maps of
  stabilisation edges from one vertex to it are equal.
-/

open scoped Manifold ContDiff Polynomial Real
open Set HeegaardFloer FloerAnalysis Polynomial

noncomputable section

namespace FloerTheory.NaturalitySystem

open StabilisationExample (baseSphere stabilisedBase)

/-- All classes of discs between generators of the torus diagram agree. -/
theorem subsingleton_whitneyClass_stabilisedBase (x y : stabilisedBase.Generator) :
    Subsingleton (WhitneyClass (torus (range ∘ stabilisedBase.lower))
      (torus (range ∘ stabilisedBase.upper)) x.1 y.1) :=
  CliffordDiagram.subsingleton_whitneyClass TorusSphereMaps.range_lowerCircle
    TorusSphereMaps.range_upperCircle _ _

/-- No family of structures counts a strip at a multiplicity other than zero. -/
theorem continuationCount_stabilisedBase_eq_zero
    (K : StripFamily 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace stabilisedBase.Surface (stabilisedBase.genus + 1 - 1)))
    (x y : stabilisedBase.Generator) {n : ℤ} (hn : n ≠ 0) :
    continuationCount (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper)
      stabilisedBase.basepoint K x.1 y.1 n = 0 := by
  have := subsingleton_whitneyClass_stabilisedBase x y
  have h1 := StabilisedVertex.continuationCount_eq x y 0
  rw [if_pos rfl] at h1
  unfold continuationCount at h1 ⊢
  have hne : ∀ {α : Type} (U : Set α), (U.ncard : ZMod 2) = 1 → U.Nonempty := fun U h => by
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp at h
    · exact hU
  obtain ⟨_, φ₀, -, hm₀, -⟩ := hne _ h1
  refine (congrArg (fun U : Set _ => (U.ncard : ZMod 2))
    (eq_empty_of_forall_notMem ?_)).trans (by simp)
  rintro u ⟨φ, -, hm, -⟩
  obtain rfl := Subsingleton.elim φ₀ φ
  exact hn ((hm 0).1 ((hm₀ 0).2 rfl)).symm

/-- Coefficients that are zero give the map zero. -/
private theorem levelMap_eq_zero {R G G' : Type*} [CommRing R] (L : Set ℤ)
    {c : G → G' → ℤ → R} (hc : ∀ x y n, c x y n = 0) : levelMap c L = 0 :=
  Finsupp.lhom_ext fun p r => by simp [levelMap, hc]

/-- The map of complexes of any family at the torus diagram is zero or the identity. -/
theorem continuationChainMap_stabilisedBase (f : Flavour) (s : baseSphere.SpinClass)
    (K : StripFamily 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace stabilisedBase.Surface (stabilisedBase.genus + 1 - 1))) :
    continuationChainMap stabilisedBase f s K = 0 ∨
      continuationChainMap stabilisedBase f s K = LinearMap.id := by
  have hG := StabilisedVertex.subsingleton_spinGenerators s
  rw [continuationChainMap_eq_levelMap]
  rcases isEmpty_or_nonempty (stabilisedBase.spinGenerators s) with hE | ⟨⟨x⟩⟩
  · exact .inl (levelMap_eq_zero _ fun a => hE.elim a)
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have key : ∀ (a b : stabilisedBase.spinGenerators s) (n : ℤ),
      continuationCount (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper)
        stabilisedBase.basepoint K a.1.1 b.1.1 n =
      if n = 0 then continuationCount (range ∘ stabilisedBase.lower)
        (range ∘ stabilisedBase.upper) stabilisedBase.basepoint K x.1.1 x.1.1 0 else 0 :=
    fun a b n => by
      obtain rfl := Subsingleton.elim a x
      obtain rfl := Subsingleton.elim b a
      split_ifs with hn
      · rw [hn]
      · exact continuationCount_stabilisedBase_eq_zero K _ _ hn
  rcases h2 (continuationCount (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper)
    stabilisedBase.basepoint K x.1.1 x.1.1 0) with h | h
  · exact .inl (levelMap_eq_zero _ fun a b n => by rw [key, h, ite_self])
  · exact .inr (GenusZeroTriangles.levelMap_eq_id f.levels fun a b n => by rw [key, h])

/-- The map zero of complexes induces nothing but zero. -/
private theorem eq_zero_of_inducesOnHomology {R G G' : Type*} [CommRing R] {L : Set ℤ}
    {cG : G → G → ℤ → R} {cG' : G' → G' → ℤ → R}
    {m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L}
    (h : InducesOnHomology (0 : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)) m) : m = 0 :=
  h.unique ⟨by simp, by simp, fun v _ =>
    have h0 : Module.AEval'.of (lowerLevel R G' L) ((0 : (G × L →₀ R) →ₗ[R] (G' × L →₀ R)) v) = 0 :=
      by simp
    ⟨h0 ▸ zero_mem _, ((congrArg Submodule.Quotient.mk (Subtype.ext h0)).trans
      (Submodule.Quotient.mk_zero _)).symm⟩⟩

/-- **The identity is the one bijective map of a continuation edge at the vertex of genus one.** -/
theorem eq_id_of_isContinuationEdgeMap_stabilisedBase {f : Flavour} {s : baseSphere.SpinClass}
    {c : stabilisedBase.homology StabilisedVertex.path f (stabilisedBase.spinGenerators s)
      →ₗ[(ZMod 2)[X]]
      stabilisedBase.homology StabilisedVertex.path f (stabilisedBase.spinGenerators s)}
    (hc : IsContinuationEdgeMap stabilisedBase f s StabilisedVertex.path StabilisedVertex.path c)
    (hb : Function.Bijective c) : c = LinearMap.id := by
  obtain ⟨_, K, -, -, hi⟩ := hc
  rcases continuationChainMap_stabilisedBase f s K with h | h <;> rw [h] at hi
  · obtain rfl := eq_zero_of_inducesOnHomology hi
    exact LinearMap.ext fun v => hb.1 rfl
  · exact hi.unique InducesOnHomology.id

/-- A stabilisation map between structures with one generator is zero or the one that appends the
crossing. -/
private theorem eq_zero_or_matching {f : Flavour} {s : baseSphere.SpinClass}
    {n : FloerVertex baseSphere f s} [Subsingleton (n.diagram.spinGenerators s)]
    {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {J : stabilisedBase.StructurePath}
    {σ : n.floerGroup →ₗ[(ZMod 2)[X]]
      stabilisedBase.homology J f (stabilisedBase.spinGenerators s)}
    (hσ : IsStabilisationMap K ε f s stabilisedBase J σ) :
    σ = 0 ∨ InducesOnHomology (levelMap (pointCoefficient
      fun (_ : n.diagram.spinGenerators s) (_ : stabilisedBase.spinGenerators s) => True) f.levels)
      σ := by
  classical
  have := StabilisedVertex.subsingleton_spinGenerators s
  obtain ⟨-, hε, h, -, hi⟩ := hσ
  by_cases hr : ∃ (x : n.diagram.spinGenerators s) (y : stabilisedBase.spinGenerators s),
      K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1
  · obtain ⟨x, y, hxy⟩ := hr
    have e : (fun (x : n.diagram.spinGenerators s) (y : stabilisedBase.spinGenerators s) =>
        K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) = fun _ _ => True :=
      funext fun a => funext fun b => eq_true <| by
        obtain rfl := Subsingleton.elim a x
        obtain rfl := Subsingleton.elim b y
        exact hxy
    rw [e] at hi
    exact .inr hi
  · have hz : levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
        (y : stabilisedBase.spinGenerators s) => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1)
        f.levels = 0 :=
      levelMap_eq_zero _ fun a b k => if_neg fun hk => hr ⟨a, b, hk.2⟩
    exact .inl (eq_zero_of_inducesOnHomology ((congrArg (InducesOnHomology · σ) hz).mp hi))

/-- **All stabilisation edges from one vertex to that of genus one have at most one bijective map**,
for every flavour: the map from a diagram with one generator of the structure is the one that
appends the crossing. -/
theorem eq_of_isStabilisationEdgeMap_stabilisedBase {f : Flavour} {s : baseSphere.SpinClass}
    {n : FloerVertex baseSphere f s} [Subsingleton (n.diagram.spinGenerators s)]
    {K K' : StabilisationDatum n.diagram n.path} {ε ε' : ℝ} {J J' : stabilisedBase.StructurePath}
    {m m' : n.floerGroup →ₗ[(ZMod 2)[X]] (StabilisedVertexValues.vertex f s).floerGroup}
    (hm : IsStabilisationEdgeMap n (StabilisedVertexValues.vertex f s) K ε J m)
    (hm' : IsStabilisationEdgeMap n (StabilisedVertexValues.vertex f s) K' ε' J' m')
    (hb : Function.Bijective m) (hb' : Function.Bijective m') : m = m' := by
  -- a bijective zero map has no other map beside it
  have hzero : ∀ g g' : n.floerGroup →ₗ[(ZMod 2)[X]]
      (StabilisedVertexValues.vertex f s).floerGroup,
      Function.Bijective g → g = 0 → g' = g := fun g g' hg h0 => by
    subst h0
    refine LinearMap.ext fun v => ?_
    obtain rfl : v = 0 := hg.1 rfl
    exact (map_zero g').trans (map_zero _).symm
  have main : ∀ {K ε J} (g : n.floerGroup →ₗ[(ZMod 2)[X]]
      (StabilisedVertexValues.vertex f s).floerGroup),
      IsStabilisationEdgeMap n (StabilisedVertexValues.vertex f s) K ε J g →
      g = 0 ∨ InducesOnHomology (levelMap (pointCoefficient fun (_ : n.diagram.spinGenerators s)
        (_ : stabilisedBase.spinGenerators s) => True) f.levels) g := by
    rintro K ε J g ⟨σ, c, hσ, ⟨_, L, -, -, hi⟩, rfl⟩
    have hi0 : InducesOnHomology (continuationChainMap stabilisedBase f s L) c := hi
    rcases continuationChainMap_stabilisedBase f s L with h | h <;> rw [h] at hi0
    · have hc := eq_zero_of_inducesOnHomology hi0
      exact .inl (LinearMap.ext fun v => LinearMap.congr_fun hc (σ v))
    · rcases eq_zero_or_matching hσ with h0 | h0
      · exact .inl (LinearMap.ext fun v =>
          (congrArg c (LinearMap.congr_fun h0 v)).trans (map_zero c))
      · exact .inr (hi0.comp h0)
  rcases main m hm with h | h
  · exact (hzero m m' hb h).symm
  rcases main m' hm' with h' | h'
  · exact hzero m' m hb' h'
  exact h.unique h'

end FloerTheory.NaturalitySystem

end
