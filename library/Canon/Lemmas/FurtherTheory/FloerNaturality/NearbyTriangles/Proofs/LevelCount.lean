/-
The numbers of rigid triangles of each multiplicity, on nearby surfaces and on the fixed one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.CarriedIndex
import Canon.FloerAnalysis.Naturality.TriangleStep

/-!
# Triangles of each multiplicity on nearby surfaces

On a diagram with one basepoint, a family over the triangle that is nearly symmetric through `Φ a`
has as many rigid triangles of each multiplicity at a point off the circles as the family on `T a`
to which `Φ a` carries it.

## Main results

* `triangleLevelCount_comp`: the two numbers agree.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric FloerAnalysis HeegaardFloer SymmetricProductSpace
open HeegaardFloer.ModuliTransport

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {r : ℝ} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hWV : W ⊆ Δ.nearDiagonal)

include hF hWV in
/-- The inverse diffeomorphism carries the torus of the image family back. -/
theorem mapsTo_torus_symm (ha : a ∈ U) (i : Fin N) :
    MapsTo (Φ a).symm (torus (range ∘ (diagramAt hF ha).curve i)) (torus (range ∘ D.curve i)) := by
  rintro _ ⟨p, hp, rfl⟩
  choose s hs using hp
  have hmem : SymmetricProductSpace.mk (fun k => D.curve i k (s k)) ∈ torus (range ∘ D.curve i) :=
    ⟨_, fun k => mem_range_self _, rfl⟩
  have hpW := fun hW => disjoint_left.1 (Δ.disjoint_closure i) (subset_closure (hWV hW)) hmem
  have e := hF.apply_of_notMem a ha _ hpW
  rw [show p = fun k => h a (D.curve i k (s k)) from funext fun k => (hs k).symm, ← e,
    (Φ a).symm_apply_apply]
  exact hmem

variable (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r) {x y v : SymmetricProductSpace D.Surface D.d}
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include hF hWV in
/-- The triangles on `T a` come from those on the fixed surface. -/
theorem exists_comp_eq (ha : a ∈ U)
    {ψ' : TriangleClass (torus (range ∘ (diagramAt hF ha).curve i))
      (torus (range ∘ (diagramAt hF ha).curve j)) (torus (range ∘ (diagramAt hF ha).curve l))
      (Φ a x) (Φ a y) (Φ a v)} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (T a) D.d)}
    (hw : w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (pullbackFamily (Φ a).symm K) ψ') :
    ∃ (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v), ∃ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ,
      ((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u = w := by
  obtain ⟨⟨hx, hy, hv, hα, hβ, hγ⟩, -, hsm, heq⟩ := hw
  have hback : ∀ {q q'}, q = Φ a q' → (Φ a).symm q = q' := fun e => by
    rw [e, (Φ a).symm_apply_apply]
  refine ⟨_, ((Φ a).symm.toHomeomorph : C(SymmetricProductSpace (T a) D.d,
      SymmetricProductSpace D.Surface D.d)).comp w,
    ⟨⟨fun z hz => hback (hx z hz), fun z hz => hback (hy z hz), fun z hz => hback (hv z hz),
      fun z h₁ h₂ => mapsTo_torus_symm hF hWV ha i (hα z h₁ h₂),
      fun z h₁ h₂ h₃ => mapsTo_torus_symm hF hWV ha j (hβ z h₁ h₂ h₃),
      fun z h₁ h₂ h₃ => mapsTo_torus_symm hF hWV ha l (hγ z h₁ h₂ h₃)⟩, rfl, equation_comp
        (fun z => mfderiv_pullbackFamily (φ := (Φ a).symm) K z) hsm heq⟩,
    ContinuousMap.ext fun z => (Φ a).apply_symm_apply (w z)⟩

include hWV in
/-- **The numbers of rigid triangles agree** on `T a` and on the fixed surface, in each
multiplicity. -/
theorem triangleLevelCount_comp (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {q : D.Surface} (hq : q ∉ ⋃ c, familySet D.curve c) (n : ℤ) :
    triangleLevelCount (range ∘ (diagramAt hF (hr ha)).curve i)
        (range ∘ (diagramAt hF (hr ha)).curve j) (range ∘ (diagramAt hF (hr ha)).curve l) (h a q)
        (pullbackFamily (Φ a).symm K) (Φ a x) (Φ a y) (Φ a v) n =
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q
        K x y v n := by
  have hinj : Injective fun u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) =>
      ((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u := fun u u' e =>
    ContinuousMap.ext fun z => (Φ a).injective (DFunLike.congr_fun e z)
  refine congrArg (fun m : ℕ => (m : ZMod 2)) ((congrArg ncard ?_).trans
    (ncard_image_of_injective _ hinj))
  -- the classes of a triangle and of its image have the same index and multiplicities
  have key : ∀ {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v} {ψ' : TriangleClass
        (torus (range ∘ (diagramAt hF (hr ha)).curve i))
        (torus (range ∘ (diagramAt hF (hr ha)).curve j))
        (torus (range ∘ (diagramAt hF (hr ha)).curve l)) (Φ a x) (Φ a y) (Φ a v)}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ →
      ((Φ a).toHomeomorph : C(_, SymmetricProductSpace (T a) D.d)).comp u ∈
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (pullbackFamily (Φ a).symm K) ψ' →
      (∀ μ, IsTriangleIndex (range ∘ (diagramAt hF (hr ha)).curve i)
        (range ∘ (diagramAt hF (hr ha)).curve j) (range ∘ (diagramAt hF (hr ha)).curve l) ψ' μ ↔
          IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ) ∧
        ∀ m, IsTriangleMultiplicity (h a q) ψ' m ↔ IsTriangleMultiplicity q ψ m := by
    intro ψ ψ' u hu hu'
    obtain ⟨_, ⟨_, rfl, -⟩, hm⟩ := exists_class_comp hF hWV hr ha hu
    obtain ⟨hW, rfl, -⟩ := hu
    obtain ⟨hW', rfl, -⟩ := hu'
    exact ⟨isTriangleIndex_comp_iff hF hWV hr ha hk hij hjl hil hW hW',
      hm q hq⟩
  refine Subset.antisymm ?_ ?_
  · rintro w ⟨ψ', hμ, hm, hw⟩
    obtain ⟨ψ, u, hu, rfl⟩ := exists_comp_eq hF hWV (hr ha) hw
    have h := key hu hw
    exact ⟨u, ⟨ψ, fun μ => (h.1 μ).symm.trans (hμ μ), fun m => (h.2 m).symm.trans (hm m), hu⟩, rfl⟩
  · rintro _ ⟨u, ⟨ψ, hμ, hm, hu⟩, rfl⟩
    obtain ⟨ψ', hu'⟩ := comp_mem_triangleModuli hF (hr ha) hWV hu
    have h := key hu hu'
    exact ⟨ψ', fun μ => (h.1 μ).trans (hμ μ), fun m => (h.2 m).trans (hm m), hu'⟩

end FurtherTheory.FloerNaturality
