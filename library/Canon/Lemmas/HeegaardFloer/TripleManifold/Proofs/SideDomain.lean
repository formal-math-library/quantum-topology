/-
Triply periodic domains as two-cycles over a side of the triangle of a Heegaard triple.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.Domain

/-!
# Triply periodic domains over the first side

Over the first side of its triangle the four-manifold of a Heegaard triple is the product of the
side and the first handlebody; the other two handlebodies lie over the ends of the side.  A triply
periodic domain has a two-cycle in the union of the three.

## Main results

* `FloerAnalysis.TripleManifold.exists_isClosedDomain_side`: the two-cycle.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] {h : Space ι ≃ₜ X}

/-- A closed domain stays one for larger sets. -/
theorem _root_.FloerAnalysis.IsCobordismMap.IsClosedDomain.mono
    [ChartedSpace (EuclideanHalfSpace 4) X] {F A B C F' A' B' C' : Set X}
    {a b c : Fin d → Circle → X} {ja jb jc : Fin d → ℤ} {ζ : singularChain X 2}
    (hζ : IsCobordismMap.IsClosedDomain F A B C a b c ja jb jc ζ) (hF : F ⊆ F') (hA : A ⊆ A')
    (hB : B ⊆ B') (hC : C ⊆ C') : IsCobordismMap.IsClosedDomain F' A' B' C' a b c ja jb jc ζ := by
  obtain ⟨p, hp, u, hu, v, hv, w, hw, hζ⟩ := hζ
  exact ⟨p, singularChainsIn_mono hF 2 hp, u, singularChainsIn_mono hA 2 hu,
    v, singularChainsIn_mono hB 2 hv, w, singularChainsIn_mono hC 2 hw, hζ⟩

/-- **The two-cycle of a triply periodic domain over the first side of the triangle.**  The circles
of the first two systems bound in the handlebodies over the last vertex, and those of the third one
in the handlebody over the second vertex. -/
theorem exists_isClosedDomain_side [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace ℂ S]
    [RiemannSurface S] {a b c : Fin d → Circle → S} {z : S} (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    ∃ ζ, IsCobordismMap.IsClosedDomain (range fun q : side 0 × S => base h (⟨q.1, q.1.2.1⟩, q.2))
      (⋃ t : side 0, range (slice h t)) (range (slice h (vertexSide (i := 1) (j := 2) (by decide))))
      (range (slice h (vertexSide (i := 2) (j := 1) (by decide))))
      (fun i => level h ⟨vertex 2, vertex_mem 2⟩ ∘ a i)
      (fun i => level h ⟨vertex 2, vertex_mem 2⟩ ∘ b i)
      (fun i => level h ⟨vertex 1, vertex_mem 1⟩ ∘ c i) ja jb jc ζ ∧
        IsDomainCycle h a b c ja jb jc ζ := by
  obtain ⟨p, hp⟩ := exists_boundary_eq_of_hasPeriodicBoundary hT hP
  obtain ⟨u, hu, hud⟩ := exists_chain_slice (h := h) (vertexSide (i := 0) (j := 2) (by decide))
    (g := fun k => circleMap (hT.2.1.1 k)) (hι 0) ja
  obtain ⟨v, hv, hvd⟩ := exists_chain_slice (h := h) (vertexSide (i := 1) (j := 2) (by decide))
    (g := fun k => circleMap (hT.2.2.1.1 k)) (hι 1) jb
  obtain ⟨w, hw, hwd⟩ := exists_chain_slice (h := h) (vertexSide (i := 2) (j := 1) (by decide))
    (g := fun k => circleMap (hT.2.2.2.1.1 k)) (hι 2) jc
  let γ : C(I, side 0) := (toVertexSide (i := 0) (j := 1) (by decide)).comp
    ⟨fun s => (s, vertexSide (i := 0) (j := 2) (by decide)), by fun_prop⟩
  let γ' : C(I, triangle) := ⟨fun s => ⟨γ s, (γ s).2.1⟩, by fun_prop⟩
  have h0 : γ' 0 = ⟨vertex 2, vertex_mem 2⟩ :=
    Subtype.ext (congrArg (fun t : side 0 => (t : ℂ)) (toVertexSide_zero (by decide) _))
  have h1 : γ' 1 = ⟨vertex 1, vertex_mem 1⟩ := Subtype.ext (toVertex_one 1 _)
  obtain ⟨q, hq, hqd⟩ := exists_chain_cylinder (h := h) γ'
    (fun k => circleMap (hT.2.2.2.1.1 k)) jc
  rw [h0, h1] at hqd
  have hs : ∀ (g : Fin d → C(Circle, S)) (t : triangle) (j : Fin d → ℤ),
      IsCobordismMap.IsCurveSum (fun k => level h t ∘ g k) j
        (∑ k, j k • loopChain ((level h t).comp (g k))) := fun g t j =>
    IsCobordismMap.isCurveSum_sum (fun k => (level h t).comp (g k)) j
  have hslice : ∀ {i : Fin 3} (t : side i), range (slice h t) ⊆ part h {i} := by
    rintro i t _ ⟨x, rfl⟩
    exact Or.inr (mem_iUnion₂.2 ⟨i, rfl, _, rfl⟩)
  refine Exists.imp (fun ζ hζ => ⟨hζ, _, _, _, IsCobordismMap.IsClosedDomain.mono hζ
    (by rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩) (iUnion_subset hslice) (hslice _) (hslice _)⟩)
    ⟨_, _, Submodule.add_mem _
      (singularChainPush_mem_singularChainsIn_of_forall 2 (level h ⟨vertex 2, vertex_mem 2⟩)
        (fun x => mem_range.2 ⟨(vertexSide (i := 0) (j := 2) (by decide), x), rfl⟩) p)
      (singularChainsIn_mono (by rintro _ ⟨x, rfl⟩; exact ⟨(γ x.1, x.2), rfl⟩) 2 hq),
      u, singularChainsIn_mono (subset_iUnion (fun t : side 0 => range (slice h t)) _) 2 hu,
      v, hv, w, hw, hud ▸ hs (fun k => circleMap (hT.2.1.1 k)) _ ja,
      hvd ▸ hs (fun k => circleMap (hT.2.2.1.1 k)) _ jb,
      hwd ▸ hs (fun k => circleMap (hT.2.2.2.1.1 k)) _ jc, ?_, rfl⟩
  rw [map_add, map_add, map_add, singularChainBoundary_singularChainPush, hp, hqd, hud, hvd, hwd,
    map_add, map_add, IsCobordismMap.singularChainPush_sum_loopChain,
    IsCobordismMap.singularChainPush_sum_loopChain, IsCobordismMap.singularChainPush_sum_loopChain]
  simp only [vertexSide]
  abel

end FloerAnalysis.TripleManifold

end
