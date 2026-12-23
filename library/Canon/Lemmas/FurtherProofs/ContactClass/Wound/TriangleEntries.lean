/-
Lemmas only: the entries of the triangle map of the wound family.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.TriangleLevels

/-!
# Entries of the triangle map of the wound family

An entry of the triangle map of the lower circles, the wound family and the cores at the
distinguished point comes from a class of triangles with a non-negative domain that vanishes at the
basepoint.  So no entry starts at a generator on the returning longitude.

## Main results

* `FloerAnalysis.Surgery.exists_isTriangleDomain_of_triangleMap`: an entry that is not zero.
* `FloerAnalysis.Surgery.WindingFrame.triangleMap_returnTuple`: the returning longitude.
-/

open scoped Manifold ContDiff Topology Real TensorProduct
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- **An entry of a triangle map that is not zero** comes from a class with a non-negative domain
that vanishes at the basepoints. -/
theorem exists_isTriangleDomain_of_triangleMap {N : ℕ} {M : MultiDiagram N}
    (Δ : MultiAnalyticData M) {i j l : Fin N} (hil : i ≠ l)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x} {T : ℝ}
    {K : ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    (hK : IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
    (h : triangleMap (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) M.w K
      (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v ≠ 0) :
    ∃ (ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
        (torus (range ∘ M.curve l)) x.1 y.1 v.1) (g : M.Surface → ℤ),
      HS.IsTriangleDomain (M.curve i) (M.curve j) (M.curve l) x.1 y.1 v.1 g ∧
      HS.IsTriangleMultiplicities (M.curve i) (M.curve j) (M.curve l) ψ g ∧
      (∀ p ∉ circleSet (M.curve i) ∪ circleSet (M.curve j) ∪ circleSet (M.curve l), 0 ≤ g p) ∧
      ∀ m, g (M.w m) = 0 := by
  have : Finite ↥(torus (range ∘ M.curve i) ∩ torus (range ∘ M.curve l)) :=
    (M.pair i l hil).finite_generator
  rw [triangleMap_single_tmul_single_apply] at h
  obtain ⟨u, ψ, hψ, -, hu⟩ :=
    Set.nonempty_of_ncard_ne_zero fun h0 => h (by rw [h0, Nat.cast_zero])
  obtain ⟨f, hf, hfw, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hK hψ hu
  refine ⟨ψ, f, hf, fun w h1 h2 h3 => (hmult w ?_ ?_ ?_ _).2 rfl, fun p hp => hnn p ?_,
    fun m => hfw _ ⟨m, rfl⟩⟩
  · exact fun h => let ⟨k, hk⟩ := mem_iUnion.1 h; h1 k hk
  · exact fun h => let ⟨k, hk⟩ := mem_iUnion.1 h; h2 k hk
  · exact fun h => let ⟨k, hk⟩ := mem_iUnion.1 h; h3 k hk
  · exact ⟨⟨trivial, fun h => hp (Or.inl h)⟩, fun h => hp (Or.inr h)⟩

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {n j k : ℕ}
  {hw : F.bumpPoint n j ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}

/-- **No entry starts on the returning longitude.** -/
theorem triangleMap_returnTuple (hn : 3 ≤ n) (hj : j ≤ 1)
    (Δ : MultiAnalyticData (F.bumpTriple n hw))
    {P Q R : EndomorphismPath 𝓘(ℝ, Fin (F.bumpTriple n hw).d → ℂ)
      (SymmetricProductSpace (F.bumpTriple n hw).Surface (F.bumpTriple n hw).d)} {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin (F.bumpTriple n hw).d → ℂ)
      (SymmetricProductSpace (F.bumpTriple n hw).Surface (F.bumpTriple n hw).d)}
    (hK : IsTriangleFamily (range ∘ (F.bumpTriple n hw).curve 0)
      (range ∘ (F.bumpTriple n hw).curve 1) (range ∘ (F.bumpTriple n hw).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric P Q R T K) {σ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k + 1 < n)
    {x : (F.bumpTriple n hw).Generator 0 1} {θ : (F.bumpTriple n hw).Generator 1 2}
    (hx : x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n σ k j))
    (hθ : θ.1 = F.woundTheta (bumpShift n)) :
    triangleMap (range ∘ (F.bumpTriple n hw).curve 0) (range ∘ (F.bumpTriple n hw).curve 1)
      (range ∘ (F.bumpTriple n hw).curve 2) (F.bumpTriple n hw).w K
        (Finsupp.single x 1 ⊗ₜ Finsupp.single θ 1) = 0 := by
  refine Finsupp.ext fun v => ?_
  by_contra hv
  obtain ⟨-, g, hg, -, hpos, h0⟩ :=
    exists_isTriangleDomain_of_triangleMap Δ (i := 0) (j := 1) (l := 2) (by decide) hK hv
  have hE : F.IsEdgeDomain n (F.returnTuple n σ k) (fun j => Circle.exp (F.thetaAngle j)) g :=
    isEdgeDomain_of_isTriangleDomain hx hθ hg hpos
  have h1 := hE.bumpPoint_ne_zero hn hσ hk (r' := 0) fun ε hε => by
    rw [thetaAngle, if_pos rfl, Circle.exp_zero]
    exact isPassed_one hε.1 n
  have h2 : g (F.bumpPoint n j) = 0 := h0 ⟨0, one_pos⟩
  interval_cases j
  exacts [h1.1 h2, h1.2 h2]

end WindingFrame

end FloerAnalysis.Surgery

end
