import Canon.Lemmas.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Transport
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple

/-!
# The handles

The law of two-handles is stated for a triple on the surface of one pointed diagram; an orientation
preserving diffeomorphism that carries the last system to the upper circles of a second diagram
carries it to the clause of an absolute grading.  The law of one-handles is that clause read at
generators with torsion.

## Main definitions

* `FloerTheory.AbsoluteGrading.HasTwoHandleLaw δ`: triangles of triples subordinate to framed links.
* `FloerTheory.AbsoluteGrading.HasOneHandleLaw δ`: sums with `S¹ × S²`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.sub_eq_triangleDegree`: the two-handle
  clause. -/

open scoped Manifold ContDiff

open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- For a triple subordinate to a framed link on the surface of a diagram with one basepoint, a
class of triangles from `x` through the top generator to `y`, both with torsion, changes the degree
by that of the map of the link. -/
def HasTwoHandleLaw (δ : PointedDegree) : Prop :=
  ∀ (E : PointedDiagram) {c : Fin E.d → Circle → E.Surface} (hc : IsDiagramFamily E c)
    (hx : CurveFamily.Crosses E.lower c) (m : Fin E.k) (n : ℕ) (x : E.Generator)
    (y : (withCircles (isDiagramFamily_lower E) hc hx).Generator)
    (θ : SymmetricProductSpace E.Surface E.d)
    (ψ : TriangleClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (torus (range ∘ c))
      x.1 θ y.1) (r : ℚ) (F : ℤ),
    E.k = 1 → IsTorsionAt E x → IsTorsionAt (withCircles (isDiagramFamily_lower E) hc hx) y →
    IsTwoHandleTriple E.lower E.upper c (E.w m) n →
    IsTopIntersectionPoint (range ∘ E.upper) (range ∘ c) (E.w m) θ →
    HasShiftedIndex (E.w m) ψ F → HasTriangleShift (E.w m) n ψ r →
    δ (withCircles (isDiagramFamily_lower E) hc hx) y - δ E x = triangleDegree r F

/-- In a sum with `S¹ × S²` a generator with torsion gives two with torsion whose degrees are
higher and lower by one half. -/
def HasOneHandleLaw (δ : PointedDegree) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (D : AnalyticDiagram o) (D' : AnalyticDiagram o') (hd : 0 < D.genus + 1 - 1)
    (hd' : 0 < D'.genus + 1 - 1) (f : OpenPartialHomeomorph D.Surface D'.Surface)
    (a b : Fin (D'.genus + 1 - 1)) (x : D.Generator) (x₁ x₂ : D'.Generator)
    (θ₁ θ₂ : D'.Surface),
    IsOneHandleSum D D' f a b → IsTorsionAt (pointed D hd) x →
    IsTorsionAt (pointed D' hd') x₁ → IsTorsionAt (pointed D' hd') x₂ →
    θ₁ ≠ θ₂ → {θ₁, θ₂} = range (D'.lower a) ∩ range (D'.upper b) →
    SymmetricProductSpace.points x₁.1 = θ₁ ::ₘ (SymmetricProductSpace.points x.1).map f →
    SymmetricProductSpace.points x₂.1 = θ₂ ::ₘ (SymmetricProductSpace.points x.1).map f →
    {δ (pointed D' hd') x₁, δ (pointed D' hd') x₂} = oneHandleDegrees (δ (pointed D hd) x)

/-- A tuple whose image lies on the torus of the image circles lies on the torus of the circles. -/
theorem mk_mem_torus_of_carried {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] {d d' : ℕ}
    (h : d = d') {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'} {c : Fin d → Circle → S}
    {c' : Fin d' → Circle → S'}
    (hc : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hc' : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (hr : range (fun i => range (e ∘ c i)) = range (range ∘ c')) {p : Fin d → S}
    (hp : SymmetricProductSpace.mk (fun i => e (p (Fin.cast h.symm i))) ∈ torus (range ∘ c')) :
    SymmetricProductSpace.mk p ∈ torus (range ∘ c) := by
  subst h
  obtain ⟨π, hπ⟩ := Transport.exists_perm_of_range_eq
    (show Injective (⇑e) from e.injective) hc hc' hr
  obtain ⟨q, hq, hqp⟩ := hp
  refine ⟨fun k => e.symm (q (π.symm k)), fun k => ?_, ?_⟩
  · obtain ⟨z, hz, hze⟩ := hπ (π.symm k) ▸ hq (π.symm k)
    rw [π.apply_symm_apply] at hz
    show e.symm (q (π.symm k)) ∈ (range ∘ c) k
    rwa [← hze, e.symm_apply_apply]
  · have hperm : SymmetricProductSpace.mk (fun k => e.symm (q k)) =
        SymmetricProductSpace.mk fun k => e.symm (q (π.symm k)) :=
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π.symm, rfl⟩
    refine hperm.symm.trans ?_
    have hm := congrArg (SymFamily.symmetricMap e.symm) hqp
    rw [SymFamily.symmetricMap_mk, SymFamily.symmetricMap_mk] at hm
    simpa using hm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}

/-- **The degree of the maps of two-handles** between diagrams with the same lower half. -/
theorem sub_eq_triangleDegree {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (htwo : HasTwoHandleLaw δ) (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (h : D.genus + 1 - 1 = D'.genus + 1 - 1)
    (c : Fin (D.genus + 1 - 1) → Circle → D.Surface) (n : ℕ) (x : D.Generator) (y : D'.Generator)
    (θ : D.SymProduct) (p : Fin (D.genus + 1 - 1) → D.Surface)
    (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (torus (range ∘ c))
      x.1 θ (SymmetricProductSpace.mk p)) (r : ℚ) (F : ℤ)
    (hxt : IsTorsionAt (pointed D hd) x) (hyt : IsTorsionAt (pointed D' hd') y)
    (hlow : HasSameLowerHalf D D' e) (hc : ∀ i u, c i u = e.symm (D'.upper (Fin.cast h i) u))
    (hp : SymmetricProductSpace.mk (fun i => e (p (Fin.cast h.symm i))) = y.1)
    (htri : IsTwoHandleTriple D.lower D.upper c D.basepoint n)
    (hθ : IsTopIntersectionPoint (range ∘ D.upper) (range ∘ c) D.basepoint θ)
    (hF : HasShiftedIndex D.basepoint ψ F) (hr : HasTriangleShift D.basepoint n ψ r) :
    δ (pointed D' hd') y - δ (pointed D hd) x = triangleDegree r F := by
  obtain ⟨hdet, hlo, hbase⟩ := hlow
  obtain ⟨-, -, -, ⟨hcs, hcd, hcc, hcz⟩, -, hac, -, -⟩ := htri.1
  have hfam : IsDiagramFamily (pointed D hd) c :=
    { isSmoothEmbedding := hcs
      disjoint := hcd
      w_notMem := fun _ => hcz
      component := fun q hq => ⟨(0 : Fin 1),
        hcc.subset_connectedComponentIn hq subset_rfl hcz, fun k _ => Fin.fin_one_eq_zero k⟩ }
  have hcross : CurveFamily.Crosses (pointed D hd).lower c := fun i j s t hst h0 =>
    hac i j s t hst (by
      rw [crossingSign, show ((starRingEnd ℂ) (velocity (D.lower i) s) * velocity (c j) t).im = 0
        from h0, sign_zero]
      rfl)
  have hup : range (fun i => range (e ∘ c i)) = range (range ∘ D'.upper) := by
    rw [show (fun i => range (e ∘ c i)) = (range ∘ D'.upper) ∘ Fin.cast h from funext fun i =>
      congrArg range (funext fun u => by simp [hc])]
    exact (finCongr h).surjective.range_comp _
  let y₂ : (withCircles (isDiagramFamily_lower (pointed D hd)) hfam hcross).Generator :=
    ⟨SymmetricProductSpace.mk p,
      mk_mem_torus_of_carried h (pointed D hd).lower_disjoint (pointed D' hd').lower_disjoint hlo
        (hp ▸ y.2.1),
      mk_mem_torus_of_carried h hcd (pointed D' hd').upper_disjoint hup (hp ▸ y.2.2)⟩
  have he : (withCircles (isDiagramFamily_lower (pointed D hd)) hfam hcross).IsPointedDiffeomorphism
      (pointed D' hd') e :=
    ⟨fun q _ => hdet q, hlo, hup, by
      show e '' range (fun _ : Fin 1 => D.basepoint) = range fun _ : Fin 1 => D'.basepoint
      rw [range_const, range_const, image_singleton, hbase]⟩
  have ht₂ := isTorsionAt_of_isPointedDiffeomorphism he h.symm (x := y₂) rfl hp.symm hyt
  rw [hδ.diffeomorphism _ (pointed D' hd') e rfl he h.symm y₂ y p rfl hp.symm ht₂]
  exact htwo (pointed D hd) hfam hcross (0 : Fin 1) n x y₂ θ ψ r F rfl hxt ht₂ htri hθ hF hr

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
