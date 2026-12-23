/-
Closed one-cochains of a common Heegaard surface which extend over the exterior of a framed link.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.Handle
import Canon.Lemmas.FloerTheory.CobordismDegree.Proofs.ExteriorClass
import Canon.Lemmas.FloerTheory.CobordismDegree.TripleForm
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.CupSquare
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusCurves

/-!
# The exterior of a framed link and a common Heegaard surface

Two diagrams of the ends of a cobordism of two-handles have a common Heegaard surface in the
exterior of the link, which lies in both ends.  The closed one-cochains of the surface that vanish
on the lower circles and on the upper circles that are no meridians extend over the exterior.

## Main results

* `FloerTheory.CobordismDegree.IsExteriorCocycle.exists_eq_of_commonSurface`: extension.
* `FloerTheory.CobordismDegree.isExteriorCocycle_of_eq`: restriction.
* `FloerTheory.CobordismDegree.IsLinkBordism.isExteriorCocycle_iff`: both, for the trace of a link.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FundamentalGroup HeegaardFloer Manifold3 Metric Set Topology SingularCochain
open FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerTheory.CobordismDegree

variable {M N W : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} {out : M → W} {top : N → W} {T : Set M}
  {third : Fin (D.genus + 1 - 1) → Circle → D.Surface} {K : Type} [Field K] {n : ℕ}

/-- **Closed one-cochains of the common surface extend over the exterior**, if they vanish on the
lower circles and on the upper circles that are no meridians. -/
theorem IsExteriorCocycle.exists_eq_of_commonSurface (hg : D.genus = D'.genus)
    (e : D.Surface ≃ₜ D'.Surface) (he : ∀ p, top (D'.inclusion (e p)) = out (D.inclusion p))
    (hlow : top '' D'.lowerBody = out '' D.lowerBody)
    (hthird : ∀ k, ∃ l, range (e ∘ third k) = range (D'.upper l))
    (hout : Function.Injective out) (htop : Function.Injective top) (f : C(↥Tᶜ, N))
    (hf : ∀ x, top (f x) = out x) (hT : Disjoint (closure T) D.lowerBody)
    (i : C(D.Surface, ↥Tᶜ)) (hi : ∀ p, (i p : M) = D.inclusion p)
    (ht : IsTwoHandleTriple D.lower D.upper third D.basepoint n) {φ : oneCocycles D.Surface K}
    (hφ : IsExteriorCocycle ht.1 φ) :
    ∃ Φ ∈ oneCocycles ↥Tᶜ K, singularCochainMap ℤ K 1 i Φ = φ.1 := by
  have hP := D.isDiagram.isPointed
  have hP' := D'.isDiagram.isPointed
  have hC := D.isDiagram.complexStructure
  have hC' := D'.isDiagram.complexStructure
  obtain ⟨e', he'⟩ := (hg ▸ hP'.isHeegaardSplitting :
    IsHeegaardSplitting D.genus D'.lowerBody D'.upperBody).exists_homeomorph_snd
  -- the exterior in the second upper body
  have hfι : ∀ (p : D.Surface) (hp : D.inclusion p ∈ Tᶜ), f ⟨D.inclusion p, hp⟩ =
      D'.inclusion (e p) := fun p hp => htop ((hf _).trans (he p).symm)
  have hbody : ∀ x : ↥(D.upperBody \ T), f ⟨x, x.2.2⟩ ∈ D'.upperBody := fun x => by
    by_contra hx
    have hx' : f ⟨x, x.2.2⟩ ∈ D'.lowerBody :=
      (hP'.isHeegaardSplitting.union_eq_univ.symm ▸ mem_univ _ :
        f ⟨x, x.2.2⟩ ∈ D'.lowerBody ∪ D'.upperBody).resolve_right hx
    obtain ⟨y, hy, hyx⟩ := (hlow.subset ⟨_, hx', hf _⟩ : out x ∈ out '' D.lowerBody)
    obtain ⟨p, hp⟩ := hC.range_eq.symm.subset ⟨hout hyx ▸ hy, x.2.1⟩
    refine hx ?_
    rw [show (⟨x, x.2.2⟩ : ↥Tᶜ) = ⟨D.inclusion p, hp ▸ x.2.2⟩ from Subtype.ext hp.symm, hfι]
    exact (hC'.range_eq.subset (mem_range_self _)).2
  let ι : C(D.Surface, M) := ⟨D.inclusion, hC.isEmbedding.continuous⟩
  let ι' : C(D.Surface, N) := ⟨D'.inclusion ∘ e, hC'.isEmbedding.continuous.comp e.continuous⟩
  let j : C(↥(D.upperBody \ T), ↥D'.upperBody) := ⟨fun x => ⟨f ⟨x, x.2.2⟩, hbody x⟩, by fun_prop⟩
  have hι' : IsEmbedding ι' := hC'.isEmbedding.comp e.isEmbedding
  have hιT : ∀ p, ι p ∈ Tᶜ := fun p => (hi p).subst (motive := (· ∈ Tᶜ)) (i p).2
  rw [show i = ⟨fun p => ⟨ι p, hιT p⟩, by fun_prop⟩ from
    ContinuousMap.ext fun p => Subtype.ext (hi p)]
  refine exists_cocycle_of_isTwoHandleTriple (ι := ι) (ι' := ι') hP.isHeegaardSplitting hT
    hC.isEmbedding hC.range_eq hιT hι' e' (fun x => ?_) j (fun p hp => hfι p hp.2) ht (fun k => ?_)
    (fun k => ?_) (fun k => ?_) φ.2 hφ.left hφ.right
  · rw [show range ι' = range D'.inclusion from e.surjective.range_comp _, hC'.range_eq,
      mem_inter_iff, and_iff_left x.2, he']
  · obtain ⟨F, h1, h2, -, h3⟩ := hP.lower_bounds k
    exact ⟨F, h1.continuous, h2, h3⟩
  · obtain ⟨F, h1, h2, -, h3⟩ := hP.upper_bounds k
    exact ⟨F, h1.continuous, h2, h3⟩
  · obtain ⟨l, hl⟩ := hthird k
    obtain ⟨F, h1, h2, -, h3⟩ := hP'.upper_bounds l
    obtain ⟨F', h1', h2', -, h3'⟩ := exists_disc_of_range_eq (hP'.upper_isEmbedding l)
      (hι'.comp (ht.1.2.2.2.1.1 k).isEmbedding) (by
        rw [range_comp D'.inclusion, ← hl, ← range_comp]
        rfl) h1 h3
    exact ⟨F', h1'.continuous, h2'.le.trans h2, h3'⟩

/-- A closed one-cochain is zero on a closed curve that bounds a disc. -/
theorem map_circleLoop_eq_zero_of_disc {X A : Type} [TopologicalSpace X] [AddCommGroup A]
    {φ : singularCochain X A 1} (hφ : φ ∈ oneCocycles X A) {γ : C(Circle, X)}
    (F : C(closedBall (0 : ℂ) 1, X))
    (hF : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u) :
    φ (SingularSimplex.ofPath (circleLoop γ)) = 0 := by
  have h := (circleLoop_homotopic_refl_iff γ).2
    (LowDimensionalTopology.Tower.nullhomotopic_of_disc F fun z => hF _ z rfl)
  rw [map_ofPath_eq_of_homotopic hφ h, map_ofPath_refl hφ]

/-- **Closed one-cochains of the exterior restrict to the surface** as cochains that vanish on the
lower circles and on the upper circles that are no meridians, as these bound discs off the link. -/
theorem isExteriorCocycle_of_eq (hT : Disjoint T D.lowerBody) (i : C(D.Surface, ↥Tᶜ))
    (hi : ∀ p, (i p : M) = D.inclusion p)
    (ht : IsPointedTriple D.lower D.upper third D.basepoint) {r : ℕ}
    {m k : Fin r → Fin (D.genus + 1 - 1)}
    (hm : ∀ a, (range (D.upper (m a)) ∩ range (third (k a))).ncard = 1)
    (hE : ∀ j ∉ range m, ∃ E : C(closedBall (0 : ℂ) 1, M),
      (∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → E w = D.inclusion (D.upper j u)) ∧
        ∀ w, E w ∉ T) {φ : oneCocycles D.Surface K} {Φ : singularCochain ↥Tᶜ K 1}
    (hΦ : Φ ∈ oneCocycles ↥Tᶜ K) (hφ : singularCochainMap ℤ K 1 i Φ = φ.1) :
    IsExteriorCocycle ht φ := by
  have key : ∀ γ : C(Circle, D.Surface), (∃ E : C(closedBall (0 : ℂ) 1, M),
      (∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → E w = D.inclusion (γ u)) ∧
        ∀ w, E w ∉ T) → period φ γ = 0 := fun γ ⟨E, h1, h2⟩ => by
    rw [period, ← hφ]
    exact map_circleLoop_eq_zero_of_disc hΦ (γ := i.comp γ) ⟨fun w => ⟨E w, h2 w⟩, by fun_prop⟩
      fun w u hw => Subtype.ext ((h1 w u hw).trans (hi _).symm)
  refine ⟨fun j => key _ ?_, fun j hj => key _ (hE j ?_)⟩
  · obtain ⟨F, h1, h2, -, h3⟩ := D.isDiagram.isPointed.lower_bounds j
    exact ⟨⟨F, h1.continuous⟩, h3, fun w hw => disjoint_left.1 hT hw (h2 ⟨w, rfl⟩)⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨p, hp⟩ := ncard_eq_one.1 (hm a)
    have h1 := algebraicIntersection_mul_self_of_meet_once (ht.2.2.1.isCurveFamily.injective _)
      (ht.2.2.2.1.isCurveFamily.injective _) hp (ht.2.2.2.2.2.2.1 _ _)
    rw [hj, mul_zero] at h1
    exact zero_ne_one h1

/-- **The closed one-cochains of the exterior of a framed link** restrict to a common Heegaard
surface of the ends of the trace of the link as the cochains that vanish on the lower circles and on
the upper circles that are no meridians. -/
theorem IsLinkBordism.isExteriorCocycle_iff {M N : BordismB.ClosedOrientedManifold 3}
    {W : BordismB M N} {r : ℕ} {S : Fin r → Manifold.FramedSphere.Embedding M.orientation 1 2}
    {c : M.carrier × unitInterval → W.carrier}
    {h : Fin r → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → W.carrier}
    (hS : IsLinkBordism S W c h) {D : AnalyticDiagram M.orientation}
    {D' : AnalyticDiagram N.orientation} (hg : D.genus + 1 - 1 = D'.genus + 1 - 1)
    (hU : ∀ a, range (S a).toFun ⊆ D.upperBody \ D.lowerBody) (e : D.Surface ≃ₜ D'.Surface)
    (he : ∀ p, W.outEnd (D'.inclusion (e p)) = c (D.inclusion p, 1))
    (hlow : W.outEnd '' D'.lowerBody = (fun x => c (x, 1)) '' D.lowerBody)
    {third : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hthird : ∀ k, ∃ l, range (e ∘ third k) = range (D'.upper l))
    (ht : IsTwoHandleTriple D.lower D.upper third D.basepoint n)
    {m k : Fin r → Fin (D.genus + 1 - 1)}
    (hm : ∀ a, (range (D.upper (m a)) ∩ range (third (k a))).ncard = 1)
    (hE : ∀ j ∉ range m, ∃ E : C(closedBall (0 : ℂ) 1, M.carrier),
      (∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → E w = D.inclusion (D.upper j u)) ∧
        ∀ w a, E w ∉ range (S a).toFun)
    (i : C(D.Surface, ↥(linkExterior S))) (hi : ∀ p, (i p : M.carrier) = D.inclusion p)
    {φ : oneCocycles D.Surface K} :
    IsExteriorCocycle ht.1 φ ↔
      ∃ Φ ∈ oneCocycles ↥(linkExterior S) K, singularCochainMap ℤ K 1 i Φ = φ.1 := by
  set T : Set M.carrier := ⋃ a, (S a).toFun '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ < 1}
  have hT : T ⊆ ⋃ a, range (S a).toFun := iUnion_mono fun a => image_subset_range _ _
  have hcl : Disjoint (closure T) D.lowerBody := by
    refine disjoint_left.2 fun x hx hxl => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 (closure_minimal hT (isClosed_iUnion_of_finite fun a =>
      (isCompact_range (NegativeDefinite.TraceSquare.continuous_framedCircle (S a))).isClosed) hx)
    exact (hU a ha).2 hxl
  obtain ⟨f, hf⟩ := hS.exists_exteriorMap
  refine ⟨fun hφ => hφ.exists_eq_of_commonSurface (T := T) (by omega) e he hlow hthird
    (fun x y hxy => congrArg Prod.fst (hS.1.injective hxy))
    W.isClosedEmbedding_outCollar_zero.injective f hf hcl i hi ht, fun ⟨Φ, hΦ, h1⟩ => ?_⟩
  refine isExteriorCocycle_of_eq (T := T) (hcl.mono_left subset_closure) i hi ht.1 hm
    (fun j hj => ?_) hΦ h1
  obtain ⟨E, h2, h3⟩ := hE j hj
  exact ⟨E, h2, fun w hw => (mem_iUnion.1 (hT hw)).elim (h3 w)⟩

end FloerTheory.CobordismDegree
