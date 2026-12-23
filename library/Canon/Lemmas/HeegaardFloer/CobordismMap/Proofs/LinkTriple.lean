/-
The number of the cobordism of a framed link, read from a subordinate Heegaard triple.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.ChernValue
import Canon.Lemmas.FloerTheory.CobordismDegree.ClosedDomain
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.ChainValue
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.Signature
import Canon.Lemmas.FloerTheory.CobordismDegree.Proofs.LinkExterior
import Canon.Lemmas.FloerTheory.CobordismDegree.Proofs.LinkForm
import Canon.Lemmas.FloerTheory.CobordismDegree.Proofs.UpperPeriods
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.Number

/-!
# The number of a framed link in a Heegaard triple

Let `W` be the trace of the surgery along a framed link, and let a Heegaard triple be subordinate to
the link.  The closed one-cochains of the exterior of the link restrict to the surface of the
triple.  In their values there both the intersection form of `W` and that of the triple are minus
the sum of the products of the values on longitudes and meridians.  So the signatures of `W` and of
the triple agree, and so do the squares of the first Chern classes of a `Spin^c` structure of `W`
and of a class of triangles that belongs to it.

## Main definitions

* `FloerAnalysis.IsCobordismMap.IsLinkTriple`: a triple subordinate to a framed link.

## Main results

* `FloerAnalysis.IsCobordismMap.IsLinkTriple.isTripleSignature_iff_isSignature`: the signatures.
* `FloerAnalysis.IsCobordismMap.IsLinkTriple.hasTriangleChernSquare`: the squares.
* `FloerAnalysis.IsCobordismMap.IsLinkTriple.hasTriangleShift`: the numbers.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FundamentalGroup HeegaardFloer Manifold Set SingularCochain SingularSimplex
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open FloerTheory.NegativeDefinite.TraceSquare (Plane inEnd_mem_boundary outEnd_mem_boundary)

noncomputable section

namespace FloerAnalysis.IsCobordismMap

/-- A combination of the chains of closed curves is one of the curves. -/
theorem isCurveSum_sum {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {d : ℕ} (γ : Fin d → C(Circle, X)) (j : Fin d → ℤ) :
    IsCurveSum (fun i => γ i) j (∑ i, j i • loopChain (γ i)) :=
  ⟨fun i => circleLoop (γ i), fun _ _ => rfl, Finset.sum_congr rfl fun i _ => by
    rw [loopChain_eq_single, Finsupp.smul_single, smul_eq_mul, mul_one]⟩

/-- A combination of closed curves is one chain. -/
theorem IsCurveSum.eq {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {d : ℕ} {a : Fin d → Circle → X} {j : Fin d → ℤ} {ζ ζ' : singularChain X 1}
    (h : IsCurveSum a j ζ) (h' : IsCurveSum a j ζ') : ζ = ζ' := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨γ', hγ', rfl⟩ := h'
  rw [show γ = γ' from funext fun i => Path.ext (funext fun r => (hγ i r).trans (hγ' i r).symm)]

/-- The image of a combination of the chains of closed curves. -/
theorem singularChainPush_sum_loopChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {d : ℕ} (j : Fin d → ℤ) (γ : Fin d → C(Circle, X)) :
    singularChainPush 1 f (∑ i, j i • loopChain (γ i)) = ∑ i, j i • loopChain (f.comp (γ i)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul]
    exact congrArg _ (lmapDomain_loopChain f (γ i))

variable {M N : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}
  {D' : AnalyticDiagram N.orientation} {r : ℕ}

/-- The cobordism `W` is the trace of the surgery along the framed link `T`, with the cylinder `c`
and the handles `h`, and the diagrams `D` and `D'` of its ends are two of the three of a Heegaard
triple subordinate to the link: `e` carries the surface of one to that of the other. -/
structure IsLinkTriple (T : Fin r → FramedSphere.Embedding M.orientation 1 2) (W : BordismB M N)
    (c : M.carrier × unitInterval → W.carrier) (h : Fin r → Plane × Plane → W.carrier)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hd : D.genus + 1 - 1 = D'.genus + 1 - 1) :
    Prop where
  isLinkBordism : IsLinkBordism T W c h
  isCommonSurface : IsCommonSurface W c e
  range_subset : ∀ a, range (T a).toFun ⊆ D.upperBody \ D.lowerBody
  isSubordinate : IsSubordinate D.upperBody (fun a => (T a).toFun) D.inclusion D.lower D.upper
    (pull e hd D'.upper) D.basepoint

namespace IsLinkTriple

variable {T : Fin r → FramedSphere.Embedding M.orientation 1 2} {W : BordismB M N}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin r → Plane × Plane → W.carrier}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {hd : D.genus + 1 - 1 = D'.genus + 1 - 1}
  (H : IsLinkTriple T W c h e hd)

include H in
/-- The triple is one of surgery on the components of the link. -/
theorem isTwoHandleTriple :
    IsTwoHandleTriple D.lower D.upper (pull e hd D'.upper) D.basepoint r :=
  H.isSubordinate.1

/-- The surface of the triple in the exterior of the link. -/
def surfaceMap : C(D.Surface, ↥(linkExterior T)) :=
  ⟨fun p => ⟨D.inclusion p, fun hp => by
    obtain ⟨a, q, -, hq⟩ := mem_iUnion.1 hp
    exact (H.range_subset a ⟨q, hq⟩).2
      (D.isDiagram.complexStructure.range_eq.le (mem_range_self p)).1⟩,
    D.isDiagram.complexStructure.isEmbedding.continuous.subtype_mk _⟩

/-- A closed one-cochain of the exterior restricts to one of the surface. -/
theorem exists_restriction {K : Type} [Field K] {f : singularCochain ↥(linkExterior T) K 1}
    (hf : f ∈ oneCocycles ↥(linkExterior T) K) :
    ∃ φ : oneCocycles D.Surface K, singularCochainMap ℤ K 1 H.surfaceMap f = φ.1 :=
  ⟨⟨_, fun σ => hf ((TopCat.toSSet.map (TopCat.ofHom H.surfaceMap)).app _ σ)⟩, rfl⟩

/-- The values of a restriction on closed curves of the surface. -/
theorem period_eq {K : Type} [Field K] {f : singularCochain ↥(linkExterior T) K 1}
    {φ : oneCocycles D.Surface K} (hφ : singularCochainMap ℤ K 1 H.surfaceMap f = φ.1)
    (γ : C(Circle, D.Surface)) :
    period φ γ = f (ofPath (circleLoop (H.surfaceMap.comp γ))) := by
  rw [period, ← hφ]
  rfl

/-- A class of the trace relative to the boundary has a closed trace, which restricts to the
surface. -/
theorem exists_isTrace {K : Type} [Field K]
    (w : relativeCocycles K W.carrier K ((𝓡∂ 4).boundary W.carrier) 2) :
    ∃ f ∈ oneCocycles ↥(linkExterior T) K, H.isLinkBordism.IsTrace w.1 f ∧
      ∃ φ : oneCocycles D.Surface K, singularCochainMap ℤ K 1 H.surfaceMap f = φ.1 := by
  have hw : IsVanishingOn w.1 ((𝓡∂ 4).boundary W.carrier) :=
    mem_relativeCochains_iff_forall.1 w.2.1
  obtain ⟨f, hf⟩ := H.isLinkBordism.exists_isTrace w.2.2
    (hw.mono (range_subset_iff.2 fun y => inEnd_mem_boundary y))
  have hfc : f ∈ oneCocycles ↥(linkExterior T) K := by
    have h := mem_singularCocycles_iff.2 (hf.coboundary_eq_zero hw)
    rwa [singularCocycles_one_eq] at h
  exact ⟨f, hfc, hf, H.exists_restriction hfc⟩

/-- The closed one-cochains of the surface that are restrictions. -/
theorem isExteriorCocycle_iff {K : Type} [Field K] {φ : oneCocycles D.Surface K} :
    IsExteriorCocycle H.isTwoHandleTriple.1 φ ↔
      ∃ f ∈ oneCocycles ↥(linkExterior T) K, singularCochainMap ℤ K 1 H.surfaceMap f = φ.1 := by
  obtain ⟨m, k, A, -, -, -, -, hA, hE⟩ := H.isSubordinate.2
  exact H.isLinkBordism.isExteriorCocycle_iff hd H.range_subset e.toHomeomorph
    H.isCommonSurface.2.2.1 H.isCommonSurface.2.2.2
    (fun k => ⟨Fin.cast hd k, congrArg range (funext fun u => e.apply_symm_apply _)⟩)
    H.isTwoHandleTriple (fun a => (hA a).1)
    (fun j hj => (hE j hj).imp fun E hE => ⟨hE.1, fun w a => (hE.2 w).2 a⟩) H.surfaceMap
    fun _ => rfl

/-- **The form of the triple** on the values of closed one-cochains of the exterior. -/
theorem partnerForm_eq {K : Type} [Field K] [CharZero K]
    {f g : singularCochain ↥(linkExterior T) K 1} (hf : f ∈ oneCocycles ↥(linkExterior T) K)
    (hg : g ∈ oneCocycles ↥(linkExterior T) K) {φ ψ : oneCocycles D.Surface K}
    (hφ : singularCochainMap ℤ K 1 H.surfaceMap f = φ.1)
    (hψ : singularCochainMap ℤ K 1 H.surfaceMap g = ψ.1) :
    partnerForm (crossingMatrix K D.upper (pull e hd D'.upper))
        (circlePeriods H.isTwoHandleTriple.1 φ) (circlePeriods H.isTwoHandleTriple.1 ψ) =
      -∑ a, g (seg (H.isLinkBordism.longitude a) 0 1) *
        f (seg (H.isLinkBordism.meridian a) 0 1) := by
  obtain ⟨m, k, A, hm, hA, hAi, hAU, hA1, -⟩ := H.isSubordinate.2
  obtain ⟨-, -, hb, hc, -, -, hbc, -⟩ := H.isTwoHandleTriple.1
  have hι := D.isDiagram.complexStructure.isEmbedding
  choose z hz F h0 h1 using fun a => H.isLinkBordism.exists_longitude_homotopy hA hAi hAU
    (hA1 a).2.1 (δ := ⟨D.inclusion ∘ pull e hd D'.upper (k a),
      hι.continuous.comp (hc.1 (k a)).isEmbedding.continuous⟩)
    (hι.injective.comp (hc.1 (k a)).isEmbedding.injective) (hA1 a).2.2
  refine partnerForm_eq_neg_sum H.isTwoHandleTriple hm (fun l => (hA1 l).1) (ζ := z) (fun l => ?_)
    fun i => ?_
  · rw [H.isLinkBordism.map_longitude_eq (h0 l)
      (δ := H.surfaceMap.comp (circleMap (hc.1 (k l)))) (hz l) (h1 l) hg, zsmul_eq_mul]
    exact congrArg _ (H.period_eq hψ _).symm
  · exact (H.period_eq hφ _).trans (H.isLinkBordism.map_upper_eq_sum H.range_subset i
      (γ := fun a => pull e hd D'.upper (k a)) (fun a => hc.1 _) (fun a => hbc i (k a)) h0 h1
      (κ := H.surfaceMap.comp (circleMap (hb.1 i))) (fun _ => rfl) hf)

variable {x y v : D.SymProduct} {ψ : TriangleClass (torus (range ∘ D.lower))
  (torus (range ∘ D.upper)) (torus (range ∘ pull e hd D'.upper)) x y v}

include H in
/-- **The signature of the triple** is that of the trace of the framed link. -/
theorem isTripleSignature_iff_isSignature {σ : ℤ} :
    IsTripleSignature D.lower D.upper (pull e hd D'.upper) D.basepoint σ ↔
      IsSignature 1 W.orientation σ := by
  obtain ⟨-, -, hb, hg, -⟩ := H.isTwoHandleTriple.1
  rw [isTripleSignature_iff_sig H.isTwoHandleTriple]
  let ev : C(Circle, D.Surface) → (singularCochain ↥(linkExterior T) ℝ 1 →ₗ[ℝ] ℝ) := fun γ =>
    ⟨⟨fun f => f (ofPath (circleLoop (H.surfaceMap.comp γ))), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let P : singularCochain ↥(linkExterior T) ℝ 1 →ₗ[ℝ]
      (Fin (D.genus + 1 - 1) → ℝ) × (Fin (D.genus + 1 - 1) → ℝ) :=
    (LinearMap.pi fun i => ev (circleMap (hb.1 i))).prod
      (LinearMap.pi fun i => ev (circleMap (hg.1 i)))
  have hP : ∀ {f} {φ : oneCocycles D.Surface ℝ}, singularCochainMap ℤ ℝ 1 H.surfaceMap f = φ.1 →
      P f = circlePeriods H.isTwoHandleTriple.1 φ := fun hφ =>
    (Prod.ext (funext fun i => H.period_eq hφ (circleMap (hb.1 i)))
      (funext fun i => H.period_eq hφ (circleMap (hg.1 i)))).symm
  have hc : ∀ {f : singularCochain ↥(linkExterior T) ℝ 1},
      singularCoboundary ℝ _ ℝ 1 f = 0 ↔ f ∈ oneCocycles ↥(linkExterior T) ℝ := fun {f} => by
    rw [← mem_singularCocycles_iff, singularCocycles_one_eq]
    rfl
  have hsig : ∀ {τ : ℤ}, IsSignature 1 W.orientation τ →
      (σ = τ ↔ IsSignature 1 W.orientation σ) := fun hτ =>
    ⟨fun hσ => hσ ▸ hτ, fun hσ => hσ.eq_of_halfSpace hτ⟩
  refine hsig (H.isLinkBordism.isSignature P _ (fun p => ?_) _ fun f hf => ?_)
  · constructor
    · rintro ⟨φ, hφ, rfl⟩
      obtain ⟨f, hf, hfφ⟩ := H.isExteriorCocycle_iff.1 hφ
      exact ⟨f, hc.2 hf, hP hfφ⟩
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨φ, hφ⟩ := H.exists_restriction (hc.1 hf)
      exact ⟨φ, H.isExteriorCocycle_iff.2 ⟨f, hc.1 hf, hφ⟩, (hP hφ).symm⟩
  · obtain ⟨φ, hφ⟩ := H.exists_restriction (hc.1 hf)
    rw [hP hφ]
    exact H.partnerForm_eq (hc.1 hf) (hc.1 hf) hφ hφ

include H in
/-- **A triply periodic domain as a two-cycle**: a chain of the surface, closed by discs in the
three handlebodies. -/
theorem exists_isClosedDomain {P : D.Surface → ℤ} {ja jb jc : Fin (D.genus + 1 - 1) → ℤ}
    (hP : HasPeriodicBoundary D.lower D.upper (pull e hd D'.upper) D.basepoint P ja jb jc) :
    ∃ ζ, IsClosedDomain (range fun p => c (D.inclusion p, 1)) ((fun x => c (x, 1)) '' D.lowerBody)
      ((fun x => c (x, 1)) '' D.upperBody) (W.outEnd '' D'.upperBody)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ D.lower i)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ D.upper i)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ pull e hd D'.upper i) ja jb jc ζ := by
  have hT := H.isTwoHandleTriple.1
  obtain ⟨-, ha, hb, hg, -⟩ := id hT
  let ι : C(D.Surface, W.carrier) :=
    (((ContinuousMap.id W.carrier).restrict (range c)).comp H.isLinkBordism.exteriorTop).comp
      H.surfaceMap
  obtain ⟨p, hp⟩ := exists_boundary_eq_of_hasPeriodicBoundary hT hP
  have htop : Continuous fun x => c (x, 1) := H.isLinkBordism.1.continuous.comp (by fun_prop)
  obtain ⟨u, hu, hud⟩ := exists_boundary_eq_sum_of_discs (H := (fun x => c (x, 1)) '' D.lowerBody)
    (γ := fun i => ι.comp (circleMap (ha.1 i))) (fun i => by
      obtain ⟨F, h1, h2, -, h3⟩ := D.isDiagram.isPointed.lower_bounds i
      exact ⟨_, htop.comp h1.continuous, (range_comp _ F).le.trans (image_mono h2),
        fun w u hw => congrArg (fun x => c (x, 1)) (h3 w u hw)⟩) ja
  obtain ⟨v, hv, hvd⟩ := exists_boundary_eq_sum_of_discs (H := (fun x => c (x, 1)) '' D.upperBody)
    (γ := fun i => ι.comp (circleMap (hb.1 i))) (fun i => by
      obtain ⟨F, h1, h2, -, h3⟩ := D.isDiagram.isPointed.upper_bounds i
      exact ⟨_, htop.comp h1.continuous, (range_comp _ F).le.trans (image_mono h2),
        fun w u hw => congrArg (fun x => c (x, 1)) (h3 w u hw)⟩) jb
  obtain ⟨w, hw, hwd⟩ := exists_boundary_eq_sum_of_discs (H := W.outEnd '' D'.upperBody)
    (γ := fun i => ι.comp (circleMap (hg.1 i))) (fun i => by
      obtain ⟨F, h1, h2, -, h3⟩ := D'.isDiagram.isPointed.upper_bounds (Fin.cast hd i)
      refine ⟨_, W.isClosedEmbedding_outCollar_zero.continuous.comp h1.continuous,
        (range_comp _ F).le.trans (image_mono h2), fun w u hw => ?_⟩
      refine (congrArg W.outEnd (h3 w u hw)).trans ?_
      refine Eq.trans ?_ (H.isCommonSurface.2.2.1 _)
      exact congrArg (fun p => W.outEnd (D'.inclusion p)) (e.apply_symm_apply _).symm) jc
  refine ⟨_, _, singularChainPush_mem_singularChainsIn_of_forall 2 ι mem_range_self p, u, hu, v, hv,
    w, hw, hud ▸ isCurveSum_sum (fun i => ι.comp (circleMap (ha.1 i))) ja,
    hvd ▸ isCurveSum_sum (fun i => ι.comp (circleMap (hb.1 i))) jb,
    hwd ▸ isCurveSum_sum (fun i => ι.comp (circleMap (hg.1 i))) jc, ?_, rfl⟩
  rw [singularChainBoundary_singularChainPush, hp, map_add, map_add,
    singularChainPush_sum_loopChain, singularChainPush_sum_loopChain,
    singularChainPush_sum_loopChain, map_add, map_add, hud, hvd, hwd, add_assoc]

/-- **The value of a class of the trace on a triply periodic domain** is that of its trace on the
part of the boundary of the domain in the third family. -/
theorem linearCombination_eq_sum {K : Type} [Field K]
    {w : relativeCocycles K W.carrier K ((𝓡∂ 4).boundary W.carrier) 2}
    {f : singularCochain ↥(linkExterior T) K 1} (hf : H.isLinkBordism.IsTrace w.1 f)
    {φ : oneCocycles D.Surface K} (hφ : singularCochainMap ℤ K 1 H.surfaceMap f = φ.1)
    {ja jb jc : Fin (D.genus + 1 - 1) → ℤ} {ζ : singularChain W.carrier 2}
    (hζ : IsClosedDomain (range fun p => c (D.inclusion p, 1)) ((fun x => c (x, 1)) '' D.lowerBody)
      ((fun x => c (x, 1)) '' D.upperBody) (W.outEnd '' D'.upperBody)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ D.lower i)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ D.upper i)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ pull e hd D'.upper i) ja jb jc ζ) :
    Finsupp.linearCombination ℤ w.1 ζ =
      ∑ i, jc i * (circlePeriods H.isTwoHandleTriple.1 φ).2 i := by
  obtain ⟨p, hp, u, hu, v, hv, w', hw', -, -, hγ, hd', rfl⟩ := hζ
  have hc : ∀ S : Set M.carrier, (fun x => c (x, 1)) '' S ⊆ range c := fun S => by
    rintro _ ⟨x, -, rfl⟩
    exact mem_range_self _
  have hZ : p - (u + v) ∈ singularChainsIn W.carrier (range c) 2 :=
    Submodule.sub_mem _ (singularChainsIn_mono (range_subset_iff.2 fun _ => mem_range_self _) 2 hp)
      (Submodule.add_mem _ (singularChainsIn_mono (hc _) 2 hu) (singularChainsIn_mono (hc _) 2 hv))
  let top : C(↥(linkExterior T), W.carrier) :=
    ((ContinuousMap.id W.carrier).restrict (range c)).comp H.isLinkBordism.exteriorTop
  let γ : Fin (D.genus + 1 - 1) → C(Circle, ↥(linkExterior T)) := fun i =>
    H.surfaceMap.comp (circleMap (H.isTwoHandleTriple.1.2.2.2.1.1 i))
  have hZd : singularChainBoundary W.carrier 2 (p - (u + v)) =
      singularChainPush 1 top (∑ i, jc i • loopChain (γ i)) := by
    rw [map_sub, hd', map_add _ (u + v), add_sub_cancel_left, singularChainPush_sum_loopChain]
    exact hγ.eq (isCurveSum_sum (fun i => top.comp (γ i)) jc)
  rw [← sub_sub, map_sub, IntersectionForm.linearCombination_eq_zero_of_mem_singularChainsIn
    (fun σ hσ => mem_relativeCochains_iff_forall.1 w.2.1 σ fun t => ?_) hw', sub_zero,
    hf.linearCombination_eq hZ hZd, map_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, loopChain_eq_single, Finsupp.linearCombination_single, one_smul, zsmul_eq_mul]
    exact congrArg _ (H.period_eq hφ _).symm
  · obtain ⟨y, -, hy⟩ := hσ t
    exact hy ▸ outEnd_mem_boundary y

include H in
/-- **The square of the first Chern class** of a `Spin^c` structure of the trace of a framed link is
that of each class of triangles that belongs to the structure. -/
theorem hasTriangleChernSquare {s : SpinCStructure W.orientation}
    (hψ : IsOfClass s c D D' (pull e hd D'.upper) ψ) {q : ℚ}
    (hq : IsChernSquare W.orientation s q) : HasTriangleChernSquare D.basepoint ψ q := by
  obtain ⟨S, a, -, rfl, ha, haw, z, w, hz, rfl, rfl⟩ := hq
  obtain ⟨f, hfc, hf, φ, hφ⟩ := H.exists_isTrace w
  refine (hasTriangleChernSquare_iff_partnerForm H.isTwoHandleTriple ψ
    (H.isExteriorCocycle_iff.2 ⟨f, hfc, hφ⟩) (fun P ja jb jc l hP hl => ?_) _).2 ?_
  · obtain ⟨ζ, hζ⟩ := H.exists_isClosedDomain hP
    obtain ⟨h0, S', φ', hS', hφ', rfl⟩ := hψ P ja jb jc l ζ hP hl hζ
    rw [intCast_eq_of_isChernClass hS'.symm ha haw hφ' h0, H.linearCombination_eq_sum hf hφ hζ]
  · rw [H.partnerForm_eq hfc hfc hφ hφ, hf.linearCombination_cochainCup hz hf]

include H in
/-- **The number of the trace of a framed link** with a `Spin^c` structure is that of each class of
triangles that belongs to the structure. -/
theorem hasTriangleShift {s : SpinCStructure W.orientation}
    (hψ : IsOfClass s c D D' (pull e hd D'.upper) ψ) {ρ : ℚ} (hρ : HasNumber W s ρ) :
    HasTriangleShift D.basepoint r ψ ρ := by
  obtain ⟨q, σ, hq, hσ, rfl⟩ := hρ
  refine ⟨H.isTwoHandleTriple, q, σ, H.hasTriangleChernSquare hψ hq,
    H.isTripleSignature_iff_isSignature.2 hσ, ?_⟩
  rw [BordismB.eulerCharacteristic_of_isLinkTraceWith H.isLinkBordism]
  norm_num

end IsLinkTriple

end FloerAnalysis.IsCobordismMap

end
