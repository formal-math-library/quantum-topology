/-
The Chern square of a Heegaard triple and the trace of the surgery on a framed link.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.SplittingTorsion
import Canon.Lemmas.FloerTheory.CobordismDegree.TwoFamilyDomain
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.LinkTriple
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.TorsionCut

/-!
# The Chern square of a Heegaard triple in its four-manifold

Let `W` be the trace of a framed link and `(a, b, c, z)` a Heegaard triple subordinate to the link.
For a class `ψ` of triangles with the `Spin^c` structure `s` of `W`, the square `c₁(s_z(ψ))²` that
is read from the triple is the square `c₁(s)²` of the four-manifold: the one exists exactly when the
other does, which is when `c₁(s)` restricts to torsion classes on the two ends of `W`.

The triply periodic domains with boundary in two of the families close up to two-cycles of an end,
and have intersection number zero with all others.  So a rational dual `H(R) / m` of `c₁(s)` forces
`c₁(s)` to be zero on them, and a two-cocycle of a closed three-manifold that is zero on the
two-cycles made of a chain of the Heegaard surface and of chains of the handlebodies is torsion.

## Main results

All names are in the namespace `FloerAnalysis.IsCobordismMap.IsLinkTriple`.

* `map_inEnd_eq_zero`, `map_outEnd_eq_zero`: if the triple has a Chern square, the first Chern class
  is torsion on the ends.
* `hasTriangleChernSquare_iff`: the Chern square of the triple is that of the four-manifold.
* `hasTriangleChernSquare_iff_cochainCup`: the same with the square of the four-manifold written
  out.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FundamentalGroup HeegaardFloer Manifold Set SingularCochain SingularSimplex
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree

noncomputable section

namespace FloerAnalysis.IsCobordismMap

/-- A class whose restriction is torsion restricts to zero rationally. -/
theorem map_isRationalImage_eq_zero_of_zsmul {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : C(Y, X)) {φ : relativeCocycles ℤ X ℤ (∅ : Set X) 2}
    {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2}
    (h : IsRationalImage (Submodule.Quotient.mk φ) c) {m : ℤ} (hm : m ≠ 0)
    (h0 : m • singularCochainMap ℤ ℤ 2 j φ.1 ∈ singularCoboundariesB ℤ Y ℤ 2) :
    relativeCohomology.map ℚ ℚ 2 j (mapsTo_empty _ _) c = (0 : relativeCohomology ℚ Y ℚ ∅ 2) := by
  obtain ⟨φ', ψ, hψ, hφ', rfl⟩ := h
  obtain ⟨θ, hθ⟩ := mem_singularCoboundaries_succ_iff.1 h0
  obtain ⟨k, -, hk⟩ := mem_relativeCoboundaries_succ_iff.1 ((Submodule.Quotient.eq _).1 hφ')
  have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm
  let g : ℤ →+ ℚ := (AddMonoidHom.mulLeft (m : ℚ)⁻¹).comp (Int.castAddHom ℚ)
  have h1 : singularCoboundary ℤ Y ℤ 1 (θ + m • singularCochainMap ℤ ℤ 1 j k) =
      m • singularCochainMap ℤ ℤ 2 j φ'.1 := by
    rw [map_add, map_smul, hθ, ← singularCochainMap_singularCoboundary, hk, ← smul_add, ← map_add]
    exact congrArg (fun x => m • singularCochainMap ℤ ℤ 2 j x) (add_sub_cancel _ _)
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
  refine mem_relativeCoboundaries_succ_iff.2 ⟨g ∘ (θ + m • singularCochainMap ℤ ℤ 1 j k),
    mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, ?_⟩
  rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ ℚ, h1]
  funext σ
  show (m : ℚ)⁻¹ * ((m * φ'.1 _ : ℤ) : ℚ) = ψ.1 _
  rw [hψ, Int.cast_mul, inv_mul_cancel_left₀ hm']

section ClosedDomain

variable {X : Type} [TopologicalSpace X] {d : ℕ} {F A B C : Set X}

/-- The second and the third handlebody of a closed domain may be exchanged. -/
theorem IsClosedDomain.swap {a b c : Fin d → Circle → X} {ja jb jc : Fin d → ℤ}
    {ζ : singularChain X 2} (h : IsClosedDomain F A B C a b c ja jb jc ζ) :
    IsClosedDomain F A C B a c b ja jc jb ζ := by
  obtain ⟨p, hp, u, hu, v, hv, w, hw, h1, h2, h3, h4, h5⟩ := h
  exact ⟨p, hp, u, hu, w, hw, v, hv, h1, h3, h2, by rw [h4, add_right_comm], by
    rw [h5, add_right_comm]⟩

/-- A chain of the surface, closed by chains of two handlebodies of an end, is a closed domain. -/
theorem isClosedDomain_push [ChartedSpace (EuclideanHalfSpace 4) X] {Y S : Type}
    [TopologicalSpace Y] [TopologicalSpace S] (f : C(Y, X)) (ι : C(S, Y)) {H₁ H₂ : Set Y}
    (hF : ∀ p, f (ι p) ∈ F) (hA : ∀ x ∈ H₁, f x ∈ A) (hB : ∀ x ∈ H₂, f x ∈ B)
    {a b : Fin d → C(Circle, S)} (c : Fin d → C(Circle, S))
    {ja jb : Fin d → ℤ} {p : singularChain S 2} {u v : singularChain Y 2}
    (hu : u ∈ singularChainsIn Y H₁ 2) (hv : v ∈ singularChainsIn Y H₂ 2)
    (hp : singularChainBoundary S 2 p = ∑ i, ja i • loopChain (a i) + ∑ i, jb i • loopChain (b i))
    (hud : singularChainBoundary Y 2 u = ∑ i, ja i • loopChain (ι.comp (a i)))
    (hvd : singularChainBoundary Y 2 v = ∑ i, jb i • loopChain (ι.comp (b i))) :
    IsClosedDomain F A B C (fun i => f ∘ ι ∘ a i) (fun i => f ∘ ι ∘ b i) (fun i => f ∘ ι ∘ c i)
      ja jb 0 (singularChainPush 2 f (singularChainPush 2 ι p - (u + v))) := by
  refine ⟨singularChainPush 2 f (singularChainPush 2 ι p), ?_, singularChainPush 2 f u,
    singularChainPush_mem_singularChainsIn 2 f hA hu, singularChainPush 2 f v,
    singularChainPush_mem_singularChainsIn 2 f hB hv, 0, Submodule.zero_mem _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← singularChainPush_comp]
    exact singularChainPush_mem_singularChainsIn_of_forall 2 _ hF p
  · rw [singularChainBoundary_singularChainPush, hud, singularChainPush_sum_loopChain]
    exact isCurveSum_sum (fun i => f.comp (ι.comp (a i))) ja
  · rw [singularChainBoundary_singularChainPush, hvd, singularChainPush_sum_loopChain]
    exact isCurveSum_sum (fun i => f.comp (ι.comp (b i))) jb
  · simpa using isCurveSum_sum (fun i => f.comp (ι.comp (c i))) 0
  · rw [add_zero, ← map_add, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush]
    refine congrArg (singularChainPush 1 f) ?_
    rw [map_add, hp, map_add, hud, hvd]
    exact congrArg₂ _ (singularChainPush_sum_loopChain ι ja a)
      (singularChainPush_sum_loopChain ι jb b)
  · rw [add_zero, map_sub, map_add]

end ClosedDomain

variable {M N : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}
  {D' : AnalyticDiagram N.orientation} {r : ℕ}

namespace IsLinkTriple

variable {T : Fin r → FramedSphere.Embedding M.orientation 1 2} {W : BordismB M N}
  {c : M.carrier × unitInterval → W.carrier}
  {h : Fin r → FloerTheory.NegativeDefinite.TraceSquare.Plane ×
    FloerTheory.NegativeDefinite.TraceSquare.Plane → W.carrier}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {hd : D.genus + 1 - 1 = D'.genus + 1 - 1}
  (H : IsLinkTriple T W c h e hd) {x y v : D.SymProduct}
  {ψ : TriangleClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (torus (range ∘ pull e hd D'.upper)) x y v}
  {s : SpinCStructure W.orientation} {q : ℚ}

include H in
/-- **The first Chern class is zero on the two-cycles of the ends**, if the triple has a Chern
square. -/
theorem linearCombination_eq_zero (hψ : IsOfClass s c D D' (pull e hd D'.upper) ψ)
    (hq : HasTriangleChernSquare D.basepoint ψ q) {S : AlmostComplexPair W.orientation}
    (hS : S.spinC = s) {φ : relativeCocycles ℤ W.carrier ℤ (∅ : Set W.carrier) 2}
    (hφ : S.IsChernClass (Submodule.Quotient.mk φ)) {P : D.Surface → ℤ}
    {ja jb jc : Fin (D.genus + 1 - 1) → ℤ}
    (hP : HasPeriodicBoundary D.lower D.upper (pull e hd D'.upper) D.basepoint P ja jb jc)
    (h0 : jb = 0 ∨ jc = 0) {ζ : singularChain W.carrier 2}
    (hζ : IsClosedDomain (range fun p => c (D.inclusion p, 1)) ((fun x => c (x, 1)) '' D.lowerBody)
      ((fun x => c (x, 1)) '' D.upperBody) (W.outEnd '' D'.upperBody)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ D.lower i)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ D.upper i)
      (fun i => (fun p => c (D.inclusion p, 1)) ∘ pull e hd D'.upper i) ja jb jc ζ) :
    Finsupp.linearCombination ℤ φ.1 ζ = 0 := by
  obtain ⟨hζ0, S', φ', hS', hφ', h1⟩ := hψ P ja jb jc 0 ζ hP
    (hasTriangleChernPairing_zero H.isTwoHandleTriple.1 hq hP (Or.inr h0)) hζ
  rw [linearCombination_eq_of_mk_eq (S.existsUnique_isChernClass.unique hφ
    ((AlmostComplexPair.isChernClass_iff_of_spinC_eq (hS'.trans hS.symm) _).1 hφ')) hζ0]
  exact h1.symm

include H in
/-- **The first Chern class is torsion on the incoming end**, if the triple has a Chern square. -/
theorem map_inEnd_eq_zero (hψ : IsOfClass s c D D' (pull e hd D'.upper) ψ)
    (hq : HasTriangleChernSquare D.basepoint ψ q) {S : AlmostComplexPair W.orientation}
    (hS : S.spinC = s) {x : relativeCohomology ℤ W.carrier ℤ (∅ : Set W.carrier) 2}
    (hx : S.IsChernClass x) {x' : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2}
    (hx' : IsRationalImage x x') : relativeCohomology.map ℚ ℚ 2 W.inEnd (mapsTo_empty _ _) x' =
      (0 : relativeCohomology ℚ M.carrier ℚ ∅ 2) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hT := H.isTwoHandleTriple.1
  have := hT.1.compactSpace
  let cyl : C(unitInterval × M.carrier, W.carrier) :=
    ⟨fun p => c (p.2, p.1), H.isLinkBordism.1.continuous.comp (by fun_prop)⟩
  let top : C(M.carrier, W.carrier) := cyl.comp ⟨fun x => (1, x), by fun_prop⟩
  rw [relativeCohomology.map_eq_of_homotopy ℚ ℚ 2 (mapsTo_empty _ _) (mapsTo_empty _ _) cyl
    (g := top) (fun x => (H.isLinkBordism.inEnd_eq x).symm) (fun _ => rfl) fun _ _ h => h.elim]
  let ι : C(D.Surface, M.carrier) :=
    ⟨D.inclusion, D.isDiagram.complexStructure.isEmbedding.continuous⟩
  obtain ⟨va, hva⟩ := exists_dual_maps hT.2.1
  obtain ⟨vb, hvb⟩ := exists_dual_maps hT.2.2.1
  obtain ⟨m, hm, hmφ⟩ := exists_zsmul_mem_singularCoboundaries
    D.isDiagram.isPointed.isHeegaardSplitting (ι := ι) D.isDiagram.complexStructure.isEmbedding
    D.isDiagram.complexStructure.range_eq hT.1 (a := fun i => circleMap (hT.2.1.1 i))
    (b := fun i => circleMap (hT.2.2.1.1 i))
    (fun i => by
      obtain ⟨F, h1, h2, -, h3⟩ := D.isDiagram.isPointed.lower_bounds i
      exact ⟨F, h1.continuous, h2, h3⟩)
    (fun i => by
      obtain ⟨F, h1, h2, -, h3⟩ := D.isDiagram.isPointed.upper_bounds i
      exact ⟨F, h1.continuous, h2, h3⟩) hva hvb (β := singularCochainMap ℤ ℤ 2 top φ.1)
    (by rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 φ.2.2, map_zero])
    fun ja jb p u hu v hv hj hp hud hvd => by
      obtain ⟨P, hP⟩ := exists_hasPeriodicBoundary hT ψ (ja := ja) (jb := jb) (jc := 0)
        fun w => by simpa using hj w
      rw [linearCombination_singularCochainMap_eq (R := ℤ)]
      refine H.linearCombination_eq_zero hψ hq hS hx hP (Or.inr rfl) ?_
      exact isClosedDomain_push top ι (fun p => mem_range_self p)
        (fun x hx => mem_image_of_mem _ hx) (fun x hx => mem_image_of_mem _ hx)
        (fun i => circleMap (hT.2.2.2.1.1 i)) hu hv hp hud hvd
  exact map_isRationalImage_eq_zero_of_zsmul top hx' hm hmφ

include H in
/-- **The first Chern class is torsion on the outgoing end**, if the triple has a Chern square. -/
theorem map_outEnd_eq_zero (hψ : IsOfClass s c D D' (pull e hd D'.upper) ψ)
    (hq : HasTriangleChernSquare D.basepoint ψ q) {S : AlmostComplexPair W.orientation}
    (hS : S.spinC = s) {x : relativeCohomology ℤ W.carrier ℤ (∅ : Set W.carrier) 2}
    (hx : S.IsChernClass x) {x' : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2}
    (hx' : IsRationalImage x x') : relativeCohomology.map ℚ ℚ 2 W.outEnd (mapsTo_empty _ _) x' =
      (0 : relativeCohomology ℚ N.carrier ℚ ∅ 2) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hT := H.isTwoHandleTriple.1
  have := hT.1.compactSpace
  have hD' := D'.isDiagram
  obtain ⟨-, -, hcom, hlow⟩ := H.isCommonSurface
  have hinj : Function.Injective W.outEnd := W.isClosedEmbedding_outCollar_zero.injective
  have hg : D'.genus = D.genus + 1 - 1 := by omega
  let ι : C(D.Surface, N.carrier) := ⟨D'.inclusion ∘ e,
    hD'.complexStructure.isEmbedding.continuous.comp e.continuous⟩
  have hι : ∀ p, W.outEnd (ι p) = c (D.inclusion p, 1) := hcom
  obtain ⟨f, hf⟩ := H.isLinkBordism.exists_exteriorMap
  have hext : ∀ y ∈ D.lowerBody, y ∈ linkExterior T := fun y hy hn => by
    obtain ⟨a, p, -, hp⟩ := mem_iUnion.1 hn
    exact (H.range_subset a ⟨p, hp⟩).2 hy
  obtain ⟨va, hva⟩ := exists_dual_maps hT.2.1
  obtain ⟨vc, hvc⟩ := exists_dual_maps hT.2.2.2.1
  obtain ⟨m, hm, hmφ⟩ := exists_zsmul_mem_singularCoboundaries
    (hg ▸ hD'.isPointed.isHeegaardSplitting) (ι := ι)
    (hD'.complexStructure.isEmbedding.comp e.toHomeomorph.isEmbedding)
    ((e.surjective.range_comp _).trans hD'.complexStructure.range_eq) hT.1
    (a := fun i => circleMap (hT.2.1.1 i)) (b := fun i => circleMap (hT.2.2.2.1.1 i))
    (fun i => by
      obtain ⟨F, h1, h2, -, h3⟩ := D.isDiagram.isPointed.lower_bounds i
      refine ⟨fun w => f ⟨F w, hext _ (h2 (mem_range_self w))⟩,
        f.continuous.comp (h1.continuous.subtype_mk _), ?_, fun w u hw => hinj ?_⟩
      · rintro _ ⟨w, rfl⟩
        obtain ⟨y, hy, hyw⟩ := hlow.ge (mem_image_of_mem _ (h2 (mem_range_self w)))
        obtain rfl := hinj (hyw.trans (hf ⟨F w, hext _ (h2 (mem_range_self w))⟩).symm)
        exact hy
      · rw [hf, hι]
        exact congrArg (fun x => c (x, 1)) (h3 w u hw))
    (fun i => by
      obtain ⟨F, h1, h2, -, h3⟩ := hD'.isPointed.upper_bounds (Fin.cast hd i)
      refine ⟨F, h1.continuous, h2, fun w u hw => (h3 w u hw).trans ?_⟩
      exact congrArg D'.inclusion (e.apply_symm_apply _).symm) hva hvc
    (β := singularCochainMap ℤ ℤ 2 W.outEnd φ.1)
    (by rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 φ.2.2, map_zero])
    fun ja jc p u hu v hv hj hp hud hvd => by
      obtain ⟨P, hP⟩ := exists_hasPeriodicBoundary hT ψ (ja := ja) (jb := 0) (jc := jc)
        fun w => by simpa using hj w
      rw [linearCombination_singularCochainMap_eq (R := ℤ)]
      refine H.linearCombination_eq_zero hψ hq hS hx hP (Or.inl rfl) ?_
      have h1 := (isClosedDomain_push W.outEnd ι (F := range fun p => c (D.inclusion p, 1))
        (A := W.outEnd '' D'.lowerBody) (B := W.outEnd '' D'.upperBody)
        (C := (fun x => c (x, 1)) '' D.upperBody) (fun p => ⟨p, (hι p).symm⟩)
        (fun x hx => mem_image_of_mem _ hx) (fun x hx => mem_image_of_mem _ hx)
        (fun i => circleMap (hT.2.2.1.1 i)) hu hv hp hud hvd).swap
      have h2 : ∀ g : Fin (D.genus + 1 - 1) → Circle → D.Surface, (fun i => W.outEnd ∘ ι ∘ g i) =
          fun i => (fun p => c (D.inclusion p, 1)) ∘ g i := fun g =>
        funext fun i => funext fun u => hι (g i u)
      rw [hlow] at h1
      exact h2 D.lower ▸ h2 D.upper ▸ h2 (pull e hd D'.upper) ▸ h1
  exact map_isRationalImage_eq_zero_of_zsmul W.outEnd hx' hm hmφ

include H in
/-- **The square of the first Chern class of a class of triangles** is that of the `Spin^c`
structure of the trace of the framed link to which the class belongs; one exists exactly when the
other does. -/
theorem hasTriangleChernSquare_iff (hψ : IsOfClass s c D D' (pull e hd D'.upper) ψ) :
    HasTriangleChernSquare D.basepoint ψ q ↔ IsChernSquare W.orientation s q := by
  refine ⟨fun hq => ?_, H.hasTriangleChernSquare hψ⟩
  obtain ⟨S, rfl⟩ := Quot.exists_rep s
  obtain ⟨x, hx, -⟩ := S.existsUnique_isChernClass
  obtain ⟨x', hx', -⟩ := existsUnique_isRationalImage x
  obtain ⟨q', hq'⟩ := exists_isCupSquare_of_ends x' (H.map_inEnd_eq_zero hψ hq rfl hx hx')
    (H.map_outEnd_eq_zero hψ hq rfl hx hx')
  have h1 : IsChernSquare W.orientation (Quot.mk _ S) q' := ⟨S, x, x', rfl, hx, hx', hq'⟩
  rwa [hq.unique H.isTwoHandleTriple.1 (H.hasTriangleChernSquare hψ h1)]

include H in
/-- **The number `c₁(s)²` of the trace of a framed link**, read from a subordinate Heegaard triple.
The Chern square of `ψ` is `q` exactly when the first Chern class `c₁` in `H²(W)` of the `Spin^c`
structure of `ψ` lifts rationally to a class `w` relative to the boundary, so is torsion on the two
ends of `W`, and `q` is the value of `w ∪ w` on the fundamental class of `W`. -/
theorem hasTriangleChernSquare_iff_cochainCup {S : AlmostComplexPair W.orientation}
    (hψ : IsOfClass S.spinC c D D' (pull e hd D'.upper) ψ)
    {c₁ : relativeCohomology ℤ W.carrier ℤ (∅ : Set W.carrier) 2} (hc₁ : S.IsChernClass c₁)
    {z : singularChain W.carrier (2 + 2)} (hz : IsFundamentalCycle W.orientation z) :
    HasTriangleChernSquare D.basepoint ψ q ↔
      ∃ w : relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2,
        IsRationalImage c₁ (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier)
          (mapsTo_empty _ _) (Submodule.Quotient.mk w)) ∧
        q = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 w.1 w.1) z := by
  rw [H.hasTriangleChernSquare_iff hψ]
  constructor
  · rintro ⟨S', x, x', hS', hx, hx', hq⟩
    obtain rfl := S.existsUnique_isChernClass.unique hc₁
      ((AlmostComplexPair.isChernClass_iff_of_spinC_eq hS' x).1 hx)
    obtain ⟨-, w, -, rfl, -⟩ := id hq
    exact ⟨w, hx', hq.eq ⟨z, w, hz, rfl, rfl⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨S, c₁, _, rfl, hc₁, hw, z, w, hz, rfl, rfl⟩

end IsLinkTriple

end FloerAnalysis.IsCobordismMap

end
