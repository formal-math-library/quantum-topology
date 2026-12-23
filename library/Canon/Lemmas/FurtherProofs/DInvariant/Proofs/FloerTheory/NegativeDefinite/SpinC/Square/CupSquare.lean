import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.Periods
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.CupSquare

/-!
# Squares of rational classes of the trace of a two-handle

Let `W` be the trace of a surgery along the framed circle `S` in a rational homology sphere `M`,
with outgoing end a rational homology sphere `N`.  Let `l` and `m` be the loops `t ↦ S (e t, v₀)`
and `t ↦ S (u₀, e t)` in the exterior of the circle, and let every closed rational one-cochain
`g` of the exterior satisfy `g l = a g m`.  A rational two-cocycle `ψ` of `W` with primitives
`ζM`, `ζN` on the ends has the number `Λ = ζN γ - ζM l - ψ A`, where `γ` is the loop of `N` at
the top of the cylinder over `l` and `A` is a chain of the cylinder between `γ` and `l`.  The
square `q` of the class of `ψ` satisfies `a q = -Λ²`.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.longitudeLoop`: the loop `l`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.meridianLoop`: the loop `m`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.mul_cupSquare_eq_neg_sq`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.exists_outLoop`: the loop `γ`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.exists_cylinderChain`: the
  chain `A`. -/

open Set Metric Filter Topology AlgebraicTopology CategoryTheory Simplicial Opposite

open SingularSimplex

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

open _root_.FloerTheory.NegativeDefinite.TraceSquare

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

theorem continuous_framedCircle (S : Manifold.FramedSphere.Embedding M.orientation 1 2) :
    Continuous S.toFun := by
  obtain ⟨F, hF, hFS, -⟩ := S.exists_extension'
  exact (hF.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).congr hFS

/-- The points `S (u, v)` with `v` a unit vector are in the exterior. -/
theorem framedCircle_mem_sphereExterior (S : Manifold.FramedSphere.Embedding M.orientation 1 2)
    (u : sphere (0 : Plane) 1) {v : closedBall (0 : Plane) 1} (hv : ‖(v : Plane)‖ = 1) :
    S.toFun (u, v) ∈ sphereExterior S := by
  rintro ⟨p, hp, hpe⟩
  rw [S.injective' hpe] at hp
  exact (lt_of_le_of_lt hv.ge hp).false

/-- The loop `t ↦ S (e t, v₀)` of the exterior. -/
def longitudeLoop (S : Manifold.FramedSphere.Embedding M.orientation 1 2) :
    C(ℝ, ↥(sphereExterior S)) :=
  ⟨fun t => ⟨S.toFun (circlePoint t, ⟨unitVector, circlePoint_mem_closedBall 0⟩),
    framedCircle_mem_sphereExterior S _ norm_unitVector⟩,
    Continuous.subtype_mk ((continuous_framedCircle S).comp
      (continuous_circlePoint.prodMk continuous_const)) _⟩

/-- The loop `t ↦ S (u₀, e t)` of the exterior. -/
def meridianLoop (S : Manifold.FramedSphere.Embedding M.orientation 1 2) :
    C(ℝ, ↥(sphereExterior S)) :=
  ⟨fun t => ⟨S.toFun (circlePoint 0, ⟨circlePoint t, circlePoint_mem_closedBall t⟩),
    framedCircle_mem_sphereExterior S _ (norm_eq_of_mem_sphere (circlePoint t))⟩,
    Continuous.subtype_mk ((continuous_framedCircle S).comp (continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_circlePoint).subtype_mk _))) _⟩

/-- The inclusion of the exterior. -/
@[reducible] def exteriorIncl (S : Manifold.FramedSphere.Embedding M.orientation 1 2) :
    C(↥(sphereExterior S), M.carrier) :=
  (ContinuousMap.id M.carrier).restrict (sphereExterior S)

theorem inEnd_mem_boundary (x : M.carrier) : W.inEnd x ∈ (𝓡∂ 4).boundary W.carrier := by
  rw [← W.range_sumElim_ends]
  exact ⟨Sum.inl x, rfl⟩

theorem outEnd_mem_boundary (y : N.carrier) : W.outEnd y ∈ (𝓡∂ 4).boundary W.carrier :=
  W.isBoundaryPoint_outEnd y

theorem rim_eq (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) (t : ℝ) :
    fullHandleMap hS (rimLoop t) = c ((longitudeLoop S t : M.carrier), 1) :=
  apply_attach hS (circlePoint t) ⟨unitVector, circlePoint_mem_closedBall 0⟩

/-- The loop of the outgoing end at the top of the cylinder over the longitude. -/
theorem exists_outLoop (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) :
    ∃ γ : C(ℝ, N.carrier), ∀ t, W.outEnd (γ t) = c ((longitudeLoop S t : M.carrier), 1) := by
  obtain ⟨f, hf⟩ := exists_exteriorMap hS
  exact ⟨f.comp (longitudeLoop S), fun t => hf _⟩

/-- The chain of the cylinder between the two loops. -/
theorem exists_cylinderChain (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) (γ : C(ℝ, N.carrier))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, W.outEnd (γ t) = c ((longitudeLoop S t : M.carrier), 1)) :
    ∃ A ∈ singularChainsIn W.carrier (range c) 2,
      singularChainBoundary W.carrier 2 A =
        Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
          Finsupp.single (seg (W.inEnd.comp ((exteriorIncl S).comp (longitudeLoop S))) 0 1) 1 := by
  let G : C(ℝ × ℝ, W.carrier) := (cylinderMap hS).comp
    ⟨fun p => ((longitudeLoop S p.2 : M.carrier), SingularCochain.clampI p.1),
      (continuous_subtype_val.comp ((longitudeLoop S).continuous.comp continuous_snd)).prodMk
        (SingularCochain.clampI.continuous.comp continuous_fst)⟩
  refine ⟨Finsupp.single (tri G (0, 0) (1, 0) (1, 1)) 1 -
      Finsupp.single (tri G (0, 0) (0, 1) (1, 1)) 1, ?_, ?_⟩
  · refine Submodule.sub_mem _ ?_ ?_ <;>
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
      rw [tri, affineSimplex, toMap_ofMap]
      exact ⟨_, rfl⟩
  · have hside : seg G ((0, 0) : ℝ × ℝ) (1, 0) = seg G (0, 1) (1, 1) := seg_congr fun s _ => by
      refine congrArg (cylinderMap hS) (Prod.ext ?_ ?_)
      · simp [longitudeLoop, show circlePoint 1 = circlePoint 0 by
          rw [← circlePoint_add_one 0, zero_add]]
      · simp
    have htop : seg G ((1, 0) : ℝ × ℝ) (1, 1) = seg (W.outEnd.comp γ) 0 1 :=
      seg_congr fun s hs => by
        simp only [ContinuousMap.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
        rw [hγ s hs]
        refine congrArg c (Prod.ext ?_ ?_) <;> simp [SingularCochain.clampI_one]
    have hbot : seg G ((0, 0) : ℝ × ℝ) (0, 1) =
        seg (W.inEnd.comp ((exteriorIncl S).comp (longitudeLoop S))) 0 1 :=
      seg_congr fun s _ => by
        simp only [ContinuousMap.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
        rw [inEnd_eq hS]
        refine congrArg c (Prod.ext ?_ ?_) <;> simp [SingularCochain.clampI_zero]
    rw [map_sub, singularChainBoundary_single_tri G, singularChainBoundary_single_tri G, hside,
      htop, hbot]
    abel

/-- The value of a coboundary on a chain with boundary the difference of two segments. -/
theorem linearCombination_coboundary_of_boundary {A : singularChain W.carrier 2}
    {σ τ : (TopCat.toSSet.obj (TopCat.of W.carrier)) _⦋1⦌}
    (hA : singularChainBoundary W.carrier 2 A = Finsupp.single σ 1 - Finsupp.single τ 1)
    (η : singularCochain W.carrier ℚ 1) :
    Finsupp.linearCombination ℤ (singularCoboundary ℚ W.carrier ℚ 1 η) A = η σ - η τ := by
  refine (linearCombination_singularCoboundaryTo (R := ℚ) 2 η A).trans ?_
  rw [hA, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul]

/-- A closed one-cochain of a closed disc has value zero on the circle. -/
theorem apply_circle_eq_zero {f : singularCochain ↥(closedBall (0 : Plane) 1) ℚ 1}
    (hf : singularCoboundary ℚ ↥(closedBall (0 : Plane) 1) ℚ 1 f = 0)
    (L : C(ℝ, ↥(closedBall (0 : Plane) 1))) (hL : L 0 = L 1) : f (seg L 0 1) = 0 := by
  have hφ : f ∈ SingularCochain.oneCocycles ↥(closedBall (0 : Plane) 1) ℚ := by
    have h1 : f ∈ singularCocyclesB ℚ ↥(closedBall (0 : Plane) 1) ℚ 1 := by
      rw [mem_singularCocycles_iff]; exact hf
    rwa [singularCocycles_one_eq] at h1
  let γ : C(unitInterval, ↥(closedBall (0 : Plane) 1)) :=
    L.comp ⟨Subtype.val, continuous_subtype_val⟩
  have e : seg L 0 1 = seg (((ContinuousMap.id _).comp γ).comp SingularCochain.clampI) 0 1 :=
    seg_congr fun s hs => by
      simp only [ContinuousMap.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
      rw [show SingularCochain.clampI s = ⟨s, hs⟩ from SingularCochain.clampI_coe ⟨s, hs⟩]
      rfl
  rw [e]
  exact map_seg_eq_zero_of_convex hφ (convex_closedBall (0 : Plane) 1) (ContinuousMap.id _) γ hL

/-- **The square of a rational class of the trace.** -/
theorem mul_cupSquare_eq_neg_sq
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {a : ℚ}
    (ha : ∀ g : singularCochain ↥(sphereExterior S) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior S) ℚ 1 g = 0 →
        g (seg (longitudeLoop S) 0 1) = a * g (seg (meridianLoop S) 0 1))
    (ψ : relativeCocycles ℚ W.carrier ℚ (∅ : Set W.carrier) 2)
    {ζM : singularCochain M.carrier ℚ 1}
    (hζM : singularCoboundary ℚ M.carrier ℚ 1 ζM = singularCochainMap ℚ ℚ 2 W.inEnd ψ.1)
    {ζN : singularCochain N.carrier ℚ 1}
    (hζN : singularCoboundary ℚ N.carrier ℚ 1 ζN = singularCochainMap ℚ ℚ 2 W.outEnd ψ.1)
    (γ : C(ℝ, N.carrier))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, W.outEnd (γ t) = c ((longitudeLoop S t : M.carrier), 1))
    {A : singularChain W.carrier 2} (hA : A ∈ singularChainsIn W.carrier (range c) 2)
    (hAb : singularChainBoundary W.carrier 2 A =
      Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
        Finsupp.single (seg (W.inEnd.comp ((exteriorIncl S).comp (longitudeLoop S))) 0 1) 1)
    {q : ℚ} (hq : FloerAnalysis.IsCupSquare W.orientation (Submodule.Quotient.mk ψ) q) :
    a * q = -(ζN (seg γ 0 1) - ζM (seg ((exteriorIncl S).comp (longitudeLoop S)) 0 1) -
      Finsupp.linearCombination ℤ ψ.1 A) ^ 2 := by
  obtain ⟨z, φ, hz, hφψ, hqv⟩ := hq
  obtain ⟨O, hO, hbO, hrep⟩ := Manifold.exists_isOpen_forall_exists_isVanishingOn
    (m := 3) (M := W.carrier) ℚ ℚ 2
  obtain ⟨φ', hφ', hxO⟩ := hrep (Submodule.Quotient.mk φ)
  set x : singularCochain W.carrier ℚ 2 := φ'.1
  have hx : singularCoboundary ℚ W.carrier ℚ 2 x = 0 := φ'.2.2
  -- the class of `x` is that of `ψ`
  obtain ⟨η, hη⟩ : ∃ η, x = ψ.1 + singularCoboundary ℚ W.carrier ℚ 1 η := by
    have h1 := hφψ
    rw [← hφ', relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at h1
    obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 h1
    refine ⟨η, ?_⟩
    have h2 : singularCoboundary ℚ W.carrier ℚ 1 η =
        singularCochainMap ℚ ℚ 2 (ContinuousMap.id W.carrier) x - ψ.1 := hη
    rw [singularCochainMap_id, LinearMap.id_apply] at h2
    rw [h2]; abel
  have hqx : q = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 x x) z :=
    hqv.trans (FloerAnalysis.cupValue_eq_of_mk_eq hz hz hφ'.symm)
  have hxin : IsVanishingOn x (range W.inEnd) :=
    hxO.mono (range_subset_iff.2 fun y => hbO (inEnd_mem_boundary y))
  have hxout : IsVanishingOn x (range W.outEnd) :=
    hxO.mono (range_subset_iff.2 fun y => hbO (outEnd_mem_boundary y))
  have pull : ∀ {X : Type} [TopologicalSpace X] (f : C(X, W.carrier)),
      (∀ p, f p ∈ O) → singularCochainMap ℚ ℚ 2 f x = 0 := fun f hf => funext fun σ => by
    rw [singularCochainMap_apply]
    exact hxO _ fun _ => hf _
  -- the primitives on the ends
  set l : C(ℝ, M.carrier) := (exteriorIncl S).comp (longitudeLoop S)
  have hl01 : longitudeLoop S 0 = longitudeLoop S 1 := Subtype.ext (by
    simp [longitudeLoop, show circlePoint 1 = circlePoint 0 by
      rw [← circlePoint_add_one 0, zero_add]])
  have hγ01 : γ 0 = γ 1 := by
    refine W.isClosedEmbedding_outCollar_zero.injective ?_
    show W.outEnd (γ 0) = W.outEnd (γ 1)
    rw [hγ 0 (left_mem_Icc.2 zero_le_one), hγ 1 (right_mem_Icc.2 zero_le_one), hl01]
  set so := seg (W.outEnd.comp γ) 0 1 with hso
  set si := seg (W.inEnd.comp l) 0 1 with hsi
  have hMl : ζM (seg l 0 1) = -η si := by
    have hc' : singularCoboundary ℚ M.carrier ℚ 1 (singularCochainMap ℚ ℚ 1 W.inEnd η + ζM) = 0 := by
      rw [map_add, ← singularCochainMap_singularCoboundary ℚ ℚ 1 W.inEnd η, hζM, ← map_add,
        add_comm _ ψ.1, ← hη]
      exact pull W.inEnd fun y => hbO (inEnd_mem_boundary y)
    have h0 := map_seg_eq_zero_of_isRationalHomologySphere hM
      (mem_oneCocycles_comap (R := ℚ) (ContinuousMap.id M.carrier) (Z := univ) (fun _ => mem_univ _)
        (fun σ _ => congrFun hc' σ)) l (congrArg (exteriorIncl S) hl01)
    rw [singularCochainMap_id, LinearMap.id_apply, Pi.add_apply, singularCochainMap_apply,
      map_seg_apply] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hNl : ζN (seg γ 0 1) = -η so := by
    have hc' : singularCoboundary ℚ N.carrier ℚ 1 (singularCochainMap ℚ ℚ 1 W.outEnd η + ζN) = 0 := by
      rw [map_add, ← singularCochainMap_singularCoboundary ℚ ℚ 1 W.outEnd η, hζN, ← map_add,
        add_comm _ ψ.1, ← hη]
      exact pull W.outEnd fun y => hbO (outEnd_mem_boundary y)
    have h0 := map_seg_eq_zero_of_isRationalHomologySphere hN
      (mem_oneCocycles_comap (R := ℚ) (ContinuousMap.id N.carrier) (Z := univ) (fun _ => mem_univ _)
        (fun σ _ => congrFun hc' σ)) γ hγ01
    rw [singularCochainMap_id, LinearMap.id_apply, Pi.add_apply, singularCochainMap_apply,
      map_seg_apply] at h0
    exact eq_neg_of_add_eq_zero_right h0
  set X := Finsupp.linearCombination ℤ x A with hX
  have hψA : Finsupp.linearCombination ℤ ψ.1 A = X - (η so - η si) := by
    rw [hX, ← linearCombination_coboundary_of_boundary hAb η, hη, linearCombination_add_cochain,
      add_sub_cancel_right]
  have hΛ : ζN (seg γ 0 1) - ζM (seg l 0 1) - Finsupp.linearCombination ℤ ψ.1 A = -X := by
    rw [hNl, hMl, hψA]; ring
  -- on the cylinder
  obtain ⟨K, hK0, hKd⟩ := exists_primitive_cylinder hS hx hxin
  let top : C(↥(sphereExterior S), M.carrier × unitInterval) :=
    ⟨fun p => ((p : M.carrier), 1), continuous_subtype_val.prodMk continuous_const⟩
  set g := singularCochainMap ℚ ℚ 1 top K
  have hg : singularCoboundary ℚ ↥(sphereExterior S) ℚ 1 g = 0 := by
    obtain ⟨f, hf⟩ := exists_exteriorMap hS
    rw [← singularCochainMap_singularCoboundary ℚ ℚ 1 top K, hKd]
    funext σ
    rw [singularCochainMap_apply, singularCochainMap_apply]
    exact hxout _ fun _ => ⟨f _, hf _⟩
  set e := g (seg (meridianLoop S) 0 1)
  have hXe : X = a * e := by
    have hKext : IsVanishingOn
        (x - singularCoboundary ℚ W.carrier ℚ 1
          (singularCochainExtend ℚ ℚ 1 (cylinderMap hS) K)) (range c) := fun σ hσ => by
      let em := hS.1.isEmbedding.toHomeomorph
      let τ : (TopCat.toSSet.obj (TopCat.of (M.carrier × unitInterval))) _⦋2⦌ :=
        ofMap ⟨fun s => em.symm ⟨toMap σ s, hσ s⟩,
          em.symm.continuous.comp ((map_continuous _).subtype_mk _)⟩
      have hτ : (TopCat.toSSet.map (TopCat.ofHom (cylinderMap hS))).app (op ⦋2⦌) τ = σ :=
        ext_toMap fun s => congrArg Subtype.val (em.apply_symm_apply ⟨toMap σ s, hσ s⟩)
      have h2 : singularCochainMap ℚ ℚ 2 (cylinderMap hS) (x - singularCoboundary ℚ W.carrier ℚ 1
          (singularCochainExtend ℚ ℚ 1 (cylinderMap hS) K)) = 0 := by
        rw [map_sub, singularCochainMap_singularCoboundary ℚ ℚ 1 (cylinderMap hS),
          singularCochainMap_singularCochainExtend 1 (cylinderMap hS) hS.1.injective, hKd, sub_self]
      rw [← hτ]
      exact (singularCochainMap_apply ℚ ℚ 2 (cylinderMap hS) _ τ).symm.trans (congrFun h2 τ)
    have h0 := hKext.linearCombination_eq_zero hA
    rw [linearCombination_sub_cochain, sub_eq_zero,
      linearCombination_coboundary_of_boundary hAb] at h0
    let topL : C(ℝ, M.carrier × unitInterval) := top.comp (longitudeLoop S)
    let botL : C(ℝ, M.carrier × unitInterval) :=
      ⟨fun t => (l t, 0), l.continuous.prodMk continuous_const⟩
    have eo : so = seg ((cylinderMap hS).comp topL) 0 1 := seg_congr fun s hs => by
      simp only [ContinuousMap.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
      exact hγ s hs
    have ei : si = seg ((cylinderMap hS).comp botL) 0 1 := seg_congr fun s _ => inEnd_eq hS _
    rw [eo, ei, ← map_seg_apply (cylinderMap hS) topL, ← map_seg_apply (cylinderMap hS) botL,
      singularCochainExtend_apply_map 1 _ hS.1.injective,
      singularCochainExtend_apply_map 1 _ hS.1.injective,
      hK0 (seg botL 0 1) (fun s => ⟨mem_univ _, rfl⟩), sub_zero] at h0
    have e3 : g (seg (longitudeLoop S) 0 1) = K (seg topL 0 1) := by
      show singularCochainMap ℚ ℚ 1 top K _ = _
      rw [singularCochainMap_apply, map_seg_apply]
    rw [hX, h0, ← e3]
    exact ha g hg
  -- concentrate on the middle disc
  obtain ⟨w₂, η₁, hw, hwZ, hxw⟩ := exists_vanishing_off_middleDisc hS hx hxin
  have hη₁in : η₁ si = 0 := by
    have hc' : singularCoboundary ℚ M.carrier ℚ 1 (singularCochainMap ℚ ℚ 1 W.inEnd η₁) = 0 := by
      rw [← singularCochainMap_singularCoboundary ℚ ℚ 1 W.inEnd η₁]
      have h0 := pull W.inEnd fun y => hbO (inEnd_mem_boundary y)
      rw [hxw, map_add] at h0
      refine (eq_neg_of_add_eq_zero_right h0).trans (funext fun σ => ?_)
      show -(singularCochainMap ℚ ℚ 2 W.inEnd w₂ σ) = 0
      rw [singularCochainMap_apply, hwZ _ fun _ => inEnd_mem_middleCompl hS _, neg_zero]
    have h0 := map_seg_eq_zero_of_isRationalHomologySphere hM
      (mem_oneCocycles_comap (R := ℚ) (ContinuousMap.id M.carrier) (Z := univ) (fun _ => mem_univ _)
        (fun σ _ => congrFun hc' σ)) l (congrArg (exteriorIncl S) hl01)
    rw [singularCochainMap_id, LinearMap.id_apply, singularCochainMap_apply, map_seg_apply] at h0
    exact h0
  have hXη : X = η₁ so := by
    rw [hX, hxw, linearCombination_add_cochain,
      (hwZ.mono (range_subset_middleCompl hS)).linearCombination_eq_zero hA, zero_add,
      linearCombination_coboundary_of_boundary hAb, hη₁in, sub_zero]
  have hqw : q = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 w₂ x) z := by
    obtain ⟨θ, hθ, hθd⟩ := exists_coboundaryTo_eq_cochainCup_left (LinearMap.mul ℚ ℚ)
      (S := (∅ : Set W.carrier)) (T := (𝓡∂ 4).boundary W.carrier)
      (φ := singularCoboundary ℚ W.carrier ℚ 1 η₁) (ψ := x)
      (mem_relativeCoboundaries_succ_iff.2 ⟨η₁, mem_relativeCochains_iff_forall.2
        fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, rfl⟩) φ'.2
    have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2
        (singularCoboundary ℚ W.carrier ℚ 1 η₁) x) z = 0 := by
      rw [← hθd]
      refine (linearCombination_singularCoboundaryTo (R := ℚ) (1 + 1 + 2) θ z).trans ?_
      exact linearCombination_eq_zero_of_mem_relativeCochains hθ.2 hz.2.1
    have e2 : cochainCup (LinearMap.mul ℚ ℚ) 2 2 x x =
        cochainCup (LinearMap.mul ℚ ℚ) 2 2 w₂ x +
          cochainCup (LinearMap.mul ℚ ℚ) 2 2 (singularCoboundary ℚ W.carrier ℚ 1 η₁) x := by
      conv_lhs => arg 1; rw [hxw]
      rw [map_add, LinearMap.add_apply]
    rw [hqx, e2, linearCombination_add_cochain, h0, add_zero]
  obtain ⟨r, hr, hrO⟩ := exists_radius hS hO hbO
  have hbox := linearCombination_cochainCup_handle hS hz hO hbO hr hrO hw hwZ hx hxO
  let qO : ↥fullHandle := ⟨(0, unitVector),
    mem_closedBall_self zero_le_one, circlePoint_mem_closedBall 0⟩
  let qZ : ↥fullHandle := ⟨(unitVector, 0),
    circlePoint_mem_closedBall 0, mem_closedBall_self zero_le_one⟩
  have hqO : h qO ∈ O := hrO _ qO.2 (by
    show r ≤ ‖unitVector‖
    rw [norm_unitVector]; exact hr.2.le)
  have hqZ : h qZ ∈ middleCompl h :=
    handle_mem_middleCompl hS qZ.2 (ne_zero_of_mem_unit_sphere (circlePoint 0))
  obtain ⟨θw, hθw⟩ := exists_primitive_handle hS hw qZ (hwZ.mono (singleton_subset_iff.2 hqZ))
  obtain ⟨θx, hθx⟩ := exists_primitive_handle hS hx qO (hxO.mono (singleton_subset_iff.2 hqO))
  have vw : IsVanishingOn (singularCoboundary ℚ ↥fullHandle ℚ 1 θw) offDisc := fun σ hσ => by
    rw [hθw, singularCochainMap_apply]
    exact hwZ _ fun s => handle_mem_middleCompl hS (toMap σ s).2 (hσ s)
  have vx : IsVanishingOn (singularCoboundary ℚ ↥fullHandle ℚ 1 θx) (outerPart r) := fun σ hσ => by
    rw [hθx, singularCochainMap_apply]
    exact hxO _ fun s => hrO _ (toMap σ s).2 (hσ s)
  have push : ∀ (G : C(Plane, ↥fullHandle)) (P : Fin 3 → Plane) (y : singularCochain W.carrier ℚ 2),
      y (affineSimplex ((fullHandleMap hS).comp G) P) =
        singularCochainMap ℚ ℚ 2 (fullHandleMap hS) y (affineSimplex G P) := fun G P y => by
    rw [singularCochainMap_apply]
    exact congrArg y (ext_toMap fun _ => rfl)
  rw [push (frontMap hr) _ w₂, push (backMap hr) _ x, push (backMap hr) _ x, ← hθw, ← hθx, singularCoboundary_frontMap hr vw,
    singularCoboundary_backMap hr vx] at hbox
  -- the rim
  have hP : θw (seg rimLoop 0 1) = -X := by
    let D : C(↥(closedBall (0 : Plane) 1), ↥fullHandle) :=
      ⟨fun u => ⟨((u : Plane), unitVector), u.2, circlePoint_mem_closedBall 0⟩,
        (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
    let f := singularCochainMap ℚ ℚ 1 D (θw + singularCochainMap ℚ ℚ 1 (fullHandleMap hS) η₁)
    have hf : singularCoboundary ℚ ↥(closedBall (0 : Plane) 1) ℚ 1 f = 0 := by
      rw [← singularCochainMap_singularCoboundary ℚ ℚ 1 D, map_add, hθw,
        ← singularCochainMap_singularCoboundary ℚ ℚ 1 (fullHandleMap hS), ← map_add, ← hxw]
      funext σ
      rw [singularCochainMap_apply, singularCochainMap_apply]
      exact hxout _ fun s => handle_mem_range_outEnd hS (toMap σ s).2
        (mem_sphere_zero_iff_norm.2 norm_unitVector)
    let L : C(ℝ, ↥(closedBall (0 : Plane) 1)) :=
      ⟨fun t => ⟨circlePoint t, circlePoint_mem_closedBall t⟩,
        (continuous_subtype_val.comp continuous_circlePoint).subtype_mk _⟩
    have h0 : f (seg L 0 1) = 0 := apply_circle_eq_zero hf L (Subtype.ext (by
      simp [L, show circlePoint 1 = circlePoint 0 by rw [← circlePoint_add_one 0, zero_add]]))
    simp only [f, map_add, Pi.add_apply, singularCochainMap_apply, map_seg_apply] at h0
    have e1 : seg (D.comp L) 0 1 = seg rimLoop 0 1 := seg_congr fun s _ => rfl
    have e2 : seg ((fullHandleMap hS).comp (D.comp L)) 0 1 = so := seg_congr fun s hs => by
      simp only [ContinuousMap.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
      exact (rim_eq hS s).trans (hγ s hs).symm
    rw [e1, e2] at h0
    rw [hXη]
    exact eq_neg_of_add_eq_zero_left h0
  -- the core
  have hE : θx (seg coreLoop 0 1) = e := by
    let D : C(↥(closedBall (0 : Plane) 1), ↥fullHandle) :=
      ⟨fun v => ⟨(unitVector, (v : Plane)), circlePoint_mem_closedBall 0, v.2⟩,
        (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
    let Dc : C(↥(closedBall (0 : Plane) 1), M.carrier × unitInterval) :=
      ⟨fun v => (S.toFun (circlePoint 0, v), 1),
        ((continuous_framedCircle S).comp (continuous_const.prodMk continuous_id)).prodMk
          continuous_const⟩
    let f := singularCochainMap ℚ ℚ 1 D θx - singularCochainMap ℚ ℚ 1 Dc K
    have hf : singularCoboundary ℚ ↥(closedBall (0 : Plane) 1) ℚ 1 f = 0 := by
      rw [map_sub, ← singularCochainMap_singularCoboundary ℚ ℚ 1 D,
        ← singularCochainMap_singularCoboundary ℚ ℚ 1 Dc, hθx, hKd, sub_eq_zero]
      funext σ
      simp only [singularCochainMap_apply]
      exact congrArg x (ext_toMap fun s => apply_attach hS (circlePoint 0) (toMap σ s))
    let L : C(ℝ, ↥(closedBall (0 : Plane) 1)) :=
      ⟨fun t => ⟨circlePoint t, circlePoint_mem_closedBall t⟩,
        (continuous_subtype_val.comp continuous_circlePoint).subtype_mk _⟩
    have h0 : f (seg L 0 1) = 0 := apply_circle_eq_zero hf L (Subtype.ext (by
      simp [L, show circlePoint 1 = circlePoint 0 by rw [← circlePoint_add_one 0, zero_add]]))
    simp only [f, Pi.sub_apply, singularCochainMap_apply, map_seg_apply, sub_eq_zero] at h0
    have e1 : seg (D.comp L) 0 1 = seg coreLoop 0 1 := seg_congr fun s _ => rfl
    have e2 : seg (Dc.comp L) 0 1 = seg (top.comp (meridianLoop S)) 0 1 :=
      seg_congr fun s _ => rfl
    have e3 : e = K (seg (top.comp (meridianLoop S)) 0 1) := by
      show singularCochainMap ℚ ℚ 1 top K _ = _
      rw [singularCochainMap_apply, map_seg_apply]
    rw [e1, e2, ← e3] at h0
    exact h0
  rw [hP, hE, ← hqw] at hbox
  rw [hΛ, hbox, hXe]
  ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

end
