/-
Classes of the trace of a framed link in terms of closed cochains of the link exterior.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Handles.Realise
import Canon.Lemmas.FloerTheory.CobordismDegree.Link.TwoHandles
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.CupSquare

/-!
# The classes of the trace of a framed link on the exterior

A class of the trace `W` relative to its boundary has a primitive on the cylinder that vanishes on
the bottom; on the exterior of the link at the top this primitive is a closed cochain, a *trace* of
the class.  Every closed cochain of the exterior is a trace, and the cup product is a sum over the
components of products of values on longitudes and meridians.

## Main definitions

* `FloerTheory.CobordismDegree.IsLinkBordism.longitude`, `meridian`: the loops of a component.
* `FloerTheory.CobordismDegree.IsLinkBordism.IsTrace`: traces of a cochain.

## Main results

* `FloerTheory.CobordismDegree.IsLinkBordism.IsTrace.linearCombination_cochainCup`: the cup product.
* `FloerTheory.CobordismDegree.IsLinkBordism.exists_isTrace_of_closed`: closed cochains are traces.
-/

open Set Metric Filter Topology AlgebraicTopology CategoryTheory Simplicial Opposite
open SingularSimplex
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {n : ℕ}
  {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin n → Plane × Plane → W.carrier}
  {R : Type} [CommRing R]

namespace IsLinkBordism

/-- The points `S (u, v)` with `v` a unit vector are in the exterior. -/
theorem toFun_mem_linkExterior (hS : IsLinkBordism S W c h) (a : Fin n)
    (u : sphere (0 : Plane) 1) {v : closedBall (0 : Plane) 1} (hv : ‖(v : Plane)‖ = 1) :
    (S a).toFun (u, v) ∈ linkExterior S := by
  intro hn
  obtain ⟨b, p, hp, hpe⟩ := mem_iUnion.1 hn
  obtain rfl := hS.eq_of_toFun_eq hpe
  rw [(S b).injective' hpe] at hp
  exact (lt_of_le_of_lt hv.ge hp).false

/-- The loop `t ↦ S (e t, v₀)` of the exterior. -/
def longitude (hS : IsLinkBordism S W c h) (a : Fin n) : C(ℝ, ↥(linkExterior S)) :=
  ⟨fun t => ⟨(S a).toFun (circlePoint t, ⟨unitVector, circlePoint_mem_closedBall 0⟩),
    hS.toFun_mem_linkExterior a _ norm_unitVector⟩,
    Continuous.subtype_mk ((continuous_framedCircle (S a)).comp
      (continuous_circlePoint.prodMk continuous_const)) _⟩

/-- The loop `t ↦ S (u₀, e t)` of the exterior. -/
def meridian (hS : IsLinkBordism S W c h) (a : Fin n) : C(ℝ, ↥(linkExterior S)) :=
  ⟨fun t => ⟨(S a).toFun (circlePoint 0, ⟨circlePoint t, circlePoint_mem_closedBall t⟩),
    hS.toFun_mem_linkExterior a _ (norm_eq_of_mem_sphere (circlePoint t))⟩,
    Continuous.subtype_mk ((continuous_framedCircle (S a)).comp (continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_circlePoint).subtype_mk _))) _⟩

/-- The exterior at the top of the cylinder. -/
def exteriorTop (hS : IsLinkBordism S W c h) : C(↥(linkExterior S), ↥(range c)) :=
  ⟨fun x => ⟨c ((x : M.carrier), 1), mem_range_self _⟩,
    (hS.1.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩

/-- The first loop of a handle is the longitude at the top of the cylinder. -/
theorem rim_eq (hS : IsLinkBordism S W c h) (a : Fin n) :
    hS.isTwoHandles.rim a = hS.exteriorTop.comp (hS.longitude a) :=
  ContinuousMap.ext fun t => Subtype.ext
    (hS.apply_attach a (circlePoint t) ⟨unitVector, circlePoint_mem_closedBall 0⟩)

/-- The second loop of a handle is the meridian at the top of the cylinder. -/
theorem core_eq (hS : IsLinkBordism S W c h) (a : Fin n) :
    hS.isTwoHandles.core a = hS.exteriorTop.comp (hS.meridian a) :=
  ContinuousMap.ext fun t => Subtype.ext
    (hS.apply_attach a (circlePoint 0) ⟨circlePoint t, circlePoint_mem_closedBall t⟩)

/-- The exterior at the top of the cylinder is in the boundary. -/
theorem exteriorTop_mem_boundary (hS : IsLinkBordism S W c h) (x : ↥(linkExterior S)) :
    (hS.exteriorTop x : W.carrier) ∈ (𝓡∂ 4).boundary W.carrier := by
  obtain ⟨f, hf⟩ := hS.exists_exteriorMap
  show c ((x : M.carrier), 1) ∈ _
  rw [← hf x]
  exact outEnd_mem_boundary _

/-- The cochain `g` of the exterior is a *trace* of the cochain `w` of `W`: some primitive of `w` on
the cylinder vanishes on the bottom and is `g` on the exterior at the top. -/
def IsTrace (hS : IsLinkBordism S W c h) (w : singularCochain W.carrier R 2)
    (g : singularCochain ↥(linkExterior S) R 1) : Prop :=
  ∃ K : singularCochain ↥(range c) R 1, IsVanishingOn K {p | (p : W.carrier) ∈ range W.inEnd} ∧
    singularCoboundary R ↥(range c) R 1 K =
      singularCochainMap R R 2 ((ContinuousMap.id W.carrier).restrict (range c)) w ∧
    singularCochainMap R R 1 hS.exteriorTop K = g

/-- The points of the cylinder in the boundary are at the bottom, or at the top in the exterior. -/
theorem eq_zero_or_of_mem_boundary (hS : IsLinkBordism S W c h) {x : M.carrier} {t : unitInterval}
    (hb : c (x, t) ∈ (𝓡∂ 4).boundary W.carrier) : t = 0 ∨ t = 1 ∧ x ∈ linkExterior S := by
  obtain ⟨g, i, U, hg, -, -, -, -, hU, hcore, -, hout, houtS⟩ := hS.exists_beltCharts
  rw [← W.range_sumElim_ends] at hb
  obtain ⟨x' | y, hxy⟩ := hb
  · exact Or.inl (congrArg Prod.snd (hS.1.injective ((hS.inEnd_eq x').symm.trans hxy))).symm
  · right
    have hy : W.outEnd y = c (x, t) := hxy
    by_cases hyU : y ∈ U
    · by_cases hS' : ∃ b, i y ∈ range (S b).toFun
      · obtain ⟨b, ⟨u, w⟩, hp⟩ := hS'
        have hw : (w : Plane) ≠ 0 := fun h0 => hcore y hyU b
          ⟨u, (congrArg (fun w => (S b).toFun (u, w)) (Subtype.ext h0.symm)).trans hp⟩
        have e := houtS b y hyU _ hp
        have hq : (‖(w : Plane)‖ • (u : Plane), ‖(w : Plane)‖⁻¹ • (w : Plane)) ∈ fullHandle := by
          refine ⟨?_, ?_⟩
          · rw [mem_closedBall_zero_iff, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
            exact mem_closedBall_zero_iff.1 w.2
          · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
        have h1 : ‖(w : Plane)‖ = 1 := by
          have h2 := hS.2.2.2.2.2.2.1 b (x, t) _ hq (hy.symm.trans e)
          rwa [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one] at h2
        simp only [h1, one_smul, inv_one] at e
        have e2 := hS.1.injective (hy.symm.trans (e.trans (hS.apply_attach b u w)))
        rw [Prod.mk.injEq] at e2
        rw [e2.1]
        exact ⟨e2.2, hS.toFun_mem_linkExterior b u h1⟩
      · have e2 := hS.1.injective (hy.symm.trans (hout y hyU fun b hb => hS' ⟨b, hb⟩))
        rw [Prod.mk.injEq] at e2
        refine ⟨e2.2, fun hn => hS' ?_⟩
        obtain ⟨b, p, -, hp⟩ := mem_iUnion.1 hn
        exact ⟨b, p, hp.trans e2.1⟩
    · obtain ⟨b, v, rfl⟩ := hU y hyU
      have hq : ((0 : Plane), (v : Plane)) ∈ openHandle :=
        ⟨mem_ball_self one_pos, sphere_subset_closedBall v.2⟩
      exact (hS.handle_notMem_range b hq
        ⟨(x, t), hy.symm.trans (hg b 0 (mem_ball_self one_pos) v).1⟩).elim

/-- A cocycle which vanishes on the incoming end has a trace on the exterior. -/
theorem exists_isTrace (hS : IsLinkBordism S W c h) {w : singularCochain W.carrier R 2}
    (hw : singularCoboundary R W.carrier R 2 w = 0) (hwM : IsVanishingOn w (range W.inEnd)) :
    ∃ g, hS.IsTrace w g := by
  let cyl : C(M.carrier × unitInterval, W.carrier) := ⟨c, hS.1.continuous⟩
  let e := hS.1.isEmbedding.toHomeomorph
  let e' : C(↥(range c), M.carrier × unitInterval) := ⟨e.symm, e.symm.continuous⟩
  have he' : cyl.comp e' = (ContinuousMap.id W.carrier).restrict (range c) :=
    ContinuousMap.ext fun p => congrArg Subtype.val (e.apply_symm_apply p)
  have hφ : singularCochainMap R R 2 cyl w ∈
      relativeCocycles R (M.carrier × unitInterval) R (univ ×ˢ {0}) 2 := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
    · rw [singularCochainMap_apply]
      refine hwM _ fun s => ⟨(toMap σ s).1, (hS.inEnd_eq _).trans ?_⟩
      rw [← show (toMap σ s).2 = 0 from (hσ s).2]
      rfl
    · rw [← singularCochainMap_singularCoboundary R R 2 cyl w, hw, map_zero]
  have := subsingleton_cylinder (M := M) R R 2
  obtain ⟨K, hK, hKd⟩ := mem_relativeCoboundaries_succ_iff.1
    (mem_relativeCoboundaries_of_subsingleton hφ)
  refine ⟨_, singularCochainMap R R 1 e' K, fun σ hσ => ?_, ?_, rfl⟩
  · rw [singularCochainMap_apply]
    refine mem_relativeCochains_iff_forall.1 hK _ fun s => ⟨mem_univ _, ?_⟩
    obtain ⟨x, hx⟩ := hσ s
    show (e.symm (toMap σ s)).2 = 0
    rw [show e.symm (toMap σ s) = (x, 0) from e.symm_apply_eq.2
      (Subtype.ext (hx.symm.trans (hS.inEnd_eq x)))]
  · rw [← singularCochainMap_singularCoboundary, hKd, singularCochainMap_map, he']

/-- The trace of a sum is the sum of the traces. -/
theorem IsTrace.add {hS : IsLinkBordism S W c h} {w w' : singularCochain W.carrier R 2}
    {g g' : singularCochain ↥(linkExterior S) R 1} (hg : hS.IsTrace w g) (hg' : hS.IsTrace w' g') :
    hS.IsTrace (w + w') (g + g') := by
  obtain ⟨K, hK0, hK, rfl⟩ := hg
  obtain ⟨L, hL0, hL, rfl⟩ := hg'
  exact ⟨K + L, hK0.add hL0, by rw [map_add, map_add, hK, hL], map_add _ _ _⟩

/-- The trace of a multiple is the multiple of the trace. -/
theorem IsTrace.smul {hS : IsLinkBordism S W c h} {w : singularCochain W.carrier R 2}
    {g : singularCochain ↥(linkExterior S) R 1} (r : R) (hg : hS.IsTrace w g) :
    hS.IsTrace (r • w) (r • g) := by
  obtain ⟨K, hK0, hK, rfl⟩ := hg
  exact ⟨r • K, hK0.smul r, by rw [map_smul, map_smul, hK], map_smul _ _ _⟩

/-- The trace of a cocycle relative to the boundary is closed. -/
theorem IsTrace.coboundary_eq_zero {hS : IsLinkBordism S W c h}
    {w : singularCochain W.carrier R 2} {g : singularCochain ↥(linkExterior S) R 1}
    (hg : hS.IsTrace w g) (hw : IsVanishingOn w ((𝓡∂ 4).boundary W.carrier)) :
    singularCoboundary R _ R 1 g = 0 := by
  obtain ⟨K, -, hK, rfl⟩ := hg
  rw [← singularCochainMap_singularCoboundary, hK, singularCochainMap_map]
  funext σ
  rw [singularCochainMap_apply]
  exact hw _ fun s => hS.exteriorTop_mem_boundary _

/-- **The cup product of two classes of the trace of a framed link.** -/
theorem IsTrace.linearCombination_cochainCup {hS : IsLinkBordism S W c h}
    {z : singularChain W.carrier (2 + 2)} (hz : Manifold.IsFundamentalCycle W.orientation z)
    {w x : relativeCocycles R W.carrier R ((𝓡∂ 4).boundary W.carrier) 2}
    {g f : singularCochain ↥(linkExterior S) R 1} (hg : hS.IsTrace w.1 g) (hf : hS.IsTrace x.1 f) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w.1 x.1) z =
      -∑ a, g (seg (hS.longitude a) 0 1) * f (seg (hS.meridian a) 0 1) := by
  obtain ⟨K, -, hK, rfl⟩ := hg
  obtain ⟨L, -, hL, rfl⟩ := hf
  rw [hS.isTwoHandles.linearCombination_cochainCup hz w x hK hL]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  rw [hS.rim_eq, hS.core_eq, singularCochainMap_apply, singularCochainMap_apply, map_seg_apply,
    map_seg_apply]

/-- **Every closed cochain of the exterior is a trace.** -/
theorem exists_isTrace_of_closed (hS : IsLinkBordism S W c h)
    {g : singularCochain ↥(linkExterior S) R 1} (hg : singularCoboundary R _ R 1 g = 0) :
    ∃ w : relativeCocycles R W.carrier R ((𝓡∂ 4).boundary W.carrier) 2, hS.IsTrace w.1 g := by
  have hinj : Function.Injective hS.exteriorTop := fun x y e => Subtype.ext
    (congrArg Prod.fst (hS.1.injective (congrArg Subtype.val e)))
  have hemb : IsEmbedding hS.exteriorTop :=
    (hS.1.isEmbedding.toHomeomorph.isEmbedding.comp
      ((isEmbedding_prodMkLeft (1 : unitInterval)).comp IsEmbedding.subtypeVal))
  set K := singularCochainExtend R R 1 hS.exteriorTop g
  have hKg : singularCochainMap R R 1 hS.exteriorTop K = g :=
    singularCochainMap_singularCochainExtend 1 _ hinj g
  have hK0 : IsVanishingOn K {p | (p : W.carrier) ∈ range W.inEnd} := fun σ hσ => by
    refine singularCochainExtend_apply_of_not_exists 1 _ g σ ?_
    rintro ⟨τ, rfl⟩
    obtain ⟨x, hx⟩ := hσ (stdSimplex.vertex 0)
    have e := hS.1.injective ((hS.inEnd_eq x).symm.trans hx)
    exact zero_ne_one (congrArg Prod.snd e)
  have hK : IsVanishingOn (singularCoboundary R ↥(range c) R 1 K)
      {p | (p : W.carrier) ∈ (𝓡∂ 4).boundary W.carrier} := fun σ hσ => by
    have : PreconnectedSpace (stdSimplex ℝ (Fin (2 + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
    let e := hS.1.isEmbedding.toHomeomorph
    have he : ∀ s, c (e.symm (toMap σ s)) = toMap σ s := fun s =>
      congrArg Subtype.val (e.apply_symm_apply (toMap σ s))
    have h2 : Continuous fun s => (e.symm (toMap σ s)).2 :=
      continuous_snd.comp (e.symm.continuous.comp (toMap σ).continuous)
    have hcase : ∀ s, (e.symm (toMap σ s)).2 = 0 ∨
        (e.symm (toMap σ s)).2 = 1 ∧ (e.symm (toMap σ s)).1 ∈ linkExterior S := fun s =>
      hS.eq_zero_or_of_mem_boundary (by rw [Prod.mk.eta, he]; exact hσ s)
    have hclopen : IsClopen {s | (e.symm (toMap σ s)).2 = 0} := by
      refine ⟨isClosed_singleton.preimage h2, ?_⟩
      rw [show {s | (e.symm (toMap σ s)).2 = 0} = {s | (e.symm (toMap σ s)).2 = 1}ᶜ from
        Set.ext fun s => ⟨fun h0 h1 => zero_ne_one (h0.symm.trans h1), fun h1 =>
          (hcase s).resolve_right fun h3 => h1 h3.1⟩]
      exact (isClosed_singleton.preimage h2).isOpen_compl
    rcases isClopen_iff.1 hclopen with h0 | h0
    · obtain ⟨τ, rfl⟩ := exists_simplex_map_eq hemb (σ := σ) fun s => by
        have h3 := (hcase s).resolve_left (eq_empty_iff_forall_notMem.1 h0 s)
        have h4 : ((e.symm (toMap σ s)).1, (1 : unitInterval)) = e.symm (toMap σ s) :=
          Prod.ext rfl h3.1.symm
        exact ⟨⟨_, h3.2⟩, Subtype.ext ((congrArg c h4).trans (he s))⟩
      show singularCochainMap R R 2 hS.exteriorTop (singularCoboundary R _ R 1 K) τ = 0
      rw [singularCochainMap_singularCoboundary, hKg, hg]
      rfl
    · refine hK0.singularCoboundary R σ fun s => ⟨(e.symm (toMap σ s)).1, ?_⟩
      rw [hS.inEnd_eq, ← he s]
      exact congrArg c (Prod.ext rfl (eq_univ_iff_forall.1 h0 s).symm)
  obtain ⟨w, hw⟩ := hS.isTwoHandles.exists_relativeCocycle hK
  exact ⟨w, K, hK0, hw.symm, hKg⟩

end IsLinkBordism

end FloerTheory.CobordismDegree

end
