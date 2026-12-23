/-
Closures of a sutured manifold without its cylinders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureSides
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Filling
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.BallComponent

/-!
# Closures without cylinders

A cylinder among the components of a sutured manifold is glued into a closure as a disc times the
interval.  So it may be counted to the other piece, the product of the auxiliary surface: the
closure is one of the manifold without the cylinder, for the surface with a disc glued in.

## Main results

* `MonopoleKnot.Sides.exists_closure_restrictPart`
-/

open Set Filter Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open FarFloer.Sutured Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y}

/-- **A closure without its cylinders.**  If the components outside an open and closed part are
cylinders, a closure of a sutured manifold is a closure of the part: the cylinders become discs of
the auxiliary surface. -/
theorem exists_closure_restrictPart {U : Opens M} [CompactSpace U] (hU : IsClosed (U : Set M))
    (hcyl : ∀ i ∉ range (partIndex γ U), ∀ {w : Circle → Circle}, Continuous w → Injective w →
      ∃ Φ, IsCylinder γ i w Φ)
    (hcov : ∀ x ∉ U, ∃ i ∉ range (partIndex γ U), x ∈ connectedComponent (γ.collar i (1, 0)))
    (C : γ.Closure oY) :
    ∃ C₀ : (restrictPart γ U hU).Closure oY, C₀.dual = C.dual ∧ C₀.genusT = C.genusT ∧
      C.inclT '' {p | (p.1 : ℝ) = 1} ⊆ C₀.inclT '' {p | (p.1 : ℝ) = 1} := by
  obtain ⟨T₀, _, j, d, w, hF, hT₀, hbd⟩ := exists_isFilling C.isOfType C.edge_isEmbedding
    C.edge_disjoint C.boundary_eq (partIndex_injective γ U)
  choose Φ hΦ using fun i : {i // i ∉ range (partIndex γ U)} =>
    hcyl i.1 i.2 (hF.continuous_rim i) (hF.injective_rim i)
  have := C.isOfType.compactSpace
  have := hT₀.t2Space
  obtain ⟨G, hGj, hGd⟩ := hF.exists_glue C.inclT
    (fun i => ⟨fun p => C.inclM (Φ i (p.2, p.1)), by
      have := (hΦ i).isEmbedding.continuous
      fun_prop⟩) fun i t v z hv => by
        rw [C.glue]
        exact congrArg C.inclM ((hΦ i).side v z t hv)
  have hT : ∀ p, (∃ y, j y = p) ∨ ∃ i v, d i v = p := fun p =>
    (hF.cover.superset (mem_univ p)).imp id mem_iUnion.1
  have hΦm : ∀ (i : {i // i ∉ range (partIndex γ U)}) p,
      Φ i p ∈ connectedComponent (γ.collar i (1, 0)) := fun i p =>
    (hΦ i).range_eq.subset (mem_range_self p)
  have hΦU : ∀ i p, Φ i p ∉ U := fun i p h => i.2 (exists_partIndex_eq γ hU
    (p := (1, 0)) (IsClopen.connectedComponent_subset ⟨hU, U.2⟩ h
      (connectedComponent_eq (hΦm i p) ▸ mem_connectedComponent)))
  -- what holds for both halves
  have key : ∀ (P : Set M) (s : ℝ), (∀ i v t, Φ i (v, t) ∈ P ↔ (t : ℝ) = s) →
      InjOn C.inclM Pᶜ → InjOn C.inclT {p | (p.1 : ℝ) ≠ s} →
      (∀ x ∉ P, ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ s → ∀ y, C.inclM x = C.inclT (t, y) →
        ∃ i z, y = C.edge i z ∧ x = γ.collar i (z, (t : ℝ))) →
      (fun x : U => C.inclM x) '' (Subtype.val ⁻¹' P) ∪ G '' {p | (p.1 : ℝ) = s} =
          C.inclM '' P ∪ C.inclT '' {p | (p.1 : ℝ) = s} ∧
        InjOn G {p | (p.1 : ℝ) ≠ s} ∧
        ∀ x : U, (x : M) ∉ P → ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ s → ∀ p, C.inclM x = G (t, p) →
          ∃ k z, p = j (C.edge (partIndex γ U k) z) ∧
            (x : M) = γ.collar (partIndex γ U k) (z, (t : ℝ)) := by
    intro P s hP hM hTi hmeet
    have hmix : ∀ i v (t t' : Icc (-1 : ℝ) 1) y, (t : ℝ) ≠ s → (t' : ℝ) ≠ s →
        C.inclM (Φ i (v, t')) = C.inclT (t, y) → (t', d i v) = (t, j y) := by
      intro i v t t' y ht ht' he
      obtain ⟨i', z, rfl, hz⟩ := hmeet _ (by rwa [hP]) t ht y he
      obtain rfl : i' = i := (hΦ i).eq_of_mem (hz ▸ hΦm i (v, t'))
      obtain ⟨z, rfl⟩ := Circle.surjective_of_continuous_of_injective (hF.continuous_rim i)
        (hF.injective_rim i) z
      let v' : closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩
      obtain ⟨hv, rfl⟩ := Prod.mk.inj ((hΦ i).isEmbedding.injective
        (hz.trans ((hΦ i).side v' z t rfl).symm))
      rw [hv, hF.rim i v' z rfl]
    refine ⟨?_, ?_, ?_⟩
    · refine Subset.antisymm (union_subset ?_ ?_) (union_subset ?_ ?_)
      · exact fun _ ⟨x, hx, h⟩ => .inl ⟨x, hx, h⟩
      · rintro _ ⟨⟨t, p⟩, ht, rfl⟩
        obtain ⟨y, rfl⟩ | ⟨i, v, rfl⟩ := hT p
        · exact .inr ⟨(t, y), ht, (hGj t y).symm⟩
        · exact .inl ⟨Φ i (v, t), (hP i v t).2 ht, (hGd i t v).symm⟩
      · rintro _ ⟨x, hx, rfl⟩
        by_cases hxU : x ∈ U
        · exact .inl ⟨⟨x, hxU⟩, hx, rfl⟩
        · obtain ⟨i, hi, h⟩ := hcov x hxU
          obtain ⟨⟨v, t⟩, rfl⟩ := (hΦ ⟨i, hi⟩).range_eq.superset h
          exact .inr ⟨(t, d ⟨i, hi⟩ v), (hP _ v t).1 hx, hGd _ t v⟩
      · rintro _ ⟨⟨t, y⟩, ht, rfl⟩
        exact .inr ⟨(t, j y), ht, hGj t y⟩
    · rintro ⟨t, p⟩ ht ⟨t', p'⟩ ht' he
      obtain ⟨y, rfl⟩ | ⟨i, v, rfl⟩ := hT p <;> obtain ⟨y', rfl⟩ | ⟨i', v', rfl⟩ := hT p' <;>
        simp only [hGj, hGd] at he
      · exact congrArg (Prod.map id j) (hTi ht ht' he)
      · exact (hmix i' v' t t' y ht ht' he.symm).symm
      · exact hmix i v t' t y' ht' ht he
      · have h := hM (by rwa [mem_compl_iff, hP]) (by rwa [mem_compl_iff, hP]) he
        obtain rfl : i' = i := Subtype.ext ((hΦ i).eq_of_mem (p := (1, 0))
          (connectedComponent_eq (h ▸ hΦm i (v, t)) ▸ connectedComponent_eq (hΦm i' (v', t')) ▸
            mem_connectedComponent))
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((hΦ i').isEmbedding.injective h)
        rfl
    · intro x hx t ht p he
      obtain ⟨y, rfl⟩ | ⟨i, v, rfl⟩ := hT p <;> simp only [hGj, hGd] at he
      · obtain ⟨i, z, rfl, hz⟩ := hmeet x hx t ht y he
        obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU (hz ▸ x.2)
        exact ⟨k, z, rfl, hz⟩
      · exact absurd (hM hx (by rwa [mem_compl_iff, hP]) he ▸ x.2) (hΦU i _)
  obtain ⟨hp, hpT, hpM⟩ := key γ.rPlus 1 (fun i => (hΦ i).mem_rPlus_iff) C.injOn_inclM_minus
    C.injOn_inclT_minus C.meet_minus
  obtain ⟨hm, hmT, hmM⟩ := key γ.rMinus (-1) (fun i => (hΦ i).mem_rMinus_iff) C.injOn_inclM_plus
    C.injOn_inclT_plus C.meet_plus
  have hcor : ∀ x : U, x ∉ (restrictPart γ U hU).corners → (x : M) ∉ γ.corners := fun x hx h => by
    obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 h
    obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU (hpx ▸ x.2)
    exact hx (mem_iUnion.2 ⟨k, p, hp, Subtype.ext hpx⟩)
  have hval : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hder : ∀ x : U, x ∉ (restrictPart γ U hU).corners → ∀ v : TangentSpace (𝓡∂ 3) x,
      mfderiv (𝓡∂ 3) I (fun x : U => C.inclM x) x v = mfderiv (𝓡∂ 3) I C.inclM (x : M) v :=
    fun x hx v => by
      rw [show (fun x : U => C.inclM x) = C.inclM ∘ Subtype.val from rfl, mfderiv_comp x
        ((InstantonKnot.contMDiffAt_inclM C (hcor x hx)).mdifferentiableAt (by simp))
        (hval.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
      rfl
  refine ⟨{
    T := T₀
    genusT := C.genusT
    isOfType := hT₀
    edge := fun k => ⟨j ∘ C.edge (partIndex γ U k),
      hF.isClosedEmbedding.continuous.comp (C.edge _).continuous⟩
    edge_isEmbedding := fun k => hF.isClosedEmbedding.isEmbedding.comp (C.edge_isEmbedding _)
    edge_disjoint := fun k k' h => ?_
    boundary_eq := hbd
    inclM := C.inclM.comp ⟨Subtype.val, continuous_subtype_val⟩
    inclT := G
    glue := fun k z t => (hGj t _).trans (C.glue _ z t)
    cover := ?_
    injOn_inclM_plus := fun x hx y hy h => Subtype.ext (C.injOn_inclM_plus hx hy h)
    injOn_inclM_minus := fun x hx y hy h => Subtype.ext (C.injOn_inclM_minus hx hy h)
    injOn_inclT_plus := hmT
    injOn_inclT_minus := hpT
    meet_plus := fun x hx t ht p h => (hmM x hx t ht p h).imp fun k h => h.imp fun z h =>
      ⟨h.1, Subtype.ext h.2⟩
    meet_minus := fun x hx t ht p h => (hpM x hx t ht p h).imp fun k h => h.imp fun z h =>
      ⟨h.1, Subtype.ext h.2⟩
    top_eq_bottom := hp.trans (C.top_eq_bottom.trans hm.symm)
    contMDiffOn_inclM := fun x hx => ?_
    positive := fun x hx => ?_
    dual := C.dual
    contMDiff_dual := C.contMDiff_dual
    norm_dual := C.norm_dual
    dual_eq_one := fun y => (C.dual_eq_one y).trans (hp.symm ▸ Iff.rfl)
    dual_regular := C.dual_regular
    dual_outward := fun x hx ν hν => ?_ }, rfl, rfl, ?_⟩
  · exact disjoint_left.2 fun _ ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1
      (C.edge_disjoint ((partIndex_injective γ U).ne h)) (mem_range_self z)
      ⟨z', hF.isClosedEmbedding.injective (hz'.trans hz.symm)⟩
  · refine eq_univ_of_forall fun y => ?_
    rcases C.cover.superset (mem_univ y) with ⟨x, rfl⟩ | ⟨⟨t, y⟩, rfl⟩
    · by_cases hxU : x ∈ U
      · exact .inl ⟨⟨x, hxU⟩, rfl⟩
      · obtain ⟨i, hi, h⟩ := hcov x hxU
        obtain ⟨⟨v, t⟩, rfl⟩ := (hΦ ⟨i, hi⟩).range_eq.superset h
        exact .inr ⟨(t, d ⟨i, hi⟩ v), hGd _ t v⟩
    · exact .inr ⟨(t, j y), hGj t y⟩
  · exact ((InstantonKnot.contMDiffAt_inclM C (hcor x hx)).comp x
      hval.contMDiffAt).contMDiffWithinAt
  · obtain ⟨b, b', hb, hb', h⟩ := C.positive x (hcor x hx)
    exact ⟨b, b', hb, hb', fun i => (h i).trans (hder x hx _).symm⟩
  · have hxc : x ∉ (restrictPart γ U hU).corners := fun h => hx.2 <| by
      obtain ⟨k, p, hp, hpx⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨k, p, by rcases hp with hp | hp <;> simp [hp], hpx⟩
    have h := C.dual_outward x ⟨hx.1, fun h => hx.2 ?_⟩ ν hν
    · rwa [← hder x hxc] at h
    · obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 h
      obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU (hpx ▸ x.2)
      exact mem_iUnion.2 ⟨k, p, hp, Subtype.ext hpx⟩
  · rintro _ ⟨⟨t, y⟩, ht, rfl⟩
    exact ⟨(t, j y), ht, hGj t y⟩

end FurtherProofs.MonopoleKnot.Sides
