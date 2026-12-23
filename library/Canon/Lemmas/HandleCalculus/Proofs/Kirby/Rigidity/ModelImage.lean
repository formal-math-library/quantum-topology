/-
Lower sides of cuts which are images of the model handlebody, with flow collars.
-/
import Canon.Lemmas.HandleCalculus.OneHandlebody.Boundary
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Extends
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.HalfCollar
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.LevelFlow
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph

/-!
# Flow collars of the model

If the lower side of a cut is the image of the model handlebody, the orbits through the level,
read in the model and slowed to a short time, are a collar of the model as a manifold with
boundary.

## Main results

* `HandleCalculus.exists_modelCollar`: the collar, with the parametrisation of the boundary.
-/

noncomputable section

open Set Filter Function Canon
open _root_.Manifold hiding halfLineMk halfLineCoord
open scoped Manifold ContDiff Topology

namespace HandleCalculus

attribute [local instance] OneHandlebody.chartedSpace OneHandlebody.isManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {h : M → ℝ} {k : ℕ} {g : EuclideanSpace ℝ (Fin 4) → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A diffeomorphism onto the image of the model is one of an open set about the model. -/
theorem exists_partialDiffeomorph_of_model [T2Space M]
    (hg : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k))
    (hgi : InjOn g (Trisection.model k)) :
    ∃ P : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞,
      Trisection.model k ⊆ P.source ∧ ∀ q, P q = g q := by
  obtain ⟨t, ht, hKt, hti⟩ := hgi.exists_isOpen_superset (Model.isCompact_model k)
    (fun q hq => (hg ⟨q, hq⟩).contMDiffAt.continuousAt) fun q hq => by
      obtain ⟨Φ, hqΦ, he⟩ := hg ⟨q, hq⟩
      exact ⟨Φ.source, Φ.open_source.mem_nhds hqΦ, fun a ha b hb e => Φ.toPartialEquiv.injOn ha hb
        ((he ha).symm.trans (e.trans (he hb)))⟩
  set U := t ∩ {q | IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g q}
  have hU : IsOpen U := by
    refine ht.inter (isOpen_iff_mem_nhds.2 ?_)
    rintro q ⟨Φ, hqΦ, he⟩
    filter_upwards [Φ.open_source.mem_nhds hqΦ] with p hp using ⟨Φ, hp, he⟩
  exact ⟨IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (U := U) (fun q => q.2.2)
    (hti.mono inter_subset_left) hU, fun q hq => ⟨hKt hq, hg ⟨q, hq⟩⟩, fun _ => rfl⟩

/-- The points at a level lie in no neighbourhood inside the lower side. -/
theorem notMem_interior_of_eq_zero (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : h x = 0) : x ∉ interior {y | h y ≤ 0} := fun hi => by
  have hlim : Tendsto (fun t => φ t x) (𝓝 (0 : ℝ)) (𝓝 x) :=
    (hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x (hφ.map_zero x)
  obtain ⟨t, ht, ht0⟩ := (((hlim.eventually (isOpen_interior.mem_nhds hi)).filter_mono
    nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), _).exists
  exact absurd (interior_subset ht) (not_le.2 (hh.pos_of_lt hφ (s := 0)
    (by rw [hφ.map_zero, hx]) ht0))

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {j : Y → M}

/-- The collar of the model by the slowed orbits through the level. -/
theorem exists_modelCollar (H : IsCutParam X φ h j)
    (hg : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k))
    (hgi : InjOn g (Trisection.model k)) (hgim : g '' Trisection.model k = {x | h x ≤ 0})
    (P : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞)
    (hP : Trisection.model k ⊆ P.source) (hPg : ∀ q, P q = g q) :
    (∀ q ∈ Trisection.model k, g q ∈ P.target ∧ (h (g q) = 0 ↔ Model.height k q = 0)) ∧
    ∃ η₀ > (0 : ℝ), ∀ η, 0 < η → η ≤ η₀ → ∃ b : EuclideanHalfSpace 1 × Y → Trisection.model k,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ b ∧ Injective b ∧
        IsBoundaryMap (fun y => b (_root_.Manifold.halfLineMk 0, y)) ∧
        ∀ s y, g (b (s, y)) = φ (-(η * Real.arctan (_root_.Manifold.halfLineCoord s))) (j y) := by
  have hPi : InjOn g P.source := fun a ha b hb e =>
    P.toPartialEquiv.injOn ha hb (by simpa [hPg] using e)
  have htgt : ∀ q ∈ Trisection.model k, g q ∈ P.target := fun q hq =>
    hPg q ▸ P.map_source (hP hq)
  have hle : ∀ q ∈ Trisection.model k, h (g q) ≤ 0 := fun q hq =>
    hgim.subset (mem_image_of_mem g hq)
  have hmem : ∀ q ∈ P.source, h (g q) ≤ 0 → q ∈ Trisection.model k := fun q hq hle' => by
    obtain ⟨p, hp, e⟩ := hgim.symm.subset hle'
    exact hPi (hP hp) hq e ▸ hp
  have hlevel : ∀ q ∈ Trisection.model k, (h (g q) = 0 ↔ Model.height k q = 0) := fun q hq => by
    refine ⟨fun h0 => le_antisymm (Model.mem_model_iff.1 hq) (not_lt.1 fun hlt => ?_),
      fun h0 => le_antisymm (hle q hq) (not_lt.1 fun hlt => ?_)⟩
    · have hi : q ∈ interior (Trisection.model k) := by rwa [Model.interior_model]
      have himg : IsOpen (P '' interior (Trisection.model k)) :=
        P.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
          (interior_subset.trans hP)
      refine notMem_interior_of_eq_zero H.isFlowCut H.isFlow h0
        (interior_maximal ?_ himg ⟨q, hi, hPg q⟩)
      rintro _ ⟨p, hp, rfl⟩
      rw [hPg]
      exact hle p (interior_subset hp)
    · have hev : ∀ᶠ p in 𝓝 q, p ∈ P.source ∧ h (g p) < 0 :=
        (P.open_source.eventually_mem (hP hq)).and
          (((H.isFlowCut.contMDiff.continuous.continuousAt).comp
            (hg ⟨q, hq⟩).contMDiffAt.continuousAt).eventually (eventually_lt_nhds hlt))
      have hi : q ∈ interior (Trisection.model k) :=
        mem_interior_iff_mem_nhds.2 (hev.mono fun p hp => hmem p hp.1 hp.2.le)
      rw [Model.interior_model] at hi
      exact hi.ne h0
  refine ⟨fun q hq => ⟨htgt q hq, hlevel q hq⟩, ?_⟩
  -- short orbits through the level stay in the image
  obtain ⟨η₀, hη₀, hsmall⟩ : ∃ η₀ > (0 : ℝ), ∀ t, |t| ≤ η₀ → ∀ y, φ t (j y) ∈ P.target := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set Y), φ t (j y) ∈ P.target := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      obtain ⟨q, hq, e⟩ := hgim.symm.subset (show j y ∈ {x | h x ≤ 0} from (H.apply_eq y).le)
      refine (H.contMDiff_flow.continuous.comp continuous_swap).continuousAt.eventually_mem
        (P.open_target.mem_nhds ?_)
      show φ 0 (j y) ∈ P.target
      rw [H.isFlow.map_zero, ← e]
      exact htgt q hq
    obtain ⟨η₀, hη₀, hb⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨η₀ / 2, half_pos hη₀, fun t ht y => hb (by rw [Real.dist_eq, sub_zero]; linarith) y
      (mem_univ y)⟩
  refine ⟨η₀ / 2, half_pos hη₀, fun η hη hηle => ?_⟩
  have hin : ∀ (y : Y) (t : ℝ), φ (η * Real.arctan t) (j y) ∈ P.target := fun y t =>
    hsmall _ (by
      rw [abs_mul, abs_of_pos hη]
      have h2 : |Real.arctan t| ≤ 2 := by
        rw [abs_le]
        constructor <;>
          linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t, Real.pi_le_four]
      nlinarith [abs_nonneg (Real.arctan t)]) y
  set c : Y × ℝ → EuclideanSpace ℝ (Fin 4) := fun p => P.symm (φ (η * Real.arctan p.2) (j p.1))
  have hgc : ∀ p : Y × ℝ, g (c p) = φ (η * Real.arctan p.2) (j p.1) := fun p => by
    rw [← hPg]
    exact P.right_inv (hin p.1 p.2)
  have hcs : ∀ p, c p ∈ P.source := fun p => P.map_target (hin p.1 p.2)
  have hci : Injective c := fun p p' e => by
    have e1 := H.injective_flow (show (fun z : Y × ℝ => φ z.2 (j z.1)) (p.1, η * Real.arctan p.2) =
      (fun z : Y × ℝ => φ z.2 (j z.1)) (p'.1, η * Real.arctan p'.2) by
        show φ _ _ = φ _ _
        rw [← hgc, ← hgc, e])
    simp only [Prod.mk.injEq, mul_right_inj' hη.ne'] at e1
    exact Prod.ext e1.1 (Real.arctan_injective e1.2)
  have hc : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ c := fun p => by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => η * Real.arctan t) p.2 := by
      refine _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun t =>
          ((contDiff_const.mul Real.contDiff_arctan).contMDiff).contMDiffAt) ?_
      rw [mfderiv_eq_fderiv]
      have hd : HasDerivAt (fun t => η * Real.arctan t) (η * (1 / (1 + p.2 ^ 2))) p.2 :=
        (Real.hasDerivAt_arctan p.2).const_mul η
      have hne : η * (1 / (1 + p.2 ^ 2)) ≠ 0 := by positivity
      rw [(hd.hasFDerivAt_equiv hne).fderiv]
      exact ((ContinuousLinearEquiv.unitsEquivAut ℝ) (Units.mk0 _ hne)).bijective
    exact (((((Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph p.1).prodMap h1).comp (K := 𝓡 4)
      (P := M)
      (H.isLocalDiffeomorph_flow (p.1, η * Real.arctan p.2))).comp (K := 𝓡 4)
      (P := EuclideanSpace ℝ (Fin 4)) ⟨P.symm, hin p.1 p.2, fun _ _ => rfl⟩).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  have hK : ∀ y t, c (y, t) ∈ Trisection.model k ↔ t ≤ 0 := fun y t => by
    have h0 : h (φ 0 (j y)) = 0 := by rw [H.isFlow.map_zero, H.apply_eq]
    refine ⟨fun hm => not_lt.1 fun ht => ?_, fun ht => hmem _ (hcs _) ?_⟩
    · have h2 := hle _ hm
      rw [hgc] at h2
      exact absurd h2 (not_le.2 (H.isFlowCut.pos_of_lt H.isFlow h0.ge
        (mul_pos hη (Real.arctan_pos.2 ht))))
    · rw [hgc]
      rcases ht.lt_or_eq with h1 | rfl
      · refine not_lt.1 fun hpos => ?_
        have := H.isFlowCut.pos_of_lt H.isFlow hpos.le
          (show η * Real.arctan t < 0 from mul_neg_of_pos_of_neg hη (Real.arctan_lt_zero.2 h1))
        rw [h0] at this
        exact lt_irrefl _ this
      · simp [H.isFlow.map_zero, H.apply_eq]
  obtain ⟨b, hb, hbi, hbv⟩ := exists_halfCollar (OneHandlebody.exists_domainChart k) hc hci hK
  have hgb : ∀ s y, g (b (s, y)) =
      φ (-(η * Real.arctan (_root_.Manifold.halfLineCoord s))) (j y) := fun s y => by
    rw [hbv, hgc]
    simp
  refine ⟨b, hb, hbi, ?_, hgb⟩
  have hj0 : ∀ y, g (b (_root_.Manifold.halfLineMk 0, y)) = j y := fun y => by
    rw [hgb]
    simp [H.isFlow.map_zero]
  refine ⟨hb.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
    fun y z e => H.injective
      (by rw [← hj0, ← hj0]; exact congrArg (fun q : Trisection.model k => g q) e),
    fun y => ?_, Subset.antisymm (range_subset_iff.2 fun y => ?_) fun q hq => ?_⟩
  · -- read in the manifold the boundary map is the parametrisation
    set e : Y → Trisection.model k := fun y => b (_root_.Manifold.halfLineMk 0, y)
    have hes : MDifferentiableAt (𝓡 3) (𝓡∂ 4) e y :=
      (hb.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) y
    have hval : MDifferentiableAt (𝓡∂ 4) (𝓡 4)
        (Subtype.val : Trisection.model k → EuclideanSpace ℝ (Fin 4)) (e y) :=
      (DomainChart.contMDiff_val (OneHandlebody.exists_domainChart k)).mdifferentiable
        (by simp) _
    have hgd : MDifferentiableAt (𝓡 4) (𝓡 4) g (e y : EuclideanSpace ℝ (Fin 4)) :=
      (hg ⟨_, (e y).2⟩).contMDiffAt.mdifferentiableAt (by simp)
    have hj := H.injective_mfderiv y
    rw [show j = g ∘ (Subtype.val ∘ e) from funext fun z => (hj0 z).symm,
      mfderiv_comp y hgd (hval.comp y hes), mfderiv_comp y hval hes] at hj
    exact fun v w hvw => hj (by
      simp only [ContinuousLinearMap.coe_comp, comp_apply]
      rw [hvw])
  · rw [OneHandlebody.boundary_eq, mem_preimage, Model.frontier_model]
    exact (hlevel _ (b _).2).1 (by rw [hj0, H.apply_eq])
  · rw [OneHandlebody.boundary_eq, mem_preimage, Model.frontier_model] at hq
    obtain ⟨y, hy⟩ := H.range_eq.symm.subset ((hlevel _ q.2).2 hq)
    exact ⟨y, Subtype.ext (hgi (b _).2 q.2 (by rw [hj0, hy]))⟩

end HandleCalculus

end
