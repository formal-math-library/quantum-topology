/-
Product maps between lower sides which are one-handlebodies.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.ModelImage

/-!
# Extending maps of levels over handlebodies

If the lower sides of two cuts are images of one model handlebody, over whose boundary every
diffeomorphism extends, then every map of the levels is the restriction of a product map.

## Main results

* `HandleCalculus.exists_isProductMap_of_models`: the product map.
-/

noncomputable section

open Set Filter Function Canon
open _root_.Manifold hiding halfLineMk halfLineCoord
open scoped Manifold ContDiff Topology

namespace HandleCalculus

attribute [local instance] OneHandlebody.chartedSpace OneHandlebody.isManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M'] [T2Space M']
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}
  {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'} {h' : M' → ℝ}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {j : Y → M} {j' : Y → M'} {k : ℕ}
  {g : EuclideanSpace ℝ (Fin 4) → M} {g' : EuclideanSpace ℝ (Fin 4) → M'}

/-- **Maps of levels extend over one-handlebodies as product maps.** -/
theorem exists_isProductMap_of_models (H : IsCutParam X φ h j) (H' : IsCutParam X' φ' h' j')
    (hg : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k))
    (hgi : InjOn g (Trisection.model k)) (hgim : g '' Trisection.model k = {x | h x ≤ 0})
    (hg' : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g' (Trisection.model k))
    (hgi' : InjOn g' (Trisection.model k)) (hgim' : g' '' Trisection.model k = {x | h' x ≤ 0})
    (hLP : ∀ e : Y → Trisection.model k, IsBoundaryMap e →
      ∀ d : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Extends e d) :
    ∃ F : M → M', IsProductMap φ h φ' h' F ∧ ∀ y, F (j y) = j' y := by
  classical
  have : CompactSpace (Trisection.model k) :=
    isCompact_iff_compactSpace.1 (Model.isCompact_model k)
  obtain ⟨P, hP, hPg⟩ := exists_partialDiffeomorph_of_model hg hgi
  obtain ⟨P', hP', hPg'⟩ := exists_partialDiffeomorph_of_model hg' hgi'
  obtain ⟨hlev, η₁, hη₁, hcol⟩ := exists_modelCollar H hg hgi hgim P hP hPg
  obtain ⟨hlev', η₂, hη₂, hcol'⟩ := exists_modelCollar H' hg' hgi' hgim' P' hP' hPg'
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨b, hb, hbi, hj₀, hgb⟩ := hcol η hη (min_le_left _ _)
  obtain ⟨b', hb', hbi', hj₀', hgb'⟩ := hcol' η hη (min_le_right _ _)
  -- the boundary map is extended, and the collars are matched
  obtain ⟨d, hd⟩ := hj₀.exists_boundary_diffeomorph hj₀' (Diffeomorph.refl (𝓡∂ 4) _ ∞)
  obtain ⟨Φ₀, hΦ₀⟩ := hLP _ hj₀ d.symm
  have : T2Space Y := hj₀.t2Space
  obtain ⟨Θ, ε, hε, hΘ, -, -⟩ := exists_diffeomorph_comp_collar_eq_of_boundary
    (c := fun p => Φ₀ (b p)) (fun p => (hb p).comp (K := 𝓡∂ 4) (P := Trisection.model k)
      (Φ₀.isLocalDiffeomorph _))
    (Φ₀.injective.comp hbi) hb' hbi' (fun y => by
      show Φ₀ (b (_root_.Manifold.halfLineMk 0, y)) = _
      rw [hΦ₀]
      exact (hd (d.symm y)).trans (by rw [d.apply_symm_apply])) one_pos
    fun p hp => absurd hp (by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exact notMem_empty _)
  set Φ := Φ₀.trans Θ
  have hPsymm : ∀ q ∈ Trisection.model k, P.symm (g q) = q := fun q hq => by
    rw [← hPg]
    exact P.left_inv (hP hq)
  have hmem : ∀ x, h x ≤ 0 → P.symm x ∈ Trisection.model k := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hgim.symm.subset hx
    rwa [hPsymm q hq]
  set F : M → M' := fun x =>
    if hx : h x ≤ 0 then g' (Φ ⟨P.symm x, hmem x hx⟩)
    else φ' (IsFlowCut.crossTime φ h x) (if hY : Nonempty Y then
      j' (@invFun _ _ hY j (Cerf.crossPoint φ h x)) else g' 0)
  have hFg : ∀ q : Trisection.model k, F (g q) = g' (Φ q) := fun q => by
    have hle : h (g q) ≤ 0 := hgim.subset (mem_image_of_mem g q.2)
    simp only [F, dif_pos hle]
    congr 3
    exact Subtype.ext (hPsymm q q.2)
  -- near the level the map is the product
  set δ := η * Real.arctan ε
  have hδ : 0 < δ := mul_pos hη (Real.arctan_pos.2 hε)
  have hflow : ∀ y t, |t| < δ → F (φ t (j y)) = φ' t (j' y) := fun y t ht => by
    have h0 : 0 ≤ h (φ 0 (j y)) := by rw [H.isFlow.map_zero, H.apply_eq]
    by_cases hpos : 0 < t
    · have : Nonempty Y := ⟨y⟩
      have hlt : ¬h (φ t (j y)) ≤ 0 := not_le.2 (H.isFlowCut.pos_of_lt H.isFlow h0 hpos)
      simp only [F, dif_neg hlt, (H.crossPoint_flow y t).2, dif_pos (⟨y⟩ : Nonempty Y)]
      rw [H.isFlowCut.crossTime_eq H.isFlow (t := t)
        (by rw [H.isFlow.neg_apply, H.apply_eq]), leftInverse_invFun H.injective]
    · have ha : -t / η < Real.arctan ε := by
        rw [div_lt_iff₀ hη, mul_comm]
        exact lt_of_le_of_lt (neg_le_abs t) ht
      have ha0 : 0 ≤ -t / η := div_nonneg (by linarith) hη.le
      have hπ := ha.trans (Real.arctan_lt_pi_div_two ε)
      set s := Real.tan (-t / η)
      have hs : Real.arctan s = -t / η :=
        Real.arctan_tan (by linarith [Real.pi_pos]) hπ
      have hs0 : 0 ≤ s :=
        Real.arctan_strictMono.le_iff_le.1 (by rw [hs, Real.arctan_zero]; exact ha0)
      have hsε : s < ε := Real.arctan_strictMono.lt_iff_lt.1 (hs ▸ ha)
      have hc : _root_.Manifold.halfLineCoord (_root_.Manifold.halfLineMk s) = s :=
        halfLineCoord_mk_of_nonneg hs0
      have hts : -(η * Real.arctan (_root_.Manifold.halfLineCoord
          (_root_.Manifold.halfLineMk s))) = t := by
        rw [hc, hs, mul_div_cancel₀ _ hη.ne', neg_neg]
      have hΦb : Φ (b (_root_.Manifold.halfLineMk s, y)) = b' (_root_.Manifold.halfLineMk s, y) :=
        hΘ (_, y) (by rw [hc]; exact hsε)
      have e1 := hgb (_root_.Manifold.halfLineMk s) y
      have e2 := hgb' (_root_.Manifold.halfLineMk s) y
      rw [hts] at e1 e2
      rw [← e1, hFg, hΦb, e2]
  have hFj : ∀ y, F (j y) = j' y := fun y => by
    have := hflow y 0 (by rwa [abs_zero])
    rwa [H.isFlow.map_zero, H'.isFlow.map_zero] at this
  have hbdry : ∀ q : Trisection.model k, h (g q) = 0 ↔ h' (g' (Φ q)) = 0 := fun q => by
    have key : ∀ z : Trisection.model k,
        Model.height k z = 0 ↔ z ∈ (𝓡∂ 4).boundary (Trisection.model k) := fun z => by
      rw [OneHandlebody.boundary_eq, mem_preimage, Model.frontier_model]
      rfl
    rw [(hlev _ q.2).2, (hlev' _ (Φ q).2).2, key, key]
    conv_rhs => rw [← Φ.image_boundary (by simp)]
    exact ⟨mem_image_of_mem _, fun ⟨z, hz, e⟩ => Φ.injective e ▸ hz⟩
  refine ⟨F, ⟨fun x hx => ?_, fun x hx y hy e => ?_, ?_, ?_, δ, hδ, fun x t hx ht => ?_⟩, hFj⟩
  · rcases hx.lt_or_eq with hlt | h0
    · -- below the level it is read in the models
      obtain ⟨q₀, hq₀, rfl⟩ := hgim.symm.subset hx
      set q : Trisection.model k := ⟨q₀, hq₀⟩
      have hval : ∀ z : Trisection.model k, (𝓡∂ 4).IsInteriorPoint z →
          IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞
            (Subtype.val : Trisection.model k → EuclideanSpace ℝ (Fin 4)) z := fun z hz =>
        isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hz
          (Eventually.of_forall fun w =>
            DomainChart.contMDiff_val (OneHandlebody.exists_domainChart k) w)
          (DomainChart.bijective_mfderiv_val (OneHandlebody.exists_domainChart k) rfl z)
      have hq : (𝓡∂ 4).IsInteriorPoint q := by
        rw [OneHandlebody.isInteriorPoint_iff]
        exact (Model.mem_model_iff.1 hq₀).lt_of_ne fun e => hlt.ne ((hlev _ hq₀).2.2 e)
      have hq' : (𝓡∂ 4).IsInteriorPoint (Φ q) := by
        rw [OneHandlebody.isInteriorPoint_iff]
        exact (Model.mem_model_iff.1 (Φ q).2).lt_of_ne fun e =>
          hlt.ne ((hbdry q).2 ((hlev' _ (Φ q).2).2.2 e))
      refine isLocalDiffeomorphAt_of_eventually_comp_eq (j := fun z : Trisection.model k => g z)
        (j' := fun z : Trisection.model k => g' (Φ z)) (w := q)
        ((hval q hq).comp (K := 𝓡 4) (P := M) (hg ⟨q₀, hq₀⟩))
        (((Φ.isLocalDiffeomorph q).comp (K := 𝓡 4) (P := EuclideanSpace ℝ (Fin 4))
          (hval _ hq')).comp (K := 𝓡 4) (P := M') (hg' ⟨_, (Φ q).2⟩))
        (Eventually.of_forall hFg)
    · obtain ⟨y, rfl⟩ := H.range_eq.symm.subset h0
      have h1 := H.isLocalDiffeomorph_flow (y, 0)
      rw [show j y = φ ((y, (0 : ℝ)) : Y × ℝ).2 (j y) from (H.isFlow.map_zero _).symm]
      refine isLocalDiffeomorphAt_of_eventually_comp_eq (j := fun p : Y × ℝ => φ p.2 (j p.1))
        (j' := fun p : Y × ℝ => φ' p.2 (j' p.1)) (w := (y, (0 : ℝ))) h1
        (H'.isLocalDiffeomorph_flow _) ?_
      filter_upwards [(continuous_snd.abs.tendsto' ((y, (0 : ℝ)) : Y × ℝ) 0 abs_zero).eventually
        (eventually_lt_nhds hδ)] with p hp using hflow p.1 p.2 hp
  · obtain ⟨p, hp, rfl⟩ := hgim.symm.subset hx
    obtain ⟨q, hq, rfl⟩ := hgim.symm.subset hy
    rw [hFg ⟨p, hp⟩, hFg ⟨q, hq⟩] at e
    exact congrArg g (congrArg Subtype.val (Φ.injective (Subtype.ext (hgi' (Φ _).2 (Φ _).2 e))))
  · rw [← hgim, ← hgim', image_image]
    refine Subset.antisymm (fun x ⟨q, hq, e⟩ => ?_) fun x ⟨q, hq, e⟩ => ?_
    · exact ⟨Φ ⟨q, hq⟩, (Φ _).2, (hFg ⟨q, hq⟩).symm.trans e⟩
    · exact ⟨Φ.symm ⟨q, hq⟩, (Φ.symm _).2, by
        simp only [hFg, Φ.apply_symm_apply]
        exact e⟩
  · refine Subset.antisymm (fun x ⟨z, hz, e⟩ => ?_) fun x hx => ?_
    · obtain ⟨y, rfl⟩ := H.range_eq.symm.subset hz
      rw [← e, hFj]
      exact H'.apply_eq y
    · obtain ⟨y, rfl⟩ := H'.range_eq.symm.subset hx
      exact ⟨j y, H.apply_eq y, hFj y⟩
  · obtain ⟨y, rfl⟩ := H.range_eq.symm.subset hx
    rw [hflow y t ht, hFj]

end HandleCalculus

end
