/-
The bifold of a standard excision cobordism is the standard cobordism of short collars.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Slices
import Canon.Lemmas.FurtherProofs.Excision.CutCrossing
import Canon.Lemmas.FurtherProofs.Excision.EndCurves
import Canon.Lemmas.FurtherProofs.Excision.Proofs.Pieces
import Canon.Lemmas.FurtherProofs.Excision.StraightBody
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Short

/-!
# The bifold of a standard cobordism

The bifold of a standard excision cobordism is the standard cobordism of the collars of the tori, if
these are short.  At early times it is the cylinder over the bifold before the excision, at late
times it is that over the bifold after it, up to the isotopy between the bifolds.

## Main results

* `FarTopology.Excision.CylindricalEnd.isIsoAt`: cylindrical ends are products of bifolds.
* `FarTopology.Excision.CobordismData.isConicalAt_left`, `isConicalAt_right`: the bifolds at the
  ends are in normal coordinates.
* `FarTopology.Excision.CobordismData.exists_isCobordism`: **the standard cobordism.**
-/

open scoped Manifold ContDiff
open Set Filter Topology InstantonWeb FurtherProofs
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

/-- A cylindrical end is a product of bifolds. -/
theorem CylindricalEnd.isIsoAt {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
    {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃}
    {collar : ℝ × M → W} {T : Set ℝ} (e : CylindricalEnd g g₃ collar T) {t : ℝ} (ht : t ∈ T)
    (p : M) : (GaugeAnalysis.WebProductCylinder.atlas A₃).IsIsoAt A collar (t, p) := by
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart p
  have hd : timeCons t x ∈ A.domain (e.index i) := by
    rw [e.domain_index]
    exact ⟨ht, hx⟩
  refine ⟨(none, i), e.index i, id, timeCons t x, ⟨trivial, hx⟩, rfl, hd,
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, ?_⟩
  filter_upwards [(A.isOpen_domain _).mem_nhds hd] with y hy
  rw [e.domain_index] at hy
  have h1 := e.chart_index i _ hy.1 _ hy.2
  rwa [show timeCons (y 0) (spacePart y) = y from PiLp.ext (Fin.cases rfl fun _ => rfl)] at h1

namespace CobordismData

attribute [local instance] plainSpace

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}
  {φ : AddSubgroup (signClasses X.Y)} {φ' : AddSubgroup (signClasses X'.Y)}
  {φ₄ : AddSubgroup (signClasses S.W)} {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'}

/-- The bifold before the excision is in normal coordinates. -/
theorem isConicalAt_left (E : CobordismData a b S.left S.right S.surface S.curve φ₄) {p : X.Y}
    (hp : p ∈ X.link) : a.atlas.IsConicalAt p := by
  have hD := D.isCollarPair.notMem_coreTori_of_mem_link hp
  obtain ⟨v, hv, hv'⟩ := X.exists_equation hp
  refine ConicalBifolds.isConicalAt_of_isIsoAt_atlas hp
    ⟨v, hv.mono fun x hx => ⟨hx.1, hx.2.1⟩, hv'⟩
    (isLocalDiffeomorphAt_left S (show (-2 : ℝ) < 0 by norm_num) p)
    (E.leftEnd.isIsoAt (show (-2 : ℝ) < -1 by norm_num) p) (E.isConical _ ?_)
  rw [left_of_off S _ hD]
  exact (body_mem_surface_iff S hD).2 hp

/-- The bifold after the excision is in normal coordinates. -/
theorem isConicalAt_right (E : CobordismData a b S.left S.right S.surface S.curve φ₄) {p : X'.Y}
    (hp : p ∈ X'.link) : b.atlas.IsConicalAt p := by
  have hD := D.isCollarPair'.notMem_coreTori_of_mem_link hp
  obtain ⟨v, hv, hv'⟩ := X'.exists_equation hp
  refine ConicalBifolds.isConicalAt_of_isIsoAt_atlas hp
    ⟨v, hv.mono fun x hx => ⟨hx.1, hx.2.1⟩, hv'⟩ (isLocalDiffeomorphAt_right S two_pos p)
    (E.rightEnd.isIsoAt (show (1 : ℝ) < 2 by norm_num) p) (E.isConical _ ?_)
  rw [right_of_off S _ hD]
  exact (body_mem_surface_iff S (D.mapsTo_uncut hD)).2 ((D.symm.cut_mem_link_iff hD).2 hp)

/-- The curve in the neck. -/
private theorem neck_mem_curve_iff (θ : Circle × Circle) (z : ℂ) :
    S.neck (θ, z) ∈ S.curve ↔ θ ∈ D.feet := by
  by_cases hz : (z ^ 2).im = 0
  · exact S.neck_mem_curve_iff θ hz
  · rw [S.neck_eq θ z hz, S.body_mem_curve_iff _ (D.isCollarPair.notMem_coreTori _ θ hz),
      D.collar_mem_curve_iff]

/-- **The bifold of a standard cobordism** is the standard cobordism of all short collars. -/
theorem exists_isCobordism [LindelofSpace S.W]
    (E : CobordismData a b S.left S.right S.surface S.curve φ₄)
    {T : FurtherProofs.InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
    (hT : ∀ z : ℝ × ℝ, ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (fun z => (Circle.exp z.1, Circle.exp z.2)) z
        (![((1 : ℝ), (0 : ℝ)), (0, 1)] i) =
          ∑ j, A i j • T.frame j (Circle.exp z.1, Circle.exp z.2))
    {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y} {U : Set X.Y}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.Y => h q.1 q.2) (hU : IsOpen U)
    (hDU : D.tori ⊆ U) (hp : ∀ t, ∀ p ∈ X.link ∪ X.curve ∪ U, h t p = p)
    (h0 : ∀ t ≤ 0, ∀ p, h t p = p) (h1 : ∀ t, 1 ≤ t → h t = h 1)
    (hD : ∀ y ∉ D.symm.tori, b.atlas.IsIsoAt a.atlas (fun y => h 1 (D.uncut y)) y) :
    ∃ ε > 0, ∀ (δ : ℝ) (κ : ℝ → ℝ), 0 < δ → δ ≤ 1 → ContDiff ℝ ∞ κ → (∀ x, 0 < deriv κ x) →
      (∀ x, |x| ≤ 1 → κ x = δ * x) → (∀ x, |κ x| < ε) →
      ∀ u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold a.atlas), IsPair u →
      (∀ o q, u o q = D.collar (if o then 0 else 1) (q.2, κ q.1)) →
      ∃ (j : OpenPartialHomeomorph (ℝ × Bifold a.atlas) (Bifold E.atlas))
        (k : OpenPartialHomeomorph (ℝ × ℝ × Circle × Circle) (Bifold E.atlas)),
        IsCobordism u j k ∧
        (metricFrame a.metric a.bifold.isOriented E.convex_left).cylinder.IsPositive
          (metricFrame E.metric E.isOriented E.isConvex) j ∧
        (plainFrame T).cylinder.cylinder.IsPositive
          (metricFrame E.metric E.isOriented E.isConvex) k ∧
        (∀ s ≤ -2, ∀ y ∉ D.tori, S.left (s, y) = j (s, y)) ∧
        (∀ s, 2 ≤ s → ∀ y ∉ D.tori, S.right (s, D.cut y) = j (s, h 1 y)) ∧
        (∀ q ∈ j.source, (j q ∈ S.surface ↔ q.2 ∈ X.link) ∧ (j q ∈ S.curve ↔ q.2 ∈ X.curve)) ∧
        (∀ p, k p ∉ S.surface ∧ (k p ∈ S.curve ↔ p.2.2 ∈ D.feet)) ∧
        S.IsMoved (fun s => h s) j := by
  -- the first piece as a product
  obtain ⟨G, V, ψ, hV, hDV, hψ, hψp, hψG, hGp, hG₂, hGE⟩ := S.exists_straight (A := a.atlas)
    (A' := b.atlas) (B := E.atlas) (fun p => E.isConicalAt_left) E.isConical hh hU hDU hp h0 h1 hD
    (fun s hs y hy => (E.leftEnd.isIsoAt hs y).congr (by
      have h2 := D.isCollarPair.notMem_coreTori_of_mem_link hy
      filter_upwards [continuousAt_snd.eventually ((isClosed_tori D).isOpen_compl.mem_nhds h2)]
        with q hq using (left_of_off S q.1 hq).symm))
    (fun s hs y hy => (E.rightEnd.isIsoAt hs y).congr (by
      have h2 := D.isCollarPair'.notMem_coreTori_of_mem_link hy
      filter_upwards [continuousAt_snd.eventually
        ((isClosed_tori D.symm).isOpen_compl.mem_nhds h2)] with q hq
        using (right_of_off S q.1 hq).symm))
  have hG (q : ℝ × X.Y) (hq : q.1 < -2 ∨ q.2 ∈ V) : G q = q := by
    rcases hq with hq | hq
    · rw [hG₂ q (le_abs.2 (.inr (by linarith))), h0 _ (by linarith)]
    · exact hGp q (.inr hq)
  -- the collars
  have hc (o : Bool) : IsOpenEmbedding fun q : ℝ × Circle × Circle =>
      (D.collar (if o then 0 else 1) (q.2, q.1) : Bifold a.atlas) :=
    (D.isCollarPair.1 _).1.comp (Homeomorph.prodComm _ _).isOpenEmbedding
  let u₀ (o : Bool) : OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold a.atlas) :=
    (hc o).toOpenPartialHomeomorph
  have hr (o : Bool) : (u₀ o).target ⊆ range (D.collar (if o then 0 else 1)) := by
    rintro _ ⟨q, -, rfl⟩
    exact ⟨(q.2, q.1), rfl⟩
  have hu₀ : IsPair u₀ := ⟨fun _ => rfl, D.isCollarPair.2.symm.mono (hr false) (hr true)⟩
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ o q, |q.1| < ε → u₀ o q ∈ V := by
    have h2 : ∀ᶠ s : ℝ in 𝓝 0, ∀ o, ∀ z ∈ (univ : Set (Circle × Circle)), u₀ o (s, z) ∈ V :=
      eventually_all.2 fun o => isCompact_univ.eventually_forall_of_forall_eventually fun z _ =>
        (hc o).continuous.continuousAt.eventually_mem (hV.mem_nhds (hDV (mem_iUnion.2 ⟨_, z, rfl⟩)))
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨ε, hε, fun o q hq => h3 (by simpa using hq) o q.2 trivial⟩
  obtain ⟨j₀, k₀, hj₀, hk₀, hjk, hjc, hjT, hkT, hj₀', hk₀'⟩ := E.exists_pieces hu₀ (fun _ _ => rfl)
    (fun o => isPositive_collar a.metric E.convex_left hT D.isCollarPair (κ := id) contDiff_id
      (by simp) fun _ => rfl) hDV hG hGE hε hεV
  refine ⟨ε, hε, fun δ κ hδ hδ' hκ hκ' hκ₀ hκε u hu hDu => ?_⟩
  obtain ⟨j, k, γ, hγs, hγd, hγ, hN, hj, hk, hj', hk'⟩ := Join.exists_isCobordism hδ hδ' hκ hκ' hκ₀
    hκε hDu hj₀ hk₀ hjk hjc hjT hkT
  have hκ0 : κ 0 = 0 := by rw [hκ₀ 0 (by simp), mul_zero]
  have hjD {q : ℝ × X.Y} (hq : q.2 ∉ D.tori) : q ∈ j₀.source := by
    rw [hj₀]
    exact fun o z h => hq (mem_iUnion.2 ⟨_, z, h⟩)
  have hjG (q : ℝ × X.Y) (hq : q.2 ∉ D.tori) : j q = S.body (G.symm (γ q.1, q.2)) :=
    (hj' q).trans (hj₀' _ (hjD (q := (γ q.1, q.2)) hq))
  have hGA {A : Set X.Y} (hA : A ⊆ X.link ∪ X.curve ∪ V) (q : ℝ × X.Y) :
      (G.symm q).2 ∈ A ↔ q.2 ∈ A := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 := hGp _ (hA h)
      rw [G.apply_symm_apply] at h2
      rwa [h2]
    · have h2 := congrArg G.symm (hGp _ (hA h))
      rw [G.symm_apply_apply] at h2
      rwa [← h2]
  have key {s : ℝ} (hs : 2 ≤ |s|) {y : X.Y} (hy : y ∉ D.tori) : j (s, h s y) = S.body (s, y) := by
    have hy' : h s y ∉ D.tori := fun h2 => hy ((h s).injective (hp s _ (.inr (hDU h2))) ▸ h2)
    refine (hjG (s, h s y) hy').trans (congrArg S.body ?_)
    show G.symm (γ s, h s y) = _
    rw [hγ s (one_le_two.trans hs)]
    exact (congrArg G.symm (hG₂ (s, y) hs)).symm.trans (G.symm_apply_apply _)
  refine ⟨j, k, hN, hj, hk, fun s hs y hy => ?_, fun s hs y hy => ?_, fun q hq => ?_, fun p => ?_,
    ψ, V, γ, hψ, hV, hDV, hψp, hγs, hγd, hγ, fun q hq s hs => ?_⟩
  · have h2 := key (le_abs.2 (.inr (le_neg.2 hs))) hy
    rw [h0 s (by linarith)] at h2
    exact (left_of_off S s hy).trans h2.symm
  · have h2 := key (le_abs.2 (.inl hs)) hy
    rw [h1 s (by linarith)] at h2
    rw [right_of_off S s (D.mapsTo_cut hy), D.uncut_cut y hy]
    exact h2.symm
  · have hq' : q.2 ∉ D.tori := fun h2 => by
      obtain ⟨i, z, h2⟩ := mem_iUnion.1 h2
      refine hN.source_left.le hq (decide (i = 0)) z ((hDu _ _).trans (Eq.trans ?_ h2))
      rw [hκ0]
      fin_cases i <;> rfl
    have h2 : (G.symm (γ q.1, q.2)).2 ∉ D.tori := by
      rwa [hGA (hDV.trans subset_union_right)]
    rw [hjG q hq']
    exact ⟨(body_mem_surface_iff S h2).trans (hGA (fun y hy => .inl (.inl hy)) _),
      (S.body_mem_curve_iff _ h2).trans (hGA (fun y hy => .inl (.inr hy)) _)⟩
  · obtain ⟨q, hq, h2, h3⟩ := hk' p
    rw [h3, hk₀' q hq, ← h2]
    exact ⟨S.neck_notMem_surface _, neck_mem_curve_iff _ _⟩
  · have h2 : G q = (γ s, h (γ s) (ψ 1 q).2) := by rw [hψG, hs]
    have h3 : (G q).2 ∉ D.tori := fun h3 => hq <| by
      rw [← G.symm_apply_apply q]
      exact (hGA (hDV.trans subset_union_right) (G q)).2 h3
    rw [h2] at h3
    refine (hjG (s, h (γ s) (ψ 1 q).2) h3).trans (congrArg S.body ?_)
    exact (congrArg G.symm h2.symm).trans (G.symm_apply_apply q)

end CobordismData

end FarTopology.Excision
