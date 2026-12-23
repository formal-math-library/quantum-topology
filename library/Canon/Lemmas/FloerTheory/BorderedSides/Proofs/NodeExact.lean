/-
The node model places the middle level exactly.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.MiddleLevel
import Canon.Lemmas.Covering.LocalCocycleExtension
import Canon.Lemmas.FloerTheory.BorderedSides.Exact
import Canon.Lemmas.FloerTheory.BorderedSides.LevelExtension
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# The middle level of a top height is exact

For a height with one maximum, the part above the middle level is what the traces of the upper
saddles compress and the part below it what the traces of the lower saddles compress.  A local
cocycle of the level with potentials on the traces is carried along the orbits; above, the
maximum is filled in, a punctured ball about it being simply connected, and below, the collar is
first pushed to the height of half its width.

## Main results

* `FloerTheory.BorderedSides.isExact_middle`: the exactness.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric BorderedFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedSides

/-- A point of a three-manifold has small neighbourhoods that are, without the point, simply
connected. -/
private theorem exists_punctured_nhds {X : Type*} [TopologicalSpace X]
    (χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) {p : X} (hp : p ∈ χ.source)
    (h0 : χ p = 0) {N : Set X} (hN : N ∈ 𝓝 p) :
    ∃ W, W ⊆ N ∧ IsOpen W ∧ p ∈ W ∧ SimplyConnectedSpace ↥(W \ {p}) ∧
      LocallyPathConnectedSpace ↥(W \ {p}) := by
  set S := χ.source ∩ interior N
  have hS : IsOpen S := χ.open_source.inter isOpen_interior
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1
    (χ.isOpen_image_of_subset_source hS inter_subset_left) (χ p)
    (mem_image_of_mem χ ⟨hp, mem_interior_iff_mem_nhds.2 hN⟩)
  rw [h0] at hrS
  set W := S ∩ χ ⁻¹' ball 0 r
  have hW : IsOpen W := (χ.continuousOn.mono inter_subset_left).isOpen_inter_preimage hS isOpen_ball
  have hpW : p ∈ W := ⟨⟨hp, mem_interior_iff_mem_nhds.2 hN⟩, by simp [h0, hr]⟩
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ χ.target := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hrS hx
    exact χ.map_source hy.1
  have hsymm : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r \ {0}, χ.symm x ∈ W \ {p} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hrS hx.1
    rw [χ.left_inv hy.1]
    exact ⟨⟨hy, hx.1⟩, fun e => hx.2 (by rw [e]; exact h0)⟩
  let e : ↥(W \ {p}) ≃ₜ ↥(ball (0 : EuclideanSpace ℝ (Fin 3)) r \ {0}) :=
    { toFun := fun w => ⟨χ w, w.2.1.2, fun e => w.2.2 (χ.injOn w.2.1.1.1 hp (e.trans h0.symm))⟩
      invFun := fun x => ⟨χ.symm x, hsymm x x.2⟩
      left_inv := fun w => Subtype.ext (χ.left_inv w.2.1.1.1)
      right_inv := fun x => Subtype.ext (χ.right_inv (hsub x.2.1))
      continuous_toFun :=
        (χ.continuousOn.comp_continuous continuous_subtype_val fun w => w.2.1.1.1).subtype_mk _
      continuous_invFun :=
        (χ.continuousOn_symm.comp_continuous continuous_subtype_val
          fun x => hsub x.2.1).subtype_mk _ }
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := (Metric.isSimplyConnected_ball_diff_singleton (E := EuclideanSpace ℝ (Fin 3))
    hr).simplyConnectedSpace
  have : LocallyPathConnectedSpace ↥(ball (0 : EuclideanSpace ℝ (Fin 3)) r \ {0}) :=
    (isOpen_ball.sdiff isClosed_singleton).locallyPathConnectedSpace
  exact ⟨W, fun y hy => interior_subset hy.1.2, hW, hpW, e.toHomotopyEquiv.simplyConnectedSpace,
    e.isOpenEmbedding.locallyPathConnectedSpace⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
  {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} [IsEmpty N.carrier]
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}
  (F : IsMiddleFlow W f v δ low high top c v' Θ)

include F

omit [IsEmpty N.carrier] in
/-- What is below the middle level moves onto its part above half the width, fixing the level. -/
private theorem exists_squeeze :
    ∃ r : C({q | f q ≤ c}, {q | δ / 2 ≤ f q ∧ f q ≤ c}),
      ∀ q, f q.1 = c → ((r q : W.carrier)) = q := by
  classical
  have hfc : Continuous fun q : {q | f q ≤ c} => f q :=
    F.height.contMDiff.continuous.comp continuous_subtype_val
  have hδ := F.height.pos
  have hδc := F.lt_middle
  set hoe := W.isOpenEmbedding_inCollar.isEmbedding.toHomeomorph
  have hmem : ∀ q : {q | f q ≤ c}, f q < δ → (q : W.carrier) ∈ range W.inCollar := fun q hq => by
    obtain ⟨p, -, e⟩ := F.height.exists_inCollar hq
    exact ⟨p, e⟩
  let π : {q : {q | f q ≤ c} | f q < δ} → M.carrier := fun q =>
    (hoe.symm ⟨q.1.1, hmem q.1 q.2⟩).2
  have hπ : Continuous π := continuous_snd.comp (hoe.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have hcoll : ∀ q, W.inCollar (Manifold.halfLineMk (f q.1.1), π q) = q.1.1 := fun q => by
    obtain ⟨p, hp, e⟩ := F.height.exists_inCollar q.2
    have hpq : hoe.symm ⟨q.1.1, hmem q.1 q.2⟩ = p := hoe.symm_apply_eq.2 (Subtype.ext e.symm)
    simp only [π, hpq]
    conv_rhs => rw [← e]
    rw [← hp]
    exact congrArg (fun a => W.inCollar (a, p.2)) (Manifold.halfLineMk_coord p.1)
  let ρ : {q | f q ≤ c} → W.carrier := fun q => if h : f q < δ then
    W.inCollar (Manifold.halfLineMk (max (δ / 2) (f q)), π ⟨q, h⟩) else q
  have hid : ∀ q, δ / 2 ≤ f q.1 → ρ q = q := fun q hq => by
    by_cases h : f q.1 < δ
    · simp only [ρ, dif_pos h, max_eq_right hq]
      exact hcoll ⟨q, h⟩
    · simp only [ρ, dif_neg h]
  have hval : ∀ q, ρ q ∈ {q | δ / 2 ≤ f q ∧ f q ≤ c} := fun q => by
    by_cases hq : δ / 2 ≤ f q.1
    · rw [hid q hq]
      exact ⟨hq, q.2⟩
    · have h : f q.1 < δ := by linarith [not_le.1 hq]
      have h2 : (Manifold.halfLineMk (δ / 2)).1 0 = δ / 2 :=
        Manifold.halfLineCoord_mk_of_nonneg (by linarith)
      simp only [ρ, dif_pos h, max_eq_left (not_le.1 hq).le, mem_ofPred_eq]
      rw [F.height.inCollar _ (by rw [h2]; linarith), h2]
      exact ⟨le_rfl, by linarith⟩
  have hρ : Continuous ρ := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases h : f q.1 < δ
    · have ho : IsOpen {q : {q | f q ≤ c} | f q < δ} := isOpen_lt hfc continuous_const
      refine (ho.continuousOn_iff (f := ρ)).1 ?_ h
      rw [continuousOn_iff_continuous_domRestrict]
      have hcomp : Continuous fun a : {q : {q | f q ≤ c} | f q < δ} =>
          W.inCollar (Manifold.halfLineMk (max (δ / 2) (f a.1.1)), π a) :=
        W.continuous_inCollar.comp ((Manifold.continuous_halfLineMk.comp
          (continuous_const.max (hfc.comp continuous_subtype_val))).prodMk hπ)
      refine hcomp.congr fun a => ?_
      simp only [domRestrict_apply, ρ, dif_pos (show f a.1.1 < δ from a.2)]
    · refine continuous_subtype_val.continuousAt.congr ?_
      filter_upwards [hfc.continuousAt.eventually
        (eventually_gt_nhds (show δ / 2 < f q.1 by linarith [not_lt.1 h]))] with a ha
      exact (hid a ha.le).symm
  exact ⟨⟨fun q => ⟨ρ q, hval q⟩, hρ.subtype_mk _⟩, fun q hq => hid q (by linarith)⟩

/-- **The middle level is exact.** -/
theorem isExact_middle {e : H.Surface → W.carrier} (he : Topology.IsEmbedding e)
    (hr : range e = {q | f q = c})
    (ha : (e '' ⋃ i, range (H.alpha i)) = {q | f q = c ∧
      ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = low ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 p)})
    (hb : (e '' ⋃ j, range (H.beta j)) = {q | f q = c ∧
      ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = high ∧
        Tendsto (fun t => Θ t q) atTop (𝓝 p)})
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] {ι : P → W.carrier}
    (hι : Sutured.EndFlow.IsInteriorModel (n := 3) ι) {e' : H.Surface → P}
    (he' : ∀ x, ι (e' x) = e x) :
    IsExact H ι {y | f (ι y) < c} e' := by
  classical
  have hfc := F.height.contMDiff.continuous
  have hfe : ∀ x, f (e x) = c := fun x => hr.subset (mem_range_self x)
  have hkill : ∀ {G : Type} [Group G] {φ : H.Surface → H.Surface → G} {κ : Type} [Finite κ]
      {A : κ → Circle → H.Surface}, (∀ i, Continuous (A i)) →
      (Pairwise fun i j => Disjoint (range (A i)) (range (A j))) →
      (∀ i, Killed φ (range (A i))) → IsCompact (⋃ i, range (A i)) ∧ Killed φ (⋃ i, range (A i)) :=
    fun hc hd hk => ⟨isCompact_iUnion fun i => isCompact_range (hc i),
      Killed.iUnion (fun i => (isCompact_range (hc i)).isClosed) hd hk⟩
  refine ⟨?_, ?_⟩
  · -- above: reversed, the flow descends to the upper saddles
    refine ⟨fun x => by simp [he', hfe], fun G _ φ hφ hA => ?_⟩
    obtain ⟨hK, hKφ⟩ := hkill (fun j => (H.circle_spec.1 j).1.contMDiff.continuous)
      H.circle_spec.2.2.1 hA
    have htop : c < f top := F.mem.2.trans F.height.high_lt
    set Y := {q | c ≤ f q ∧ q ≠ top}
    have hXY : ∀ x, e x ∈ Y := fun x => ⟨(hfe x).ge, fun e' => htop.ne (e' ▸ (hfe x).symm)⟩
    obtain ⟨ψ₀, u, hψ₀, hu⟩ := F.flow.neg.exists_levelExtension he
      (hr.trans (Set.ext fun q => by simp only [mem_ofPred_eq, neg_eq_zero, sub_eq_zero]))
      (fun q hq => neg_ne_zero.2 (F.field_middle (by linarith))) hφ hK hKφ (Y := Y) hXY
      fun y hy => by
        have hlt := F.height.lt_top y hy.2
        refine ⟨by linarith [hy.1], c - (f y + f top) / 2, by linarith,
          (F.finite_zeros F.middle_pos).subset fun p hp => ⟨neg_eq_zero.1 hp.1,
            by linarith [hp.2.2]⟩, fun q p hq hv hpI hlim => ?_⟩
        have hp : c ≤ f p := by linarith [hpI.2]
        obtain ⟨hc, rfl | hl | ⟨hh, -⟩⟩ :=
          F.critical_of_zero (F.middle_pos.trans_le hp) (neg_eq_zero.1 hv)
        · linarith [hpI.1]
        · linarith [F.mem.1]
        · exact hb.symm.subset ⟨by linarith, p, hc, hh,
            by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot⟩
    -- the maximum is filled in
    set S := {q : W.carrier | c ≤ f q}
    set t : S := ⟨top, htop.le⟩
    have hYS : Y ⊆ S := fun q hq => hq.1
    have hrange : range (inclusion hYS) = {t}ᶜ := by
      ext a
      simp only [range_inclusion, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, Y, t,
        Subtype.ext_iff]
      exact ⟨fun h => h.2, fun h => ⟨a.2, h⟩⟩
    have hj : Topology.IsOpenEmbedding (inclusion hYS) :=
      ⟨Topology.IsEmbedding.inclusion hYS, hrange ▸ isClosed_singleton.isOpen_compl⟩
    let ψ₁ : S → S → G := fun a b =>
      if h : (a : W.carrier) ∈ Y ∧ (b : W.carrier) ∈ Y then ψ₀ ⟨a, h.1⟩ ⟨b, h.2⟩ else 1
    have hψ₁ : ∀ a b : Y, ψ₁ (inclusion hYS a) (inclusion hYS b) = ψ₀ a b := fun a b =>
      dif_pos (And.intro a.2 b.2)
    have hmem : ∀ a ∉ ({t} : Set S), ∃ y, inclusion hYS y = a := fun a ha => hrange.symm.subset ha
    obtain ⟨χ, hχt, hχ0⟩ :
        ∃ χ : OpenPartialHomeomorph W.carrier (EuclideanSpace ℝ (Fin 3)),
          top ∈ χ.source ∧ χ top = 0 := by
      obtain ⟨-, -, -, -, χ, h1, h2, -⟩ := F.height.critical top F.height.critical_top
      exact ⟨χ, h1, h2⟩
    obtain ⟨ψ₂, hψ₂, hext⟩ := exists_isLocalCocycle_extension (ψ := ψ₁)
      (isClosed_singleton (x := t))
      (fun a ha => by obtain ⟨y, rfl⟩ := hmem a ha; rw [hψ₁, hψ₀.self])
      (fun a ha => by
        obtain ⟨y, rfl⟩ := hmem a ha
        rw [← hj.map_nhds_eq, eventually_map]
        filter_upwards [hψ₀.trans y] with z hz
        rw [← hj.map_nhds_eq, eventually_map]
        exact hz.mono fun w hw => by simpa only [hψ₁] using hw)
      fun a ha N' hN' => by
        obtain rfl : a = t := ha
        obtain ⟨O, hO, hON⟩ := mem_nhds_subtype S t N' |>.1 hN'
        obtain ⟨V, hVO, hV, htV, hsc, hlp⟩ := exists_punctured_nhds χ hχt hχ0
          (inter_mem hO ((isOpen_lt continuous_const hfc).mem_nhds htop))
        let η : ↥(Subtype.val ⁻¹' V \ {t} : Set S) ≃ₜ ↥(V \ {top}) :=
          { toFun := fun a => ⟨a.1.1, a.2.1, fun e => a.2.2 (Subtype.ext e)⟩
            invFun := fun b => ⟨⟨b.1, le_of_lt (show c < f b.1 from (hVO b.2.1).2)⟩, b.2.1,
              fun e => b.2.2 (congrArg Subtype.val e)⟩
            left_inv := fun a => rfl
            right_inv := fun b => rfl
            continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
        exact ⟨Subtype.val ⁻¹' V, fun a ha => hON (hVO ha).1,
          hV.preimage continuous_subtype_val, htV, η.toHomotopyEquiv.simplyConnectedSpace,
          η.isOpenEmbedding.locallyPathConnectedSpace⟩
    let T : ({y | f (ι y) < c}ᶜ : Set P) → S := fun y =>
      ⟨ι y, not_lt.1 (show ¬f (ι y) < c from y.2)⟩
    refine ⟨fun a b => ψ₂ (T a) (T b), u, isLocalCocycle_comap hψ₂
      ((hι.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _), fun x =>
        Eventually.of_forall fun y => ?_⟩
    have hT : ∀ z h, T ⟨e' z, h⟩ = inclusion hYS ⟨e z, hXY z⟩ := fun z _ => Subtype.ext (he' z)
    have hne : ∀ z : Y, inclusion hYS z ∉ ({t} : Set S) := fun z =>
      hrange.subset (mem_range_self z)
    exact (congrArg₂ ψ₂ (hT x _) (hT y _)).trans
      (((hext _ (hne _) _ (hne _)).trans (hψ₁ _ _)).trans (hu x y))
  · -- below: the flow descends to the lower saddles above the collar
    have hlow : ∀ q ∈ lowerBody ι {y | f (ι y) < c}, f q ≤ c := by
      refine fun q hq => not_lt.1 fun hlt => hq ?_
      have hint : q ∈ range ι := hι.range_eq ▸
        (F.height.isInteriorPoint_iff q).2 (F.middle_pos.trans hlt)
      obtain ⟨y, rfl⟩ := hint
      refine mem_image_of_mem ι fun hy => hlt.not_ge ?_
      exact closure_minimal (show {y | f (ι y) < c} ⊆ {y | f (ι y) ≤ c} from fun z hz => le_of_lt
          (show f (ι z) < c from hz))
        (isClosed_le (hfc.comp hι.isOpenEmbedding.continuous) continuous_const) hy
    have hclosure : ∀ x, e' x ∈ closure {y | f (ι y) < c} := fun x => by
      rw [hι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, mem_preimage, he']
      refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (f := fun s => Θ s (e x)) ?_ ?_
      · exact ((F.flow.continuous_orbit (e x)).tendsto' 0 _ (F.flow.map_zero _)).mono_left
          nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hlt := F.flow.strictMono_height (F.field_middle (hfe x)) (show s < 0 from hs)
      simp only [F.flow.map_zero, hfe] at hlt
      obtain ⟨y, hy⟩ : Θ s (e x) ∈ range ι := hι.range_eq ▸
        (F.flow.mem_interior_iff s _).2 (F.middle_mem_interior (hfe x))
      exact ⟨y, show f (ι y) < c by rw [hy]; linarith, hy⟩
    refine ⟨fun x ⟨y, hy, hyx⟩ => hy (hι.isOpenEmbedding.injective hyx ▸ hclosure x),
      fun G _ φ hφ hA => ?_⟩
    obtain ⟨hK, hKφ⟩ := hkill (fun i => (H.circle_spec.2.1 i).1.contMDiff.continuous)
      H.circle_spec.2.2.2 hA
    have hδ := F.height.pos
    have hXY : ∀ x, e x ∈ {q | δ / 2 ≤ f q ∧ f q ≤ c} := fun x =>
      ⟨by linarith [hfe x, F.lt_middle], (hfe x).le⟩
    obtain ⟨ψ₀, u, hψ₀, hu⟩ := F.flow.exists_levelExtension he
      (hr.trans (Set.ext fun q => sub_eq_zero.symm))
      (fun q hq => F.field_middle (sub_eq_zero.1 hq)) hφ hK hKφ hXY
      fun y hy => by
        refine ⟨sub_nonpos.2 hy.2, δ / 4 - c, by linarith [hy.1],
          (F.finite_zeros (by linarith : 0 < δ / 4)).subset fun p hp => ⟨hp.1,
            by linarith [hp.2.1]⟩, fun q p hq hv hpI hlim => ?_⟩
        obtain ⟨hc, hl⟩ := F.eq_low_of_zero
          ⟨by linarith [hpI.1], by linarith [hpI.2, F.mem.2]⟩ hv
        exact ha.symm.subset ⟨sub_eq_zero.1 hq, p, hc, hl, hlim⟩
    obtain ⟨r, hr'⟩ := exists_squeeze F
    let T : lowerBody ι {y | f (ι y) < c} → {q | f q ≤ c} := fun q => ⟨q, hlow q q.2⟩
    refine ⟨fun a b => ψ₀ (r (T a)) (r (T b)), u, isLocalCocycle_comap hψ₀
      (r.continuous.comp (continuous_subtype_val.subtype_mk _)), fun x =>
        Eventually.of_forall fun y => ?_⟩
    have hT : ∀ z h, r (T ⟨(ι ∘ e') z, h⟩) = ⟨e z, hXY z⟩ := fun z _ =>
      Subtype.ext ((hr' _ (by simp [T, he', hfe])).trans (he' z))
    exact (congrArg₂ ψ₀ (hT x _) (hT y _)).trans (hu x y)

end FloerTheory.BorderedSides

end
