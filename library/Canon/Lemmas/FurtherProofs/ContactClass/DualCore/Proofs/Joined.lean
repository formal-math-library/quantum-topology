/-
The circles of a turned two-handle triple are joined to the axes of the tube of the knot.
-/
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Complement
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.CoreDisc
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.DualMap
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.LogOffDisc
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.MeridianJoined
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.CircleExtension
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.ComplementExtension
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.DiscJoined
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Filled
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.PushedDisc
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The circles of a triple are joined to the axes of the tube

In the upper body without the knot the framing circle of a turned two-handle triple is joined to a
parallel of the knot, and its dual circle to a meridian, by annuli with a common segment.

## Main results

* `FurtherProofs.ContactClass.DualCore.IsCoreSystem.exists_isJoined`: this.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- The angle is continuous on the circle off `-1`. -/
theorem continuousAt_arg_circle {z : Circle} (h : z ≠ -1) :
    ContinuousAt (fun z : Circle => Complex.arg z) z := by
  refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
    ⟨fun h0 => h ?_, Circle.coe_ne_zero z⟩)).comp continuous_subtype_val.continuousAt
  rw [← Circle.exp_arg z, h0]
  exact Circle.ext (by simp)

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {n : ℕ} {b g : Fin (n + 1) → C(Circle, D₀.Surface)}

/-- The common surface lies in the manifold of the knot as an embedded surface. -/
theorem isEmbedding_surfaceMap : IsEmbedding (surfaceMap σ) :=
  D.isDiagram.complexStructure.isEmbedding.comp σ.surfaceEquiv.1.isEmbedding

/-- The common surface is the intersection of the two bodies. -/
theorem range_surfaceMap : range (surfaceMap σ) = D.lowerBody ∩ D.upperBody := by
  rw [← D.isDiagram.complexStructure.range_eq]
  exact σ.surfaceEquiv.1.surjective.range_comp _

/-- The disc of the circle dual to the knot is pushed off the surface. -/
theorem IsCoreSystem.exists_pushed_disc (hs : IsCoreSystem σ b g) :
    ∃ F : closedBall (0 : ℂ) 1 → X.carrier, IsEmbedding F ∧ range F ⊆ D.upperBody ∧
      (∀ z, F z ∈ D.lowerBody ↔ ‖(z : ℂ)‖ = 1) ∧
      (∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = surfaceMap σ (b 0 u)) ∧
      ∀ z, F z ∈ range (K 0) ↔ (z : ℂ) = 0 := by
  obtain ⟨F, hF, hFU, hFK, hFb⟩ := hs.exists_disc
  obtain ⟨e, he⟩ := D.isDiagram.isPointed.isHeegaardSplitting.exists_homeomorph_snd
  have hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ∃ u : Circle, (z : ℂ) = u ∧ F z = surfaceMap σ (b 0 u) := fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl, hFb _ _ rfl⟩
  have hKS : Disjoint (range (K 0)) D.lowerBody := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ hx
    exact (σ.surfaceEquiv.2.2.1 (mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, by simp⟩, T.core 0 t⟩)).2 hx
  obtain ⟨F', h1, h2, h3, h4, h5⟩ := DualCore.exists_pushed_disc e he
    (K.isCompact_range_component 0).isClosed hKS hF hFU fun z hz => by
      obtain ⟨u, -, hu⟩ := hrim z hz
      exact hu ▸ (range_surfaceMap.subset (mem_range_self _)).1
  refine ⟨F', h1, h2, h3, fun z u hzu => ?_, fun z => (h5 z).trans (hFK z)⟩
  rw [h4 z (hzu ▸ Circle.norm_coe u), hFb z u hzu]

/-- The dual map of the circle dual to the knot extends over the upper body and has a logarithm off
the disc. -/
theorem IsCoreSystem.exists_log (hs : IsCoreSystem σ b g) {F : closedBall (0 : ℂ) 1 → X.carrier}
    (hF : IsEmbedding F) (hFU : range F ⊆ D.upperBody)
    (hFb : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = surfaceMap σ (b 0 u)) :
    ∃ V : C(D.upperBody, Circle),
      (∀ f : C(Circle, D.upperBody), (∀ t, (f t : X.carrier) = surfaceMap σ (g 0 t)) →
        (Circle.degree (V.comp f)).natAbs = 1) ∧
      ∃ L : D.upperBody → ℝ, ContinuousOn L {y | (y : X.carrier) ∉ range F} ∧
        ∀ y : D.upperBody, (y : X.carrier) ∉ range F → Circle.exp (L y) = V y := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  obtain ⟨u, hu, hug⟩ := exists_dualMap (hs.smooth 0).1
  obtain ⟨r, hr⟩ := hs.range_fst
  -- the dual map extends over the upper body
  obtain ⟨V, hV⟩ := DualCore.exists_extension D (u.comp σ.surfaceEquiv.1.symm)
    (b := fun k => ⟨D.upper k, hι.continuous_iff.2
      (D.isDiagram.upper_isSmoothEmbedding k).contMDiff.continuous⟩) (fun _ => rfl) fun k => by
    have hk : ∀ t, ∃ s, σ.surfaceEquiv.1 (b (r.symm k) s) = D.upper k t := fun t => by
      obtain ⟨s, hs⟩ := (hr (r.symm k)).symm.subset ⟨t, by rw [r.apply_symm_apply]⟩
      exact ⟨s, hι.injective hs⟩
    by_cases h0 : r.symm k = 0
    · convert Circle.degree_const (-1) using 2
      ext1 t
      obtain ⟨s, hs⟩ := hk t
      simp [← hs, h0, (hu _).2 (mem_range_self s)]
    · refine degree_eq_zero_of_neg_one (.inl fun t ht => ?_)
      obtain ⟨s, hs'⟩ := hk t
      refine disjoint_left.1 (hs.disjoint _ _ h0).1 (mem_range_self s) ((hu _).1 ?_)
      simpa [← hs'] using ht
  have hV' : ∀ (y : D.upperBody) x, (y : X.carrier) = surfaceMap σ x → V y = u x := fun y x hy => by
    simpa using hV (σ.surfaceEquiv.1 x) y hy
  refine ⟨V, fun f hf => ?_, ?_⟩
  · convert hug (g 0) (hs.smooth 0).2 hs.apply_eq_iff hs.crossing using 3
    ext1 t
    exact hV' _ _ (hf t)
  -- it has a logarithm on the surface off the disc, so one off the disc
  obtain ⟨e, he⟩ := D.isDiagram.isPointed.isHeegaardSplitting.exists_homeomorph_snd
  have hP := Manifold3.isCompact_handlebody D.genus
  set F' : closedBall (0 : ℂ) 1 → ℂ × ℝ := fun z => e ⟨F z, hFU (mem_range_self z)⟩
  have hmem : ∀ y : D.upperBody, (e y : ℂ × ℝ) ∈ range F' ↔ (y : X.carrier) ∈ range F := fun y => by
    simp only [F', mem_range, Subtype.coe_inj, e.injective.eq_iff, Subtype.ext_iff]
  classical
  set θ : ℂ × ℝ → ℝ := fun p =>
    if hp : p ∈ Manifold3.handlebody D.genus then Complex.arg (V (e.symm ⟨p, hp⟩)) else 0
  have hfr : ∀ p : ↥(frontier (Manifold3.handlebody D.genus) \ range F'),
      (p : ℂ × ℝ) ∈ Manifold3.handlebody D.genus := fun p => hP.isClosed.frontier_subset p.2.1
  have hθ : ContinuousOn θ (frontier (Manifold3.handlebody D.genus) \ range F') := by
    rw [continuousOn_iff_continuous_domRestrict, show domRestrict _ θ =
      fun p : ↥(frontier (Manifold3.handlebody D.genus) \ range F') =>
        Complex.arg (V (e.symm ⟨p, hfr p⟩)) from funext fun p => dif_pos (hfr p)]
    have hc : Continuous fun p : ↥(frontier (Manifold3.handlebody D.genus) \ range F') =>
      V (e.symm ⟨p, hfr p⟩) := by fun_prop
    refine continuous_iff_continuousAt.2 fun p =>
      (continuousAt_arg_circle fun h1 => ?_).comp hc.continuousAt
    set y := e.symm ⟨p, hfr p⟩
    have hy : (e y : ℂ × ℝ) = p := by simp [y]
    obtain ⟨x, hx⟩ := range_surfaceMap.symm.subset ⟨(he y).2 (hy ▸ p.2.1), y.2⟩
    obtain ⟨t, rfl⟩ := (hu x).1 ((hV' y x hx.symm).symm.trans h1)
    exact p.2.2 (hy ▸ (hmem y).2
      ⟨⟨t, mem_closedBall_zero_iff.2 (Circle.norm_coe t).le⟩, (hFb _ t rfl).trans hx⟩)
  obtain ⟨L, hL, hLV⟩ := exists_log_off_disc hP (F := F')
    (IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (hF.codRestrict _ _))) (V.comp e.symm) hθ
    fun x _ => by simp [θ, dif_pos x.2]
  refine ⟨fun y => L (e y), hL.comp (continuous_subtype_val.comp e.continuous).continuousOn
    fun y hy => ⟨(e y).2, fun h => hy ((hmem y).1 h)⟩, fun y hy => ?_⟩
  simpa using hLV (e y) fun h => hy ((hmem y).1 h)

/-- **The framing circle is joined to a parallel and its dual circle to a meridian.** -/
theorem IsCoreSystem.exists_isJoined (hs : IsCoreSystem σ b g) (hT : T.closedTube ⊆ D.upperBody)
    {i : C(D₀.Surface, ↥(D.upperBody \ range (K 0)))}
    (hi : ∀ x, (i x : X.carrier) = surfaceMap σ x) :
    (∃ d, IsJoined (i ∘ g 0) (fun t => (puncturedTube T hT).toFun (2 * π * t, .ofCircle 1)) d ∧
      IsJoined (i ∘ b 0)
        (fun t => (puncturedTube T hT).toFun (0, .ofCircle (Circle.exp (2 * π * t)))) d) ∧
    ∀ x, Surjective (FundamentalGroup.map i x) := by
  have hι := isEmbedding_surfaceMap (σ := σ)
  have hsp := D.isDiagram.isPointed.isHeegaardSplitting
  obtain ⟨F, hF, hFU, hFS, hFb, hFK⟩ := hs.exists_pushed_disc
  obtain ⟨V, hVg, L, hL, hLV⟩ := hs.exists_log hF hFU hFb
  obtain ⟨_, _, _, hX⟩ := good_complement T hsp.exists_homeomorph_snd.choose hT
  have hS : Surface.IsOfType D₀.Surface D.genus 0 0 := hsp.isOfType_inter.of_homeomorph
    (hι.toHomeomorph.trans (Homeomorph.setCongr range_surfaceMap)).symm
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace D₀.Surface := ChartedSpace.locallyPathConnectedSpace ℂ _
  have : PathConnectedSpace D₀.Surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the disc without its centre in the complement of the knot
  set f : PuncturedDisc → ↥(D.upperBody \ range (K 0)) := fun z =>
    ⟨F ⟨z, mem_closedBall_zero_iff.2 z.2.1⟩, hFU (mem_range_self _), fun hz => z.2.2 ((hFK _).1 hz)⟩
  obtain ⟨r, q, hf⟩ := exists_isCoreDisc T hT hF (f := f)
    (fun z z' h => congrArg F (Subtype.ext h.symm)) hFK
  have hfF : ∀ y : ↥(D.upperBody \ range (K 0)), (y : X.carrier) ∈ range F → y ∈ range f := by
    rintro y ⟨z, hz⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.1 z.2, fun h0 => y.2.2 (hz ▸ (hFK z).2 h0)⟩, Subtype.ext hz⟩
  have hfu : ∀ u, i (b 0 u) = f (.ofCircle u) := fun u =>
    Subtype.ext ((hi _).trans (hFb _ u rfl).symm)
  have hfb : ∀ x, i x ∈ range f ↔ x ∈ range (b 0) := by
    refine fun x => ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      have hz' : F ⟨z, _⟩ = surfaceMap σ x := (congrArg Subtype.val hz).trans (hi x)
      have h1 := (hFS _).1 (hz' ▸ (range_surfaceMap.subset (mem_range_self x)).1)
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, hι.injective ((hFb _ _ rfl).symm.trans hz')⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, (hfu u).symm⟩
  set v : C(↥(D.upperBody \ range (K 0)), D.upperBody) :=
    ⟨inclusion sdiff_subset, continuous_inclusion _⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨Λ, hΛ⟩ := Bruschlinsky.isNull_of_contractibleSpace
    (V.comp ⟨fun z => ⟨F z, hFU (mem_range_self z)⟩, by fun_prop⟩)
  have hone : b 0 1 = g 0 1 := (hs.apply_eq_iff 1 1).2 ⟨rfl, rfl⟩
  obtain ⟨⟨s, hsr, hj⟩, hsurj⟩ := hf.exists_isJoined hX i (γ := g 0)
    (by
      rw [show i ⁻¹' range f = range (b 0) from Set.ext hfb]
      exact isPathConnected_range (b 0).continuous)
    (fun u => (hfb _).trans ⟨fun ⟨t, ht⟩ => ((hs.apply_eq_iff _ _).1 ht).2,
      fun hu => ⟨1, hu ▸ hone⟩⟩)
    (hone ▸ hfu 1) (hs.isFilled hT hi) (u := V.comp v) (L := L ∘ v)
    (Λ := fun z => Λ ⟨z, mem_closedBall_zero_iff.2 z.2.1⟩)
    (hL.comp v.continuous.continuousOn fun y hy h1 => hy (hfF y h1))
    (fun y hy => hLV (v y) fun h1 => hy (hfF y h1)) (by fun_prop) (fun z => (hΛ _).symm)
    (hVg ((v.comp i).comp (g 0)) fun t => hi _)
  refine ⟨?_, hsurj⟩
  obtain ⟨w, hw, hwb⟩ := exists_dualMap (hs.smooth 0).2
  obtain ⟨w', hw'⟩ := hs.exists_extension hi w fun k => degree_eq_zero_of_neg_one <| .inl
    fun t ht => disjoint_left.1 (hs.disjoint _ _ k.succ_ne_zero).2.2 (mem_range_self t)
      ((hw _).1 ht)
  exact hf.exists_isJoined_meridian (β := i.comp (b 0)) (v := w') hfu
    (by
      rw [← ContinuousMap.comp_assoc, hw']
      refine hwb _ (hs.smooth 0).1 (fun s t => eq_comm.trans ((hs.apply_eq_iff t s).trans and_comm))
        fun h0 => hs.crossing ?_
      rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap, h0, neg_zero]) hsr hj

end FurtherProofs.ContactClass.DualCore

end
