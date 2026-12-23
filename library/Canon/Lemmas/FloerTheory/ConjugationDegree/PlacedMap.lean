/-
The old surface without its disc in a placed connected sum with a torus.
-/
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.Sutured.Decomposition.SheetEuler

/-!
# The old part of a placed connected sum

The surface of a diagram without its disc lies in the surface of a placed connected sum with a
torus.  The inclusion is biholomorphic and carries the circles to circles.  A function that is
constant on the disc is continued over the torus by its value there.

## Main definitions

* `FloerTheory.ConjugationDegree.placedMap`: the inclusion.
* `FloerTheory.ConjugationDegree.continueDomain`: the continued function.

## Main results

* `FloerTheory.ConjugationDegree.isStraightening_comap`: positive crossing charts pull back.
* `FloerTheory.ConjugationDegree.carriesCurves_placedMap`: the circles.
* `FloerTheory.ConjugationDegree.points_of_appendsCrossing`: the points of `x × {c}`.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily
open SymmetricProductSpace (points)
open FloerTheory.NaturalityStabilisation (notMem_disc basepoint_notMem_disc mem_newPart_source)

noncomputable section

namespace FloerTheory.ConjugationDegree

section Pieces

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- A complex differentiable map of an open set is analytic there. -/
theorem contMDiffOn_omega {f : S → S'} {U : Set S} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f U := by
  intro p hp
  refine (contMDiffAt_iff.2 ⟨(hf.continuousOn.continuousAt (hU.mem_nhds hp)),
    ContDiffAt.contDiffWithinAt ?_⟩).contMDiffWithinAt
  set O : Set ℂ := (chartAt ℂ p).target ∩
    (chartAt ℂ p).symm ⁻¹' (U ∩ f ⁻¹' (chartAt ℂ (f p)).source)
  have hOo : IsOpen O := (chartAt ℂ p).isOpen_inter_preimage_symm
    (hf.continuousOn.isOpen_inter_preimage hU (chartAt ℂ (f p)).open_source)
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) O :=
    (mdifferentiableOn_atlas (chart_mem_atlas ℂ (f p))).comp
      (hf.comp ((mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ p)).mono inter_subset_left)
        fun z hz => hz.2.1)
      fun z hz => hz.2.2
  have hmem : chartAt ℂ p p ∈ O := ⟨mem_chart_target ℂ p, by
    simp [(chartAt ℂ p).left_inv (mem_chart_source ℂ p), hp]⟩
  exact ((mdifferentiableOn_iff_differentiableOn.1 hd).analyticAt
    (hOo.mem_nhds hmem)).contDiffAt

/-- **Positive crossing charts pull back** along partial biholomorphisms. -/
theorem isStraightening_comap (e : OpenPartialHomeomorph S S')
    (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source) {a : S} (ha : a ∈ e.source)
    {Ψ : OpenPartialHomeomorph S' ℂ} (h : IsStraightening 1 (e a) Ψ)
    (hsub : Ψ.source ⊆ e '' (e.source ∩ (chartAt ℂ a).source)) :
    IsStraightening 1 a (e ≫ₕ Ψ) := by
  have he' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target :=
    RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target he
      e.bijOn e.invOn
      e.continuousOn_symm
  have hω := contMDiffOn_omega e.open_source he
  have hω' := contMDiffOn_omega e.open_target he'
  set c := chartAt ℂ a
  set c' := chartAt ℂ (e a)
  set T : OpenPartialHomeomorph ℂ ℂ := (c'.symm ≫ₕ e.symm) ≫ₕ c
  have hTω : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω T T.source :=
    contMDiffOn_chart.comp ((hω'.comp (contMDiffOn_chart_symm.mono inter_subset_left)
      fun z hz => hz.2).mono inter_subset_left) fun z hz => hz.2
  have hTω' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω T.symm T.target :=
    contMDiffOn_chart.comp ((hω.comp (contMDiffOn_chart_symm.mono inter_subset_left)
      fun z hz => hz.2.1).mono subset_rfl) fun z hz => hz.2.2
  have hTd : ContDiffOn ℝ 1 T T.source :=
    ((contMDiffOn_iff_contDiffOn.1 hTω).restrict_scalars ℝ).of_le le_top
  have hTd' : ContDiffOn ℝ 1 T.symm T.target :=
    ((contMDiffOn_iff_contDiffOn.1 hTω').restrict_scalars ℝ).of_le le_top
  have hes : ∀ q ∈ Ψ.source, q ∈ e.target ∧ e.symm q ∈ c.source := fun q hq => by
    obtain ⟨z, ⟨hz, hzc⟩, rfl⟩ := hsub hq
    exact ⟨e.map_source hz, by rwa [e.left_inv hz]⟩
  have hmem : ∀ w ∈ ball (0 : ℂ) 1, c' (Ψ.symm w) ∈ T.source ∧
      T (c' (Ψ.symm w)) = c (e.symm (Ψ.symm w)) := fun w hw => by
    have hq := Ψ.map_target (h.target_eq.symm ▸ hw)
    have hc' := h.source_subset hq
    have hl : c'.symm (c' (Ψ.symm w)) = Ψ.symm w := c'.left_inv hc'
    refine ⟨⟨⟨c'.map_source hc', ?_⟩, ?_⟩, ?_⟩
    · show c'.symm (c' (Ψ.symm w)) ∈ e.target
      rw [hl]
      exact (hes _ hq).1
    · show e.symm (c'.symm (c' (Ψ.symm w))) ∈ c.source
      rw [hl]
      exact (hes _ hq).2
    · show c (e.symm (c'.symm (c' (Ψ.symm w)))) = _
      rw [hl]
  have hsrc : ∀ z ∈ (e ≫ₕ Ψ).source, z ∈ c.source ∧ z ∈ e.source ∧ e z ∈ Ψ.source :=
    fun z hz => ⟨e.left_inv hz.1 ▸ (hes _ hz.2).2, hz.1, hz.2⟩
  refine ⟨?_, ⟨ha, h.mem_source⟩, h.map_self, fun z hz => (hsrc z hz).1, ?_, ?_, fun w hw => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target, h.target_eq, inter_eq_left]
    exact fun w hw => (hes _ (Ψ.map_target (h.target_eq.symm ▸ hw))).1
  · exact (hTd.comp h.contDiffOn fun w hw => (hmem w hw).1).congr fun w hw => (hmem w hw).2.symm
  · have hmap : ∀ u ∈ c '' (e ≫ₕ Ψ).source, u ∈ T.target ∧ T.symm u ∈ c' '' Ψ.source ∧
        (e ≫ₕ Ψ) (c.symm u) = Ψ (c'.symm (T.symm u)) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hzc, hze, hzΨ⟩ := hsrc z hz
      have hl : c.symm (c z) = z := c.left_inv hzc
      have hc' := h.source_subset hzΨ
      have hTz : T.symm (c z) = c' (e z) := by
        show c' (e (c.symm (c z))) = _
        rw [hl]
      refine ⟨⟨c.map_source hzc, ?_, ?_⟩, hTz ▸ mem_image_of_mem _ hzΨ, ?_⟩
      · show c.symm (c z) ∈ e.source
        rwa [hl]
      · show e (c.symm (c z)) ∈ c'.source
        rwa [hl]
      · rw [hTz, c'.left_inv hc', hl]
        rfl
    exact (h.contDiffOn_symm.comp (hTd'.mono fun u hu => (hmap u hu).1)
      fun u hu => (hmap u hu).2.1).congr fun u hu => (hmap u hu).2.2
  · obtain ⟨hv, -⟩ := hmem w hw
    have hev : c ∘ (e ≫ₕ Ψ).symm =ᶠ[𝓝 w] T ∘ (c' ∘ Ψ.symm) :=
      eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu => (hmem u hu).2.symm
    have d1 : DifferentiableAt ℝ T (c' (Ψ.symm w)) :=
      (hTd.contDiffAt (T.open_source.mem_nhds hv)).differentiableAt one_ne_zero
    have d2 : DifferentiableAt ℝ (c' ∘ Ψ.symm) w :=
      (h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
    have hp := Stab.det_mfderiv_pos T hTω hTω' hv
    rw [mfderiv_eq_fderiv] at hp
    rw [hev.fderiv_eq, fderiv_comp w d1 d2]
    show 0 < LinearMap.det (_ ∘ₗ _ : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_comp]
    exact mul_pos hp (h.det_pos w hw)

end Pieces

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- The old surface without its disc, in the placed connected sum. -/
def placedMap (h : K.ConnectedSum ε ≃ₜ D'.Surface) :
    OpenPartialHomeomorph D.Surface D'.Surface :=
  (K.oldPart ε).transHomeomorph h

/-- Points off the unit disc lie in the old part. -/
theorem mem_placedMap_source {q : D.Surface} (hq : q ∉ K.chart.symm '' closedBall 0 1) :
    q ∈ (placedMap h).source := by
  show q ∈ (K.oldPart ε).source
  rw [(K.isPlumbing ε).1]
  exact fun h' => hq
    (image_mono (closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num))) h')

/-- A point common to the two parts lies in the neck. -/
theorem mem_disc_of_eq {q : D.Surface} (hq : q ∈ (placedMap h).source) {t : K.Torus}
    (ht : t ∈ (K.newPart ε).source) (he : placedMap h q = h (K.newPart ε t)) :
    q ∈ K.chart.symm '' closedBall 0 1 ∧ t ∈ K.torusChart.symm '' closedBall 0 1 := by
  obtain ⟨hqc, htc, hlt, hzw⟩ :=
    ((K.isPlumbing ε).2.2.2.2.2 q hq t ht).1 (h.injective he)
  refine ⟨⟨K.chart q, mem_closedBall_zero_iff.2 hlt.le, K.chart.left_inv hqc⟩,
    ⟨K.torusChart t, mem_closedBall_zero_iff.2 ?_, K.torusChart.left_inv htc⟩⟩
  have hsrc : q ∉ K.chart.symm '' closedBall 0 (ε : ℝ) := by
    have hq' : q ∈ (K.oldPart ε).source := hq
    rwa [(K.isPlumbing ε).1] at hq'
  have hlo : (ε : ℝ) < ‖K.chart q‖ := lt_of_not_ge fun hle =>
    hsrc ⟨K.chart q, mem_closedBall_zero_iff.2 hle, K.chart.left_inv hqc⟩
  have hn := congrArg norm hzw
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ε.2.1.le] at hn
  by_contra hgt
  nlinarith [not_le.1 hgt, norm_nonneg (K.chart q)]

/-- A family of circles of the placed sum meets the old part in the old circles. -/
theorem placedMap_mem_iff {c : Circle → K.Torus} {m m' : ℕ} {a : Fin m → Circle → D.Surface}
    {a' : Fin m' → Circle → D'.Surface}
    (hc : range c ⊆ range K.lowerCircle ∪ range K.upperCircle)
    (ha : ∀ i, range (a i) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i))
    (hr : range (range ∘ a') = insert (h ∘ K.newPart ε '' range c)
      (range fun i => h ∘ K.oldPart ε '' range (a i)))
    {q : D.Surface} (hq : q ∈ (placedMap h).source) :
    q ∈ curveUnion (range ∘ a) ↔ placedMap h q ∈ curveUnion (range ∘ a') := by
  have key : curveUnion (range ∘ a') = h ∘ K.newPart ε '' range c ∪
      ⋃ i, h ∘ K.oldPart ε '' range (a i) := by
    rw [curveUnion, ← sUnion_range, hr, sUnion_insert, sUnion_range]
  rw [key]
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem (h ∘ K.oldPart ε) hi⟩)
  · rintro (⟨t, ht, hte⟩ | hx)
    · exact (disjoint_left.1 K.disjoint_torusDisc
        (mem_disc_of_eq hq (mem_newPart_source (hc ht)) hte.symm).2 (hc ht)).elim
    · obtain ⟨i, z, hz, hzq⟩ := mem_iUnion.1 hx
      have hzs : z ∈ (placedMap h).source := mem_placedMap_source (notMem_disc (ha i hz))
      exact mem_iUnion.2 ⟨i, (placedMap h).injOn hzs hq hzq ▸ hz⟩

/-- The old part carries the circles of the two families. -/
theorem carriesCurves_placedMap (hh : K.IsPlacedBy ε D' J' h) :
    Sheet.CarriesCurves (placedMap h) (range ∘ D'.lower) (range ∘ D'.upper)
      (range ∘ D.lower) (range ∘ D.upper) where
  fst _ hq := placedMap_mem_iff subset_union_left
    (fun i _ hx => Or.inl (mem_iUnion.2 ⟨i, hx⟩)) hh.2.2.2.1 hq
  snd _ hq := placedMap_mem_iff subset_union_right
    (fun i _ hx => Or.inr (mem_iUnion.2 ⟨i, hx⟩)) hh.2.2.2.2.1 hq

/-- The old part is holomorphic. -/
theorem mdifferentiableOn_placedMap (hh : K.IsPlacedBy ε D' J' h) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (placedMap h) (placedMap h).source :=
  hh.1.comp_mdifferentiableOn (K.isPlumbing ε).2.2.1

open Classical in
/-- The function continued over the torus by the value `m`. -/
def continueDomain (h : K.ConnectedSum ε ≃ₜ D'.Surface) (f : D.Surface → ℤ) (m : ℤ) :
    D'.Surface → ℤ :=
  fun q => if q ∈ (placedMap h).target then f ((placedMap h).symm q) else m

/-- On the old part it is the function. -/
theorem continueDomain_placedMap {f : D.Surface → ℤ} {m : ℤ} {q : D.Surface}
    (hq : q ∈ (placedMap h).source) : continueDomain h f m (placedMap h q) = f q := by
  rw [continueDomain, if_pos ((placedMap h).map_source hq), (placedMap h).left_inv hq]

/-- On the new part it is the value. -/
theorem continueDomain_newPart {f : D.Surface → ℤ} {m : ℤ}
    (hm : ∀ q ∈ K.chart.symm '' closedBall 0 1, f q = m) {t : K.Torus}
    (ht : t ∈ (K.newPart ε).source) : continueDomain h f m (h (K.newPart ε t)) = m := by
  by_cases hmem : h (K.newPart ε t) ∈ (placedMap h).target
  · rw [continueDomain, if_pos hmem]
    exact hm _ (mem_disc_of_eq ((placedMap h).map_target hmem) ht
      ((placedMap h).right_inv hmem)).1
  · rw [continueDomain, if_neg hmem]

/-- The points of `x × {c}`. -/
theorem points_of_appendsCrossing {x : D.SymProduct} {y : D'.SymProduct}
    (hxy : K.AppendsCrossing ε h x y) :
    points y = h (K.newPart ε K.crossing) ::ₘ (points x).map (placedMap h) := by
  obtain ⟨p, σ, hp, hy⟩ := hxy
  have hu : (Finset.univ.val : Multiset (Fin (D'.genus + 1 - 1))).map σ =
      none ::ₘ (Finset.univ.val : Multiset (Fin (D.genus + 1 - 1))).map some :=
    (congrArg Finset.val (Finset.map_univ_equiv σ)).trans (by rfl)
  rw [← hy, ← hp, SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk,
    ← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.map_map]
  calc Multiset.map (h ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing)) Finset.univ.val
      = Multiset.map (fun o : Option (Fin (D.genus + 1 - 1)) =>
          h (o.elim (K.newPart ε K.crossing) fun k => K.oldPart ε (p k)))
          ((Finset.univ.val : Multiset (Fin (D'.genus + 1 - 1))).map σ) := by
        rw [Multiset.map_map]; rfl
    _ = _ := by
        rw [hu, Multiset.map_cons, Multiset.map_map]
        rfl

end FloerTheory.ConjugationDegree

end
