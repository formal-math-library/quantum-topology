/-
The edges of an adapted cut are smooth arcs with two sides.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Straighten
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.EndFunctionEdges
import Canon.Lemmas.Sutured.DiagramSurface
import Canon.Lemmas.Sutured.FloerDataExists

/-!
# Arcs of the edges

At a point of an edge of an adapted cut the surface has coordinates in which the edge is an axis.
So an edge component in the closure of a component of the complement of some circles and the edge
lies wholly in that closure, and as edge components reach the boundary, so does every component
of the complement of the upper circles and the first edges.

## Main results

* `FarFloer.Sutured.exists_edgeEquation_surface`: a regular equation on the surface.
* `FarFloer.Sutured.exists_edgeArc`: the coordinates.
* `FarFloer.Sutured.exists_edgeCircles`: smooth circles in an edge that cover a compact part.
* `FarFloer.Sutured.closure_component_inter_boundary_nonempty`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- Near a point of an edge some smooth function of non-zero differential cuts out the edge. -/
theorem exists_edgeEquation_surface (ha : D.IsAdaptedTo C S) {E : Set D.Surface}
    (hE : E = C.edgeA ∨ E = C.edgeB) {p : D.Surface} (hp : p ∈ E) :
    ∃ (φ : D.Surface → ℝ) (W : Set D.Surface), IsOpen W ∧ p ∈ W ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ W ∧ (∀ q ∈ W, q ∈ E ↔ φ q = 0) ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ p ≠ 0 := by
  obtain ⟨O, φ, v, hO, hpO, hφ, hiff, hv, -, hφv⟩ :=
    ha.edge_smooth E hE _ (subset_closure (mem_image_of_mem D.inclusion hp))
  have hφp := hφ.contMDiffAt (hO.mem_nhds hpO)
  refine ⟨φ ∘ D.inclusion, D.inclusion ⁻¹' O, hO.preimage D.contMDiff.continuous, hpO,
    hφ.comp D.contMDiff.contMDiffOn subset_rfl, fun q hq => (hiff q hq).1, fun h0 => ?_⟩
  obtain ⟨e, he⟩ := D.exists_mfderiv_inclusion_eq hv
  have h1 := mfderiv_comp_apply p (hφp.mdifferentiableAt (by simp))
    ((D.contMDiff p).mdifferentiableAt (by simp)) e
  rw [h0, he] at h1
  exact hφv.ne' h1.symm

/-- **Coordinates along an edge**, in any neighbourhood of one of its points. -/
theorem exists_edgeArc (ha : D.IsAdaptedTo C S) {E : Set D.Surface}
    (hE : E = C.edgeA ∨ E = C.edgeB) {p : D.Surface} (hp : p ∈ E) {N : Set D.Surface}
    (hN : N ∈ 𝓝 p) :
    ∃ (Ψ : ℝ × ℝ → D.Surface) (δ : ℝ), 0 < δ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ Ψ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ∧
      (∀ U ⊆ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, IsOpen U → IsOpen (Ψ '' U)) ∧ Ψ 0 = p ∧
      ∀ x ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, Ψ x ∈ N ∧ (Ψ x ∈ E ↔ x.2 = 0) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  obtain ⟨φ, W, hWo, hpW, hφW, hev, hd⟩ := exists_edgeEquation_surface ha hE hp
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 (inter_mem (hWo.mem_nhds hpW) hN)
  have hOW : O ⊆ W := fun q hq => (hO hq).1
  set ch := chartAt ℂ p
  set z₀ := ch p
  have hps : p ∈ ch.source := mem_chart_source ℂ p
  set U := ch.target ∩ ch.symm ⁻¹' O
  have hU : IsOpen U := ch.symm.isOpen_inter_preimage hOo
  have hz₀ : z₀ ∈ U := ⟨ch.map_source hps, by simpa [z₀, ch.left_inv hps] using hpO⟩
  set G : ℂ → ℝ := φ ∘ ch.symm
  have hchs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ch.symm ch.target := contMDiffOn_chart_symm
  have hG : ContDiffOn ℝ ∞ G U :=
    contMDiffOn_iff_contDiffOn.1 ((hφW.mono hOW).comp (hchs.mono inter_subset_left) fun z hz => hz.2)
  set L : ℂ →L[ℝ] ℝ := fderiv ℝ G z₀
  have hL : L ≠ 0 := by
    intro h0
    refine hd (ContinuousLinearMap.ext fun u => ?_)
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ p := (hφW.contMDiffAt (hWo.mem_nhds hpW)).mdifferentiableAt (by simp)
    rw [hmd.mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    show (fderiv ℝ (fun z => φ (ch.symm z)) z₀) u = 0
    rw [show fderiv ℝ (fun z => φ (ch.symm z)) z₀ = L from rfl, h0]
    rfl
  let π : ℂ →L[ℝ] ℝ := L.comp (ContinuousLinearMap.mul ℝ ℂ Complex.I)
  have hbij : Bijective (π.prod L) := by
    have hinj : Injective (π.prod L) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hu0 => hL ?_
      simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hu
      refine ContinuousLinearMap.ext fun z => ?_
      have hz : z = (z / u).re • u + (z / u).im • (Complex.I * u) := by
        have h : ∀ w : ℂ, w * u = w.re • u + w.im • (Complex.I * u) := fun w => by
          conv_lhs => rw [← Complex.re_add_im w]
          rw [Complex.real_smul, Complex.real_smul]
          ring
        rw [← h, div_mul_cancel₀ z hu0]
      have h1 : L (Complex.I * u) = 0 := hu.1
      rw [hz, map_add, map_smul, map_smul, h1, hu.2]
      simp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (π.prod L).toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩
  obtain ⟨Φ, hzΦ, hΦU, hΦe, hΦs, -⟩ :=
    Lasagna.GlTwo.exists_straightening_of_equation hU hG hz₀ π hbij
  have hΦ0 : Φ z₀ = (π z₀, 0) := by
    rw [hΦe z₀ hzΦ]
    refine Prod.ext rfl ?_
    show φ (ch.symm z₀) = 0
    rw [ch.left_inv hps]
    exact (hev p hpW).1 hp
  set v : ℝ × ℝ := (π z₀, 0)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 Φ.open_target v (hΦ0 ▸ Φ.map_source hzΦ)
  set R := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hR : ∀ x ∈ R, v + x ∈ Φ.target := fun x hx => hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def, max_lt_iff]
    exact ⟨abs_lt.2 hx.1, abs_lt.2 hx.2⟩
  have hRU : ∀ x ∈ R, Φ.symm (v + x) ∈ U := fun x hx => hΦU (Φ.map_target (hR x hx))
  refine ⟨fun x => ch.symm (Φ.symm (v + x)), δ, hδ, ?_, ?_, ?_, fun x hx => ?_⟩
  · refine hchs.comp (contMDiffOn_iff_contDiffOn.2 (hΦs.comp
      (contDiff_const.add contDiff_id).contDiffOn hR)) fun x hx => (hRU x hx).1
  · intro T hT hTo
    rw [show (fun x => ch.symm (Φ.symm (v + x))) '' T =
      ch.symm '' (Φ.symm '' ((v + ·) '' T)) by rw [image_image, image_image]]
    refine ch.isOpen_image_symm_of_subset_target
      (Φ.isOpen_image_symm_of_subset_target ((isOpenMap_add_left v) _ hTo) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hR x (hT hx)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hRU x (hT hx)).1
  · show ch.symm (Φ.symm (v + 0)) = p
    rw [add_zero, ← hΦ0, Φ.left_inv hzΦ, ch.left_inv hps]
  · have hmem := hO (hRU x hx).2
    refine ⟨hmem.2, (hev _ hmem.1).trans ?_⟩
    have h1 := congrArg Prod.snd ((hΦe _ (Φ.map_target (hR x hx))).symm.trans
      (Φ.right_inv (hR x hx)))
    simp only [v, Prod.snd_add, zero_add] at h1
    rw [show φ (ch.symm (Φ.symm (v + x))) = x.2 from h1]

/-- **Circles in an edge.**  Finitely many smooth maps of the circle into an edge cover a compact
part of it, each near every point that it reaches. -/
theorem exists_edgeCircles (ha : D.IsAdaptedTo C S) {E : Set D.Surface}
    (hE : E = C.edgeA ∨ E = C.edgeB) {L : Set D.Surface} (hL : IsCompact L) :
    ∃ (n : ℕ) (e : Fin n → Circle → D.Surface),
      (∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e k)) ∧ (∀ k, range (e k) ⊆ E) ∧
      E ∩ L ⊆ ⋃ k, range (e k) := by
  classical
  have hEc : IsClosed E := by
    rcases hE with rfl | rfl
    exacts [C.isClosed_edgeA, C.isClosed_edgeB]
  have hKc : IsCompact (E ∩ L) := hL.inter_left hEc
  choose Ψ δ hδ hΨ hopen h0 hmem using fun p : (E ∩ L : Set D.Surface) =>
    exists_edgeArc ha hE p.2.1 (N := univ) univ_mem
  set R : (E ∩ L : Set D.Surface) → Set (ℝ × ℝ) := fun p =>
    Ioo (-δ p) (δ p) ×ˢ Ioo (-δ p) (δ p)
  let T : (E ∩ L : Set D.Surface) → Set (ℝ × ℝ) := fun p =>
    Ioo (-(δ p / 2)) (δ p / 2) ×ˢ Ioo (-δ p) (δ p)
  have hTR : ∀ p, T p ⊆ R p := fun p =>
    prod_mono (Ioo_subset_Ioo (by linarith [hδ p]) (by linarith [hδ p])) subset_rfl
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun p => Ψ p '' T p)
    (fun p => hopen p _ (hTR p) (isOpen_Ioo.prod isOpen_Ioo))
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, by simp [T, hδ ⟨x, hx⟩], h0 ⟨x, hx⟩⟩
  -- a smooth circle runs over the middle of each arc
  let e : (E ∩ L : Set D.Surface) → Circle → D.Surface := fun p z =>
    Ψ p ((δ p / 2) * (z : ℂ).im, 0)
  have hin : ∀ p (z : Circle), ((δ p / 2) * (z : ℂ).im, (0 : ℝ)) ∈ R p := fun p z => by
    have h1 : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe z)
    refine ⟨abs_lt.1 ?_, by simp [hδ p]⟩
    rw [abs_mul, abs_of_pos (by linarith [hδ p] : (0 : ℝ) < δ p / 2)]
    nlinarith [hδ p]
  have he : ∀ p, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e p) := fun p => by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    refine (hΨ p).comp_contMDiff ?_ (hin p)
    exact ((contDiff_const.mul contDiff_id).prodMk contDiff_const).contMDiff.comp
      (Complex.imCLM.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1)))
  refine ⟨s.card, fun k => e (s.equivFin.symm k), fun k => he _, fun k => ?_, fun x hx => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (hmem _ _ (hin _ z)).2.2 rfl
  obtain ⟨p, hp, ⟨a, b⟩, hab, hxp⟩ := mem_iUnion₂.1 (hs hx)
  obtain rfl : b = 0 := (hmem p _ (hTR p hab)).2.1 (hxp ▸ hx.1)
  have hδp := hδ p
  refine mem_iUnion.2 ⟨s.equivFin ⟨p, hp⟩, Circle.exp (Real.arcsin (2 * a / δ p)), ?_⟩
  have h1 : δ p / 2 * Real.sin (Real.arcsin (2 * a / δ p)) = a := by
    have ha1 := hab.1.1
    have ha2 := hab.1.2
    rw [Real.sin_arcsin (by rw [le_div_iff₀ hδp]; linarith)
      (by rw [div_le_one hδp]; linarith)]
    field_simp
  simp only [Equiv.symm_apply_apply, e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h1]
  exact hxp

/-- **Beside an edge.**  A component of the complement of a closed set and an edge that comes
near a point of the edge off the closed set comes near all the edge around it. -/
theorem eventually_mem_closure_component (ha : D.IsAdaptedTo C S) {E : Set D.Surface}
    (hE : E = C.edgeA ∨ E = C.edgeB) {A : Set D.Surface} (hA : IsClosed A) {x p : D.Surface}
    (hp : p ∈ E) (hpA : p ∉ A) (hx : p ∈ closure (connectedComponentIn (A ∪ E)ᶜ x)) :
    ∀ᶠ q in 𝓝 p, q ∈ E → q ∈ closure (connectedComponentIn (A ∪ E)ᶜ x) := by
  obtain ⟨Ψ, δ, hδ, hΨ, hopen, h0, hmem⟩ :=
    exists_edgeArc ha hE hp (hA.isOpen_compl.mem_nhds hpA)
  set R := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hRo : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hnhd : Ψ '' R ∈ 𝓝 p := (hopen R subset_rfl hRo).mem_nhds
    ⟨0, ⟨by simp [hδ], by simp [hδ]⟩, h0⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hyK⟩ := mem_closure_iff_nhds.1 hx _ hnhd
  have hyE : Ψ y ∉ E := fun h => (connectedComponentIn_subset _ _ hyK) (Or.inr h)
  have hy2 : y.2 ≠ 0 := fun h => hyE ((hmem y hy).2.2 h)
  -- the half of the coordinates on the side of the point
  set H : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ (if 0 < y.2 then Ioo 0 δ else Ioo (-δ) 0) with hH
  have hHR : H ⊆ R := prod_mono subset_rfl (by
    split_ifs <;> intro u hu <;> constructor <;> linarith [hu.1, hu.2])
  have hyH : y ∈ H := ⟨hy.1, by
    split_ifs with h
    exacts [⟨h, hy.2.2⟩, ⟨hy.2.1, lt_of_le_of_ne (not_lt.1 h) hy2⟩]⟩
  have hsub : Ψ '' H ⊆ connectedComponentIn (A ∪ E)ᶜ x := by
    rw [connectedComponentIn_eq hyK]
    refine ((isPreconnected_Ioo.prod (by split_ifs <;> exact isPreconnected_Ioo)).image _
      (hΨ.continuousOn.mono hHR)).subset_connectedComponentIn ⟨y, hyH, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩ (h | h)
    · exact (hmem u (hHR hu)).1 h
    · have h2 := hu.2
      rw [(hmem u (hHR hu)).2.1 h] at h2
      split_ifs at h2 <;> simp at h2
  filter_upwards [hnhd] with q ⟨u, hu, hq⟩ hqE
  subst hq
  refine closure_mono hsub (((hΨ.continuousOn u hu).mono hHR).mem_closure_image ?_)
  rw [hH, closure_prod_eq]
  refine ⟨subset_closure hu.1, ?_⟩
  rw [(hmem u hu).2.1 hqE]
  split_ifs <;> rw [closure_Ioo (by linarith)] <;> constructor <;> linarith

/-- **Every component reaches the boundary** of those left by the upper circles and the first
edges. -/
theorem closure_component_inter_boundary_nonempty (ha : D.IsAdaptedTo C S) {x : D.Surface}
    (hx : x ∉ circleSet D.upper ∪ C.edgeA) :
    (closure (D.inclusion '' connectedComponentIn (circleSet D.upper ∪ C.edgeA)ᶜ x) ∩
      (𝓡∂ 3).boundary M).Nonempty := by
  have : T2Space D.Surface := D.t2Space_surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set A := circleSet D.upper
  have hA : IsClosed A := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous).isClosed
  set K := connectedComponentIn (A ∪ C.edgeA)ᶜ x
  by_contra hcon
  have hcl : D.inclusion '' closure K ⊆ closure (D.inclusion '' K) :=
    image_closure_subset_closure_image D.contMDiff.continuous
  by_cases hmeet : ∃ p ∈ C.edgeA, p ∈ closure K
  · obtain ⟨p, hp, hpK⟩ := hmeet
    have hsub : connectedComponentIn C.edgeA p ⊆ closure K := by
      intro q hq
      by_contra hqK
      obtain ⟨u, hu, huV, huK⟩ := isPreconnected_connectedComponentIn
        (interior (closure K ∪ C.edgeAᶜ)) (closure K)ᶜ isOpen_interior
        isClosed_closure.isOpen_compl
        (fun u hu => (em (u ∈ closure K)).imp (fun h => by
          have huE := connectedComponentIn_subset _ _ hu
          rw [mem_interior_iff_mem_nhds]
          filter_upwards [eventually_mem_closure_component ha (Or.inl rfl) hA huE
            (fun hA' => disjoint_left.1 (ha.disjoint_upper (mem_iUnion.1 hA').choose)
              (mem_iUnion.1 hA').choose_spec huE) h] with v hv
          exact (em (v ∈ C.edgeA)).imp hv id) id)
        ⟨p, mem_connectedComponentIn hp, by
          rw [mem_interior_iff_mem_nhds]
          filter_upwards [eventually_mem_closure_component ha (Or.inl rfl) hA hp
            (fun hA' => disjoint_left.1 (ha.disjoint_upper (mem_iUnion.1 hA').choose)
              (mem_iUnion.1 hA').choose_spec hp) hpK] with v hv
          exact (em (v ∈ C.edgeA)).imp hv id⟩
        ⟨q, hq, hqK⟩
      exact huK ((interior_subset huV).resolve_right
        (not_not.2 (connectedComponentIn_subset _ _ hu)))
    obtain ⟨q, hq, hqb⟩ := ha.edge_reaches _ (Or.inl rfl) p hp
    exact hcon ⟨q, closure_minimal ((image_mono hsub).trans hcl) isClosed_closure hq, hqb⟩
  · push Not at hmeet
    have hsub : connectedComponentIn Aᶜ x ⊆ K := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (hA.union C.isClosed_edgeA).isOpen_compl.connectedComponentIn
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun u hu => ?_) ⟨x, mem_connectedComponentIn fun h => hx (Or.inl h),
          mem_connectedComponentIn hx⟩
      by_cases huK : u ∈ closure K
      · refine Or.inl ?_
        have huF : u ∈ (A ∪ C.edgeA)ᶜ := fun h =>
          h.elim (connectedComponentIn_subset _ _ hu) fun h' => hmeet u h' huK
        obtain ⟨v, hvu, hvK⟩ := mem_closure_iff.1 huK _
          ((hA.union C.isClosed_edgeA).isOpen_compl.connectedComponentIn (x := u))
          (mem_connectedComponentIn huF)
        show u ∈ connectedComponentIn _ x
        rw [connectedComponentIn_eq hvK, ← connectedComponentIn_eq hvu]
        exact mem_connectedComponentIn huF
      · exact Or.inr huK
    obtain ⟨q, hq, hqb⟩ := D.upper_reaches x fun h => hx (Or.inl h)
    exact hcon ⟨q, closure_mono (image_mono hsub) hq, hqb⟩

end FarFloer.Sutured
