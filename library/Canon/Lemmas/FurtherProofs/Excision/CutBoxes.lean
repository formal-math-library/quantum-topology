/-
Boxes around the links on the two sides of an excision.
-/
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Field
import Canon.Lemmas.FurtherProofs.Excision.CurveCharts
import Canon.Lemmas.FurtherProofs.Excision.NonIntegral

/-!
# Boxes on the two sides of an excision

Every point has a small box around it.  A box off the tori is also one on the other side of the
excision, in the coordinates read through the identification of the complements of the tori.  So
this identification lifts to the charts of the atlases of boxes.

## Main results

* `FarTopology.Excision.exists_linkBox_subset`, `exists_freeBox_subset`: small boxes.
* `FarTopology.Excision.TorusExcision.exists_cutBox`: boxes on the other side.
* `FarTopology.Excision.TorusExcision.exists_cutLift`: the identification lifts to the charts.
* `FarTopology.Excision.TorusExcision.exists_boxCover`: boxes cover the other side.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis GaugeAnalysis.TwistedLinkAtlas Module

noncomputable section

namespace FarTopology.Excision

section Small

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K O : Set Y} {f g f' g' : Y → ℝ} {p : Y}

/-- Around a point of the link there is a box inside a given open set, also for functions that
agree there with the given ones. -/
theorem exists_linkBox_subset
    (hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p)
    (hp : p ∈ K) (hO : IsOpen O) (hpO : p ∈ O) (hf : EqOn f' f O) (hg : EqOn g' g O) :
    ∃ i : LinkBox o K f' g' ⊕ FreeBox o K, (boxCoord i).source ⊆ O ∧
      ∃ x ∈ boxDomain i, boxChart i x = p := by
  obtain ⟨i, x, hx, rfl⟩ := hcov p
  cases i with
  | inr b => exact absurd hp (b.notMem x hx)
  | inl b =>
    have ht : WebAtlas.sq x ∈ b.φ.target := boxMap_mem (.inl b) hx
    have hfree := (boxChart_mem_iff _ hx).1 hp
    obtain ⟨h1, h2⟩ := not_not.1 (mt (isFree_axes_iff x).2 hfree)
    have hsq : WebAtlas.sq x = pt (x 0) 0 0 := by
      rw [sq_eq_pt, h1, h2]
      ext k
      fin_cases k <;> simp
    let φ := b.φ.restrOpen O hO
    have hxt : WebAtlas.sq x ∈ φ.target := ⟨ht, hpO⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ hxt
    refine ⟨.inl
      { φ := φ
        isPos := b.isPos.restr hO
        coord := fun y hy => by rw [hf hy.2, hg hy.2]; exact b.coord y hy.1
        mem_iff := fun y hy => b.mem_iff y hy.1
        mid := x 0
        radius := ε / 2
        radius_pos := by positivity
        subset := fun r h0 h12 => hball <| by
          rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' hε, hsq, Fin.sum_univ_three]
          simp only [pt_zero, pt_one, pt_two, Real.dist_eq, sq_abs, sub_zero]
          have : (r 0 - x 0) ^ 2 < (ε / 2) ^ 2 := by
            rw [sq_lt_sq, abs_of_pos (by positivity : (0 : ℝ) < ε / 2)]
            exact h0
          nlinarith }, fun y hy => hy.2, x, ⟨?_, ?_⟩, rfl⟩
    · simpa using half_pos hε
    · simpa [h1, h2] using half_pos hε

/-- Around a point off the link there is a ball inside a given open set. -/
theorem exists_freeBox_subset (hK : IsClosed K) (hp : p ∉ K) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ i : LinkBox o K f g ⊕ FreeBox o K, (boxCoord i).source ⊆ O ∧
      ∃ x ∈ boxDomain i, boxChart i x = p := by
  obtain ⟨φ₀, hφ₀, hp₀, -, -⟩ := exists_isPosChart (o := o)
    (contMDiffOn_chart (x := p)) (contMDiffOn_chart_symm (x := p)) (mem_chart_source _ p) 0
  let φ := φ₀.restrOpen O hO
  have hpφ : p ∈ φ.source := ⟨hp₀, hpO⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage_symm hK.isOpen_compl) (φ p)
    ⟨φ.map_source hpφ, by rw [mem_preimage, φ.left_inv hpφ]; exact hp⟩
  exact ⟨.inr ⟨φ, hφ₀.restr hO, φ p, ε, fun r hr => (hball hr).1, fun r hr => (hball hr).2⟩,
    fun y hy => hy.2, φ p, Metric.mem_ball_self hε, φ.left_inv hpφ⟩

end Small

variable {X X' : TwistedLink} (D : TorusExcision X X')

/-- A positive chart read on the other side of the excision is positive. -/
theorem TorusExcision.isPosChart_cut {φ : OpenPartialHomeomorph X.Y (Coord 3)}
    (hφ : IsPosChart X.orientation φ) : IsPosChart X'.orientation (D.complements.symm.trans φ) := by
  have hcut : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (D.cut ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' D.toriᶜ) :=
    D.contMDiffOn_cut.comp (hφ.smooth_symm.mono inter_subset_left) fun r hr => hr.2
  refine ⟨hφ.smooth.comp (D.contMDiffOn_uncut.mono fun y hy => hy.1) fun y hy => hy.2, hcut,
    fun r hr => ?_⟩
  have ho : IsOpen D.toriᶜ := (isClosed_tori D).isOpen_compl
  have hd := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) (f := φ.symm) (g := D.cut) r
    ((D.contMDiffOn_cut.mdifferentiableOn (by simp)).mdifferentiableAt (ho.mem_nhds hr.2))
    ((hφ.smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt (φ.open_target.mem_nhds hr.1))
  have h := Manifold.frameSign_mfderiv_of_preservesAt (D.preserves_cut _ hr.2) rfl fun k =>
    mfderiv (𝓡 3) (𝓡 3) φ.symm r (stdBasis k)
  refine Eq.trans ?_ (h.trans (hφ.pos r hr.1))
  unfold sgnAt
  congr 1
  funext k
  exact DFunLike.congr_fun hd (stdBasis k)

/-- A box off the tori gives one on the other side of the excision. -/
theorem TorusExcision.exists_cutBox {f g : X.Y → ℝ} {f' g' : X'.Y → ℝ}
    (hf : ∀ y ∉ D.tori, f' (D.cut y) = f y) (hg : ∀ y ∉ D.tori, g' (D.cut y) = g y)
    (i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link)
    (hi : (boxCoord i).source ⊆ D.toriᶜ) :
    ∃ i' : LinkBox X'.orientation X'.link f' g' ⊕ FreeBox X'.orientation X'.link,
      boxDomain i' = boxDomain i ∧ ∀ x, boxChart i' x = D.cut (boxChart i x) := by
  have hlink : ∀ y' ∉ D.symm.tori, y' ∈ X'.link ↔ D.uncut y' ∈ X.link := fun y' hy' =>
    (D.symm.cut_mem_link_iff hy').symm
  cases i with
  | inl b =>
    refine ⟨.inl
      { φ := D.complements.symm.trans b.φ
        isPos := D.isPosChart_cut b.isPos
        coord := fun y hy => ?_
        mem_iff := fun y hy => (hlink y hy.1).trans (b.mem_iff _ hy.2)
        mid := b.mid
        radius := b.radius
        radius_pos := b.radius_pos
        subset := fun r h0 h12 => ?_ }, rfl, fun _ => rfl⟩
    · have h : b.φ (D.uncut y) 1 = f (D.uncut y) ∧ b.φ (D.uncut y) 2 = g (D.uncut y) :=
        b.coord _ hy.2
      rwa [← hf _ (D.mapsTo_uncut hy.1), ← hg _ (D.mapsTo_uncut hy.1), D.cut_uncut y hy.1] at h
    · exact ⟨b.subset r h0 h12, hi (b.φ.map_target (b.subset r h0 h12))⟩
  | inr b =>
    have hs : ∀ r ∈ Metric.ball b.centre b.radius, b.φ.symm r ∉ D.tori := fun r hr =>
      hi (b.φ.map_target (b.subset hr))
    exact ⟨.inr
      { φ := D.complements.symm.trans b.φ
        isPos := D.isPosChart_cut b.isPos
        centre := b.centre
        radius := b.radius
        subset := fun r hr => ⟨b.subset hr, hs r hr⟩
        notMem := fun r hr => mt (D.cut_mem_link_iff (hs r hr)).1 (b.notMem r hr) }, rfl,
      fun _ => rfl⟩

/-- The boxes of the new side cover it. -/
theorem TorusExcision.exists_boxCover {f g : X.Y → ℝ} {f' g' : X'.Y → ℝ}
    (hcov : ∀ p, ∃ i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link,
      ∃ x ∈ boxDomain i, boxChart i x = p)
    (hf : ∀ y ∉ D.tori, f' (D.cut y) = f y) (hg : ∀ y ∉ D.tori, g' (D.cut y) = g y) (p : X'.Y) :
    ∃ i : LinkBox X'.orientation X'.link f' g' ⊕ FreeBox X'.orientation X'.link,
      ∃ x ∈ boxDomain i, boxChart i x = p := by
  by_cases hp : p ∈ X'.link
  · have hT := D.isCollarPair'.notMem_coreTori_of_mem_link hp
    obtain ⟨i, hi, x, hx, e⟩ := exists_linkBox_subset hcov ((D.symm.cut_mem_link_iff hT).2 hp)
      (isClosed_tori D).isOpen_compl (D.mapsTo_uncut hT) (fun _ _ => rfl) fun _ _ => rfl
    obtain ⟨i', hi', hc⟩ := D.exists_cutBox hf hg i hi
    exact ⟨i', x, hi' ▸ hx, by rw [hc, e]; exact D.cut_uncut p hT⟩
  · obtain ⟨i, -, h⟩ := exists_freeBox_subset X'.isClosed_link hp isOpen_univ (mem_univ p)
    exact ⟨i, h⟩

/-- Off the tori the identification of the complements lifts to the charts. -/
theorem TorusExcision.exists_cutLift {f g : X.Y → ℝ} {f' g' : X'.Y → ℝ}
    (hcov : ∀ p, ∃ i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link,
      ∃ x ∈ boxDomain i, boxChart i x = p)
    (hf : ∀ y ∉ D.tori, f' (D.cut y) = f y) (hg : ∀ y ∉ D.tori, g' (D.cut y) = g y)
    (i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link)
    (j : LinkBox X'.orientation X'.link f' g' ⊕ FreeBox X'.orientation X'.link) {x x' : Coord 3}
    (hx : x ∈ boxDomain i) (hx' : x' ∈ boxDomain j) (hT : boxChart i x ∉ D.tori)
    (he : boxChart j x' = D.cut (boxChart i x)) :
    ∃ (U : Set (Coord 3)) (ψ : Coord 3 → Coord 3), IsOpen U ∧ x ∈ U ∧ U ⊆ boxDomain i ∧ ψ x = x' ∧
      MapsTo ψ U (boxDomain j) ∧ ContDiffOn ℝ ∞ ψ U ∧
        ∀ r ∈ U, boxChart i r ∉ D.tori ∧ boxChart j (ψ r) = D.cut (boxChart i r) := by
  have ho : IsOpen D.toriᶜ := (isClosed_tori D).isOpen_compl
  obtain ⟨b, hb, z, hz, ez⟩ : ∃ b : LinkBox X.orientation X.link f g ⊕
      FreeBox X.orientation X.link, (boxCoord b).source ⊆ D.toriᶜ ∧
        ∃ z ∈ boxDomain b, boxChart b z = boxChart i x := by
    by_cases hp : boxChart i x ∈ X.link
    · exact exists_linkBox_subset hcov hp ho hT (fun _ _ => rfl) fun _ _ => rfl
    · exact exists_freeBox_subset X.isClosed_link hp ho hT
  obtain ⟨b', hb', hc⟩ := D.exists_cutBox hf hg b hb
  obtain ⟨U, ψ, hU, hxU, hUi, hψx, hψ, hψs, hψe⟩ := exists_boxLift i b hx hz ez.symm
  obtain ⟨V, φ, hV, hzV, hVb, hφz, hφ, hφs, hφe⟩ := exists_boxLift b' j (hb'.symm ▸ hz) hx'
    (by rw [hc, ez, he])
  refine ⟨U ∩ ψ ⁻¹' V, fun r => φ (ψ r), hψs.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hxU, by rwa [mem_preimage, hψx]⟩, inter_subset_left.trans hUi, by simp only [hψx, hφz],
    fun r hr => hφ hr.2, hφs.comp (hψs.mono inter_subset_left) fun r hr => hr.2,
    fun r hr => ⟨?_, ?_⟩⟩
  · rw [← hψe r hr.1]
    exact hb ((boxCoord b).map_target (boxMap_mem b (hψ hr.1)))
  · rw [hφe _ hr.2, hc, hψe r hr.1]

end FarTopology.Excision
