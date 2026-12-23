/-
Relations in a cube as relations in a column.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramFamily
import Canon.Lemmas.FurtherTheory.Ribbonisation.ShowsIn
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Cubes as columns

Figures that agree outside a cube and show diagrams in it show these diagrams, continued by straight
ribbons below and above, in a column over the square whose slab is the open cube.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.figure_eq_of_isCollar`: a diagram as a column.
* `FurtherTheorems.GeneralisedOrbifolds.exists_column_of_cube`: a cube as a column.
-/

open BordismB CategoryTheory DGGPR DGGPR.Spanning MonoidalCategory RibbonGraphB Set
open SkeinStructure.GraphBasis
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A smooth increasing map of the line that takes the column of heights `[-1, 2]` to `[0, 1]` and
fixes the heights away from `0` and `1`. -/
theorem exists_columnProfile {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ t, 0 < deriv s t) ∧ Function.Surjective s ∧ s (-1) = 0 ∧
      s 2 = 1 ∧ ∀ t ∈ Icc δ (1 - δ), s t = t ∧ deriv s t = 1 := by
  obtain ⟨h, hs, hpos, -, -, hpq, -, hsurj, hz, ho⟩ := exists_height_profile (a := 3) (b := -1)
    (p := (1 + δ) / 3) (q := (2 - δ) / 3) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hd (t : ℝ) : HasDerivAt (fun t => h ((t + 1) / 3)) (deriv h ((t + 1) / 3) * (1 / 3)) t :=
    ((hs.differentiable (by simp) _).hasDerivAt).comp t
      (((hasDerivAt_id t).add_const 1).div_const 3)
  refine ⟨fun t => h ((t + 1) / 3), hs.comp ((contDiff_id.add contDiff_const).div_const 3),
    fun t => ?_, fun y => ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [(hd t).deriv]
    exact mul_pos (hpos _) (by norm_num)
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨3 * x - 1, congrArg h (by ring)⟩
  · simpa using hz
  · norm_num [ho]
  · obtain ⟨e, e'⟩ := hpq ((t + 1) / 3) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨e.trans (by ring), ?_⟩
    rw [(hd t).deriv, e']
    norm_num

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- The vertical ribbons over a boundary, moved up. -/
theorem mem_map_shift_cylinder_iff (A : Boundary V) (a : ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) :
    z ∈ (A.cylinder.map (shift a)).1 ↔ z.1.2.2 - a ∈ Icc (0 : ℝ) 1 ∧ z ∈ A.column := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t + a) 1 t := (hasDerivAt_id t).add_const a
  rw [show shift a = heightMap fun t => t + a from rfl,
    Figure.map_heightMap_fst _ fun t => (hd t).differentiableAt]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := (A.mem_cylinder_iff y).1 hy
    beta_reduce
    rw [(hd _).deriv, A.relevel_mem_column one_pos, relevel_height, add_sub_cancel_right]
    exact h
  · rintro ⟨h, hz⟩
    refine ⟨relevel (z.1.2.2 - a) 1 z, (A.relevel_mem_cylinder_iff one_pos z).2 ⟨h, hz⟩, ?_⟩
    beta_reduce
    rw [(hd _).deriv, relevel_relevel, relevel_height]
    exact relevel_eq_self z (sub_add_cancel _ _) (mul_one _)

/-- **A diagram as a column.**  A diagram whose ribbons are vertical near the bottom and the top is,
between the ends, its own column moved to the heights of the cube. -/
theorem figure_eq_of_isCollar {X Y : FreeMonoidalCategory (V × Bool)}
    {F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)} {δ : ℝ}
    (hF : F.IsCollar δ) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hpos : ∀ t, 0 < deriv s t)
    (hsurj : Function.Surjective s) (h0 : s (-1) = 0) (h1 : s 2 = 1)
    (hid : ∀ t ∈ Icc δ (1 - δ), s t = t ∧ deriv s t = 1) :
    F.figure = (({z ∈ (RibbonDiagramB.boundary X).cylinder.1 | z.1.2.2 = 0} ∪
        {z ∈ (RibbonDiagramB.boundary Y).cylinder.1 | z.1.2.2 = 1}, ∅) : Figure V) ⊔
      (diagramColumnFigure F).map (heightMap s) := by
  have hmono : StrictMono s := strictMono_of_deriv_pos hpos
  have hδ := hF.pos
  have hδ' := hF.lt
  have hsδ : s δ = δ := (hid δ ⟨le_rfl, by linarith⟩).1
  have hsδ' : s (1 - δ) = 1 - δ := (hid _ ⟨by linarith, le_rfl⟩).1
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · change z ∈ F.figure.1 ↔ z ∈ _ ∪ ((diagramColumnFigure F).map (heightMap s)).1
    rw [Figure.map_heightMap_fst _ (hs.differentiable (by simp))]
    constructor
    · intro hz
      have hc := F.figure_subset_cube.1 z hz
      have hz₁ : relevel z.1.2.2 1 z ∈ F.figure.1 := by rwa [relevel_self]
      rcases hc.1.2.2.eq_or_lt with h | h
      · exact Or.inl (Or.inl ⟨(Boundary.mem_cylinder_iff _ z).2 ⟨⟨hc.1.2.2, hc.2.2.2⟩,
          ((hF.bot z (h.symm.trans_le hδ.le) one_pos).1 hz₁).2⟩, h.symm⟩)
      rcases hc.2.2.2.eq_or_lt with h' | h'
      · exact Or.inl (Or.inr ⟨(Boundary.mem_cylinder_iff _ z).2 ⟨⟨hc.1.2.2, hc.2.2.2⟩,
          ((hF.top z (by rw [h']; exact sub_le_self _ hδ.le) one_pos).1 hz₁).2⟩, h'⟩)
      obtain ⟨t, ht⟩ := hsurj z.1.2.2
      have hd := hpos t
      have ht1 : -1 < t := hmono.lt_iff_lt.1 (by rw [h0, ht]; exact h)
      have ht2 : t < 2 := hmono.lt_iff_lt.1 (by rw [h1, ht]; exact h')
      refine Or.inr ⟨relevel t (1 / deriv s t) z, ⟨?_, ⟨⟨hc.1.1, hc.2.1⟩, hc.1.2.1, hc.2.2.1⟩,
        ht1, ht2⟩, ?_⟩
      · rcases le_or_gt t δ with h₁ | h₁
        · have hz₂ := (hF.bot z (by rw [← ht, ← hsδ]; exact hmono.monotone h₁) one_pos).1 hz₁
          rcases le_or_gt 0 t with h₂ | h₂
          · exact Or.inl (Or.inr ((hF.bot z h₁ (one_div_pos.2 hd)).2 ⟨h₂, hz₂.2⟩))
          · refine Or.inl (Or.inl ((mem_map_shift_cylinder_iff _ _ _).2
              ⟨⟨?_, ?_⟩, (Boundary.relevel_mem_column _ (one_div_pos.2 hd) z).2 hz₂.2⟩))
            · rw [relevel_height]; linarith
            · rw [relevel_height]; linarith
        rcases le_or_gt (1 - δ) t with h₂ | h₂
        · have hz₂ := (hF.top z (by rw [← ht, ← hsδ']; exact hmono.monotone h₂) one_pos).1 hz₁
          rcases le_or_gt t 1 with h₃ | h₃
          · exact Or.inl (Or.inr ((hF.top z h₂ (one_div_pos.2 hd)).2 ⟨h₃, hz₂.2⟩))
          · refine Or.inr ((mem_map_shift_cylinder_iff _ _ _).2
              ⟨⟨?_, ?_⟩, (Boundary.relevel_mem_column _ (one_div_pos.2 hd) z).2 hz₂.2⟩)
            · rw [relevel_height]; linarith
            · rw [relevel_height]; linarith
        · obtain ⟨e, e'⟩ := hid t ⟨h₁.le, h₂.le⟩
          rw [relevel_eq_self z (e.symm.trans ht) (by rw [e', div_one])]
          exact Or.inl (Or.inr hz)
      · beta_reduce
        rw [relevel_relevel, relevel_height]
        exact relevel_eq_self z ht (mul_one_div_cancel hd.ne')
    · rintro ((⟨hz, h⟩ | ⟨hz, h⟩) | ⟨y, ⟨hy, hs'⟩, rfl⟩)
      · have := (hF.bot z (u := z.1.2.2) (h.trans_le hδ.le) one_pos).2
          ⟨h.ge, ((Boundary.mem_cylinder_iff _ z).1 hz).2⟩
        rwa [relevel_self] at this
      · have := (hF.top z (u := z.1.2.2) (by rw [h]; exact sub_le_self _ hδ.le) one_pos).2
          ⟨h.le, ((Boundary.mem_cylinder_iff _ z).1 hz).2⟩
        rwa [relevel_self] at this
      obtain ⟨t, ht⟩ : ∃ t, t = y.1.2.2 := ⟨_, rfl⟩
      beta_reduce
      rw [← ht]
      have ht1 : 0 < s t := by rw [← h0, ht]; exact hmono hs'.2.1
      have ht2 : s t < 1 := by rw [← h1, ht]; exact hmono hs'.2.2
      rcases hy with (hy | hy) | hy
      · obtain ⟨h₁, h₂⟩ := (mem_map_shift_cylinder_iff _ _ _).1 hy
        have h₃ : s t ≤ δ := by
          rw [← hsδ]
          exact hmono.monotone (by linarith [h₁.2])
        exact (hF.bot y h₃ (hpos t)).2 ⟨ht1.le, h₂⟩
      · have hy' : relevel t 1 y ∈ F.figure.1 := by rwa [relevel_eq_self y ht rfl]
        rcases le_or_gt t δ with h₁ | h₁
        · exact (hF.bot y (by rw [← hsδ]; exact hmono.monotone h₁) (hpos t)).2
            ⟨ht1.le, ((hF.bot y h₁ one_pos).1 hy').2⟩
        rcases le_or_gt (1 - δ) t with h₂ | h₂
        · exact (hF.top y (by rw [← hsδ']; exact hmono.monotone h₂) (hpos t)).2
            ⟨ht2.le, ((hF.top y h₂ one_pos).1 hy').2⟩
        · obtain ⟨e, e'⟩ := hid t ⟨h₁.le, h₂.le⟩
          rwa [e, e']
      · obtain ⟨h₁, h₂⟩ := (mem_map_shift_cylinder_iff _ _ _).1 hy
        have h₃ : 1 - δ ≤ s t := by
          rw [← hsδ']
          exact hmono.monotone (by linarith [h₁.1])
        exact (hF.top y h₃ (hpos t)).2 ⟨ht2.le, h₂⟩
  · change F.figure.2 = ∅ ∪ (fun w => (heightMap s ∘ w.1, w.2)) '' F.figure.2
    rw [empty_union]
    refine (image_id _).symm.trans (image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl)
    exact Prod.ext rfl (Prod.ext rfl (hid _ (Ioo_subset_Icc_self (hF.coupon w hw q))).1.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
  {β : ℝ × ℝ × ℝ → M}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The column of a cube with other heights lies in the domain of a chart of space. -/
theorem exists_heightMap_domain (hβ : IsOrientedCube o β)
    {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hpos : ∀ t, 0 < deriv s t) (h0 : s (-1) = 0)
    (h1 : s 2 = 1) :
    MapsTo (heightMap s) column (Icc 0 1) ∧ ∃ U, IsOpen U ∧ column ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (β ∘ heightMap s) U ∧
      InjOn (β ∘ heightMap s) U ∧ ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        spaceOrientation).PreservesAt o (β ∘ heightMap s) p := by
  have hmono : StrictMono s := strictMono_of_deriv_pos hpos
  have hmaps : MapsTo (heightMap s) column (Icc 0 1) := fun p hp =>
    ⟨⟨hp.1.1.1, hp.1.2.1, h0.ge.trans (hmono.monotone hp.2.1)⟩,
      ⟨hp.1.1.2, hp.1.2.2, (hmono.monotone hp.2.2).trans h1.le⟩⟩
  have hd : Differentiable ℝ (heightMap s) := (contDiff_heightMap hs).differentiable (by simp)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (β ∘ heightMap s) :=
    hβ.1.comp (contDiff_heightMap hs).contMDiff
  have hp (p : ℝ × ℝ × ℝ) : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt o (β ∘ heightMap s) p := by
    refine (hβ.2.1 (heightMap s p)).comp (preservesAt_space_of_det3_pos ?_)
      ((hβ.1 _).mdifferentiableAt (by simp)) (hd p).mdifferentiableAt
    rw [fderiv_heightMap (hs.differentiable (by simp) _), fderiv_heightMap (hs.differentiable
      (by simp) _), fderiv_heightMap (hs.differentiable (by simp) _), det3_heightLin]
    exact mul_pos (hpos _) (by norm_num [det3])
  have hinj : InjOn (β ∘ heightMap s) column :=
    hβ.2.2.comp (heightMap_injective hmono.injective).injOn hmaps
  obtain ⟨N, hN, hNi⟩ := hinj.exists_mem_nhdsSet isCompact_column
    (fun p _ => hsm.continuous.continuousAt) fun p _ => by
      obtain ⟨Φ, h, e⟩ := (hp p).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
        (.of_forall fun q => hsm q)
      exact ⟨Φ.source, Φ.open_source.mem_nhds h, (Φ.toPartialEquiv.injOn.congr e.symm)⟩
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  exact ⟨hmaps, U, hU, hcU, hsm.contMDiffOn, hNi.mono hUN, fun p _ => hp p⟩

/-- **A cube as a column.**  Figures that agree outside a cube and show diagrams in it show these
diagrams in a column and agree outside the column. -/
theorem exists_column_of_cube {ι : Type*} [Finite ι] [Nonempty ι] (hβ : IsOrientedCube o β)
    {X Y : FreeMonoidalCategory (V × Bool)}
    (D : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (R : ι → ManifoldFigure V I M)
    (hout : ∀ i j, (R i).part (β '' Icc 0 1)ᶜ = (R j).part (β '' Icc 0 1)ᶜ)
    (hin : ∀ i, (R i).part (β '' Icc 0 1) = Figure.image I β (D i).figure) :
    ∃ (χ : ℝ × ℝ × ℝ → M) (U : Set (ℝ × ℝ × ℝ)) (rest : ManifoldFigure V I M), IsOpen U ∧
      column ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ χ U ∧ InjOn χ U ∧
      (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o χ p) ∧
      (∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) ∧ (∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) ∧
      ∀ i, R i = rest ⊔ Figure.image I χ (diagramColumnFigure (D i)) := by
  choose δ hδ using fun i => (D i).exists_isCollar
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min δ
  obtain ⟨s, hs, hpos, hsurj, h0, h1, hid⟩ := exists_columnProfile (hδ i₀).pos (hδ i₀).lt
  obtain ⟨hmaps, U, hU, hcU, hχ, hinj, hor⟩ := exists_heightMap_domain hβ hs hpos h0 h1
  have hK : (β ∘ heightMap s) '' column ⊆ β '' Icc 0 1 := by
    rw [image_comp]
    exact image_mono hmaps.image_subset
  set ends : Figure V := ({z ∈ (RibbonDiagramB.boundary X).cylinder.1 | z.1.2.2 = 0} ∪
    {z ∈ (RibbonDiagramB.boundary Y).cylinder.1 | z.1.2.2 = 1}, ∅)
  have hfig (i : ι) : R i =
      ManifoldFigure.part (R i₀) (β '' Icc 0 1)ᶜ ⊔ Figure.image I β ends ⊔
        Figure.image I (β ∘ heightMap s) (diagramColumnFigure (D i)) := by
    rw [← FurtherTheory.Orbifold.part_compl_sup_part (R i) (β '' Icc 0 1), hout i i₀, hin i,
      figure_eq_of_isCollar ((hδ i).mono (hδ i₀).pos (hi₀ i)) hs hpos hsurj h0 h1 hid,
      Figure.image_sup, Figure.image_map (fun p => (hβ.1 p).mdifferentiableAt (by simp))
        ((contDiff_heightMap hs).differentiable (by simp)), sup_assoc]
  refine ⟨β ∘ heightMap s, U, _, hU, hcU, hχ, hinj, hor, ?_, ?_, hfig⟩
  · rintro z (hz | ⟨z, hz, rfl⟩) h
    · exact hz.2 (hK (image_mono columnSlab_subset_column h))
    · obtain ⟨p, hp, e⟩ := h
      have hmono : StrictMono s := strictMono_of_deriv_pos hpos
      have hz' : z.1.2.2 = 0 ∨ z.1.2.2 = 1 := hz.imp And.right And.right
      have hzc : z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := (D i₀).figure_subset_cube.1 z
        (figure_eq_of_isCollar (hδ i₀) hs hpos hsurj h0 h1 hid ▸ Or.inl hz)
      have e' : s p.2.2 = z.1.2.2 := congrArg (fun q => q.2.2)
        (hβ.2.2 (hmaps (columnSlab_subset_column hp)) hzc e)
      have h₁ := hmono hp.2.1
      have h₂ := hmono hp.2.2
      rw [h0, e'] at h₁
      rw [h1, e'] at h₂
      rcases hz' with h | h
      exacts [h₁.ne' h, h₂.ne h]
  · rintro u (hu | ⟨_, hu, -⟩) q h
    · obtain ⟨_, ⟨q', rfl⟩, hq'⟩ := hu.2
      have hu' : u ∈ (ManifoldFigure.part (R i₀) (β '' Icc 0 1)).2 :=
        ⟨hu.1, u.1 q, mem_range_self q, hK h⟩
      rw [hin i₀] at hu'
      obtain ⟨u₀, hu₀, -, hr⟩ := hu'
      have : u.1 q' ∈ range u.1 := mem_range_self q'
      rw [hr.range_eq] at this
      obtain ⟨q'', hq''⟩ := this
      exact hq' ⟨_, interior_subset (openCube_subset_interior_cube
        ((D i₀).figure_subset_cube.2 u₀ hu₀ q'')), hq''⟩
    · exact hu

end FurtherTheorems.GeneralisedOrbifolds
