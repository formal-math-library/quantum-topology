/-
The diagram in which the contents of a cube are replaced.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Joints

/-!
# The new diagram

The outer parts of the ribbons of `T`, the coupons of `T` outside the cube, and the ribbons and
coupons of `F` in the cube, joined at the gates, form a diagram with the boundaries of `T`.

## Main definitions

* `FurtherNotions.CubeReplace.Data.assembly`: the pieces, joined at the gates.

## Main results

* `FurtherNotions.CubeReplace.Data.figure_assembly`: the figure of the diagram that they form.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Topology ContDiff

universe v u

noncomputable section

namespace FurtherNotions.CubeReplace

/-- Whether a framed curve is attached to a square depends on the curve near its end only. -/
theorem isLegAt_congr {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ}
    (h : IsLegAt γ ν κ e top x) (h' : ∀ᶠ s in 𝓝 (level e), γ' s = γ s ∧ ν' s = ν s) :
    IsLegAt γ' ν' κ e top x := by
  have h1 : γ' =ᶠ[𝓝 (level e)] γ := h'.mono fun s hs => hs.1
  rw [IsLegAt, h1.deriv_eq, h'.self_of_nhds.1, h'.self_of_nhds.2]
  exact h

/-- The coloured points with tangent and framing directions at one parameter do not depend on the
parametrisation of the band. -/
theorem exists_tangents_iff {K : Type*} {p u f u' f' : ℝ × ℝ × ℝ} {k : K} {c₀ b₀ d₀ σ : ℝ}
    (hc₀ : 0 < c₀) (hb₀ : 0 < b₀) (hu : u' = c₀ • u) (hf : f' = b₀ • f + d₀ • u)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × K} :
    (∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = (p, (a * σ) • u', b • f' + c • u', k)) ↔
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = (p, (a * σ) • u, b • f + c • u, k) := by
  subst hu
  subst hf
  constructor
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨a * c₀, mul_pos ha hc₀, b * b₀, mul_pos hb hb₀, b * d₀ + c * c₀, ?_⟩
    simp only [Prod.mk.injEq, true_and, and_true]
    constructor <;> module
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨a / c₀, div_pos ha hc₀, b / b₀, div_pos hb hb₀, (c - b / b₀ * d₀) / c₀, ?_⟩
    simp only [Prod.mk.injEq, true_and, and_true]
    constructor
    · rw [smul_smul]
      congr 1
      field_simp
    · rw [smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]
      congr 2 <;> field_simp
      ring

namespace Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C} {T : Diagram A B} {F : Diagram X Y} {D : Data T F}

/-- The coupons of the new diagram are embedded and disjoint. -/
theorem plaque_injective (κ κ' : D.Coupon) (q q' : ℝ × ℝ) (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : D.square κ q = D.square κ' q') : κ = κ' ∧ q = q' := by
  have hin : ∀ c, ∀ q ∈ unitSquare, D.Φ (F.plaque c q) ∈ D.cube := fun c q hq =>
    ⟨_, openCube_subset_Icc (F.plaque_mem_openCube c q hq), rfl⟩
  rcases κ with c | c <;> rcases κ' with c' | c'
  · obtain ⟨h1, h2⟩ := T.plaque_injective c.1 c'.1 q q' hq hq' h
    exact ⟨by rw [Subtype.ext h1], h2⟩
  · exact absurd ((show T.plaque c.1 q = _ from h) ▸ hin c' q' hq') (c.2 q hq)
  · exact absurd ((show T.plaque c'.1 q' = _ from h.symm) ▸ hin c q hq) (c'.2 q' hq')
  · obtain ⟨rfl, h1⟩ := F.plaque_injective c c' q q' hq hq' (D.injOn
      (openCube_subset_Icc (F.plaque_mem_openCube c q hq))
      (openCube_subset_Icc (F.plaque_mem_openCube c' q' hq')) h)
    exact ⟨rfl, h1⟩

/-- A piece of a ribbon meets a coupon only at an end of the piece that is a leg of the coupon. -/
theorem curve_plaque (p : D.Piece) (κ : D.Coupon) (s : ℝ) (q : ℝ × ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : D.pieceCurve p s = D.square κ q) :
    ∃ e top, (p, e) ∈ D.legs κ top ∧ s = level e ∧ q.2 = level top := by
  rcases p with g | r <;> rcases κ with c | c
  · obtain ⟨e, top, h1, h2, h3⟩ := T.strand_plaque g.rib c.1 _ q
      (g.mem_Icc (g.bijOn_param.mapsTo hs)) hq h
    obtain ⟨h4, h5⟩ := g.stop_eq_level hs h2
    exact ⟨e, top, mem_legs_inl.2 ⟨h4, c, rfl, h1⟩, h5, h3⟩
  · exact absurd ⟨_, F.plaque_mem_openCube c q hq, h.symm⟩
      (g.notMem_image (g.bijOn_param.mapsTo hs))
  · exact absurd ((show T.plaque c.1 q = _ from h.symm) ▸ D.inCurve_mem_cube r hs) (c.2 q hq)
  · obtain ⟨ψ, hψ, hψe, hψs⟩ := D.sameBand r
    obtain ⟨e, top, h1, h2, h3⟩ := F.strand_plaque r c _ q (hψ.mapsTo hs) hq (D.injOn
      (strand_mem_Icc F r (hψ.mapsTo hs)) (openCube_subset_Icc (F.plaque_mem_openCube c q hq))
      ((hψs s hs).1.symm.trans h))
    exact ⟨e, top, mem_legs_inr.2 ⟨c, rfl, h1⟩,
      hψ.injOn hs (level_mem_Icc e) (h2.trans (hψe e).symm), h3⟩

/-- The legs on each side of a coupon are attached to it in their order. -/
theorem legs_attached (κ : D.Coupon) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun z x => IsLegAt (D.pieceCurve z.1) (D.pieceFrame z.1) (D.square κ) z.2 top x)
        (D.legs κ top) xs := by
  rcases κ with c | c
  · obtain ⟨xs, h1, h2, h3⟩ := T.legs_attached c.1 top
    refine ⟨xs, h1, h2, RibbonGraphB.Replace.forall₂_pmap _ (fun b hb x hx => ?_) h3⟩
    refine isLegAt_congr hx ?_
    have h := (D.outEnd b hb).eventually_eq (D.stop_outEnd b hb)
    rw [D.rib_outEnd b hb] at h
    exact h
  · obtain ⟨xs, h1, h2, h3⟩ := F.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    show List.Forall₂ _ ((F.graph.legs c top).map (Prod.map Sum.inr id)) xs
    rw [List.forall₂_map_left_iff]
    obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 h3
    refine List.forall₂_iff_zip.2 ⟨hlen, fun {b x} hbx => ?_⟩
    have hb := (List.of_mem_zip hbx).1
    have hx := h2 x (List.of_mem_zip hbx).2
    refine isLegAt_congr (IsLegAt.mapSpace D.differentiable (D.det_pos _ (openCube_subset_Icc
      (F.plaque_mem_openCube c _ ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩)))
      ((F.strand_contDiff b.1).differentiable (by simp))
      ((F.plaque_contDiff c).differentiable (by simp)) (hzip hbx)) ?_
    exact (D.isFit b.1 b.2).2 fun h => h.2 c top hb

/-- The colour of a base of a coupon of `T` outside the cube is the tensor product of the colours of
the pieces attached to it. -/
theorem baseColour_inl (c : {c : Fin T.graph.coupons // ∀ q ∈ unitSquare, T.plaque c q ∉ D.cube})
    (top : Bool) : T.graph.baseColour T.colouring.ribbon c.1 top =
      tensorList ((D.legs (Sum.inl c) top).map (pieceColour D.dir D.col !top)) := by
  simp only [legs, Sum.elim_inl, List.map_pmap]
  refine congrArg tensorList ?_
  rw [← List.pmap_eq_map (p := fun b => T.strand b.1 (level b.2) ∉ D.cube)
    (H := D.notMem_cube_of_mem_legs c.2)]
  refine List.pmap_congr_left _ fun b _ hb _ => ?_
  show _ = T.graph.legColour T.colouring.ribbon (!top) ((D.outEnd b hb).rib, b.2)
  rw [D.rib_outEnd b hb]

/-- The tangent and the framing of a piece of a ribbon are linearly independent. -/
theorem independent (p : D.Piece) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (D.pieceCurve p) s, D.pieceFrame p s] := by
  rcases p with g | r
  · show LinearIndependent ℝ ![deriv g.curve s, g.frame s]
    rw [g.deriv_curve]
    exact Diagram.Reparam.linearIndependent_smul_left (T.framing_independent g.rib _
      (g.mem_Icc (g.bijOn_param.mapsTo hs))) (g.deriv_param_pos s).ne'
  · obtain ⟨ψ, hψ, -, hψs⟩ := D.sameBand r
    obtain ⟨-, ⟨c, hc, h1⟩, b, hb, d, h2⟩ := hψs s hs
    show LinearIndependent ℝ ![deriv (D.inCurve r) s, D.inFrame r s]
    rw [h1, h2, D.deriv_curve, Data.frame]
    have h3 := F.framing_independent r (ψ s) (hψ.mapsTo hs)
    have hL := injective_of_det3_pos _ (D.det_pos _ (strand_mem_Icc F r (hψ.mapsTo hs)))
    rw [LinearIndependent.pair_iff] at h3 ⊢
    intro x y hxy
    have h4 := h3 (x * c + y * d) (y * b) (hL (by
      rw [map_zero, map_add, map_smul, map_smul, ← hxy]
      module))
    have h5 : y = 0 := by simpa [hb.ne'] using h4.2
    subst h5
    simpa [hc.ne'] using h4.1

/-- A piece of a ribbon lies in the open cube, except at the ends that are free. -/
theorem curve_mem_openCube (p : D.Piece) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, D.mate (p, e) = (p, e) → (∀ κ top, (p, e) ∉ D.legs κ top) → s ≠ level e) :
    D.pieceCurve p s ∈ openCube := by
  rcases p with g | r
  · refine T.strand_mem_openCube g.rib _ (g.mem_Icc (g.bijOn_param.mapsTo hs)) fun e he h1 => ?_
    obtain ⟨h2, h3⟩ := g.stop_eq_level hs h1
    exact h e (outer_inl he h2).1 (outer_inl he h2).2 h3
  · obtain ⟨x, hx, h1⟩ := D.inCurve_mem_cube r hs
    show D.inCurve r s ∈ openCube
    rw [← h1]
    exact D.mem_openCube x hx

variable (D)

/-- The outer parts and the ribbons of `F` with the coupons of both, joined at the gates. -/
def assembly : Assembly A B D.Piece D.Coupon where
  M := D.matching
  dir := D.dir
  col := D.col
  legs := D.legs
  arrow := D.arrow
  curve := D.pieceCurve
  frame := D.pieceFrame
  plaque := D.square
  legs_nodup κ top := by
    rcases κ with c | c
    · refine (T.graph.legs_nodup c.1 top).pmap ?_
      intro a ha b hb h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext ((D.rib_outEnd a ha).symm.trans ((congrArg Out.rib h.1).trans
        (D.rib_outEnd b hb))) h.2
    · exact (F.graph.legs_nodup c top).map (Sum.inr_injective.prodMap Function.injective_id)
  legs_disjoint κ top κ' top' hne := by
    rintro ⟨g | r, e⟩ hz hz'
    · obtain ⟨-, c, rfl, hc⟩ := mem_legs_inl.1 hz
      obtain ⟨-, c', rfl, hc'⟩ := mem_legs_inl.1 hz'
      exact T.graph.legs_disjoint c.1 top c'.1 top' (fun h => hne (by
        rw [Subtype.ext (Prod.mk.inj h).1, (Prod.mk.inj h).2])) hc hc'
    · obtain ⟨c, rfl, hc⟩ := mem_legs_inr.1 hz
      obtain ⟨c', rfl, hc'⟩ := mem_legs_inr.1 hz'
      exact F.graph.legs_disjoint c top c' top' (fun h => hne (by rw [(Prod.mk.inj h).1,
        (Prod.mk.inj h).2])) hc hc'
  legs_unmatched κ top z hz := mate_eq_self (not_joined_of_mem_legs hz)
  mate_col z := by
    by_cases h : D.mate z = z
    · exact congrArg (fun z : D.Piece × Bool => D.col z.1) h
    · exact (joined_mate h).col
  mate_dir z h := (joined_mate h).dir
  arrow_left κ := by
    rcases κ with c | c
    · exact baseColour_inl c false
    · show F.graph.baseColour F.colouring.ribbon c false =
        tensorList (((F.graph.legs c false).map (Prod.map Sum.inr id)).map _)
      rw [List.map_map]
      rfl
  arrow_right κ := by
    rcases κ with c | c
    · exact baseColour_inl c true
    · show F.graph.baseColour F.colouring.ribbon c true =
        tensorList (((F.graph.legs c true).map (Prod.map Sum.inr id)).map _)
      rw [List.map_map]
      rfl
  curve_contDiff p := by
    rcases p with g | r
    · exact g.contDiff_curve
    · exact D.contDiff_inCurve r
  frame_contDiff p := by
    rcases p with g | r
    · exact g.contDiff_frame
    · exact D.contDiff_inFrame r
  plaque_contDiff κ := by
    rcases κ with c | c
    · exact T.plaque_contDiff c.1
    · exact D.contDiff.comp (F.plaque_contDiff c)
  fits_curve := fits_of_ends (M := D.matching) fun _ hz =>
    (joined_mate hz).fit.mono fun _ ht => ht.1
  fits_frame := fits_of_ends (M := D.matching) fun _ hz =>
    (joined_mate hz).fit.mono fun _ ht => ht.2
  independent p _ hs := D.independent p hs
  curve_injective := curve_injective
  plaque_upward κ q hq := by
    rcases κ with c | c
    · exact T.plaque_upward c.1 q hq
    · exact D.upward c q hq
  plaque_immersion κ q hq := by
    rcases κ with c | c
    · exact T.plaque_immersion c.1 q hq
    · intro x y hxy
      have hκ := (F.plaque_contDiff c).differentiable (by simp) q
      rw [show D.square (Sum.inr c) = fun q => D.Φ (F.plaque c q) from rfl,
        fderiv_comp_space (D.differentiable _) hκ, fderiv_comp_space (D.differentiable _) hκ] at hxy
      exact F.plaque_immersion c q hq (injective_of_det3_pos _ (D.det_pos _
        (openCube_subset_Icc (F.plaque_mem_openCube c q hq))) hxy)
  plaque_injective := plaque_injective
  plaque_mem_openCube κ q hq := by
    rcases κ with c | c
    · exact T.plaque_mem_openCube c.1 q hq
    · exact D.mem_openCube _ (openCube_subset_Icc (F.plaque_mem_openCube c q hq))
  curve_plaque := curve_plaque
  legs_attached := legs_attached
  curve_mem_openCube p _ hs h := curve_mem_openCube p hs h
  outer_end z hz hlegs := by
    obtain ⟨p, e⟩ := z
    obtain ⟨g, rfl, hstop, hfr⟩ := outer hz hlegs
    obtain ⟨top, a, ha, h1, h2, h3⟩ := T.free_end (g.rib, e) hfr
    exact ⟨top, a, ha, h1, h2, h3.congr (g.eventually_eq hstop)⟩
  boundary_covered top a ha := by
    obtain ⟨b, hfr, hb⟩ := T.boundary_covered top a ha
    have h1 : T.strand b.1 (level b.2) ∉ D.cube := by
      rintro ⟨x, hx, h2⟩
      have h3 := (D.mem_openCube x hx).2
      rw [h2, hb] at h3
      cases top <;> simp [level] at h3
    have h2 := D.rib_outEnd b h1
    have h3 := D.stop_outEnd b h1
    have h4 : T.graph.IsFree ((D.outEnd b h1).rib, b.2) := by
      rw [h2]
      exact hfr
    refine ⟨(Sum.inl (D.outEnd b h1), b.2), (outer_inl h4 h3).1, (outer_inl h4 h3).2, ?_⟩
    show (D.outEnd b h1).curve (level b.2) = _
    rw [Out.curve, Out.param_level, h2, h3, hb]

/-- The figure of the new diagram: what `T` has outside the cube, and `F` in the cube. -/
theorem figure_assembly : D.assembly.diagram.figure =
    ({z | z ∈ T.figure.1 ∧ z.1 ∉ D.cube} ∪ (F.figure.map D.Φ).1,
      {w | w ∈ T.figure.2 ∧ Disjoint (range w.1) D.cube} ∪ (F.figure.map D.Φ).2) := by
  rw [Assembly.figure_diagram]
  refine Prod.ext ?_ ?_
  · ext w
    constructor
    · rintro ⟨g | r, s, hs, h⟩
      · have h1 := g.bijOn_param.mapsTo hs
        have hw : w ∈ T.figure.1 := ⟨g.rib, g.param s, g.mem_Icc h1,
          (exists_tangents_iff (b₀ := 1) (d₀ := 0) (g.deriv_param_pos s) one_pos (g.deriv_curve s)
            (show g.frame s = _ by simp [Out.frame])).1 h⟩
        have hpt : w.1 = T.strand g.rib (g.param s) := by
          obtain ⟨a, -, b, -, c, rfl⟩ := h
          rfl
        by_cases hcube : w.1 ∈ D.cube
        · right
          obtain ⟨e, he⟩ := g.exists_eq_stop h1 (hpt ▸ hcube)
          rcases g.stop_cases e with h2 | ⟨top, a, ha, h2⟩
          · exact absurd (by rw [← he, ← hpt]; exact hcube) h2.2
          · exact ((D.germ top a ha).self_of_nhds w (by rw [hpt, he, h2])).1
              ⟨hw, by rw [← h2, ← he, ← hpt]; exact hcube⟩
        · exact Or.inl ⟨hw, hcube⟩
      · right
        obtain ⟨ψ, hψ, -, hψs⟩ := D.sameBand r
        obtain ⟨h1, ⟨c, hc, h2⟩, b, hb, d, h3⟩ := hψs s hs
        refine (D.mem_figure_map_iff).2 ⟨r, ψ s, hψ.mapsTo hs, ?_⟩
        rw [← h1]
        exact (exists_tangents_iff hc hb h2 h3).1 h
    · rintro (⟨⟨r, s, hs, h⟩, hcube⟩ | h)
      · have hpt : w.1 = T.strand r s := by
          obtain ⟨a, -, b, -, c, rfl⟩ := h
          rfl
        obtain ⟨g, rfl, hg⟩ := D.exists_out hs (hpt ▸ hcube)
        obtain ⟨t, ht, rfl⟩ := g.bijOn_param.surjOn hg
        exact ⟨Sum.inl g, t, ht, (exists_tangents_iff (b₀ := 1) (d₀ := 0) (g.deriv_param_pos t)
          one_pos (g.deriv_curve t) (show g.frame t = _ by simp [Out.frame])).2 h⟩
      · obtain ⟨r, s, hs, h⟩ := (D.mem_figure_map_iff).1 h
        obtain ⟨ψ, hψ, -, hψs⟩ := D.sameBand r
        obtain ⟨t, ht, rfl⟩ := hψ.surjOn hs
        obtain ⟨h1, ⟨c, hc, h2⟩, b, hb, d, h3⟩ := hψs t ht
        refine ⟨Sum.inr r, t, ht, ?_⟩
        rw [← h1] at h
        exact (exists_tangents_iff hc hb h2 h3).2 h
  · ext w
    constructor
    · rintro ⟨c | c, rfl⟩
      · refine Or.inl ⟨⟨c.1, rfl⟩, ?_⟩
        rw [disjoint_left]
        rintro _ ⟨q, rfl⟩
        exact c.2 q q.2
      · exact Or.inr ⟨_, ⟨c, rfl⟩, rfl⟩
    · rintro (⟨⟨c, rfl⟩, hc⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl ⟨c, fun q hq => disjoint_left.1 hc ⟨⟨q, hq⟩, rfl⟩⟩, rfl⟩
      · exact ⟨Sum.inr c, rfl⟩

end Data

end FurtherNotions.CubeReplace

end
