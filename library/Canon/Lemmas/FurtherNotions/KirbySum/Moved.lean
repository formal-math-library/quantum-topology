/-
Ribbon diagrams moved sideways by a map that depends on the height.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.LocalMotion
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Book.RegionValue.Turned

/-!
# Diagrams moved sideways

At every height an increasing map of the interval moves the second coordinate of the cube.  If it
rests near the floor and near the ceiling, a ribbon diagram is moved to a ribbon diagram between the
moved boundaries, and its value stays the same.

## Main definitions

* `FurtherNotions.KirbySum.moveRow`: the map of the cube.

## Main results

* `FurtherNotions.KirbySum.exists_moved`: the moved diagram and its value.
-/

open CategoryTheory Function RibbonGraphB Set Topology
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherNotions.KirbySum

/-- The map of the cube that moves the points of height `z` along the second coordinate by `f z`. -/
def moveRow (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, f p.2.2 p.2.1, p.2.2)

/-- A smooth family of maps of the line, one for every height, which are increasing on the part `U`
of the unit interval and keep it there. -/
structure IsRowMove (U : Set ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry f)
  mem_Ioo : ∀ z, ∀ y ∈ U, f z y ∈ Ioo (0 : ℝ) 1
  strictMonoOn : ∀ z, StrictMonoOn (f z) U
  deriv_pos : ∀ z, ∀ y ∈ U, 0 < deriv (f z) y

variable {U : Set ℝ} {f g : ℝ → ℝ → ℝ}

/-- The family of identity maps is increasing and keeps every part of the unit interval in the
interval. -/
theorem isRowMove_id (hU : U ⊆ Ioo 0 1) : IsRowMove U fun _ y => y where
  contDiff := contDiff_snd
  mem_Ioo _ _ hy := hU hy
  strictMonoOn _ _ _ _ _ h := h
  deriv_pos _ _ _ := by simp

namespace IsRowMove

/-- Other heights. -/
theorem comp (h : IsRowMove U f) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    IsRowMove U fun z => f (k z) where
  contDiff := h.contDiff.comp ((hk.comp contDiff_fst).prodMk contDiff_snd)
  mem_Ioo z := h.mem_Ioo (k z)
  strictMonoOn z := h.strictMonoOn (k z)
  deriv_pos z := h.deriv_pos (k z)

/-- The map of every height is differentiable. -/
theorem differentiable (h : IsRowMove U f) (z : ℝ) : Differentiable ℝ (f z) :=
  (h.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- A mixture of two moves. -/
theorem mix (h : IsRowMove U f) (h' : IsRowMove U g) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hk' : ∀ z, k z ∈ Icc (0 : ℝ) 1) :
    IsRowMove U fun z y => (1 - k z) * f z y + k z * g z y where
  contDiff := ((contDiff_const.sub (hk.comp contDiff_fst)).mul h.contDiff).add
    ((hk.comp contDiff_fst).mul h'.contDiff)
  mem_Ioo z y hy := convex_Ioo (0 : ℝ) 1 (h.mem_Ioo z y hy) (h'.mem_Ioo z y hy)
    (sub_nonneg.2 (hk' z).2) (hk' z).1 (sub_add_cancel _ _)
  strictMonoOn z x hx y hy hxy := sub_pos.1 (by
    have := convex_Ioi (0 : ℝ) (sub_pos.2 (h.strictMonoOn z hx hy hxy))
      (sub_pos.2 (h'.strictMonoOn z hx hy hxy)) (sub_nonneg.2 (hk' z).2) (hk' z).1
      (sub_add_cancel _ _)
    simp only [smul_eq_mul, mem_Ioi] at this
    linarith)
  deriv_pos z y hy := by
    rw [(((h.differentiable z y).hasDerivAt.const_mul (1 - k z)).fun_add
      ((h'.differentiable z y).hasDerivAt.const_mul (k z))).deriv]
    exact convex_Ioi (0 : ℝ) (h.deriv_pos z y hy) (h'.deriv_pos z y hy) (sub_nonneg.2 (hk' z).2)
      (hk' z).1 (sub_add_cancel _ _)

/-- The map of the cube is smooth. -/
theorem contDiff_moveRow (h : IsRowMove U f) : ContDiff ℝ ∞ (moveRow f) :=
  contDiff_fst.prodMk ((h.contDiff.comp (contDiff_snd.snd.prodMk contDiff_snd.fst)).prodMk
    contDiff_snd.snd)

/-- The derivative of the map of the cube. -/
theorem exists_fderiv_moveRow (h : IsRowMove U f) (p : ℝ × ℝ × ℝ) :
    ∃ a : ℝ, ∀ v, fderiv ℝ (moveRow f) p v =
      (v.1, deriv (f p.2.2) p.2.1 * v.2.1 + a * v.2.2, v.2.2) := by
  have hd := (h.contDiff.differentiable (by simp) (p.2.2, p.2.1)).hasFDerivAt
  have h1 := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk ((hd.comp p (h1.snd.prodMk h1.fst)).prodMk
    h1.snd)
  have h3 : deriv (f p.2.2) p.2.1 = fderiv ℝ (uncurry f) (p.2.2, p.2.1) (0, 1) :=
    (hd.comp_hasDerivAt p.2.1 ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  refine ⟨fderiv ℝ (uncurry f) (p.2.2, p.2.1) (1, 0), fun v => ?_⟩
  rw [show fderiv ℝ (moveRow f) p = _ from h2.fderiv]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show fderiv ℝ (uncurry f) (p.2.2, p.2.1) (v.2.2, v.2.1) = _
  rw [h3, show ((v.2.2, v.2.1) : ℝ × ℝ) = v.2.2 • (1, 0) + v.2.1 • (0, 1) by simp, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The map of the cube is injective over the part. -/
theorem injOn_moveRow (h : IsRowMove U f) : InjOn (moveRow f) {p | p.2.1 ∈ U} := by
  intro p hp q hq e
  simp only [moveRow, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  rw [e3] at e2
  exact Prod.ext e1 (Prod.ext ((h.strictMonoOn _).injOn hp hq e2) e3)

/-- The map of the cube keeps the orientation over the part. -/
theorem det3_fderiv_pos (h : IsRowMove U f) {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ U) :
    0 < det3 (fderiv ℝ (moveRow f) p (1, 0, 0)) (fderiv ℝ (moveRow f) p (0, 1, 0))
      (fderiv ℝ (moveRow f) p (0, 0, 1)) := by
  obtain ⟨a, ha⟩ := h.exists_fderiv_moveRow p
  simp only [ha, det3]
  simpa using h.deriv_pos _ _ hp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {D : Diagram A B}

/-- **The moved diagram.** -/
theorem exists_diagram (h : IsRowMove U f) (hA : A.IsCentred) (hB : B.IsCentred)
    (hD : ∀ p ∈ D.support, p.2.1 ∈ U)
    (h0 : ∀ top, ∀ᶠ z in 𝓝 (level top), f z = f (level top))
    (hAB : ∀ top, (if top then B' else A').pts =
      (fun a => ((a.1.1, f (level top) a.1.2), a.2)) '' (if top then B else A).pts) :
    ∃ E : Diagram A' B', E.figure = D.figure.map (moveRow f) := by
  choose a ha using h.exists_fderiv_moveRow
  refine FieldTheoryResults.Orbifold.exists_diagram_turned D h.contDiff_moveRow ?_ ?_ ?_ ?_ ?_ ?_
  · exact h.injOn_moveRow.mono hD
  · exact fun q hq hc => ⟨⟨hc.1.1, h.mem_Ioo _ _ (hD q hq)⟩, hc.2⟩
  · exact fun p hp => h.det3_fderiv_pos (hD p hp)
  · intro c q hq
    rw [fderiv_comp_space (h.contDiff_moveRow.differentiable (by simp) _)
      ((D.plaque_contDiff c).differentiable (by simp) q), ha]
    exact D.plaque_upward c q hq
  · intro top b hb
    refine ⟨top, _, (hAB top).symm.subset (mem_image_of_mem _ hb), rfl, by simp, rfl, ?_⟩
    filter_upwards [h0 top] with z hz
    have hc : b.2.1 = (1, 0) := by
      cases top
      exacts [(hA b hb).2, (hB b hb).2]
    refine ⟨rfl, congrFun hz _, ?_⟩
    rw [ha, hc]
    simp
  · intro top b hb
    obtain ⟨c, hc, rfl⟩ := (hAB top).subset hb
    exact ⟨top, c, hc, rfl⟩

/-- The row of the moved points. -/
theorem map_ptObj_pointList (h : IsRowMove U f) (hA : A.IsCentred) (hU : ∀ a ∈ A.pts, a.1.2 ∈ U)
    {c : ℝ} (hAA : A'.pts = (fun a => ((a.1.1, f c a.1.2), a.2)) '' A.pts) :
    A.pointList.map Boundary.ptObj = A'.pointList.map Boundary.ptObj := by
  rw [← Boundary.eq_pointList A' (l := A.pointList.map fun a => ((a.1.1, f c a.1.2), a.2)) ?_
    fun a => ?_]
  · rw [List.map_map]
    rfl
  · refine List.pairwise_map.2 (A.pairwise_pointList.imp_of_mem fun {a b} ha hb hab => .inl ?_)
    rw [Boundary.mem_pointList] at ha hb
    refine h.strictMonoOn c (hU a ha) (hU b hb) (hab.resolve_right fun hlt => ?_)
    exact hlt.2.ne ((hA a ha).1.trans (hA b hb).1.symm)
  · simp [hAA, Boundary.mem_pointList]

/-- A stack whose two halves are moved is a moved stack. -/
theorem figure_eq_of_isStack (h : IsRowMove U f) {E E' : Boundary C} {F : Diagram A B}
    {G : Diagram B E} {H : Diagram A E} {F' : Diagram A' B'} {G' : Diagram B' E'}
    {H' : Diagram A' E'} (hH : F.IsStack G H) (hH' : F'.IsStack G' H')
    (hF : F'.figure = F.figure.map (moveRow fun z => f ((level false + z) / 2)))
    (hG : G'.figure = G.figure.map (moveRow fun z => f ((level true + z) / 2))) :
    H'.figure = H.figure.map (moveRow f) := by
  have hk : ∀ top : Bool, ContDiff ℝ ∞ fun z => (level top + z) / 2 := fun top => by fun_prop
  have hd : ∀ top, Differentiable ℝ (squeeze top) := fun top => by
    unfold squeeze
    fun_prop
  have hm := h.contDiff_moveRow.differentiable (by simp)
  have hm' := fun top => (h.comp (hk top)).contDiff_moveRow.differentiable (by simp)
  rw [show H.figure = F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true) from
      Prod.ext hH.1 hH.2, show H'.figure = F'.figure.map (squeeze false) ⊔
      G'.figure.map (squeeze true) from Prod.ext hH'.1 hH'.2, hF, hG, Figure.map_sup,
    Figure.map_map (hm' _) (hd _), Figure.map_map (hm' _) (hd _), Figure.map_map (hd _) hm,
    Figure.map_map (hd _) hm]
  rfl

end IsRowMove

section Support

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B E : Boundary C}

/-- The ends of a diagram. -/
theorem end_mem_support (D : Diagram A B) (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (if top then B else A).pts) : (a.1.1, a.1.2, level top) ∈ D.support := by
  obtain ⟨r, -, e⟩ := D.boundary_covered top a ha
  exact e ▸ D.strand_mem_support r.1 (level_mem_Icc r.2)

/-- The points of a stack. -/
theorem apply_mem_of_isStack {F : Diagram A B} {G : Diagram B E}
    {H : Diagram A E} (hH : F.IsStack G H) (hF : ∀ p ∈ F.support, p.2.1 ∈ U)
    (hG : ∀ p ∈ G.support, p.2.1 ∈ U) : ∀ p ∈ H.support, p.2.1 ∈ U := by
  intro p hp
  rw [Diagram.mem_support_iff_figure, hH.1, hH.2] at hp
  rcases hp with ⟨_, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, q, rfl⟩
  exacts [hF z.1 (F.fst_mem_support_of_mem_figure hz), hG z.1 (G.fst_mem_support_of_mem_figure hz),
    hF (w.1 q) (F.apply_mem_support_of_mem_figure hw q),
    hG (w.1 q) (G.apply_mem_support_of_mem_figure hw q)]

end Support

section Value

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) {A B A' B' : Boundary V}

include hθ

/-- Vertical ribbons that are moved have the identity as value. -/
theorem IsRowMove.presentedVal_vertical (h : IsRowMove U f) (hA : A.IsCentred) (hB : B.IsCentred)
    (hw : A.pointList.map Boundary.ptObj = B.pointList.map Boundary.ptObj) {E : Boundary V}
    (hE : E.IsCentred) {D : Diagram A B} (hD : D.figure = E.cylinder.map (moveRow f)) :
    D.presentedVal hθ hA hB = eqToHom (congrArg tensorList hw) := by
  choose a ha using h.exists_fderiv_moveRow
  refine (isCentredEvaluation_presentedVal hθ).upright hA hB D _ hw (hD ▸ image_empty _) ?_
  rw [hD]
  rintro _ ⟨_, ⟨b, hb, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
  refine ⟨(hE b hb).1, ?_, ?_⟩
  · show (fderiv ℝ (moveRow f) _ _).2.2 ≠ 0
    rw [ha]
    exact mul_ne_zero hx.ne' (outward_ne_zero _)
  · show 0 < (fderiv ℝ (moveRow f) _ _).1
    rw [ha, (hE b hb).2]
    simpa using hy

/-- The moved diagram has the same value. -/
theorem IsRowMove.exists_moved (h : IsRowMove U f) (hU : IsOpen U) (hU' : U ⊆ Ioo 0 1)
    (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred)
    (D : Diagram A B) (hD : ∀ p ∈ D.support, p.2.1 ∈ U)
    (h0 : ∀ top, ∀ᶠ z in 𝓝 (level top), f z = f (level top))
    (hAB : ∀ top, (if top then B' else A').pts =
      (fun a => ((a.1.1, f (level top) a.1.2), a.2)) '' (if top then B else A).pts) :
    ∃ D' : Diagram A' B', D'.figure = D.figure.map (moveRow f) ∧
      Arrow.mk (D'.presentedVal hθ hA' hB') = Arrow.mk (D.presentedVal hθ hA hB) := by
  have hpt : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.1.2 ∈ U := fun top a ha =>
    hD _ (end_mem_support D top ha)
  -- vertical ribbons below and above the diagram
  obtain ⟨P, hP⟩ := exists_diagram_cylinder A
  obtain ⟨Q, hQ⟩ := exists_diagram_cylinder B
  obtain ⟨T, hT⟩ := D.exists_isStack Q
  obtain ⟨S, hS⟩ := P.exists_isStack T
  have hcyl : ∀ {E : Boundary V} {R : Diagram E E}, R.figure = E.cylinder →
      (∀ a ∈ E.pts, a.1.2 ∈ U) → ∀ p ∈ R.support, p.2.1 ∈ U := fun {E R} hR hE p hp => by
    rw [Diagram.mem_support_iff_figure, hR] at hp
    rcases hp with ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩ | ⟨w, hw, -⟩
    exacts [hE a ha, hw.elim]
  have hPs := hcyl hP (hpt false)
  have hQs := hcyl hQ (hpt true)
  have hSs := apply_mem_of_isStack hS hPs (apply_mem_of_isStack hT hD hQs)
  -- one family for the whole stack
  set r : ℝ → ℝ := fun z => Real.smoothTransition (3 * z - 1)
  have hr0 : ∀ z ≤ 1 / 3, r z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hr1 : ∀ z, 2 / 3 ≤ z → r z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hrI : ∀ z, r z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hr : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff.comp (by fun_prop)
  set k : ℝ → ℝ := fun z => r (2 * z) * (1 - r (4 * z - 3))
  have hk : ContDiff ℝ ∞ k :=
    (hr.comp (by fun_prop)).mul (contDiff_const.sub (hr.comp (by fun_prop)))
  have hkI : ∀ z, k z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨mul_nonneg (hrI _).1 (sub_nonneg.2 (hrI _).2),
      mul_le_one₀ (hrI _).2 (sub_nonneg.2 (hrI _).2) (sub_le_self _ (hrI _).1)⟩
  set g : ℝ → ℝ → ℝ := fun z y => (1 - k z) * y + k z * f (4 * z - 2) y with hg
  have hgm : IsRowMove U g := (isRowMove_id hU').mix (h.comp (by fun_prop)) hk hkI
  have hgi : ∀ z, z < 1 / 6 ∨ 11 / 12 < z → g z = fun y => y := fun z hz => by
    have : k z = 0 := by
      rcases hz with hz | hz
      · exact mul_eq_zero_of_left (hr0 _ (by linarith)) _
      · exact mul_eq_zero_of_right _ (sub_eq_zero.2 (hr1 _ (by linarith)).symm)
    funext y
    simp [hg, this]
  have hgf : ∀ z, 3 / 8 < z → z < 13 / 16 → g z = f (4 * z - 2) := fun z hz hz' => by
    have : k z = 1 := by
      simp only [k]
      rw [hr1 _ (by linarith), hr0 _ (by linarith), sub_zero, mul_one]
    funext y
    simp [hg, this]
  have hnear : ∀ c c' : ℝ, 3 / 8 < c → c < 13 / 16 → 4 * c - 2 = c' →
      (∀ᶠ z in 𝓝 c', f z = f c') → g c = f c' ∧ ∀ᶠ z in 𝓝 c, g z = g c :=
    fun c c' hc hc' e hf => by
      subst e
      refine ⟨hgf c hc hc', ?_⟩
      filter_upwards [Ioo_mem_nhds hc hc', (Continuous.tendsto (by fun_prop :
        Continuous fun z : ℝ => 4 * z - 2) c).eventually hf] with z hz hz'
      rw [hgf z hz.1 hz.2, hgf c hc hc', hz']
  have hid : ∀ c, c < 1 / 6 ∨ 11 / 12 < c → g c = (fun y => y) ∧ ∀ᶠ z in 𝓝 c, g z = g c :=
    fun c hc => ⟨hgi c hc, by
      filter_upwards [(isOpen_Iio.union isOpen_Ioi).mem_nhds hc] with z hz
      rw [hgi c hc, hgi z hz]⟩
  obtain ⟨g0, n0⟩ := hid 0 (by norm_num)
  obtain ⟨g1, n1⟩ := hid 1 (by norm_num)
  obtain ⟨g2, n2⟩ := hnear (1 / 2) (level false) (by norm_num) (by norm_num) (by norm_num [level])
    (h0 false)
  obtain ⟨g3, n3⟩ := hnear (3 / 4) (level true) (by norm_num) (by norm_num) (by norm_num [level])
    (h0 true)
  -- the three parts
  have piece : ∀ {X Y X' Y' : Boundary V} (R : Diagram X Y), X.IsCentred → Y.IsCentred →
      (∀ p ∈ R.support, p.2.1 ∈ U) → ∀ m : ℝ → ℝ, ContDiff ℝ ∞ m → ∀ c c' : ℝ, m 0 = c → m 1 = c' →
      (∀ᶠ z in 𝓝 c, g z = g c) → (∀ᶠ z in 𝓝 c', g z = g c') →
      X'.pts = (fun a => ((a.1.1, g c a.1.2), a.2)) '' X.pts →
      Y'.pts = (fun a => ((a.1.1, g c' a.1.2), a.2)) '' Y.pts →
      ∃ E : Diagram X' Y', E.figure = R.figure.map (moveRow fun z => g (m z)) := by
    rintro X Y X' Y' R hX hY hR m hm _ _ rfl rfl hc hc' hXX hYY
    refine (hgm.comp hm).exists_diagram hX hY hR ?_ ?_
    · rintro (_ | _)
      exacts [(hm.continuous.tendsto _).eventually hc, (hm.continuous.tendsto _).eventually hc']
    · rintro (_ | _)
      exacts [hXX, hYY]
  obtain ⟨M, hM⟩ := piece (X' := A) (Y' := A') P hA hA hPs (fun z => (level false + z) / 2)
    (by fun_prop) 0 (1 / 2) (by norm_num [level]) (by norm_num [level]) n0 n2
    (by rw [g0]; exact (image_id' A.pts).symm) (by rw [g2]; exact hAB false)
  obtain ⟨D', hD'⟩ := piece (X' := A') (Y' := B') D hA hB hD
    (fun z => (level true + (level false + z) / 2) / 2) (by fun_prop) (1 / 2) (3 / 4)
    (by norm_num [level]) (by norm_num [level]) n2 n3 (by rw [g2]; exact hAB false)
    (by rw [g3]; exact hAB true)
  obtain ⟨N, hN⟩ := piece (X' := B') (Y' := B) Q hB hB hQs
    (fun z => (level true + (level true + z) / 2) / 2) (by fun_prop) (3 / 4) 1
    (by norm_num [level]) (by norm_num [level]) n3 n1 (by rw [g3]; exact hAB true)
    (by rw [g1]; exact (image_id' B.pts).symm)
  obtain ⟨T', hT'⟩ := D'.exists_isStack N
  obtain ⟨S', hS'⟩ := M.exists_isStack T'
  have hfig : S'.figure = S.figure.map (moveRow g) := hgm.figure_eq_of_isStack hS hS' hM
    ((hgm.comp (by fun_prop)).figure_eq_of_isStack hT hT' hD' hN)
  have hmix : ∀ s ∈ Icc (0 : ℝ) 1, IsRowMove U fun z y => (1 - s) * y + s * g z y := fun s hs =>
    (isRowMove_id hU').mix hgm contDiff_const fun _ => hs
  have hdef : S.IsDeformableTo S' := by
    refine KirbyValue.isDeformableTo_of_localMotion (W := {p | p.2.1 ∈ U})
      (V := {p | p.2.2 < 1 / 6} ∪ {p | 11 / 12 < p.2.2})
      (f := fun s => moveRow fun z y => (1 - s) * y + s * g z y)
      (hU.preimage (continuous_fst.comp continuous_snd)) hSs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (contDiff_snd.fst.prodMk ((((contDiff_const.sub contDiff_fst).mul
        contDiff_snd.snd.fst).add (contDiff_fst.mul (hgm.contDiff.comp
          (contDiff_snd.snd.snd.prodMk contDiff_snd.snd.fst)))).prodMk
            contDiff_snd.snd.snd)).contDiffOn
    · exact fun y _ => Prod.ext rfl (Prod.ext (by simp [moveRow]) rfl)
    · exact (isOpen_lt continuous_snd.snd continuous_const).union
        (isOpen_lt continuous_const continuous_snd.snd)
    · intro s y hy
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show (1 - s) * y.2.1 + s * g y.2.2 y.2.1 = y.2.1
      rw [hgi _ hy.1]
      ring
    · exact fun s hs => (hmix s hs).injOn_moveRow.mono hSs
    · exact fun s hs y hy => injective_of_det3_pos _ ((hmix s hs).det3_fderiv_pos (hSs y hy))
    · intro s hs y hy
      by_cases hc : y.2.2 < 1 / 6 ∨ 11 / 12 < y.2.2
      · exact .inr hc
      · simp only [not_or, not_lt] at hc
        exact .inl ⟨⟨(S.mem_openSquare_and_mem_Icc_of_mem_support hy).1.1,
          (hmix s hs).mem_Ioo _ _ (hSs y hy)⟩, (by linarith : 0 < y.2.2), (by linarith : y.2.2 < 1)⟩
    · simpa using hfig
  have hval := congrArg Arrow.mk (hdef.presentedVal_eq hθ hA hB)
  rw [hS.presentedVal_eq hθ hA hA hB, hS'.presentedVal_eq hθ hA hA' hB,
    hT.presentedVal_eq hθ hA hB hB, hT'.presentedVal_eq hθ hA' hB' hB,
    (hgm.comp (by fun_prop)).presentedVal_vertical hθ hA hA'
      (h.map_ptObj_pointList hA (hpt false) (hAB false)) hA (hM.trans (congrArg _ hP)),
    (hgm.comp (by fun_prop)).presentedVal_vertical hθ hB' hB
      (h.map_ptObj_pointList hB (hpt true) (hAB true)).symm hB (hN.trans (congrArg _ hQ)),
    (isCentredEvaluation_presentedVal hθ).vertical hA hP,
    (isCentredEvaluation_presentedVal hθ).vertical hB hQ] at hval
  refine ⟨D', ?_, by simpa using hval.symm⟩
  rw [hD']
  have hgz : ∀ p ∈ D.support,
      (moveRow fun z => g ((level true + (level false + z) / 2) / 2)) =ᶠ[𝓝 p] moveRow f := by
    intro p hp
    obtain ⟨h1, h2⟩ := (D.mem_openSquare_and_mem_Icc_of_mem_support hp).2
    filter_upwards [(isOpen_Ioo.preimage continuous_snd.snd).mem_nhds
      (⟨by linarith, by linarith⟩ : p.2.2 ∈ Ioo (-1 / 2 : ℝ) (5 / 4))] with q hq
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show g ((1 + (0 + q.2.2) / 2) / 2) q.2.1 = f q.2.2 q.2.1
    rw [hgf _ (by linarith [hq.1]) (by linarith [hq.2])]
    congr 1
    ring
  exact Figure.map_congr (fun z hz => hgz _ (D.fst_mem_support_of_mem_figure hz)) fun w hw q =>
    (hgz _ (D.apply_mem_support_of_mem_figure hw q)).eq_of_nhds

/-- **The moved diagram.**  At every height an increasing map of the interval, which rests near the
floor and near the ceiling, moves the second coordinate: the moved ribbon diagram has the same
value. -/
theorem exists_moved (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred)
    (hB' : B'.IsCentred) (D : Diagram A B) (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Ioo 0 1))
    (hf' : ∀ z, ∀ y ∈ Ioo (0 : ℝ) 1, f z y ∈ Ioo (0 : ℝ) 1 ∧ 0 < deriv (f z) y)
    {ε : ℝ} (hε : 0 < ε) (h0 : ∀ z ≤ ε, f z = f 0) (h1 : ∀ z, 1 - ε ≤ z → f z = f 1)
    (hAA : A'.pts = (fun a => ((a.1.1, f 0 a.1.2), a.2)) '' A.pts)
    (hBB : B'.pts = (fun a => ((a.1.1, f 1 a.1.2), a.2)) '' B.pts) :
    ∃ D' : Diagram A' B', D'.figure = D.figure.map (moveRow f) ∧
      Arrow.mk (D'.presentedVal hθ hA' hB') = Arrow.mk (D.presentedVal hθ hA hB) := by
  obtain ⟨χ, hχ, -, hχ1, L, hL, hLI, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (D.isCompact_support.image continuous_snd.fst) isOpen_Ioo
    (image_subset_iff.2 fun p hp => (D.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2)
  -- the family near the diagram
  set U : Set ℝ := interior {y | χ y = 1} ∩ Ioo 0 1
  have hU : IsOpen U := isOpen_interior.inter isOpen_Ioo
  have hD : ∀ p ∈ D.support, p.2.1 ∈ U := fun p hp =>
    ⟨mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hχ1 _ (mem_image_of_mem _ hp)),
      (D.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2⟩
  set F : ℝ → ℝ → ℝ := fun z y => χ y * f z y
  have hF : ∀ z, ∀ y ∈ U, F z y = f z y := fun z y hy =>
    (congrArg (· * f z y) (interior_subset (s := {y | χ y = 1}) hy.1)).trans (one_mul _)
  have hmono : ∀ z, StrictMonoOn (f z) (Ioo 0 1) := fun z =>
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (fun y hy => (differentiableAt_of_deriv_ne_zero
      (hf' z y hy).2.ne').continuousAt.continuousWithinAt)
      fun y hy => (hf' z y (interior_subset hy)).2
  have hm : IsRowMove U F :=
    { contDiff := by
        rw [contDiff_iff_contDiffAt]
        rintro ⟨z, y⟩
        by_cases hy : y ∈ L
        · exact (hχ.contDiffAt.comp _ contDiffAt_snd).mul (hf.contDiffAt
            ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hLI hy⟩))
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [(hL.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hy] with q hq
          exact mul_eq_zero_of_left (hχ0 _ hq) _
      mem_Ioo := fun z y hy => hF z y hy ▸ (hf' z y hy.2).1
      strictMonoOn := fun z =>
        ((hmono z).mono inter_subset_right).congr fun y hy => (hF z y hy).symm
      deriv_pos := fun z y hy => by
        rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (hF z)).deriv_eq]
        exact (hf' z y hy.2).2 }
  have hAB : ∀ top, (if top then B' else A').pts =
      (fun a => ((a.1.1, F (level top) a.1.2), a.2)) '' (if top then B else A).pts := by
    have : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
        ((a.1.1, f (level top) a.1.2), a.2) = ((a.1.1, F (level top) a.1.2), a.2) := by
      intro top a ha
      rw [hF _ _ (hD _ (end_mem_support D top ha))]
    rintro (_ | _)
    exacts [hAA.trans (image_congr (this false)), hBB.trans (image_congr (this true))]
  have hlevel : ∀ top, ∀ᶠ z in 𝓝 (level top), F z = F (level top) := by
    rintro (_ | _)
    · filter_upwards [Iio_mem_nhds hε] with z hz
      exact congrArg (fun φ y => χ y * φ y) (h0 z hz.le)
    · filter_upwards [Ioi_mem_nhds (sub_lt_self 1 hε)] with z hz
      exact congrArg (fun φ y => χ y * φ y) (h1 z hz.le)
  obtain ⟨D', hD', hv⟩ := hm.exists_moved hθ hU inter_subset_right hA hB hA' hB' D hD hlevel hAB
  have hFf : ∀ p ∈ D.support, moveRow F =ᶠ[𝓝 p] moveRow f := fun p hp => by
    filter_upwards [(hU.preimage continuous_snd.fst).mem_nhds (hD p hp)] with q hq
    exact Prod.ext rfl (Prod.ext (hF _ _ hq) rfl)
  exact ⟨D', hD'.trans (Figure.map_congr (fun z hz => hFf _ (D.fst_mem_support_of_mem_figure hz))
    fun w hw q => (hFf _ (D.apply_mem_support_of_mem_figure hw q)).eq_of_nhds), hv⟩

end Value

end FurtherNotions.KirbySum

end
