/-
An invariant of a region as a function of passages drawn in a box of a chart.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation
import Canon.Lemmas.LatticeConjectures.Skein.Sliding.Balanced

/-!
# Invariants on passages in a box

In a chart, let a box meet a closed set `A` at most in the line `u ↦ (u, 1 / 2, 1 / 2)`, and let
the data outside it avoid `A`. An invariant on the complement of `A` gives a function of the
expressions in the box. It is layer-linear: each of the four blocks of a passage lies in an
axis-parallel sub-box that misses the line.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.isLayerLinear_boxGraph`: the function is
  layer-linear.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open RibbonSkein
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A box of positive size has positive Jacobian. -/
theorem det3_boxMap_pos (c a : ℝ) {d b : ℝ} (hd : 0 < d) (hb : 0 < b) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (boxMap c d a b) x (1, 0, 0)) (fderiv ℝ (boxMap c d a b) x (0, 1, 0))
      (fderiv ℝ (boxMap c d a b) x (0, 0, 1)) := by
  simp only [fderiv_boxMap, boxLin_apply, det3]
  simpa using mul_pos hd hb

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A box map is smooth. -/
theorem contDiff_boxMap (c d a b : ℝ) : ContDiff ℝ ∞ (boxMap c d a b) := by
  unfold boxMap
  fun_prop

/-- A box of positive size is injective. -/
theorem boxMap_injective (c a : ℝ) {d b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    Function.Injective (boxMap c d a b) := fun x y h => by
  simp only [boxMap, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (mul_left_cancel₀ hd.ne' (by linarith [h.2.1]))
    (mul_left_cancel₀ hb.ne' (by linarith [h.2.2])))

/-- The second and third coordinates of a point of an image of the cube in a box. -/
theorem mem_image_boxMap {c d a b : ℝ} (hd : 0 < d) (hb : 0 < b) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ boxMap c d a b '' Icc 0 1) :
    x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Icc c (c + d) ∧ x.2.2 ∈ Icc a (a + b) := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨h1, h2, h3⟩ := mem_Icc_space_iff.1 hq
  refine ⟨h1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [boxMap] <;>
    nlinarith [h2.1, h2.2, h3.1, h3.2]

/-- The points of an expression drawn in a box. -/
theorem bounds_of_mem_map_boxMap {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) {c d a b : ℝ} (hd : 0 < d) (hb : 0 < b)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (f.figure.map (boxMap c d a b)).1) :
    z.1.1 ∈ Icc (0 : ℝ) 1 ∧ z.1.2.1 ∈ Icc c (c + d) ∧ z.1.2.2 ∈ Icc a (a + b) := by
  obtain ⟨q, hq, rfl⟩ := hz
  exact mem_image_boxMap hd hb ⟨q.1, (figure_mem_cube f).1 q hq, rfl⟩

/-- The squares of an expression drawn in a box. -/
theorem bounds_of_mem_map_boxMap_snd {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) {c d a b : ℝ} (hd : 0 < d) (hb : 0 < b)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (f.figure.map (boxMap c d a b)).2)
    (q : unitSquare) :
    (w.1 q).1 ∈ Icc (0 : ℝ) 1 ∧ (w.1 q).2.1 ∈ Ioo c (c + d) ∧ (w.1 q).2.2 ∈ Ioo a (a + b) := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, h3, h3'⟩ := (figure_mem_cube f).2 w₀ hw₀ q
  refine ⟨⟨h1.le, h1'.le⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Function.comp_apply, boxMap] <;>
    nlinarith

variable {L L' L'' R R' R'' P Q : FreeMonoidalCategory (C × Bool)}

/-- A point of two lanes lies in one of the outer quarters. -/
theorem mem_map_lanes_iff (l : RibbonDiagramB C L L') (r : RibbonDiagramB C R R') (n : ℝ)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ ((lanes l r).figure.map (layer n)).1 ↔
      z ∈ (l.figure.map (boxMap 0 (1 / 4) (n / 8) (1 / 8))).1 ∨
        z ∈ (r.figure.map (boxMap (3 / 4) (1 / 4) (n / 8) (1 / 8))).1 := by
  rw [figure_lanes, Figure.map_sup, map_boxMap_boxMap, map_boxMap_boxMap]
  norm_num

/-- The points of a column drawn in the box of a lane. -/
theorem figure_column (c : RibbonDiagramB C L L') (c' : RibbonDiagramB C L' L'') (p d : ℝ) :
    (column c c').figure.map (boxMap p d (1 / 4) (1 / 2)) =
      c.figure.map (boxMap p d (1 / 4) (1 / 8)) ⊔
        (RibbonDiagramB.id L').figure.map (boxMap p d (3 / 8) (1 / 8)) ⊔
      ((RibbonDiagramB.id L').figure.map (boxMap p d (1 / 2) (1 / 8)) ⊔
        c'.figure.map (boxMap p d (5 / 8) (1 / 8))) := by
  simp only [column, figure_comp', Figure.map_sup, map_boxMap_boxMap]
  norm_num

variable (bot : RibbonDiagramB C P (gapRow L R)) (l : RibbonDiagramB C L L')
  (r : RibbonDiagramB C R R') (l' : RibbonDiagramB C L' L'') (r' : RibbonDiagramB C R' R'')
  (top : RibbonDiagramB C (gapRow L'' R'') Q)

/-- A passage has no point on the line `y = 1 / 2` at the height `1 / 2`. -/
theorem fst_ne_middle_of_mem_passage {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (passage bot l r l' r' top).figure.1) : z.1.2 ≠ (1 / 2, 1 / 2) := by
  intro h
  obtain ⟨hy, ht⟩ : z.1.2.1 = 1 / 2 ∧ z.1.2.2 = 1 / 2 := by simp [h]
  rw [figure_passage] at hz
  simp only [Prod.fst_sup, sup_eq_union, mem_union, mem_map_lanes_iff] at hz
  rcases hz with ((hz | hz) | (hz | hz) | (hz | hz)) | ((hz | hz) | (hz | hz)) | (hz | hz)
  all_goals
    have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
    linarith [hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2]

/-- The squares of a passage miss the line `y = 1 / 2` at the height `1 / 2`. -/
theorem square_ne_middle_of_mem_passage {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (passage bot l r l' r' top).figure.2) (q : unitSquare) :
    (w.1 q).2 ≠ (1 / 2, 1 / 2) := by
  intro h
  obtain ⟨hy, ht⟩ : (w.1 q).2.1 = 1 / 2 ∧ (w.1 q).2.2 = 1 / 2 := by simp [h]
  rw [figure_passage] at hw
  simp only [Prod.snd_sup, sup_eq_union, mem_union] at hw
  rcases hw with ((hw | hw) | (hw | hw)) | ((hw | hw) | (hw | hw))
  all_goals
    have hb := bounds_of_mem_map_boxMap_snd _ (by norm_num) (by norm_num) hw q
    linarith [hb.2.2.1, hb.2.2.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
  {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Shape C} {hψ : IsSpaceChart o ψ N}
  {hσ : IsBoxes fun _ : Unit => τ} {hσN : ∀ _ : Unit, range τ ⊆ N}
  {hS : IsOuter (fun _ : Unit => τ) (fun _ => RibbonDiagramB.boundary P)
    (fun _ => RibbonDiagramB.boundary Q) S} {hN : shapePoints S ⊆ N} {W A : Set M}

/-- The graph of an expression that misses the line avoids `A`. -/
theorem support_boxGraph_subset_compl (hSU : ψ '' shapePoints S ⊆ W \ A)
    (hW : (ψ ∘ τ) '' Icc 0 1 ⊆ W)
    (hA : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (τ y) ∈ A → y.2 = (1 / 2, 1 / 2))
    (D : RibbonDiagramB C P Q) (h₁ : ∀ z ∈ D.figure.1, z.1.2 ≠ (1 / 2, 1 / 2))
    (h₂ : ∀ w ∈ D.figure.2, ∀ q, (w.1 q).2 ≠ (1 / 2, 1 / 2)) :
    (boxGraph hψ hσ hσN hS hN fun _ => D).support ⊆ W \ A := by
  obtain ⟨S', -, hS', -⟩ := exists_boxShape hσ hσN hS hN fun _ : Unit => D
  rw [support_of_figure_eq (S := S') (by rw [figure_boxGraph, hS']), shapePoints_eq_figure, hS',
    iSup_unique]
  rw [shapePoints_eq_figure] at hSU
  have hbox : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, p.2 ≠ (1 / 2, 1 / 2) → ψ (τ p) ∈ W \ A :=
    fun p hp hne => ⟨hW ⟨p, hp, rfl⟩, fun h => hne (hA p hp h)⟩
  rintro _ ⟨x, hx | hx, rfl⟩
  · obtain ⟨z, hz | ⟨z₀, hz₀, rfl⟩, rfl⟩ := hx
    · exact hSU ⟨z.1, Or.inl ⟨z, hz, rfl⟩, rfl⟩
    · exact hbox _ ((figure_mem_cube D).1 z₀ hz₀) (h₁ z₀ hz₀)
  · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
    rcases hw with hw | ⟨w₀, hw₀, rfl⟩
    · exact hSU ⟨x, Or.inr (mem_iUnion₂.2 ⟨w, hw, hx⟩), rfl⟩
    · obtain ⟨q, rfl⟩ := hx
      exact hbox _
        (interior_subset (openCube_subset_interior_cube ((figure_mem_cube D).2 w₀ hw₀ q)))
        (h₂ w₀ hw₀ q)

variable [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {Z : Type*} [AddCommGroup Z]
  [Module k Z] {f : InManifold C o → Z}

/-- **Relations in a sub-box.** Expressions of the box that differ only in a sub-box off the
line, where they are drawn by expressions with a vanishing combination of values, give a
vanishing combination of values of an invariant. -/
theorem IsRegionInvariant.sum_smul_boxGraph_block (hf : IsRegionInvariant k θ (W \ A) f)
    (hθ : TensorCat.IsRibbon θ) (hSU : ψ '' shapePoints S ⊆ W \ A)
    (hW : (ψ ∘ τ) '' Icc 0 1 ⊆ W)
    (hA : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (τ y) ∈ A → y.2 = (1 / 2, 1 / 2))
    {n : ℕ} {co : Fin n → k} {X Y : FreeMonoidalCategory (C × Bool)}
    {D : Fin n → RibbonDiagramB C P Q} {B : Fin n → RibbonDiagramB C X Y} {G : Figure C}
    {c d a b : ℝ} (hd : 0 < d) (hb : 0 < b) (hc : 0 ≤ c ∧ c + d ≤ 1) (ha : 0 ≤ a ∧ a + b ≤ 1)
    (hoff : c + d < 1 / 2 ∨ 1 / 2 < c ∨ a + b < 1 / 2 ∨ 1 / 2 < a)
    (hfig : ∀ m, (D m).figure = G ⊔ (B m).figure.map (boxMap c d a b))
    (hD₁ : ∀ m, ∀ z ∈ (D m).figure.1, z.1.2 ≠ (1 / 2, 1 / 2))
    (hD₂ : ∀ m, ∀ w ∈ (D m).figure.2, ∀ q, (w.1 q).2 ≠ (1 / 2, 1 / 2))
    (hpt : ∀ m, ∀ z ∈ G.1, z.1.2.1 ∈ Icc c (c + d) → z.1.2.2 ∈ Icc a (a + b) →
      z ∈ ((B m).figure.map (boxMap c d a b)).1)
    (hsq : ∀ w ∈ G.2, ∀ q, (w.1 q).2.1 ∉ Icc c (c + d) ∨ (w.1 q).2.2 ∉ Icc a (a + b))
    (h : ∑ m, co m • RibbonDiagramB.eval θ (B m) = 0) :
    ∑ m, co m • f (boxGraph hψ hσ hσN hS hN fun _ => D m) = 0 := by
  rcases n with _ | n
  · simp
  have hG₁ : ∀ z ∈ G.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun z hz =>
    (figure_mem_cube (D 0)).1 z ((hfig 0).symm ▸ Or.inl hz)
  have hG₂ : ∀ w ∈ G.2, ∀ q, w.1 q ∈ openCube := fun w hw q =>
    (figure_mem_cube (D 0)).2 w ((hfig 0).symm ▸ Or.inl hw) q
  have hcube : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, boxMap c d a b q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    fun q hq => by
      obtain ⟨h1, h2, h3⟩ := mem_image_boxMap hd hb ⟨q, hq, rfl⟩
      exact mem_Icc_space_iff.2 ⟨h1, ⟨hc.1.trans h2.1, h2.2.trans hc.2⟩,
        ⟨ha.1.trans h3.1, h3.2.trans ha.2⟩⟩
  have hblock : (ψ ∘ (τ ∘ boxMap c d a b)) '' Icc 0 1 ⊆ W \ A := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨hW ⟨_, hcube q hq, rfl⟩, fun hmem => ?_⟩
    obtain ⟨-, h2, h3⟩ := mem_image_boxMap (c := c) (a := a) hd hb
      (x := boxMap c d a b q) ⟨q, hq, rfl⟩
    obtain ⟨hy, ht⟩ := Prod.mk.inj (hA _ (hcube q hq) hmem)
    rcases hoff with h' | h' | h' | h' <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hdet : ∀ x, 0 < det3 (fderiv ℝ (τ ∘ boxMap c d a b) x (1, 0, 0))
      (fderiv ℝ (τ ∘ boxMap c d a b) x (0, 1, 0))
      (fderiv ℝ (τ ∘ boxMap c d a b) x (0, 0, 1)) := fun x => by
    rw [fderiv_comp x (hσ.differentiable () _) (differentiable_boxMap c d a b x),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, det3_map]
    exact mul_pos (hσ.det_pos () _) (det3_boxMap_pos c a hd hb x)
  refine hf.map_relation (n + 1) co _ (ψ ∘ (τ ∘ boxMap c d a b)) X Y B
    (isRelationInstance_of_figure_eq hθ hψ ((hσ.contDiff ()).comp (contDiff_boxMap c d a b)) hdet
      ((hσ.injOn ()).comp (boxMap_injective c a hd hb).injOn hcube)
      ((range_comp_subset_range _ _).trans (hσN ())) (G := shapeFigure S ⊔ G.map τ)
      ?_ ?_ ?_ ?_ h fun m => ?_)
    (fun m => support_boxGraph_subset_compl hSU hW hA _ (hD₁ m) (hD₂ m)) hblock
  · rintro z (hz | ⟨z₀, -, rfl⟩)
    · exact hN (fst_mem_shapePoints hz)
    · exact hσN () (mem_range_self _)
  · rintro w (⟨κ, rfl⟩ | ⟨w₀, -, rfl⟩)
    · rintro _ ⟨q, rfl⟩
      exact hN (plaque_mem_shapePoints κ q.2)
    · rintro _ ⟨q, rfl⟩
      exact hσN () (mem_range_self _)
  · intro m z hz hzb
    obtain ⟨x, hx, hxz⟩ := hzb
    rw [← Figure.map_map (differentiable_boxMap c d a b) (hσ.differentiable ())]
    obtain ⟨Λ, hΛ⟩ := (D m).isDrawn
    have hz' : z ∈ (((D m).figure).map τ).1 := by
      rcases hz with hz | ⟨z₀, hz₀, rfl⟩
      · have := hS.mem_map_of_mem_box hσ (fun _ => Λ) (j := ()) hz ⟨_, hcube x hx, hxz⟩
        rwa [hΛ] at this
      · exact ⟨z₀, (hfig m).symm ▸ Or.inl hz₀, rfl⟩
    rw [hfig, Figure.map_sup] at hz'
    rcases hz' with ⟨z₀, hz₀, rfl⟩ | hz'
    · have he : boxMap c d a b x = z₀.1 :=
        hσ.injOn () (hcube x hx) (hG₁ z₀ hz₀) hxz
      obtain ⟨-, h2, h3⟩ := mem_image_boxMap hd hb ⟨x, hx, he⟩
      exact ⟨z₀, hpt m z₀ hz₀ h2 h3, rfl⟩
    · exact hz'
  · rintro w (⟨κ, rfl⟩ | ⟨w₀, hw₀, rfl⟩) <;> refine disjoint_left.2 ?_
    · rintro _ ⟨q, rfl⟩ ⟨x, hx, hxq⟩
      exact hS.plaque_box () κ q q.2 ⟨_, hcube x hx, hxq⟩
    · rintro _ ⟨q, rfl⟩ ⟨x, hx, hxq⟩
      have he : boxMap c d a b x = w₀.1 q := hσ.injOn () (hcube x hx)
        (interior_subset (openCube_subset_interior_cube (hG₂ w₀ hw₀ q))) hxq
      obtain ⟨-, h2, h3⟩ := mem_image_boxMap hd hb ⟨x, hx, he⟩
      rcases hsq w₀ hw₀ q with h' | h'
      · exact h' h2
      · exact h' h3
  · rw [figure_boxGraph, iSup_unique, hfig m, Figure.map_sup,
      Figure.map_map (differentiable_boxMap c d a b) (hσ.differentiable ()), sup_assoc]

/-- An invariant is linear in the second and third layers of passages in a box. -/
theorem IsRegionInvariant.sum_smul_boxGraph_low
    {hS' : IsOuter (fun _ : Unit => τ) (fun _ => RibbonDiagramB.boundary P)
      (fun _ => RibbonDiagramB.boundary P) S}
    (hf : IsRegionInvariant k θ (W \ A) f) (hθ : TensorCat.IsRibbon θ)
    (hSU : ψ '' shapePoints S ⊆ W \ A) (hW : (ψ ∘ τ) '' Icc 0 1 ⊆ W)
    (hA : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (τ y) ∈ A → y.2 = (1 / 2, 1 / 2))
    {n : ℕ} (co : Fin n → k) (L R : Fin n → FreeMonoidalCategory (C × Bool))
    (bot : ∀ m, RibbonDiagramB C P (gapRow (L m) (R m))) (l : ∀ m, RibbonDiagramB C (L m) L')
    (r : ∀ m, RibbonDiagramB C (R m) R') (l' : RibbonDiagramB C L' L'')
    (r' : RibbonDiagramB C R' R'') (top : RibbonDiagramB C (gapRow L'' R'') P)
    (h : ∑ m, co m • RibbonDiagramB.eval θ ((bot m).comp (lanes (l m) (r m))) = 0) :
    ∑ m, co m • f (boxGraph hψ hσ hσN hS' hN fun _ => passage (bot m) (l m) (r m) l' r' top) =
      0 := by
  refine hf.sum_smul_boxGraph_block hθ hSU hW hA (c := 0) (d := 1) (a := 1 / 8) (b := 1 / 4)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun m => figure_passage_low _ _ _ _ _ _)
    (fun m z hz => fst_ne_middle_of_mem_passage _ _ _ _ _ _ hz)
    (fun m w hw => square_ne_middle_of_mem_passage _ _ _ _ _ _ hw) (fun m z hz _ ht => ?_)
    (fun w hw q => Or.inr fun ht => ?_) h
  · simp only [Prod.fst_sup, sup_eq_union, mem_union] at hz
    rw [figure_comp', Figure.map_sup, map_boxMap_boxMap, map_boxMap_boxMap]
    norm_num
    rcases hz with ((hz | hz) | hz | hz) | hz | hz
    · have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
      have he : z.1.2.2 = 1 / 8 := le_antisymm (by linarith [hb.2.2.2]) ht.1
      refine Or.inl ?_
      have := (mem_map_boxMap_next (RibbonDiagramB.id P) (bot m) (by norm_num)
        (by rw [he]; norm_num)).1 hz
      norm_num at this
      exact this
    · have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
      have he : z.1.2.2 = 3 / 8 := le_antisymm (by linarith [ht.2]) (by linarith [hb.2.2.1])
      refine Or.inr ((mem_map_boxMap_next (lanes (l m) (r m))
        (lanes (RibbonDiagramB.id L') (RibbonDiagramB.id R')) (c := 0) (d := 1)
        (a := 1 / 4) (b := 1 / 8) (by norm_num) (by rw [he]; norm_num)).2 ?_)
      norm_num [layer] at hz ⊢
      exact hz
    all_goals
      have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
      linarith [hb.2.2.1, ht.2]
  · simp only [Prod.snd_sup, sup_eq_union, mem_union] at hw
    rcases hw with ((hw | hw) | hw | hw) | hw | hw
    all_goals
      have hb := bounds_of_mem_map_boxMap_snd _ (by norm_num) (by norm_num) hw q
      linarith [hb.2.2.1, hb.2.2.2, ht.1, ht.2]

/-- An invariant is linear in the sixth and seventh layers of passages in a box. -/
theorem IsRegionInvariant.sum_smul_boxGraph_high
    {hS' : IsOuter (fun _ : Unit => τ) (fun _ => RibbonDiagramB.boundary P)
      (fun _ => RibbonDiagramB.boundary P) S}
    (hf : IsRegionInvariant k θ (W \ A) f) (hθ : TensorCat.IsRibbon θ)
    (hSU : ψ '' shapePoints S ⊆ W \ A) (hW : (ψ ∘ τ) '' Icc 0 1 ⊆ W)
    (hA : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (τ y) ∈ A → y.2 = (1 / 2, 1 / 2))
    {n : ℕ} (co : Fin n → k) (L'' R'' : Fin n → FreeMonoidalCategory (C × Bool))
    (bot : RibbonDiagramB C P (gapRow L R)) (l : RibbonDiagramB C L L')
    (r : RibbonDiagramB C R R') (l' : ∀ m, RibbonDiagramB C L' (L'' m))
    (r' : ∀ m, RibbonDiagramB C R' (R'' m))
    (top : ∀ m, RibbonDiagramB C (gapRow (L'' m) (R'' m)) P)
    (h : ∑ m, co m • RibbonDiagramB.eval θ ((lanes (l' m) (r' m)).comp (top m)) = 0) :
    ∑ m, co m • f (boxGraph hψ hσ hσN hS' hN fun _ => passage bot l r (l' m) (r' m) (top m)) =
      0 := by
  refine hf.sum_smul_boxGraph_block hθ hSU hW hA (c := 0) (d := 1) (a := 5 / 8) (b := 1 / 4)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun m => figure_passage_high _ _ _ _ _ _)
    (fun m z hz => fst_ne_middle_of_mem_passage _ _ _ _ _ _ hz)
    (fun m w hw => square_ne_middle_of_mem_passage _ _ _ _ _ _ hw) (fun m z hz _ ht => ?_)
    (fun w hw q => Or.inr fun ht => ?_) h
  · simp only [Prod.fst_sup, sup_eq_union, mem_union] at hz
    rw [figure_comp', Figure.map_sup, map_boxMap_boxMap, map_boxMap_boxMap]
    norm_num
    rcases hz with ((hz | hz) | hz | hz) | hz | hz
    iterate 4
      have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
      linarith [hb.2.2.2, ht.1]
    · have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
      have he : z.1.2.2 = 5 / 8 := le_antisymm (by linarith [hb.2.2.2]) ht.1
      refine Or.inl ?_
      have := (mem_map_boxMap_next _ (lanes (l' m) (r' m)) (by norm_num)
        (by rw [he]; norm_num)).1 hz
      norm_num at this
      exact this
    · have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
      have he : z.1.2.2 = 7 / 8 := le_antisymm (by linarith [ht.2]) (by linarith [hb.2.2.1])
      refine Or.inr ((mem_map_boxMap_next (top m) (RibbonDiagramB.id P) (c := 0) (d := 1)
        (a := 3 / 4) (b := 1 / 8) (by norm_num) (by rw [he]; norm_num)).2 ?_)
      norm_num [layer] at hz ⊢
      exact hz
  · simp only [Prod.snd_sup, sup_eq_union, mem_union] at hw
    rcases hw with ((hw | hw) | hw | hw) | hw | hw
    all_goals
      have hb := bounds_of_mem_map_boxMap_snd _ (by norm_num) (by norm_num) hw q
      linarith [hb.2.2.1, hb.2.2.2, ht.1, ht.2]

/-- **An invariant is layer-linear on passages in a box.** -/
theorem IsRegionInvariant.isLayerLinear_boxGraph
    {hS' : IsOuter (fun _ : Unit => τ) (fun _ => RibbonDiagramB.boundary P)
      (fun _ => RibbonDiagramB.boundary P) S}
    (hf : IsRegionInvariant k θ (W \ A) f) (hθ : TensorCat.IsRibbon θ)
    (hSU : ψ '' shapePoints S ⊆ W \ A) (hW : (ψ ∘ τ) '' Icc 0 1 ⊆ W)
    (hA : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (τ y) ∈ A → y.2 = (1 / 2, 1 / 2)) :
    IsLayerLinear k θ P fun D => f (boxGraph hψ hσ hσN hS' hN fun _ => D) where
  low {n} co L R {L' L'' R' R''} bot l r l' r' top h :=
    hf.sum_smul_boxGraph_low hθ hSU hW hA co L R bot l r l' r' top h
  high {n} co L'' R'' {L L' R R'} bot l r l' r' top h :=
    hf.sum_smul_boxGraph_high hθ hSU hW hA co L'' R'' bot l r l' r' top h
  left {n} co L' {L L'' R R' R''} bot l r l' r' top h := by
    refine hf.sum_smul_boxGraph_block hθ hSU hW hA (c := 0) (d := 1 / 4) (a := 1 / 4) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun m => figure_passage_left _ _ _ _ _ _)
      (fun m z hz => fst_ne_middle_of_mem_passage _ _ _ _ _ _ hz)
      (fun m w hw => square_ne_middle_of_mem_passage _ _ _ _ _ _ hw) (fun m z hz hy ht => ?_)
      (fun w hw q => ?_) h
    · simp only [Prod.fst_sup, sup_eq_union, mem_union] at hz
      rw [figure_column]
      simp only [Prod.fst_sup, sup_eq_union, mem_union]
      rcases hz with ((hz | hz) | hz | hz) | hz
      iterate 1
        have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
        linarith [hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2, hy.1, hy.2, ht.1, ht.2]
      · have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
        have he : z.1.2.2 = 1 / 4 := le_antisymm (by linarith [hb.2.2.2]) ht.1
        have := (mem_map_boxMap_next bot (lanes (l m) r) (by norm_num)
          (by rw [he]; norm_num)).1 hz
        rw [show (1 : ℝ) / 8 + 1 / 8 = 2 / 8 by norm_num] at this
        rcases (mem_map_lanes_iff (l m) r 2).1 this with h' | h'
        · norm_num at h'
          exact Or.inl (Or.inl h')
        · linarith [(bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) h').2.1.1, hy.2]
      · have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
        have he : z.1.2.2 = 3 / 4 := le_antisymm (by linarith [ht.2]) (by linarith [hb.2.2.1])
        have := (mem_map_boxMap_next (lanes (l' m) r') top (c := 0) (d := 1) (a := 5 / 8)
          (b := 1 / 8) (by norm_num) (by rw [he]; norm_num)).2
            (by norm_num [layer] at hz ⊢; exact hz)
        rcases (mem_map_lanes_iff (l' m) r' 5).1 this with h' | h'
        · exact Or.inr (Or.inr h')
        · linarith [(bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) h').2.1.1, hy.2]
      all_goals
        have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
        linarith [hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2, hy.1, hy.2, ht.1, ht.2]
    · simp only [Prod.snd_sup, sup_eq_union, mem_union] at hw
      rcases hw with ((hw | hw) | hw | hw) | hw
      iterate 4
        refine Or.inr fun ht => ?_
        have hb := bounds_of_mem_map_boxMap_snd _ (by norm_num) (by norm_num) hw q
        linarith [hb.2.2.1, hb.2.2.2, ht.1, ht.2]
      refine Or.inl fun hy => ?_
      have hb := bounds_of_mem_map_boxMap_snd _ (by norm_num) (by norm_num) hw q
      linarith [hb.2.1.1, hy.2]
  right {n} co R' {L L' L'' R R''} bot l r l' r' top h := by
    refine hf.sum_smul_boxGraph_block hθ hSU hW hA (c := 3 / 4) (d := 1 / 4) (a := 1 / 4)
      (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun m => figure_passage_right _ _ _ _ _ _)
      (fun m z hz => fst_ne_middle_of_mem_passage _ _ _ _ _ _ hz)
      (fun m w hw => square_ne_middle_of_mem_passage _ _ _ _ _ _ hw) (fun m z hz hy ht => ?_)
      (fun w hw q => ?_) h
    · simp only [Prod.fst_sup, sup_eq_union, mem_union] at hz
      rw [figure_column]
      simp only [Prod.fst_sup, sup_eq_union, mem_union]
      rcases hz with ((hz | hz) | hz | hz) | hz
      iterate 1
        have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
        linarith [hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2, hy.1, hy.2, ht.1, ht.2]
      · have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
        have he : z.1.2.2 = 1 / 4 := le_antisymm (by linarith [hb.2.2.2]) ht.1
        have := (mem_map_boxMap_next bot (lanes l (r m)) (by norm_num)
          (by rw [he]; norm_num)).1 hz
        rw [show (1 : ℝ) / 8 + 1 / 8 = 2 / 8 by norm_num] at this
        rcases (mem_map_lanes_iff l (r m) 2).1 this with h' | h'
        · linarith [(bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) h').2.1.2, hy.1]
        · norm_num at h'
          exact Or.inl (Or.inl h')
      · have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
        have he : z.1.2.2 = 3 / 4 := le_antisymm (by linarith [ht.2]) (by linarith [hb.2.2.1])
        have := (mem_map_boxMap_next (lanes l' (r' m)) top (c := 0) (d := 1) (a := 5 / 8)
          (b := 1 / 8) (by norm_num) (by rw [he]; norm_num)).2
            (by norm_num [layer] at hz ⊢; exact hz)
        rcases (mem_map_lanes_iff l' (r' m) 5).1 this with h' | h'
        · linarith [(bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) h').2.1.2, hy.1]
        · exact Or.inr (Or.inr h')
      all_goals
        have hb := bounds_of_mem_map_boxMap _ (by norm_num) (by norm_num) hz
        linarith [hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2, hy.1, hy.2, ht.1, ht.2]
    · simp only [Prod.snd_sup, sup_eq_union, mem_union] at hw
      rcases hw with ((hw | hw) | hw | hw) | hw
      iterate 4
        refine Or.inr fun ht => ?_
        have hb := bounds_of_mem_map_boxMap_snd _ (by norm_num) (by norm_num) hw q
        linarith [hb.2.2.1, hb.2.2.2, ht.1, ht.2]
      refine Or.inl fun hy => ?_
      have hb := bounds_of_mem_map_boxMap_snd _ (by norm_num) (by norm_num) hw q
      linarith [hb.2.1.2, hy.1]

end LatticeConjectures.Skein
