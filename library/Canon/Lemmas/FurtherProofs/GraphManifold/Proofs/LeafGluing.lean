/-
Gluing a pair of pants times the circle with two solid tori to a tree of pieces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerLaws
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.CurveBases
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.FillingLines
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.LeafLines

/-!
# The gluing laws of leaves

A leaf is a pair of pants times the circle with two solid tori.  If it is glued to a tree of pieces,
the manifolds are no L-spaces exactly when the closures of the sets of slopes along which the two
sides have to be filled to get no L-space meet.  If the other side looks like a solid torus, its
rational longitude has to be such a slope of the leaf.

## Main definitions

* `Code.IsThin`: trees of pieces that look like solid tori.

## Main results

* `noLSpace_leaf_iff`, `noLSpace_leaf_iff_of_isThin`: the two laws.
-/

open Set
open scoped OnePoint MatrixGroups

noncomputable section

namespace FurtherProofs.GraphManifold

open Words BorderedFloer.CurvePairing

variable {s : Code} {g g' : SL(2, ℤ)} {W : SignedCurves} {A : Gluing}

/-- Rooted trees that look like solid tori: all curves are straight lines in one direction, up to
curves round the puncture. -/
def Code.IsThin (s : Code) : Prop :=
  (∃ x, fillingSlopes ClosedCode.NoLSpace s = {x}) ∧ ∃ g W, s.HasCurves g W ∧
    ∀ i, Words.IsTurning (line (W.word i)) ∨ ∃ v, Words.IsStraight v (line (W.word i))

/-- The slopes seen from the other side of a gluing. -/
theorem Code.HasCurves.mixedSlopes_reflect (h : s.HasCurves g W)
    (hA : A.1 * g'.1 = g.1 * !![0, 1; 1, 0]) {G : Gluing} (hG : G.1 = g'.1 * !![-1, 0; 0, 1]) :
    mixedSlopes ray (reflect '' W.lines) =
      (fun x => G.toGL • A.toGL • x) '' fillingSlopes ClosedCode.NoLSpace s := by
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : Gluing, G₀.1 = g.1 * !![-1, 0; 0, 1] := ⟨⟨_, by simp [g.2]⟩, rfl⟩
  have e : Words.mirror.toGL * G₀.toGL = G.toGL * A.toGL := Gluing.toGL_mul (by
    rw [hG₀, hG, ← mul_assoc, hA, mul_assoc, mul_assoc]
    congr 1
    simp [Words.mirror])
  rw [Words.mixedSlopes_reflect, h.mixedSlopes_eq hG₀, image_image]
  simp only [smul_smul, e]

/-- The closure of a set of slopes after a change of the basis. -/
theorem closure_image_smul (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) (F : Set (OnePoint ℝ)) :
    closure ((fun x => g • x) '' F) = (fun x => g • x) '' closure F := by
  refine Subset.antisymm (fun y hy => ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩)
    (image_closure_subset_closure_image (continuous_smul_slope g))
  refine map_mem_closure (continuous_smul_slope g⁻¹) hy ?_
  rintro _ ⟨x, hx, rfl⟩
  rwa [inv_smul_smul]

/-- The curves of a tree that is glued to a pair of pants times the circle with two solid tori, in
bases that fit together. -/
theorem exists_hasCurves_leaf_gluing {B C : Gluing} (s : Code) (A : Gluing)
    (ht : (Code.node B .solid C .solid).IsReduced) :
    ∃ (g g' : SL(2, ℤ)) (W W' : SignedCurves) (G : Gluing), s.HasCurves g W ∧
      (Code.node B .solid C .solid).HasCurves g' W' ∧
      ((⟨s, A, .node B .solid C .solid⟩ : ClosedCode).NoLSpace ↔
        ¬ ∃ ε, IsOneWay ε (reflect '' W.lines) W'.lines) ∧
      ((∀ a ∈ W'.lines, ∀ n, a n ≠ 1) ∨ ∀ a ∈ W'.lines, ∀ n, a n ≠ 3) ∧
      mixedSlopes ray (reflect '' W.lines) =
        (fun x => (G.toGL * A.toGL) • x) '' fillingSlopes ClosedCode.NoLSpace s ∧
      mixedSlopes ray W'.lines =
        (fun x => G.toGL • x) '' fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid) := by
  obtain ⟨g', W', h', -, hgood⟩ := exists_hasCurves_leaf ht
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), A.1 * g'.1 = g.1 * !![0, 1; 1, 0] :=
    ⟨⟨A.1 * g'.1 * !![0, 1; 1, 0], by simp [A.2]⟩, by
      rw [mul_assoc _ !![0, 1; 1, 0]]
      simp [Matrix.one_fin_two.symm]⟩
  obtain ⟨W, h⟩ := s.exists_hasCurves g
  obtain ⟨G, hG⟩ : ∃ G : Gluing, G.1 = g'.1 * !![-1, 0; 0, 1] := ⟨⟨_, by simp⟩, rfl⟩
  obtain ⟨u, -, hu⟩ := W'.exists_isLine
  refine ⟨g, g', W, W', G, h, h', h.noLSpace_iff_isOneWay h' hg fun a ha => ?_, hgood,
    by simpa only [smul_smul] using h.mixedSlopes_reflect hg hG, h'.mixedSlopes_eq hG⟩
  obtain ⟨k, hk⟩ := hu a ha
  refine ⟨_, ?_, hk⟩
  rcases hgood with hgood | hgood
  · exact (isGeometry.isGood hk (hgood a ha)).1
  · refine neg_ne_zero.1 (isGeometry.isGood hk.backwards fun n h => hgood a ha (-n) ?_).1
    have key : ∀ d : ZMod 4, d + 2 = 1 → d = 3 := by decide
    exact key _ h

/-- A tree whose lines are straight lines of one direction, up to lines round the puncture. -/
theorem Code.HasCurves.isThin (h : s.HasCurves g W) {S : Set (ℤ → ZMod 4)}
    {G : Matrix.GeneralLinearGroup (Fin 2) ℝ}
    (hS : mixedSlopes ray S = (fun x => G • x) '' fillingSlopes ClosedCode.NoLSpace s)
    {w : Fin 2 → ℤ} (hw : IsBundle Words.IsStraight Words.IsTurning w S)
    (hW : ∀ a ∈ W.lines, Words.IsTurning a ∨ ∃ v, Words.IsStraight v a) : s.IsThin := by
  refine ⟨?_, g, W, h, W.isTurning_or_iff.1 hW⟩
  rw [isGeometry.mixedSlopes_of_isBundle hw] at hS
  obtain ⟨x, hx, hxw⟩ := hS ▸ mem_singleton (slope w)
  refine ⟨x, eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => smul_left_cancel G ?_⟩⟩
  have h1 : G • y ∈ ({slope w} : Set (OnePoint ℝ)) := hS ▸ mem_image_of_mem _ hy
  exact h1.trans hxw.symm

/-- **The gluing theorem** for a pair of pants times the circle with two solid tori. -/
theorem noLSpace_leaf_iff {B C : Gluing} (hs : ¬ s.IsThin)
    (ht : (Code.node B .solid C .solid).IsReduced) (ht' : ¬ (Code.node B .solid C .solid).IsThin) :
    (⟨s, A, .node B .solid C .solid⟩ : ClosedCode).NoLSpace ↔
      ∃ x ∈ closure (fillingSlopes ClosedCode.NoLSpace s),
        A.toGL • x ∈ closure (fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid)) := by
  obtain ⟨g, g', W, W', G, h, h', h1, hgood, hS, hT⟩ := exists_hasCurves_leaf_gluing s A ht
  obtain ⟨u, hu, hu'⟩ := W.exists_isLine
  obtain ⟨v, hv, hv'⟩ := W'.exists_isLine
  rw [h1, exists_isOneWay_iff_disjoint (W.finite_lines.image _) W'.finite_lines
    (u := ![-u 1, -u 0]) (by simpa using hu.symm.neg_neg) hv ?_ hv' hgood
    (fun w hw => hs (h.isThin hS hw fun a ha => hw.isTurning_or ha))
    (fun w hw => ht' (h'.isThin hT hw fun a ha => or_iff_not_imp_left.2 fun ha' =>
      ⟨w, hw.2 a ha ha'⟩)), hS, hT, closure_image_smul, closure_image_smul, not_disjoint_iff]
  · constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, hxy⟩
      refine ⟨x, hx, ?_⟩
      rwa [← smul_left_cancel G.toGL (hxy.trans (mul_smul _ _ _))]
    · rintro ⟨x, hx, hx'⟩
      exact ⟨_, mem_image_of_mem _ hx, _, hx', (mul_smul _ _ _).symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := hu' a ha
    exact ⟨k, by simpa using hk.reflect⟩

/-- **Thin trees behave like solid tori.** -/
theorem noLSpace_leaf_iff_of_isThin {B C : Gluing} (hs : s.IsThin)
    (ht : (Code.node B .solid C .solid).IsReduced) :
    (⟨s, A, .node B .solid C .solid⟩ : ClosedCode).NoLSpace ↔
      A.toGL • s.longitude ∈ fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid) := by
  obtain ⟨g, g', W, W', G, h, h', h1, hgood, hS, hT⟩ := exists_hasCurves_leaf_gluing s A ht
  obtain ⟨⟨x, hx⟩, g₀, W₀, h₀, hW₀⟩ := hs
  obtain ⟨u, hu, hu'⟩ := W.exists_isLine
  rw [hx, image_singleton] at hS
  obtain ⟨w, hw⟩ := exists_isBundle (S := reflect '' W.lines) (u := ![-u 1, -u 0])
    (by simpa using hu.symm.neg_neg) (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨k, hk⟩ := hu' a ha
      exact ⟨k, by simpa using hk.reflect⟩) (by
      rintro _ ⟨a, ha, rfl⟩
      exact (W.isTurning_or_iff.2 (h₀.isTurning_or h hW₀) a ha).imp (·.reflect)
        fun ⟨v, hv⟩ => ⟨_, hv.reflect⟩) hS.subset
  have hl : s.longitude = x := mem_singleton_iff.1 (hx ▸ s.longitude_mem_fillingSlopes)
  have hslope : slope w = G.toGL • A.toGL • s.longitude := by
    have h2 := (isGeometry.mixedSlopes_of_isBundle hw).symm.trans hS
    rw [singleton_eq_singleton_iff.1 h2, hl, mul_smul]
  rw [h1, isGeometry.exists_isOneWay_iff_of_isBundle hw, not_not, hT, hslope]
  exact ⟨fun ⟨y, hy, hyx⟩ => smul_left_cancel _ hyx ▸ hy, fun h => ⟨_, h, rfl⟩⟩

end FurtherProofs.GraphManifold
