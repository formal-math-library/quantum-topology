/-
The grid diagrams of the mirror image and of the reverse of a link.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.HalfTurn
import Canon.Lemmas.Grid.Transpose
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# Grid diagrams of mirror images and of reverses

Reversing the order of the columns of a grid diagram reflects its picture in a vertical line: the
vertical segments stay above the horizontal ones, so the new diagram presents the mirror image.
Exchanging the two kinds of decorations makes every segment run the other way, so the new diagram
presents the reverse.  Together with the half turn about the diagonal this shows that the
transpose of a diagram presents the reverse as well.

## Main results

* `GridConcordance.reflectCols`, `GridConcordance.swapMarks`: the two operations on diagrams;
* `GridConcordance.presentsAt_reflectCols`, `GridConcordance.presents_reflectCols`: mirror image;
* `GridConcordance.presentsAt_swapMarks`, `GridConcordance.presents_swapMarks`,
  `GridConcordance.presents_transpose`: reverse.
-/

open scoped Manifold ContDiff
open Real

namespace GridConcordance

open Grid (Diagram)

variable {n l : ℕ}

/-- The grid diagram with the columns in the opposite order. -/
def reflectCols (G : Diagram n) : Diagram n where
  O := G.O * Fin.revPerm
  X := G.X * Fin.revPerm
  O_ne_X i := G.O_ne_X (Fin.rev i)

/-- The grid diagram with the two kinds of decorations exchanged. -/
def swapMarks (G : Diagram n) : Diagram n where
  O := G.X
  X := G.O
  O_ne_X i h := G.O_ne_X i h.symm

/-- The link of the reflected diagram passes through the reflected columns. -/
theorem reflectCols_next (G : Diagram n) :
    (reflectCols G).next = Fin.revPerm * G.next * Fin.revPerm := by
  ext i
  simp [reflectCols, Diagram.next, Equiv.Perm.inv_def]

/-- The link of the diagram with exchanged decorations passes through the columns backwards. -/
theorem swapMarks_next (G : Diagram n) : (swapMarks G).next = G.next⁻¹ := by
  change G.O⁻¹ * G.X = (G.X⁻¹ * G.O)⁻¹
  group

/-- The `q`-th column after a reflected column is the reflection of the `q`-th column after it. -/
theorem reflectCols_next_zpow_apply (G : Diagram n) (q : ℤ) (i : Fin n) :
    ((reflectCols G).next ^ q) (Fin.rev i) = Fin.rev ((G.next ^ q) i) := by
  have h : (Fin.revPerm : Equiv.Perm (Fin n)) * G.next * Fin.revPerm =
      Fin.revPerm * G.next * Fin.revPerm⁻¹ := rfl
  rw [reflectCols_next, h, conj_zpow]
  simp [Equiv.Perm.inv_def]

/-- Two columns of the reflected diagram lie on one component exactly when their reflections do
in the diagram. -/
theorem reflectCols_comp_eq_iff (G : Diagram n) {i j : Fin n} :
    (reflectCols G).comp i = (reflectCols G).comp j ↔ G.comp (Fin.rev i) = G.comp (Fin.rev j) := by
  have h : (Fin.revPerm : Equiv.Perm (Fin n)) * G.next * Fin.revPerm =
      Fin.revPerm * G.next * Fin.revPerm⁻¹ := rfl
  rw [Diagram.comp_eq_comp_iff, Diagram.comp_eq_comp_iff, reflectCols_next, h,
    Equiv.Perm.sameCycle_conj]
  simp [Equiv.Perm.inv_def]

/-- Exchanging the decorations keeps the components. -/
theorem swapMarks_comp_eq_iff (G : Diagram n) {i j : Fin n} :
    (swapMarks G).comp i = (swapMarks G).comp j ↔ G.comp i = G.comp j := by
  rw [Diagram.comp_eq_comp_iff, Diagram.comp_eq_comp_iff, swapMarks_next,
    Equiv.Perm.sameCycle_inv]

/-- The components of the reflected diagram have as many columns as those of the diagram. -/
theorem minimalPeriod_reflectCols_next (G : Diagram n) (i : Fin n) :
    Function.minimalPeriod (reflectCols G).next (Fin.rev i) =
      Function.minimalPeriod G.next i := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  have h := reflectCols_next_zpow_apply G (k : ℤ) i
  rw [zpow_natCast, zpow_natCast] at h
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, h,
    Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, Fin.rev_inj]

/-- The components of the diagram with exchanged decorations have as many columns as those of
the diagram. -/
theorem minimalPeriod_swapMarks_next (G : Diagram n) (i : Fin n) :
    Function.minimalPeriod (swapMarks G).next i = Function.minimalPeriod G.next i := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  rw [swapMarks_next, Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
    Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, inv_pow,
    Equiv.Perm.inv_eq_iff_eq]
  exact eq_comm

/-- **The reflection of a grid curve.**  The reflection `(x, y, z) ↦ (n - x, y, z)` carries a
curve that draws a component of `G` to one that draws a component of the reflected diagram. -/
theorem isGridCurve_reflectCols {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : G.IsGridCurve i c) :
    (reflectCols G).IsGridCurve (Fin.rev i) fun s => !₂[(n : ℝ) - c s 0, c s 1, c s 2] := by
  intro q
  rw [minimalPeriod_reflectCols_next, reflectCols_next_zpow_apply,
    reflectCols_next_zpow_apply]
  obtain ⟨h1, h2, h3, h4⟩ := hc q
  have hrev : ∀ j : Fin n, ((Fin.rev j : ℕ) : ℝ) = (n : ℝ) - (j : ℕ) - 1 := fun j => by
    rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt j.isLt)]
    push_cast
    ring
  have hO : ∀ j, (reflectCols G).O (Fin.rev j) = G.O j := fun j => by simp [reflectCols]
  have hX : ∀ j, (reflectCols G).X (Fin.rev j) = G.X j := fun j => by simp [reflectCols]
  have hd : ∀ s : ℝ,
      deriv (fun t => (!₂[(n : ℝ) - c t 0, c t 1, c t 2] : EuclideanSpace ℝ (Fin 3)) 0) s =
        -deriv (fun t => c t 0) s := fun s => deriv_const_sub _
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · change (n : ℝ) - c s 0 = _
    rw [h1 s hs, hrev]
    ring
  · rw [hO, hX]
    exact h2 s hs
  · rw [hO]
    exact h3 s hs
  · obtain ⟨h5, h6⟩ := h4 s hs
    rw [hd, hrev, hrev]
    refine ⟨?_, h6⟩
    linarith

/-- **The reverse of a grid curve.**  A curve that draws a component of `G`, run backwards from
its first arrival at an `O`, draws the same component of the diagram with exchanged
decorations. -/
theorem isGridCurve_swapMarks {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : G.IsGridCurve i c) :
    (swapMarks G).IsGridCurve i fun s => c (π / Function.minimalPeriod G.next i - s) := by
  intro q
  rw [minimalPeriod_swapMarks_next]
  set δ : ℝ := π / Function.minimalPeriod G.next i with hδ
  have hz : ∀ m : ℤ, ((swapMarks G).next ^ m) i = (G.next ^ (-m)) i := fun m => by
    rw [swapMarks_next, inv_zpow']
  obtain ⟨h1, h2, -, -⟩ := hc (-q)
  obtain ⟨-, -, h3, h4⟩ := hc (-q - 1)
  have hsucc : (G.next ^ (-q - 1 + 1)) i = G.next ((G.next ^ (-q - 1)) i) := by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hq : -q - 1 + 1 = -q := by ring
  have hq' : -(q + 1) = -q - 1 := by ring
  have hd : ∀ (k : Fin 3) (s : ℝ),
      deriv (fun t => c (δ - t) k) s = -deriv (fun t => c t k) (δ - s) := fun k s =>
    deriv_comp_const_sub (f := fun t => c t k) δ s
  rw [hq] at hsucc
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [hz]
    refine h1 _ ?_
    push_cast
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · obtain ⟨h5, h6⟩ := h2 (δ - s) (by
      push_cast
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    rw [hz, hd]
    refine ⟨?_, h6⟩
    simp only [swapMarks]
    linarith
  · have h5 := h3 (δ - s) (by
      push_cast
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    rw [hz]
    change c (δ - s) 1 = ((G.X _ : ℕ) : ℝ) + 1 / 2
    rw [hsucc, Diagram.X_next]
    exact h5
  · obtain ⟨h5, h6⟩ := h4 (δ - s) (by
      push_cast
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    rw [hz, hz, hd, hq']
    rw [hq] at h5
    refine ⟨?_, h6⟩
    linarith

/-- A link in grid position for `G` has its mirror image isotopic to a link in grid position for
the reflected diagram. -/
theorem exists_isGridLink_reflectCols {G : Diagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} {start : Fin l → Fin n}
    (h : G.IsGridLink L start) :
    ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (reflectCols G).IsGridLink L' (fun k => Fin.rev (start k)) ∧ L.mirror.IsotopicB L' := by
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (n : ℝ) with hv
  set L₁ := (L.mirror.rotZ π).mapEquiv (Knot.rotX π) with hL₁
  refine ⟨L₁.translate v, ⟨⟨fun a b hab => h.1.1 ?_, fun C => ?_⟩, fun k => ?_⟩,
    ((L.mirror.isotopic_rotZ π).trans ((L.mirror.rotZ π).isotopic_mapEquiv_rotX π)).trans
      (L₁.translate_isotopic v).symm⟩
  · simpa using (reflectCols_comp_eq_iff G).1 hab
  · obtain ⟨j, rfl⟩ := (reflectCols G).comp_surjective C
    obtain ⟨k, hk⟩ := h.1.2 (G.comp (Fin.rev j))
    exact ⟨k, (reflectCols_comp_eq_iff G).2 (by simpa using hk)⟩
  · have hcurve : (fun s => L₁.translate v k s) = fun s =>
        !₂[(n : ℝ) - L k s 0, L k s 1, L k s 2] := by
      funext s
      rw [Knot.Link.translate_apply, hL₁, Knot.Link.mapEquiv_apply, Knot.Link.rotZ_apply]
      have hm : L.mirror k s = !₂[L k s 0, L k s 1, -L k s 2] := Knot.mirrorMap_apply _
      ext a
      fin_cases a <;> simp [hm, hv, Knot.rotX_apply, Knot.rotZ_apply]; ring
    change (reflectCols G).IsGridCurve (Fin.rev (start k)) (fun s => L₁.translate v k s)
    rw [hcurve]
    exact isGridCurve_reflectCols (h.2 k)

/-- A link in grid position for `G` has its reverse isotopic to a link in grid position for the
diagram with exchanged decorations. -/
theorem exists_isGridLink_swapMarks {G : Diagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} {start : Fin l → Fin n}
    (h : G.IsGridLink L start) :
    ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (swapMarks G).IsGridLink L' start ∧ L.reverse.IsotopicB L' := by
  set δ : Fin l → ℝ := fun k => π / Function.minimalPeriod G.next (start k) with hδ
  have hφ : ∀ k, ContDiff ℝ ∞ fun t : ℝ => t - δ k := fun k => contDiff_id.sub contDiff_const
  have hpos : ∀ k (t : ℝ), 0 < deriv (fun t : ℝ => t - δ k) t := fun k t => by
    rw [deriv_sub_const, deriv_id'']
    exact one_pos
  have hper : ∀ k (t : ℝ), t + 2 * π - δ k = t - δ k + 2 * π := fun k t => by ring
  refine ⟨L.reverse.reparam (fun k t => t - δ k) hφ hpos hper,
    ⟨⟨fun a b hab => h.1.1 ((swapMarks_comp_eq_iff G).1 hab), fun C => ?_⟩, fun k => ?_⟩,
    L.reverse.isotopic_reparam (fun k t => t - δ k) hφ hpos hper⟩
  · obtain ⟨j, rfl⟩ := (swapMarks G).comp_surjective C
    obtain ⟨k, hk⟩ := h.1.2 (G.comp j)
    exact ⟨k, (swapMarks_comp_eq_iff G).2 hk⟩
  · have hcurve : (fun s => (L.reverse.reparam (fun k t => t - δ k) hφ hpos hper) k s) =
        fun s => L k (δ k - s) := by
      funext s
      rw [Knot.Link.reparam_apply, Knot.Link.reverse_apply, neg_sub]
    change (swapMarks G).IsGridCurve (start k)
      (fun s => (L.reverse.reparam (fun k t => t - δ k) hφ hpos hper) k s)
    rw [hcurve]
    exact isGridCurve_swapMarks (h.2 k)

/-- **The reflected diagram presents the mirror image**, with the marked columns reflected. -/
theorem presentsAt_reflectCols {G : Diagram n} {marked : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt marked K) :
    (reflectCols G).PresentsAt (fun k => Fin.rev (marked k)) K.sphereMirror := by
  obtain ⟨L, hL, hK⟩ := h
  obtain ⟨L', hL', hiso⟩ := exists_isGridLink_reflectCols hL
  refine ⟨L', hL', hiso.symm.toSphere.trans ?_⟩
  rw [LinkPoly.MortonCromwell.toSphere_mirror]
  exact LinkPoly.MortonCromwell.isotopic_sphereMirror hK

/-- **The diagram with exchanged decorations presents the reverse**, with the same marked
columns. -/
theorem presentsAt_swapMarks {G : Diagram n} {marked : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt marked K) : (swapMarks G).PresentsAt marked K.reverse := by
  obtain ⟨L, hL, hK⟩ := h
  obtain ⟨L', hL', hiso⟩ := exists_isGridLink_swapMarks hL
  exact ⟨L', hL', hiso.symm.toSphere.trans hK.reverse⟩

/-- **The reflected diagram presents the mirror image.** -/
theorem presents_reflectCols {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) : (reflectCols G).Presents K.sphereMirror := by
  obtain ⟨m, hm⟩ := Diagram.presents_iff_exists_presentsAt.1 h
  exact (presentsAt_reflectCols hm).presents

/-- **The diagram with exchanged decorations presents the reverse.** -/
theorem presents_swapMarks {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) : (swapMarks G).Presents K.reverse := by
  obtain ⟨m, hm⟩ := Diagram.presents_iff_exists_presentsAt.1 h
  exact (presentsAt_swapMarks hm).presents

/-- The transpose is the half turn with the decorations exchanged. -/
theorem swapMarks_halfTurn (G : Diagram n) : swapMarks G.halfTurn = G.transpose := rfl

/-- **The transpose presents the reverse.** -/
theorem presents_transpose {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.Presents K) : G.transpose.Presents K.reverse := by
  obtain ⟨m, hm⟩ := Diagram.presents_iff_exists_presentsAt.1 h
  rw [← swapMarks_halfTurn]
  exact presents_swapMarks hm.halfTurn.presents

end GridConcordance
