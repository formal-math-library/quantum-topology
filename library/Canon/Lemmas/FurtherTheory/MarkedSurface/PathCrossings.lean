/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.BandGraph.LoopPathExists
import Canon.Lemmas.MarkedSurface.SnakeGraph.ArcValueUnique
import Canon.Lemmas.FurtherTheory.MarkedSurface.MatchingQuotient

/-!
# Curves between marked points across an ideal triangulation

The triangles through which a curve between marked points passes lift to a chain of triangles of
the universal cover of the complement of the marked points, from one cusp to another, and every
pair of cusps is joined by such a chain. Without punctures each pair of cusps has a value in the
field of a seed, and it is the quotient of the matching sum of every chain that starts and ends at
the corners opposite to the first and the last crossed side, as a shortest chain does.

## Main results

* `FurtherTheory.exists_isLiftedChain`: any two cusps are joined by a chain.
* `FurtherTheory.IsLiftedPath.exists_lift`: the lift of a curve along a path of triangles.
* `FurtherTheory.IsLiftedPath.exists_passesThrough`: a curve along a path of triangles between two
  given corners.
* `FurtherTheory.IsLiftedPath.opposite_of_minimal`: the ends of a shortest chain.
* `FurtherTheory.exists_cuspValue`: the values of the pairs of cusps.
-/

open Set Filter Topology Surface Surface.TriangleDisc FareySet FareySet.IdealTriangulation
  MarkedSurface
open scoped Manifold unitInterval

namespace FurtherTheory

section Chains

variable {S : Type*} [TopologicalSpace S] {G C E ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {U : FareySet.IdealTriangulation G p cusp ι} {m : ℕ}
  {T₀ : Surface.IdealTriangulation S (Fin m) ι} {π : C × C × C → Fin m × Fin 3}

/-- The two ends of a lifted edge are consecutive corners of a lifted triangle. -/
theorem exists_isCorner_of_label {v a : C} (h : (U.label s(v, a)).isSome) :
    ∃ y, IsCorner U.label v a y ∨ IsCorner U.label a v y := by
  have hva : v ≠ a := fun e => by
    simp [U.label_eq_none_of_isDiag _ (Sym2.mk_isDiag_iff.2 e)] at h
  have key : ∀ {x y}, (U.label s(x, y)).isSome → ∀ {c}, sbtw x c y →
      ∃ z, IsCorner U.label y x z := fun {x y} h {c} hc => by
    obtain ⟨z, hz, h1, h2⟩ :=
      exists_face_of_label U.not_crosses U.finite_crosses U.exists_crosses h hc
    exact ⟨z, hz.cyclic_right, by rwa [Sym2.eq_swap], h1, h2⟩
  obtain ⟨c, hcv, hca⟩ : ∃ c, c ≠ v ∧ c ≠ a := by
    obtain ⟨x, y, z, hxy, hyz, hxz⟩ := U.exists_three
    by_contra! H
    have h := fun c => or_iff_not_imp_left.2 (H c)
    rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> rcases h z with rfl | rfl <;>
      simp_all
  rcases sbtw_or_sbtw hva hcv.symm hca.symm with hc | hc
  · obtain ⟨y, hy⟩ := key (by rwa [Sym2.eq_swap]) hc.cyclic_left
    exact ⟨y, Or.inl hy⟩
  · obtain ⟨y, hy⟩ := key h hc
    exact ⟨y, Or.inr hy⟩

/-- Every cusp is a corner of a lifted triangle. -/
theorem exists_isLiftedFace_corner (hπ : IsCornerMap G U.label T₀.side π) (v : C) :
    ∃ f X k, U.IsLiftedFace π f X ∧ X k = v := by
  obtain ⟨a, hva⟩ : ∃ a, v ≠ a := by
    obtain ⟨a, b, -, hab, -⟩ := U.exists_three
    by_cases h : v = a
    · exact ⟨b, h ▸ hab⟩
    · exact ⟨a, h⟩
  suffices h : ∃ x y, IsCorner U.label v x y by
    obtain ⟨x, y, h⟩ := h
    obtain ⟨c, hc, h0, -⟩ := exists_isLiftedFace_of_isCorner hπ h
      (f := (π (v, x, y)).1) (k := (π (v, x, y)).2) rfl
    exact ⟨_, c, _, hc, h0⟩
  by_cases h : (U.label s(v, a)).isSome
  · obtain ⟨y, h | h⟩ := exists_isCorner_of_label h
    exacts [⟨a, y, h⟩, ⟨y, a, IsCorner.rotate h⟩]
  · obtain ⟨x, y, hx, hy, hxy, hvx, hvy⟩ := exists_first_crossed_of_label U.not_crosses
      U.finite_crosses U.exists_crosses hva (Option.not_isSome_iff_eq_none.1 h)
    exact ⟨x, y, hx.trans_right hy.cyclic_right, hvx, hxy, by rwa [Sym2.eq_swap]⟩

variable (U T₀ π) in
/-- A chain of lifted triangles, each reached from the one before through a common side and none
left by the side through which it was entered. -/
structure IsLiftedChain (n : ℕ) (fc : ℕ → Fin m) (cl : ℕ → Fin 3 → C) (ex en : ℕ → Fin 3) :
    Prop where
  isLiftedFace : ∀ i ≤ n, U.IsLiftedFace π (fc i) (cl i)
  ne : ∀ i < n, (fc i, ex i) ≠ (fc (i + 1), en i)
  side_eq : ∀ i < n, T₀.side (fc i) (ex i) = T₀.side (fc (i + 1)) (en i)
  entry_eq : ∀ i < n, cl (i + 1) (en i) = cl i (ex i + 1)
  entry_succ_eq : ∀ i < n, cl (i + 1) (en i + 1) = cl i (ex i)
  turn : ∀ i, i + 1 < n → en i ≠ ex (i + 1)

/-- **A chain between two cusps.** -/
theorem exists_isLiftedChain (hπ : IsCornerMap G U.label T₀.side π) (v w : C) :
    ∃ n fc cl ex en i j, IsLiftedChain U T₀ π n fc cl ex en ∧ cl 0 i = v ∧ cl n j = w := by
  obtain ⟨f, X, i, hX, hi⟩ := exists_isLiftedFace_corner hπ v
  obtain ⟨f', B, j, hB, hj⟩ := exists_isLiftedFace_corner hπ w
  obtain ⟨fc, cl, ex, en, hcl0, -, hf, hend, hstep⟩ := exists_chain hπ hB _ hX rfl
  refine ⟨_, fc, cl, ex, en, i, j,
    ⟨hf, fun i hi => (hstep i hi).1, fun i hi => (hstep i hi).2.1, fun i hi => (hstep i hi).2.2.1,
      fun i hi => (hstep i hi).2.2.2.1, fun i hi e => ?_⟩, by rw [hcl0, hi],
    by rw [((hf _ le_rfl).eq_of_forall_tripleOnArc hB hend).2, hj]⟩
  obtain ⟨-, -, e0, e1, hk, -⟩ := hstep i (by omega)
  obtain ⟨-, -, -, -, hk', -⟩ := hstep (i + 1) hi
  rw [← e, e0, e1] at hk'
  exact not_tripleOnArc_both (hB 0).1.1 ⟨hk, hk'⟩

namespace IsLiftedChain

variable {n : ℕ} {fc : ℕ → Fin m} {cl : ℕ → Fin 3 → C} {ex en : ℕ → Fin 3}
  (h : IsLiftedChain U T₀ π n fc cl ex en)

include h

/-- **The first cusp lies beyond every crossed side** if it is opposite to the first one. -/
theorem sbtw_of_opposite {j : ℕ} (hj : j < n) :
    sbtw (cl j (ex j + 1)) (cl 0 (ex 0 + 2)) (cl j (ex j)) := by
  induction j with
  | zero => exact (h.isLiftedFace 0 (Nat.zero_le _) (ex 0)).1.1.cyclic_left
  | succ j ih =>
    have hv := ih (by omega)
    rw [← h.entry_eq j (by omega), ← h.entry_succ_eq j (by omega)] at hv
    have hcor := (h.isLiftedFace (j + 1) hj.le (en j)).1.1
    rcases (show ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2 by decide) _ _ (h.turn j hj) with
      e | e <;> rw [e]
    · rw [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl]
      exact hcor.cyclic_right.trans_left hv
    · rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
      exact hv.trans_right hcor

/-- **The ends of a chain are joined by no lifted edge** if they are opposite to the first and the
last crossed side. -/
theorem label_eq_none (hn : n ≠ 0) :
    cl 0 (ex 0 + 2) ≠ cl n (en (n - 1) + 2) ∧
      U.label s(cl 0 (ex 0 + 2), cl n (en (n - 1) + 2)) = none := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hv := h.sbtw_of_opposite (j := j) (by omega)
  rw [← h.entry_eq j (by omega), ← h.entry_succ_eq j (by omega)] at hv
  have hcor := h.isLiftedFace (j + 1) le_rfl (en j)
  refine ⟨fun e => hv.not_sbtw (by rw [e]; exact hcor.1.1.cyclic_left), ?_⟩
  by_contra hsome
  exact U.not_crosses _ _ hcor.1.2.1 (Option.ne_none_iff_isSome.1 hsome)
    ⟨_, _, _, _, rfl, rfl, hv, hcor.1.1.cyclic_left⟩

end IsLiftedChain

end Chains

section Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}
  {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
  {π : C × C × C → Fin R.faceCount × Fin 3}

/-- Where a curve along a path of triangles is at a marked point, it is at a corner. -/
theorem exists_eq_one_of_mem [T2Space S] {c : CrossingPath R.triangulation.side d} {g : ℝ → S}
    {t : Fin (d + 2) → ℝ} {h : Fin (d + 1) → ℝ → Fin 3 → ℝ} (hc : c.PassesThrough g t h)
    {j : Fin (d + 1)} {s : ℝ} (hs : s ∈ Icc (t j.castSucc) (t j.succ)) (hM : g s ∈ M) :
    ∃ i, h j s i = 1 := by
  obtain ⟨hg, ht, ht0, htl, hh, hin, -⟩ := hc
  have hlt : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
  have hsub : Icc (t j.castSucc) (t j.succ) ⊆ Icc 0 1 :=
    Icc_subset_Icc (ht0 ▸ ht.monotone (Fin.zero_le _)) (htl ▸ ht.monotone (Fin.le_last _))
  by_contra! hne
  have hK : _root_.IsClosed (stdSimplex ℝ (Fin 3)) := isClosed_stdSimplex _ _
  have hmem : h j s ∈ stdSimplex ℝ (Fin 3) := by
    rw [← closure_Ioo hlt.ne] at hs
    refine closure_minimal ?_ hK (((hh j).mono (by rw [closure_Ioo hlt.ne])).image_closure
      ⟨s, hs, rfl⟩)
    rintro _ ⟨s', hs', rfl⟩
    exact (hin j s' hs').1.1
  have hD : ∀ r ∈ insert s (Ioo (t j.castSucc) (t j.succ)), h j r ∈ idealTriangle := by
    rintro r (rfl | hr)
    exacts [⟨hmem, hne⟩, (hin j r hr).1]
  have hDI : insert s (Ioo (t j.castSucc) (t j.succ)) ⊆ Icc (t j.castSucc) (t j.succ) :=
    insert_subset hs Ioo_subset_Icc_self
  have hcont : ContinuousOn (fun r => CrossingPath.facePoint (h j r))
      (insert s (Ioo (t j.castSucc) (t j.succ))) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 (((hh j).mono hDI).congr fun r hr => by
      simp [CrossingPath.facePoint, hD r hr])
  have heq : EqOn (fun r => (R.triangulation.faceMap (c.face j)
      (CrossingPath.facePoint (h j r))).1) g (insert s (Ioo (t j.castSucc) (t j.succ))) := by
    refine EqOn.of_subset_closure (fun r hr => ?_) ((continuous_subtype_val.comp
      (R.triangulation.continuous_faceMap _)).comp_continuousOn hcont)
      (hg.mono (hDI.trans hsub)) (subset_insert _ _) (hDI.trans (closure_Ioo hlt.ne).ge)
    obtain ⟨hx, -, e⟩ := hin j r hr
    rw [← e, show CrossingPath.facePoint (h j r) = ⟨h j r, hx⟩ by
      simp [CrossingPath.facePoint, hx]]
  exact (R.triangulation.faceMap _ _).2 (heq (mem_insert s _) ▸ hM)

variable (L π) in
/-- The lifted triangles `cl` lie over the triangles of the path `c`, in their order. -/
structure IsLiftedPath (c : CrossingPath R.triangulation.side d) (cl : ℕ → Fin 3 → C) : Prop where
  isLiftedFace : ∀ i (hi : i < d + 1), L.IsLiftedFace π (c.face ⟨i, hi⟩) (cl i)
  entry_eq : ∀ i (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1)
  entry_succ_eq : ∀ i (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩)

/-- **The lift of a curve along a path of triangles** runs through the lifts `LF` of the triangles
with the corners `cl`. -/
theorem IsLiftedPath.exists_lift [T2Space S] {c : CrossingPath R.triangulation.side d}
    {cl : ℕ → Fin 3 → C} (hcl : IsLiftedPath L π c cl) {LF : Fin (d + 1) → idealTriangle → E}
    (hLF : ∀ j, Continuous (LF j))
    (hLFp : ∀ j z, p (LF j z) = R.triangulation.faceMap (c.face j) z)
    (hLFt : ∀ j i, Tendsto (LF j) (comap (fun w : idealTriangle => (w : Fin 3 → ℝ) i) (𝓝 1))
      (cusp (cl j i)))
    {g : ℝ → S} {t : Fin (d + 2) → ℝ} {h : Fin (d + 1) → ℝ → Fin 3 → ℝ}
    (hc : c.PassesThrough g t h) :
    ∃ K : ℝ → E, ContinuousOn K (Ioo 0 1) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, (p (K s)).1 = g s) ∧
      ∀ j, ∀ s ∈ Icc (t j.castSucc) (t j.succ) ∩ Ioo 0 1,
        h j s ∈ idealTriangle ∧ K s = LF j (CrossingPath.facePoint (h j s)) := by
  obtain ⟨hg, ht, ht0, htl, hh, hin, hside⟩ := hc
  -- the pieces in the closed triangle
  have hmem : ∀ j, ∀ s ∈ Icc (t j.castSucc) (t j.succ),
      (∀ i, 0 ≤ h j s i) ∧ h j s 0 + h j s 1 + h j s 2 = 1 := by
    intro j s hs
    have hlt : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
    have hK : _root_.IsClosed {x : Fin 3 → ℝ | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = 1} := by
      simp only [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    rw [← closure_Ioo hlt.ne] at hs
    refine closure_minimal ?_ hK (((hh j).mono (by rw [closure_Ioo hlt.ne])).image_closure
      ⟨s, hs, rfl⟩)
    rintro _ ⟨s', hs', rfl⟩
    obtain ⟨hx, -, -⟩ := hin j s' hs'
    exact ⟨hx.1.1, by rw [← Fin.sum_univ_three]; exact hx.1.2⟩
  have hfp : ∀ j, ∀ s ∈ Icc (t j.castSucc) (t j.succ) ∩ Ioo 0 1, h j s ∈ idealTriangle := by
    rintro j s ⟨hs, hs0, hs1⟩
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · induction j using Fin.cases with
      | zero => exact absurd hs0 (by rw [Fin.castSucc_zero, ht0]; exact lt_irrefl 0)
      | succ j =>
        obtain ⟨u0, u1, hu⟩ := (hside j).2.eq_sideAt (hmem _ _ hs).2
        rw [hu]
        exact sideAt_mem _ u0 u1
    rcases eq_or_lt_of_le hs.2 with rfl | h2
    · induction j using Fin.lastCases with
      | last => exact absurd hs1 (by rw [Fin.succ_last, htl]; exact lt_irrefl 1)
      | cast j =>
        obtain ⟨u0, u1, hu⟩ := (hside j).1.eq_sideAt (hmem _ _ hs).2
        rw [hu]
        exact sideAt_mem _ u0 u1
    exact (hin j s ⟨h1, h2⟩).1
  have hcont : ∀ j, ContinuousOn (fun s => CrossingPath.facePoint (h j s))
      (Icc (t j.castSucc) (t j.succ) ∩ Ioo 0 1) :=
    fun j => Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (((hh j).mono inter_subset_left).congr fun s hs => by
        simp [CrossingPath.facePoint, hfp j s hs])
  have hover : ∀ j, ∀ s ∈ Icc (t j.castSucc) (t j.succ) ∩ Ioo 0 1,
      (p (LF j (CrossingPath.facePoint (h j s)))).1 = g s := by
    intro j
    have hlt : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
    have hcp : Continuous fun z => (p (LF j z)).1 :=
      continuous_subtype_val.comp
        (L.isQuotientCoveringMap.isCoveringMap.continuous.comp (hLF j))
    have hsub : Ioo (t j.castSucc) (t j.succ) ⊆ Icc (t j.castSucc) (t j.succ) ∩ Ioo 0 1 :=
      fun s hs => ⟨Ioo_subset_Icc_self hs,
        (ht0.ge.trans (ht.monotone (Fin.zero_le _))).trans_lt hs.1,
        hs.2.trans_le ((ht.monotone (Fin.le_last _)).trans htl.le)⟩
    refine EqOn.of_subset_closure (fun s hs => ?_) (hcp.comp_continuousOn (hcont j))
      (hg.mono (inter_subset_right.trans Ioo_subset_Icc_self)) hsub
      (inter_subset_left.trans (closure_Ioo hlt.ne).ge)
    obtain ⟨hx, -, e⟩ := hin j s hs
    rw [← e, show CrossingPath.facePoint (h j s) = ⟨h j s, hx⟩ by
      simp [CrossingPath.facePoint, hx], hLFp]
  have hinner : ∀ j : Fin d, t j.castSucc.succ ∈ Ioo (0 : ℝ) 1 := fun j => by
    rw [← ht0, ← htl]
    exact ⟨ht (Fin.succ_pos _), ht (by rw [Fin.lt_def]; simp)⟩
  -- consecutive pieces meet in the cover
  have hjoin : ∀ j : Fin d,
      LF j.castSucc (CrossingPath.facePoint (h j.castSucc (t j.castSucc.succ))) =
        LF j.succ (CrossingPath.facePoint (h j.succ (t j.succ.castSucc))) := by
    intro j
    have ha : t j.castSucc.succ ∈ Icc (t j.castSucc.castSucc) (t j.castSucc.succ) :=
      right_mem_Icc.2 (ht.monotone Fin.castSucc_lt_succ.le)
    have hb : t j.succ.castSucc ∈ Icc (t j.succ.castSucc) (t j.succ.succ) :=
      left_mem_Icc.2 (ht.monotone Fin.castSucc_lt_succ.le)
    have hb' : t j.succ.castSucc ∈ Ioo (0 : ℝ) 1 := by
      rw [← Fin.succ_castSucc]
      exact hinner j
    obtain ⟨u0, u1, hu⟩ := (hside j).1.eq_sideAt (hmem _ _ ha).2
    obtain ⟨v0, v1, hv⟩ := (hside j).2.eq_sideAt (hmem _ _ hb).2
    set u := h j.castSucc (t j.castSucc.succ) (c.exit j + 1)
    set v := h j.succ (t j.succ.castSucc) (c.entry j + 1)
    have eu : CrossingPath.facePoint (h j.castSucc (t j.castSucc.succ)) =
        FareySet.sideArc (c.exit j) ⟨u, u0, u1⟩ := by
      rw [hu]; simp [CrossingPath.facePoint, sideAt_mem _ u0 u1, FareySet.sideArc]
    have ev : CrossingPath.facePoint (h j.succ (t j.succ.castSucc)) =
        FareySet.sideArc (c.entry j) ⟨v, v0, v1⟩ := by
      rw [hv]; simp [CrossingPath.facePoint, sideAt_mem _ v0 v1, FareySet.sideArc]
    have heq := (hover _ _ ⟨ha, hinner j⟩).trans
      ((congrArg g (congrArg t (Fin.castSucc_succ j).symm)).trans (hover _ _ ⟨hb, hb'⟩).symm)
    rw [eu, ev, hLFp, hLFp] at heq
    have hvu : v = 1 - u := by
      rcases (discMap_sideArc_eq_iff (M := (↑M : Set S)) u0 u1 v0 v1).1
          ((discMap_sideArc (M := (↑M : Set S)) (T := R.triangulation) _ _ u0 u1).trans
            (heq.trans (discMap_sideArc (M := (↑M : Set S)) (T := R.triangulation) _ _ v0 v1).symm))
        with ⟨e, -⟩ | ⟨-, -, e⟩
      · exact absurd e (c.exit_ne_entry j)
      · exact e
    rw [eu, ev, lift_sideArc_eq (c.exit_ne_entry j)
      ((c.side_exit j).trans (c.side_entry j).symm) (hcl.isLiftedFace _ j.castSucc.2)
      (hcl.entry_eq j j.2) (hcl.entry_succ_eq j j.2) (hLF j.castSucc)
      (hLF j.succ) (hLFp _) (hLFp _) (hLFt _) (hLFt _)]
    congr 2
    exact Subtype.ext hvu.symm
  -- the pieces fit together
  have hcover : ∀ s ∈ Icc (0 : ℝ) 1, ∃ j : Fin (d + 1), s ∈ Icc (t j.castSucc) (t j.succ) := by
    suffices key : ∀ k : Fin (d + 1), ∀ s ∈ Icc (0 : ℝ) (t k.succ),
        ∃ j : Fin (d + 1), s ∈ Icc (t j.castSucc) (t j.succ) from fun s hs =>
      key (Fin.last d) s (by rwa [Fin.succ_last, htl])
    intro k
    induction k using Fin.induction with
    | zero => exact fun s hs => ⟨0, by rwa [Fin.castSucc_zero, ht0]⟩
    | succ k ih =>
      intro s hs
      rcases le_total s (t k.succ.castSucc) with hle | hle
      · exact ih s ⟨hs.1, by rwa [Fin.succ_castSucc]⟩
      · exact ⟨k.succ, hle, hs.2⟩
  choose! idx hidx using hcover
  let K : ℝ → E := fun s => LF (idx s) (CrossingPath.facePoint (h (idx s) s))
  have hlt : ∀ j j' : Fin (d + 1), j < j' → ∀ s ∈ Icc (t j.castSucc) (t j.succ),
      s ∈ Icc (t j'.castSucc) (t j'.succ) →
        LF j (CrossingPath.facePoint (h j s)) = LF j' (CrossingPath.facePoint (h j' s)) := by
    intro j j' hjj s hs hs'
    have h1 : j.succ ≤ j'.castSucc := by rw [Fin.le_def]; simpa using hjj
    have e1 : s = t j.succ := le_antisymm hs.2 ((ht.monotone h1).trans hs'.1)
    have e2 : s = t j'.castSucc := le_antisymm (hs.2.trans (ht.monotone h1)) hs'.1
    obtain ⟨i, rfl⟩ : ∃ i : Fin d, j = i.castSucc :=
      ⟨j.castPred (Fin.ne_last_of_lt hjj), (Fin.castSucc_castPred _ _).symm⟩
    have e3 : j' = i.succ := Fin.castSucc_injective _ (by
      rw [← ht.injective (e1.symm.trans e2), Fin.succ_castSucc])
    subst e3
    have := hjoin i
    rwa [← e1, ← e2] at this
  have hK : ∀ j : Fin (d + 1), ∀ s ∈ Icc (t j.castSucc) (t j.succ), s ∈ Icc (0 : ℝ) 1 →
      K s = LF j (CrossingPath.facePoint (h j s)) := fun j s hs hs' => by
    rcases lt_trichotomy (idx s) j with hl | hl | hl
    · exact hlt _ _ hl s (hidx s hs') hs
    · simp only [K, hl]
    · exact (hlt _ _ hl s hs (hidx s hs')).symm
  refine ⟨K, continuousOn_iff_continuous_domRestrict.2 ?_,
    fun s hs => hover _ s ⟨hidx s (Ioo_subset_Icc_self hs), hs⟩,
    fun j s hs => ⟨hfp j s hs, hK j s hs.1 (Ioo_subset_Icc_self hs.2)⟩⟩
  refine (locallyFinite_of_finite fun j : Fin (d + 1) =>
    (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ⁻¹' Icc (t j.castSucc) (t j.succ)).continuous
    (eq_univ_of_forall fun s => mem_iUnion.2 ⟨_, hidx s (Ioo_subset_Icc_self s.2)⟩)
    (fun j => isClosed_Icc.preimage continuous_subtype_val) fun j => ?_
  refine (((hLF j).comp_continuousOn (hcont j)).comp continuous_subtype_val.continuousOn
    fun s hs => ⟨hs, s.2⟩).congr fun s hs => hK j s hs (Ioo_subset_Icc_self s.2)

/-- **The ends of a curve along a path of triangles.** -/
theorem IsLiftedPath.exists_isLiftedArc [T2Space S] {c : CrossingPath R.triangulation.side d}
    {cl : ℕ → Fin 3 → C} (hcl : IsLiftedPath L π c cl)
    (hL : HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π)
    {g : ℝ → S} {t : Fin (d + 2) → ℝ} {h : Fin (d + 1) → ℝ → Fin 3 → ℝ}
    (hc : c.PassesThrough g t h) {i j : Fin 3} (hi : h 0 0 i = 1) (hj : h (Fin.last d) 1 j = 1) :
    ∃ u, IsLiftedArc p cusp (fun s : I => g s) u (cl 0 i) (cl d j) := by
  choose LF hLF hLFp hLFt using fun j : Fin (d + 1) => (hcl.isLiftedFace j j.2).exists_lift hL
  obtain ⟨K, hKc, hKp, hK⟩ := hcl.exists_lift hLF hLFp hLFt hc
  obtain ⟨hg, ht, ht0, htl, hh, -, -⟩ := hc
  have hval : ∀ x : ℝ, Tendsto (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (comap Subtype.val (𝓝 x))
      (𝓝[Ioo 0 1] x) := fun x =>
    tendsto_nhdsWithin_iff.2 ⟨tendsto_comap, Eventually.of_forall fun s => s.2⟩
  refine ⟨fun s => K s, continuousOn_iff_continuous_domRestrict.1 hKc, fun s => hKp s s.2,
    Tendsto.comp (y := 𝓝[Ioo 0 1] 0) (g := K) ?_ (hval 0),
    Tendsto.comp (y := 𝓝[Ioo 0 1] 1) (g := K) ?_ (hval 1)⟩
  · rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    have h01 : t (0 : Fin (d + 1)).castSucc < t (0 : Fin (d + 1)).succ := ht Fin.castSucc_lt_succ
    rw [Fin.castSucc_zero, ht0] at h01
    have hle : t (0 : Fin (d + 1)).succ ≤ 1 := (ht.monotone (Fin.le_last _)).trans htl.le
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (t (0 : Fin (d + 1)).succ) := Ioo_mem_nhdsGT h01
    have hin0 : ∀ s ∈ Ioo 0 (t (0 : Fin (d + 1)).succ),
        s ∈ Icc (t (0 : Fin (d + 1)).castSucc) (t (0 : Fin (d + 1)).succ) ∩ Ioo 0 1 :=
      fun s hs => ⟨⟨by rw [Fin.castSucc_zero, ht0]; exact hs.1.le, hs.2.le⟩, hs.1,
        hs.2.trans_le hle⟩
    refine ((hLFt 0 i).comp (tendsto_comap_iff.2 (?_ : Tendsto (fun s =>
      (CrossingPath.facePoint (h 0 s) : Fin 3 → ℝ) i) (𝓝[>] 0) (𝓝 1)))).congr' ?_
    · have h0 := hh 0
      rw [Fin.castSucc_zero, ht0] at h0
      have h1 := ((continuous_apply i).continuousOn.comp h0 (mapsTo_univ _ _)
        0 (left_mem_Icc.2 h01.le)).tendsto
      rw [Function.comp_apply, hi] at h1
      refine (h1.mono_left (nhdsWithin_le_iff.2
        (mem_of_superset hev Ioo_subset_Icc_self))).congr' ?_
      filter_upwards [hev] with s hs
      simp [CrossingPath.facePoint, (hK 0 s (hin0 s hs)).1]
    · filter_upwards [hev] with s hs
      exact (hK 0 s (hin0 s hs)).2.symm
  · rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    have h01 : t (Fin.last d).castSucc < t (Fin.last d).succ := ht Fin.castSucc_lt_succ
    rw [Fin.succ_last, htl] at h01
    have hle : 0 ≤ t (Fin.last d).castSucc := ht0.ge.trans (ht.monotone (Fin.zero_le _))
    have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (t (Fin.last d).castSucc) 1 := Ioo_mem_nhdsLT h01
    have hin1 : ∀ s ∈ Ioo (t (Fin.last d).castSucc) 1,
        s ∈ Icc (t (Fin.last d).castSucc) (t (Fin.last d).succ) ∩ Ioo 0 1 :=
      fun s hs => ⟨⟨hs.1.le, by rw [Fin.succ_last, htl]; exact hs.2.le⟩, hle.trans_lt hs.1, hs.2⟩
    refine ((hLFt (Fin.last d) j).comp (tendsto_comap_iff.2 (?_ : Tendsto (fun s =>
      (CrossingPath.facePoint (h (Fin.last d) s) : Fin 3 → ℝ) j) (𝓝[<] 1) (𝓝 1)))).congr' ?_
    · have h0 := hh (Fin.last d)
      rw [Fin.succ_last, htl] at h0
      have h1 := ((continuous_apply j).continuousOn.comp h0 (mapsTo_univ _ _)
        1 (right_mem_Icc.2 h01.le)).tendsto
      rw [Function.comp_apply, hj] at h1
      refine (h1.mono_left (nhdsWithin_le_iff.2
        (mem_of_superset hev Ioo_subset_Icc_self))).congr' ?_
      filter_upwards [hev] with s hs
      simp [CrossingPath.facePoint, (hK _ s (hin1 s hs)).1]
    · filter_upwards [hev] with s hs
      exact (hK _ s (hin1 s hs)).2.symm

/-- **The path of triangles under a lifted chain.** -/
theorem IsLiftedChain.exists_isLiftedPath {n : ℕ} {fc : ℕ → Fin R.faceCount} {cl : ℕ → Fin 3 → C}
    {ex en : ℕ → Fin 3} (h : IsLiftedChain L
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π n fc cl
      ex en) :
    ∃ c : CrossingPath R.triangulation.side n, IsLiftedPath L π c cl := by
  have hlab : ∀ j : Fin n, ∃ i, R.triangulation.side (fc j) (ex j) = Sum.inl i := by
    intro j
    rcases e : R.triangulation.side (fc j) (ex j) with i | b
    · exact ⟨i, rfl⟩
    · obtain ⟨q, -, hq⟩ := (R.isBoundaryEdge_iff (Sum.inr b)).2 rfl
      exact absurd ((hq (_, _) e).trans (hq (_, _) ((h.side_eq j j.2).symm.trans e)).symm)
        (h.ne j j.2)
  choose lab hlab using hlab
  exact ⟨{
    exists_triangulation := R.triangulation.exists_side_eq
    face := fun j => fc j
    exit := fun j => ex j
    entry := fun j => en j
    label := lab
    side_exit := hlab
    side_entry := fun j => by
      rw [Fin.val_succ, ← h.side_eq j j.2]
      exact hlab j
    exit_ne_entry := fun j => by simpa using h.ne j j.2
    entry_ne_exit := fun j j' hj => by
      rw [← hj]
      exact h.turn j (hj ▸ j'.2) },
    fun i hi => h.isLiftedFace i (Nat.le_of_lt_succ hi), h.entry_eq, h.entry_succ_eq⟩

/-- **The lifted chain of a path of triangles.** -/
theorem IsLiftedPath.exists_isLiftedChain {c : CrossingPath R.triangulation.side d}
    {cl : ℕ → Fin 3 → C} (h : IsLiftedPath L π c cl) :
    ∃ fc ex en, IsLiftedChain L
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π d fc cl
      ex en ∧
      ∀ i (hi : i < d), c.exit ⟨i, hi⟩ = ex i ∧ c.entry ⟨i, hi⟩ = en i := by
  refine ⟨fun i => c.face ⟨min i d, by omega⟩, fun i => if hi : i < d then c.exit ⟨i, hi⟩ else 0,
    fun i => if hi : i < d then c.entry ⟨i, hi⟩ else 0, ⟨fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
  · simpa only [min_eq_left hi] using h.isLiftedFace i (Nat.lt_succ_of_le hi)
  · simp only [dif_pos hi, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
    exact c.exit_ne_entry ⟨i, hi⟩
  · simp only [dif_pos hi, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
    exact (c.side_exit ⟨i, hi⟩).trans (c.side_entry ⟨i, hi⟩).symm
  · simpa only [dif_pos hi] using h.entry_eq i hi
  · simpa only [dif_pos hi] using h.entry_succ_eq i hi
  · simpa only [dif_pos hi, dif_pos (Nat.lt_of_succ_lt hi)] using
      c.entry_ne_exit ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
  · simp only [dif_pos hi, and_self]

/-- **A curve along a path of triangles between two given cusps**, corners of the first and the
last lifted triangle. -/
theorem IsLiftedPath.exists_passesThrough [T2Space S] [CompactSpace S]
    {c : CrossingPath R.triangulation.side d} {cl : ℕ → Fin 3 → C} (hcl : IsLiftedPath L π c cl)
    (hL : HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π)
    (i j : Fin 3) :
    ∃ (g : ℝ → S) (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ),
      c.PassesThrough g t h ∧ g 0 ∈ M ∧ g 1 ∈ M ∧
        ∃ u, IsLiftedArc p cusp (fun s : I => g s) u (cl 0 i) (cl d j) := by
  have hM : (↑M : Set S).Finite := M.finite_toSet
  have hcor : ∀ i : Fin 3, corner i ∈ Metric.closedBall (0 : ℂ) 1 := fun i =>
    mem_closedBall_zero_iff.2 (norm_corner i).le
  by_cases hij : d = 0 ∧ i = j
  · obtain ⟨rfl, rfl⟩ := hij
    let z : ℝ → ℂ := fun s => ((1 - s * (1 - s) : ℝ) : ℂ) * corner i
    have hz : Continuous z := by fun_prop
    have hzb : ∀ s ∈ Ioo (0 : ℝ) 1, z s ∈ Metric.ball (0 : ℂ) 1 := fun s hs => by
      rw [mem_ball_zero_iff, norm_mul, norm_corner, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      constructor <;> nlinarith [hs.1, hs.2]
    have hz01 : z 0 = corner i ∧ z 1 = corner i := by simp [z]
    have hzc : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ Metric.closedBall (0 : ℂ) 1 := fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · exact hz01.1 ▸ hcor i
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · exact hz01.2 ▸ hcor i
      exact Metric.ball_subset_closedBall (hzb s ⟨h0, h1⟩)
    let g : ℝ → S := fun s => discMap (M := (↑M : Set S)) R.triangulation (c.face 0) (z s)
    have hp : c.PassesThrough g ![0, 1] fun _ s => coord (z s) := by
      refine ⟨(continuousOn_discMap hM _).comp hz.continuousOn hzc, ?_, rfl, rfl, fun j =>
        (continuous_coord.comp hz).continuousOn, fun j s hs => ?_, fun j => j.elim0⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      · obtain rfl : j = 0 := Fin.eq_zero j
        have hb := hzb s hs
        have hx := coord_mem_idealTriangle (Metric.ball_subset_closedBall hb) fun ⟨i, hi⟩ => by
          rw [mem_ball_zero_iff, ← hi, norm_corner] at hb
          exact lt_irrefl _ hb
        exact ⟨hx, forall_coord_pos_iff.2 hb, (discMap_eq hx).symm⟩
    refine ⟨g, _, _, hp, ?_, ?_, hcl.exists_isLiftedArc hL hp (by simp [hz01, coord_corner])
      (by simp [hz01, coord_corner])⟩
    · simp only [g, hz01.1, discMap_corner]
      exact cornerPoint_mem _ hM _ _
    · simp only [g, hz01.2, discMap_corner]
      exact cornerPoint_mem _ hM _ _
  · have hne : ∀ i k : Fin 3, corner i ≠ TriangleDisc.sideArc k (1 / 2) := fun i k e =>
      sideArc_notMem_range_corner _ (by norm_num) (by norm_num) ⟨i, e⟩
    obtain ⟨g, t, h, hp, h0, h1, e0, e1, -⟩ := c.exists_passesThrough_between (hcor i) (hcor j)
      (hne i) (hne j) fun hd e => hij ⟨hd, by
        by_contra hn
        simpa [coord_corner, hn] using congrFun (congrArg coord e) j⟩
    refine ⟨g, t, h, hp, ?_, ?_, hcl.exists_isLiftedArc hL hp (by simp [e0, coord_corner])
      (by simp [e1, coord_corner])⟩
    · rw [h0, discMap_corner]
      exact cornerPoint_mem _ hM _ _
    · rw [h1, discMap_corner]
      exact cornerPoint_mem _ hM _ _

/-- **A path of triangles with the fewest crossings between two cusps** starts and ends at the
corners opposite to the first and the last crossed side. -/
theorem IsLiftedPath.opposite_of_minimal {c : CrossingPath R.triangulation.side d}
    {cl : ℕ → Fin 3 → C} (hcl : IsLiftedPath L π c cl) (hd : 0 < d) {i j : Fin 3}
    (hmin : ∀ (d' : ℕ) (c' : CrossingPath R.triangulation.side d') (cl' : ℕ → Fin 3 → C)
      (i' j' : Fin 3), IsLiftedPath L π c' cl' → cl' 0 i' = cl 0 i → cl' d' j' = cl d j → d ≤ d') :
    i = c.exit ⟨0, hd⟩ + 2 ∧ j = c.entry ⟨d - 1, by omega⟩ + 2 := by
  obtain ⟨fc, ex, en, h, hexen⟩ := hcl.exists_isLiftedChain
  rw [(hexen 0 hd).1, (hexen (d - 1) (by omega)).2]
  have hthree : ∀ i k : Fin 3, i ≠ k + 2 → i = k ∨ i = k + 1 := by decide
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  constructor
  · by_contra hi
    obtain ⟨c', hc'⟩ := IsLiftedChain.exists_isLiftedPath (R := R) (L := L) (π := π) (n := d)
      (fc := fun i => fc (i + 1)) (cl := fun i => cl (i + 1)) (ex := fun i => ex (i + 1))
      (en := fun i => en (i + 1)) ⟨fun i hi => h.isLiftedFace _ (by omega),
        fun i hi => h.ne _ (by omega), fun i hi => h.side_eq _ (by omega),
        fun i hi => h.entry_eq _ (by omega), fun i hi => h.entry_succ_eq _ (by omega),
        fun i hi => h.turn _ (by omega)⟩
    rcases hthree i (ex 0) hi with rfl | rfl
    · exact absurd (hmin d c' _ (en 0 + 1) j hc' (h.entry_succ_eq 0 hd) rfl) (by omega)
    · exact absurd (hmin d c' _ (en 0) j hc' (h.entry_eq 0 hd) rfl) (by omega)
  · by_contra hj
    obtain ⟨c', hc'⟩ := IsLiftedChain.exists_isLiftedPath (R := R) (L := L) (π := π) (n := d)
      (fc := fc) (cl := cl) (ex := ex) (en := en) ⟨fun i hi => h.isLiftedFace _ (by omega),
        fun i hi => h.ne _ (by omega), fun i hi => h.side_eq _ (by omega),
        fun i hi => h.entry_eq _ (by omega), fun i hi => h.entry_succ_eq _ (by omega),
        fun i hi => h.turn _ (by omega)⟩
    rcases hthree j (en d) hj with rfl | rfl
    · exact absurd (hmin d c' _ i (ex d + 1) hc' rfl (h.entry_eq d (by omega)).symm) (by omega)
    · exact absurd (hmin d c' _ i (ex d) hc' rfl (h.entry_succ_eq d (by omega)).symm) (by omega)

/-- **The variable of the ends of a path of triangles**, the corners opposite to the first and the
last crossed side, is that of its strip. -/
theorem IsLiftedPath.clusterVar_eq_strip [Finite ι] {c : CrossingPath R.triangulation.side d}
    {cl : ℕ → Fin 3 → C} (hcl : IsLiftedPath L π c cl) (hd : 0 < d) {K : Type*} [Field K]
    {H : Cluster.Farey.Chart (Fin R.faceCount × Fin 3) K}
    (D : Cluster.Farey.CuspModel H G L.label π) {P F : Type*}
    [ClusterAlgebra.CoefficientSemifield P] [Field F] (Ev : H.Evaluation P F) :
    D.clusterVar Ev (cl 0 (c.exit ⟨0, hd⟩ + 2), false)
        (cl d (c.entry ⟨d - 1, by omega⟩ + 2), false) =
      Ev.clusterVar (c.exitDart ⟨0, hd⟩) ⟨[.rot], false⟩
        ⟨[.glue] ++ Cluster.Farey.turns c.turnBits ++ [.rot], false⟩ := by
  obtain ⟨fc, ex, en, hch, hexen⟩ := hcl.exists_isLiftedChain
  have hne := (hch.label_eq_none hd.ne').1
  rw [← (hexen 0 hd).1, ← (hexen (d - 1) (by omega)).2] at hne
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  let en : ℕ → Fin 3 := fun j => if hj : j < e + 1 then c.entry ⟨j, hj⟩ else 0
  have hen : ∀ (j : ℕ) (hj : j < e + 1), en j = c.entry ⟨j, hj⟩ := fun j hj => dif_pos hj
  have hlen : c.turnBits.length = e := by simp [CrossingPath.turnBits]
  have hcor := hcl.isLiftedFace
  have key := D.clusterVar_chain Ev (hcor 0 (by omega) (c.exit ⟨0, hd⟩)).1 c.turnBits
    (u := fun j => cl (j + 1) (en j)) (v := fun j => cl (j + 1) (en j + 1))
    (w := fun j => cl (j + 1) (en j + 2))
    ⟨by rw [hen 0 hd]; exact hcl.entry_eq 0 hd, by rw [hen 0 hd]; exact hcl.entry_succ_eq 0 hd⟩
    (fun j hj => (hcor (j + 1) (by omega) (en j)).1) (fun j hj => ?_) ?_
  · rw [hlen, hen e (by omega), (hcor 0 (by omega) (c.exit ⟨0, hd⟩)).2] at key
    exact key
  · have hj' : j + 1 < e + 1 := by omega
    have h1 := hcl.entry_eq (j + 1) hj'
    have h2 := hcl.entry_succ_eq (j + 1) hj'
    simp only [hen j (by omega), hen (j + 1) hj', h1, h2]
    have hx := c.exit_succ_eq j hj'
    have hget : c.turnBits[j] = decide (c.exit ⟨j + 1, hj'⟩ ≠ c.entry ⟨j, by omega⟩ + 1) := by
      simp [CrossingPath.turnBits]
    rw [hget]
    have e1 : ∀ a : Fin 3, a + 1 + 1 = a + 2 := by decide
    have e2 : ∀ a : Fin 3, a + 2 + 1 = a := by decide
    generalize decide (c.exit ⟨j + 1, hj'⟩ ≠ c.entry ⟨j, by omega⟩ + 1) = b at hx ⊢
    rw [hx]
    cases b <;> simp [e1, e2]
  · rw [hlen, hen e (by omega)]
    exact hne

end Curves

section Values

open ClusterAlgebra Cluster
open scoped ContDiff Classical

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

/-- **The values of the pairs of cusps.**  Without punctures the triangles of an ideal
triangulation have a lift with a value for each pair of cusps, `0` for equal ones, the variable or
`1` for the ends of a lifted edge, and the matching quotient of every path of triangles between
them. -/
theorem exists_cuspValue (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hT : Function.Injective T) (hTri : IsIdealTriangulation (range T)) (R : Realisation o T)
    (hB₀ : S₀.B = R.matrix) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → {x : S // x ∉ (↑M : Set S)}) (cusp : C → Filter E)
      (L : FareySet.IdealTriangulation G p cusp (Fin n ⊕ Fin R.segmentCount))
      (π : C × C × C → Fin R.faceCount × Fin 3) (V : C → C → F),
      IsCornerMap G L.label
        (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π ∧
      HasFaceLifts p cusp L.label
        (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π ∧
      (∀ a, V a a = 0) ∧ (∀ a b, V b a = V a b) ∧ (∀ (g : G) (a b), V (g • a) (g • b) = V a b) ∧
      (∀ a b e, L.label s(a, b) = some e → V a b = Sum.elim S₀.x (fun _ => 1) e) ∧
      ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d) (hd : 0 < d) (cl : ℕ → Fin 3 → C),
        IsLiftedPath L π c cl → ∀ Pmin J s z, IsMatchingQuotient S₀ c Pmin J s z →
          z = V (cl 0 (c.exit ⟨0, hd⟩ + 2)) (cl d (c.entry ⟨d - 1, by omega⟩ + 2)) := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, hlift, hπ, hL, hV, hedge⟩ :=
    R.exists_lift_arcsAt
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hB := (hlift.isSignedAdjacencyMatrix_iff hT hTri S₀.B).1 ⟨R, hB₀.symm⟩
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h
  obtain ⟨Mod, Ev, hco, -, -, -, hx, hy⟩ := Farey.exists_start_at hι
    ((arcOrbit_injective L).comp hT) hY hB hV (edge := Sum.elim some fun _ => none)
    (fun i => rfl) hedge
    (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) hπ
  -- no arc encloses another one
  have hloop : ∀ (l a : FareySet.ArcOrbit C G) (q : FareySet.CuspOrbit C G),
      ¬ FareySet.IsLoopAround l a q := fun l a q ⟨b, u, g, hbq, hg, _, _, _⟩ => by
    have hq := (isPuncture_markedPoint_iff L q).2 ⟨b, hbq, hg.isPunctureCusp⟩
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hq.2 (hbd _ hq.1)
  have hxv : ∀ e, Ev.toF ((Farey.sideChart (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      (Sum.elim some fun _ => none)).x e) =
      Sum.elim S₀.x (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    have h := hx e
    simp only [Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one] at h
    refine h.trans ?_
    rcases R.triangulation.side e.1 e.2 with i | i
    · show S₀.x i * _ = _
      rw [Finset.prod_eq_one fun b hb => ?_, mul_one]
      · rfl
      · obtain ⟨q, hq⟩ := (Finset.mem_filter.1 hb).2
        exact absurd hq (hloop _ _ q)
    · rfl
  have hyv : ∀ e, Ev.toP ((Farey.sideChart (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      (Sum.elim some fun _ => none)).y e) =
      Sum.elim S₀.y (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    refine (hy e).trans ?_
    rcases R.triangulation.side e.1 e.2 with i | i
    · show S₀.y i / _ = _
      rw [Finset.prod_eq_one fun b hb => ?_, div_one]
      · rfl
      · obtain ⟨q, hq⟩ := (Finset.mem_filter.1 hb).2
        exact absurd hq (hloop _ _ q)
    · rfl
  -- the value at a lifted edge
  have hcor : ∀ {a b y : C}, IsCorner L.label a b y → ∀ e, L.label s(a, b) = some e →
      Mod.clusterVar Ev (a, false) (b, false) = Sum.elim S₀.x (fun _ => 1) e := by
    intro a b y h e he
    rw [Mod.clusterVar_side Ev h, Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one,
      hxv]
    rw [hπ.label_eq _ _ _ h] at he
    rw [Option.some.inj he]
  let V : C → C → F := fun a b => if a = b then 0 else Mod.clusterVar Ev (a, false) (b, false)
  refine ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, L, π, V, hπ, hL, fun a => if_pos rfl, fun a b => ?_, fun g a b => ?_,
    fun a b e he => ?_, ?_⟩
  · simp only [V, eq_comm (a := b), Mod.clusterVar_comm Ev (a, false)]
  · by_cases h : a = b
    · simp [V, h]
    · simpa only [V, if_neg h, if_neg fun e => h (MulAction.injective g e)] using
        Mod.clusterVar_smul Ev g (p := (a, false)) (q := (b, false)) h
  · have hne : a ≠ b := fun h => by
      simp [L.label_eq_none_of_isDiag _ (Sym2.mk_isDiag_iff.2 h)] at he
    obtain ⟨y, h | h⟩ := exists_isCorner_of_label (Option.isSome_of_eq_some he)
    · exact (if_neg hne).trans (hcor h e he)
    · rw [← hcor h e (by rwa [Sym2.eq_swap]), ← Mod.clusterVar_comm]
      exact if_neg hne
  rintro d c hd cl hcl Pmin J s z ⟨hmin, hJ, hs, hz⟩
  obtain ⟨s', hs', hsum⟩ := c.exists_sum_eq_mul_clusterVar Ev hd rfl
    (fun j => Farey.partner_eq_of_glued (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩) hxv hyv hmin J hJ
  obtain rfl : s = s' := WithZero.coe_inj.1 (hs.trans hs'.symm)
  rw [hco] at hsum
  obtain ⟨fc, ex, en, hch, hexen⟩ := hcl.exists_isLiftedChain
  have hne := (hch.label_eq_none hd.ne').1
  rw [← (hexen 0 hd).1, ← (hexen (d - 1) (by omega)).2] at hne
  exact (mul_left_cancel₀ (mul_ne_zero ((Group.isUnit s).map _).ne_zero
    (Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _))
    (hz.trans hsum.symm)).trans ((hcl.clusterVar_eq_strip hd Mod Ev).symm.trans (if_neg hne).symm)

end Values

end FurtherTheory
