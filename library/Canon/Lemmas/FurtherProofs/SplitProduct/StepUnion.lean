/-
The membrane of a step of two diagrams side by side.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Split
import Canon.Lemmas.FurtherProofs.SplitProduct.JointStates
import Canon.Lemmas.FloerLinks.TraceUnique
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution

/-!
# The steps of a joint state

The membrane between two split webs that differ in one half plane is the membrane of that half
beside the straight product of the other, so on a join it acts on one factor.

* `FurtherProofs.SplitProduct.foamMap_membrane_left`, `foamMap_membrane_right`: membranes.
* `FurtherProofs.SplitProduct.Beside.foamMap_stepFoam_left`, `foamMap_stepFoam_right`: **the
  steps of a joint state act on one factor.**
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks

set_option maxSynthPendingDepth 3

variable {σ : ℝ} {Γ Δ Θ Γ' Δ' Θ' : PlaneWeb} {N : ℕ} {k : Type} [CommRing k]

/-- Foams without decorations with the same triangles have one map. -/
theorem foamMap_eq_of_triangles {W W' : FoamBetween Γ Γ'} (hW : IsUndecorated W)
    (hW' : IsUndecorated W') (f : Fin W.numTriangles → Fin W'.numTriangles)
    (hf : Function.Surjective f) (hv : ∀ t, W'.vertex (f t) = W.vertex t)
    (ht : ∀ t, W'.thickness (W'.toFoam.facet (f t)) = W.thickness (W.toFoam.facet t)) :
    StateSpace.foamMap N k W = StateSpace.foamMap N k W' := by
  have key : ∀ {t t'}, Trace.Meets W.vertex W'.vertex t t' → f t = t' := by
    rintro t t' ⟨x, ⟨w, hw₀, hw, rfl⟩, hx'⟩
    refine ((Trace.IsSpatial.of_isEmbedded W'.embedded).eq_of_mem (t := f t) hw₀ hw ?_).symm
    unfold Trace.comb at hx' ⊢
    rw [hv]
    exact Trace.inner_subset_hull _ hx'
  refine Trace.foamMap_eq_of_foamSupport_eq ?_ (fun {t t'} m => ?_) fun {t t'} m => ?_
  · unfold foamSupport
    rw [← hf.iUnion_comp]
    simp only [hv]
  · obtain rfl := key m
    intro w
    unfold Trace.turnOf
    rw [hv]
  · obtain rfl := key m
    exact ⟨(ht t).symm, by rw [hW _, hW' _]; simp⟩

/-! ### Triangles of membranes -/

/-- The vertices of a fan over a segment lie over it. -/
theorem collarFan_fst_mem (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) (i : Fin 3) :
    (collarFan a b z z' j i).1 ∈ segment ℝ a b := by
  have hm : (1 / 2 : ℝ) • (a + b) ∈ segment ℝ a b :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
  fin_cases j <;> fin_cases i <;>
    first
      | exact left_mem_segment ℝ a b
      | exact right_mem_segment ℝ a b
      | simpa [collarFan] using hm

theorem mem_half_of_mem_segment {a b p : ℝ × ℝ} (ha : 0 < σ * a.1) (hb : 0 < σ * b.1)
    (hp : p ∈ segment ℝ a b) : 0 < σ * p.1 :=
  (convex_halfSpace_gt (σ • LinearMap.fst ℝ ℝ ℝ).isLinear 0).segment_subset
    (show 0 < (σ • LinearMap.fst ℝ ℝ ℝ) a from ha) (show 0 < (σ • LinearMap.fst ℝ ℝ ℝ) b from hb) hp

variable {Q : Fin 4 → ℝ × ℝ}

/-- The centre of the quadrilateral lies where its corners do. -/
theorem centre_half (hQ : ∀ j, 0 < σ * (Q j).1) :
    0 < σ * ((1 / 4 : ℝ) • (Q 0 + Q 1 + Q 2 + Q 3)).1 := by
  simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
  linarith [hQ 0, hQ 1, hQ 2, hQ 3]

/-- A membrane over a half plane. -/
theorem membrane_half (hΓ : ∀ e, 0 < σ * (Γ.tail e).1 ∧ 0 < σ * (Γ.head e).1)
    (hΓ' : ∀ e, 0 < σ * (Γ'.tail e).1 ∧ 0 < σ * (Γ'.head e).1) (hQ : ∀ j, 0 < σ * (Q j).1)
    (t : Fin (membraneSize Γ Γ')) (i : Fin 3) : 0 < σ * (membraneVertex Γ Γ' Q t i).1.1 := by
  induction t using Fin.addCases with
  | left t =>
    simp only [membraneVertex, Fin.append_left]
    exact mem_half_of_mem_segment (hΓ _).2 (hΓ _).1 (collarFan_fst_mem _ _ _ _ _ _)
  | right t =>
    induction t using Fin.addCases with
    | left t =>
      simp only [membraneVertex, Fin.append_left, Fin.append_right]
      exact mem_half_of_mem_segment (hΓ' _).1 (hΓ' _).2 (collarFan_fst_mem _ _ _ _ _ _)
    | right j =>
      simp only [membraneVertex, Fin.append_right]
      fin_cases i
      exacts [hQ j, hQ (j + 1), centre_half hQ]

/-- Every triangle of the membrane of the pieces is one of the membrane of the whole. -/
theorem exists_membrane_triangle (P : Piece σ Γ Θ) (P' : Piece σ Γ' Θ')
    (t : Fin (membraneSize Γ Γ')) :
    ∃ t', membraneVertex Θ Θ' Q t' = membraneVertex Γ Γ' Q t ∧
      membraneLabel Θ Θ' t' = membraneLabel Γ Γ' t := by
  induction t using Fin.addCases with
  | left t =>
    obtain ⟨⟨e, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    exact ⟨Fin.castAdd _ (finProdFinEquiv (P.edge e, j)),
      by simp only [membraneVertex, Fin.append_left, Equiv.symm_apply_apply,
        P.tail_eq, P.head_eq], by simp only [membraneLabel, Fin.append_left, Equiv.symm_apply_apply,
        P.thickness_eq]⟩
  | right t =>
    induction t using Fin.addCases with
    | left t =>
      obtain ⟨⟨e, j⟩, rfl⟩ := finProdFinEquiv.surjective t
      exact ⟨Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (P'.edge e, j))),
        by simp only [membraneVertex, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
        P'.tail_eq, P'.head_eq],
        by simp only [membraneLabel, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
        P'.thickness_eq]⟩
    | right j =>
      exact ⟨Fin.natAdd _ (Fin.natAdd _ j), by simp [membraneVertex], by simp [membraneLabel]⟩

/-- A triangle of the membrane of the whole over the half plane is one of the membrane of the
pieces. -/
theorem exists_membrane_triangle_of_half (P : Piece σ Γ Θ) (P' : Piece σ Γ' Θ')
    (t : Fin (membraneSize Θ Θ')) (ht : ∀ i, 0 < σ * (membraneVertex Θ Θ' Q t i).1.1) :
    ∃ t', membraneVertex Γ Γ' Q t' = membraneVertex Θ Θ' Q t ∧
      membraneLabel Γ Γ' t' = membraneLabel Θ Θ' t := by
  induction t using Fin.addCases with
  | left t =>
    obtain ⟨⟨e, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    have h2 := ht 2
    simp only [membraneVertex, Fin.append_left, Equiv.symm_apply_apply, collarFan_centre,
      Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h2
    obtain ⟨e, rfl⟩ := P.cover e (by linarith)
    exact ⟨Fin.castAdd _ (finProdFinEquiv (e, j)),
      by simp only [membraneVertex, Fin.append_left, Equiv.symm_apply_apply,
        P.tail_eq, P.head_eq], by simp only [membraneLabel, Fin.append_left, Equiv.symm_apply_apply,
        P.thickness_eq]⟩
  | right t =>
    induction t using Fin.addCases with
    | left t =>
      obtain ⟨⟨e, j⟩, rfl⟩ := finProdFinEquiv.surjective t
      have h2 := ht 2
      simp only [membraneVertex, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
        collarFan_centre, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h2
      obtain ⟨e, rfl⟩ := P'.cover e (by linarith)
      exact ⟨Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (e, j))),
        by simp only [membraneVertex, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
        P'.tail_eq, P'.head_eq],
        by simp only [membraneLabel, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
        P'.thickness_eq]⟩
    | right j =>
      exact ⟨Fin.natAdd _ (Fin.natAdd _ j), by simp [membraneVertex], by simp [membraneLabel]⟩

/-- **The part that moves**: it is the membrane of the pieces. -/
theorem foamMap_moving (P : Piece σ Γ Θ) (P' : Piece σ Γ' Θ') (h : IsSquareStep Γ Γ' Q)
    (hQ : ∀ j, 0 < σ * (Q j).1) {A : FoamBetween Γ Γ'}
    (hA : InHalf σ A) (hu : IsUndecorated A) (ι : Fin A.numTriangles → Fin (membraneSize Θ Θ'))
    (hv : ∀ t, membraneVertex Θ Θ' Q (ι t) = A.vertex t)
    (ht : ∀ t, membraneLabel Θ Θ' (ι t) = A.thickness (A.toFoam.facet t))
    (hι : ∀ t, (∀ i, 0 < σ * (membraneVertex Θ Θ' Q t i).1.1) → t ∈ range ι) :
    StateSpace.foamMap N k A = StateSpace.foamMap N k (FoamBetween.membrane h) := by
  have hex : ∀ t, ∃ t₀, membraneVertex Γ Γ' Q t₀ = A.vertex t ∧
      membraneLabel Γ Γ' t₀ = A.thickness (A.toFoam.facet t) := fun t => by
    obtain ⟨t₀, e, e'⟩ := exists_membrane_triangle_of_half (Q := Q) P P' (ι t) fun i => by
      rw [hv]; exact hA _ (vertex_mem_points A.vertex t i)
    exact ⟨t₀, e.trans (hv t), e'.trans (ht t)⟩
  choose f hf hf' using hex
  refine foamMap_eq_of_triangles hu (fun _ => rfl) f (fun t₀ => ?_) hf hf'
  obtain ⟨t', e, -⟩ := exists_membrane_triangle (Q := Q) P P' t₀
  obtain ⟨t, rfl⟩ := hι t' fun i => by
    rw [e]; exact membrane_half P.inside P'.inside hQ t₀ i
  refine ⟨t, (FoamBetween.membrane h).triangle_injective ?_⟩
  show Finset.univ.image (membraneVertex Γ Γ' Q (f t)) =
    Finset.univ.image (membraneVertex Γ Γ' Q t₀)
  rw [hf, ← e, hv]

/-- The triangles of a membrane between webs off the axis lie on one side each. -/
theorem membrane_side (hΘ : ∀ e, 0 < (Θ.tail e).1 * (Θ.head e).1)
    (hΘ' : ∀ e, 0 < (Θ'.tail e).1 * (Θ'.head e).1) (hQ : ∀ j, 0 < σ * (Q j).1)
    (t : Fin (membraneSize Θ Θ')) :
    (∀ i, 0 < σ * (membraneVertex Θ Θ' Q t i).1.1) ∨
      ∀ i, 0 < -σ * (membraneVertex Θ Θ' Q t i).1.1 := by
  have hσ : σ ≠ 0 := fun e => by simpa [e] using hQ 0
  have two : ∀ {a b : ℝ × ℝ}, 0 < a.1 * b.1 →
      (0 < σ * a.1 ∧ 0 < σ * b.1) ∨ (0 < -σ * a.1 ∧ 0 < -σ * b.1) := fun {a b} h => by
    have hab : 0 < σ * a.1 * (σ * b.1) := by
      rw [mul_mul_mul_comm]; exact mul_pos (mul_self_pos.2 hσ) h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  induction t using Fin.addCases with
  | left t =>
    simp only [membraneVertex, Fin.append_left]
    exact (two (hΘ _)).imp
      (fun h i => mem_half_of_mem_segment h.2 h.1 (collarFan_fst_mem _ _ _ _ _ _))
      (fun h i => mem_half_of_mem_segment h.2 h.1 (collarFan_fst_mem _ _ _ _ _ _))
  | right t =>
    induction t using Fin.addCases with
    | left t =>
      simp only [membraneVertex, Fin.append_left, Fin.append_right]
      exact (two (hΘ' _)).imp
        (fun h i => mem_half_of_mem_segment h.1 h.2 (collarFan_fst_mem _ _ _ _ _ _))
        (fun h i => mem_half_of_mem_segment h.1 h.2 (collarFan_fst_mem _ _ _ _ _ _))
    | right j =>
      simp only [membraneVertex, Fin.append_right]
      refine Or.inl fun i => ?_
      fin_cases i
      exacts [hQ j, hQ (j + 1), centre_half hQ]

/-- A point of a triangle lies over the half plane over which its vertices lie. -/
theorem hull_half {v : Fin 3 → Space} (hv : ∀ i, 0 < σ * (v i).1.1) {x : Space}
    (hx : x ∈ convexHull ℝ (range v)) : 0 < σ * x.1.1 :=
  convexHull_min (t := {v : Space | 0 < σ * v.1.1}) (range_subset_iff.2 hv)
    (convex_halfSpace_gt (σ • (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).isLinear 0)
    hx

/-- Such a membrane has no point over the axis. -/
theorem membrane_off_axis (hΘ : ∀ e, 0 < (Θ.tail e).1 * (Θ.head e).1)
    (hΘ' : ∀ e, 0 < (Θ'.tail e).1 * (Θ'.head e).1) (h'' : IsSquareStep Θ Θ' Q)
    (hQ : ∀ j, 0 < σ * (Q j).1) : ∀ v ∈ foamSupport (FoamBetween.membrane h''), v.1.1 ≠ 0 := by
  intro v hv e
  obtain ⟨t, ht⟩ := mem_iUnion.1 hv
  rcases membrane_side (Q := Q) hΘ hΘ' hQ t with h | h <;> simpa [e] using hull_half h ht

/-- **The part at rest**: its map is the identity. -/
theorem foamMap_resting (P : Piece σ Δ Θ) (P' : Piece σ Δ Θ')
    (hΘ : ∀ e, 0 < (Θ.tail e).1 * (Θ.head e).1)
    (hΘ' : ∀ e, 0 < (Θ'.tail e).1 * (Θ'.head e).1) (h'' : IsSquareStep Θ Θ' Q)
    (hQ : ∀ j, 0 < -σ * (Q j).1) {B : FoamBetween Δ Δ} (hu : IsUndecorated B)
    (hB : foamSupport B = foamSupport (FoamBetween.membrane h'') ∩ {v | 0 < σ * v.1.1}) :
    StateSpace.foamMap N k B = LinearMap.id := by
  obtain ⟨W, hW, hWid⟩ := exists_traceFoam_refl Δ
  rw [← hWid N k]
  refine Trace.foamMap_eq_of_isTraceFoam (ψ := PlaneIsotopy.refl) ⟨hu, ?_⟩ hW
  rw [hB]
  ext ⟨x, z⟩
  constructor
  · rintro ⟨hm, hp⟩
    obtain ⟨t, ht⟩ := mem_iUnion.1 hm
    have hpos : ∀ i, 0 < σ * (membraneVertex Θ Θ' Q t i).1.1 := by
      rcases membrane_side (Q := Q) hΘ hΘ' hQ t with h | h
      · exact absurd (hull_half h ht) (by simp only [mem_ofPred_eq] at hp; linarith)
      · simpa using h
    obtain ⟨t', e, -⟩ := exists_membrane_triangle_of_half (Q := Q) P P' t hpos
    change (x, z) ∈ convexHull ℝ (range (membraneVertex Θ Θ' Q t)) at ht
    rw [← e] at ht hpos
    clear e
    obtain ⟨d, hd⟩ : ∃ d : Fin Δ.numEdges, (x, z) ∈
        segment ℝ (Δ.tail d) (Δ.head d) ×ˢ Icc (0 : ℝ) 1 := by
      have hslab : ∀ i, (membraneVertex Δ Δ Q t' i).2 ∈ Icc (0 : ℝ) 1 := fun i =>
        membrane_mem_slab (Γ := Δ) (Γ' := Δ) (P := Q) _ (vertex_mem_points _ t' i)
      obtain ⟨d, hd⟩ : ∃ d : Fin Δ.numEdges,
          ∀ i, (membraneVertex Δ Δ Q t' i).1 ∈ segment ℝ (Δ.tail d) (Δ.head d) := by
        induction t' using Fin.addCases with
        | left t =>
          refine ⟨(finProdFinEquiv.symm t).1, fun i => ?_⟩
          simp only [membraneVertex, Fin.append_left]
          rw [segment_symm]
          exact collarFan_fst_mem _ _ _ _ _ _
        | right t =>
          induction t using Fin.addCases with
          | left t =>
            refine ⟨(finProdFinEquiv.symm t).1, fun i => ?_⟩
            simp only [membraneVertex, Fin.append_left, Fin.append_right]
            exact collarFan_fst_mem _ _ _ _ _ _
          | right j =>
            have h0 := hpos 0
            simp [membraneVertex] at h0
            linarith [hQ j]
      refine ⟨d, convexHull_min ?_ ((convex_segment _ _).prod (convex_Icc _ _)) ht⟩
      rintro _ ⟨i, rfl⟩
      exact ⟨hd i, hslab i⟩
    exact ⟨hd.2, x, mem_iUnion.2 ⟨d, hd.1⟩, rfl⟩
  · rintro ⟨hz, y, hy, e⟩
    obtain rfl : y = x := e
    obtain ⟨e, he⟩ := mem_iUnion.1 hy
    refine ⟨?_, mem_half_of_mem_segment (P.inside e).1 (P.inside e).2 he⟩
    have key : ∀ t' : Fin (membraneSize Δ Δ),
        (y, z) ∈ convexHull ℝ (range (membraneVertex Δ Δ Q t')) →
        (y, z) ∈ foamSupport (FoamBetween.membrane h'') := fun t' h' => by
      obtain ⟨t, ht, -⟩ := exists_membrane_triangle (Q := Q) P P' t'
      exact mem_iUnion.2 ⟨t, show (y, z) ∈ convexHull ℝ (range (membraneVertex Θ Θ' Q t)) by
        rwa [ht]⟩
    rcases le_total z (1 / 2) with h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan (Δ.head e) (Δ.tail e) 0 (1 / 2)
        (show (y, z) ∈ segment ℝ (Δ.head e) (Δ.tail e) ×ˢ segment ℝ (0 : ℝ) (1 / 2) from
          ⟨segment_symm ℝ (Δ.tail e) _ ▸ he,
            by rw [segment_eq_Icc (by norm_num)]; exact ⟨hz.1, h⟩⟩))
      exact key (Fin.castAdd _ (finProdFinEquiv (e, j))) (by simpa only [membraneVertex,
        Fin.append_left, Fin.append_right, Equiv.symm_apply_apply] using hj)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan (Δ.tail e) (Δ.head e) 1 (1 / 2)
        (show (y, z) ∈ segment ℝ (Δ.tail e) (Δ.head e) ×ˢ segment ℝ (1 : ℝ) (1 / 2) from
          ⟨he, by rw [segment_symm, segment_eq_Icc (by norm_num)]; exact ⟨h, hz.2⟩⟩))
      exact key (Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (e, j))))
        (by simpa only [membraneVertex, Fin.append_left, Fin.append_right,
        Equiv.symm_apply_apply] using hj)

/-! ### Membranes of split webs -/

/-- The segments of a split web have both ends on one side of the axis. -/
theorem WebUnion.same_side (V : WebUnion Γ Δ Θ) (e : Fin Θ.numEdges) :
    0 < (Θ.tail e).1 * (Θ.head e).1 := by
  obtain ⟨y | y, rfl⟩ := V.edge.surjective e <;> rw [V.tail_eq, V.head_eq]
  exacts [mul_pos_of_neg_of_neg (V.left y).1 (V.left y).2, mul_pos (V.right y).1 (V.right y).2]

variable {x : StateSpace N ℤ Γ} {y : StateSpace N ℤ Δ}

/-- **A membrane in the left half plane acts on the left factor.** -/
theorem foamMap_membrane_left (V : WebUnion Γ Δ Θ) (V' : WebUnion Γ' Δ Θ')
    (hΓ : HasIntegralSplitting N Γ) (hΔ : HasIntegralSplitting N Δ)
    (hΓ' : HasIntegralSplitting N Γ') {Q'' : Fin 4 → ℝ × ℝ} (h'' : IsSquareStep Θ Θ' Q'')
    (h : IsSquareStep Γ Γ' Q) (e : Q'' = Q) (hQ : ∀ j, (Q j).1 < 0) :
    StateSpace.foamMap N ℤ (FoamBetween.membrane h'') (joinMap V hΓ hΔ x y) =
      joinMap V' hΓ' hΔ (StateSpace.foamMap N ℤ (FoamBetween.membrane h) x) y := by
  subst e
  have hQ' : ∀ j, 0 < (-1 : ℝ) * (Q'' j).1 := fun j => by linarith [hQ j]
  have hoff := membrane_off_axis V.same_side V'.same_side h'' hQ'
  obtain ⟨A, B, U, hU, hUm, hA, hB, -, hsB, hu⟩ := exists_split _ hoff V V'
  obtain ⟨huA, huB⟩ := hu fun _ => rfl
  have hAmap : StateSpace.foamMap N ℤ A = StateSpace.foamMap N ℤ (FoamBetween.membrane h) := by
    refine foamMap_moving V.leftPiece V'.leftPiece h hQ' hA huA U.left
      (fun t => funext fun i => (U.transL.vertex_eq t i).trans (congrFun hU.1 _))
      (fun t => U.thicknessL t) fun t ht => (U.cover t).resolve_right ?_
    rintro ⟨t₀, rfl⟩
    have e0 : membraneVertex Θ Θ' Q'' (U.right t₀) 0 = B.vertex t₀ 0 :=
      (U.transR.vertex_eq t₀ 0).trans (congrFun hU.2 _)
    have := hB _ (vertex_mem_points B.vertex t₀ 0)
    have := ht 0
    rw [e0] at this
    linarith
  rw [foamMap_joinMap V hΓ hΔ V' hΓ' hΔ hU hUm, hAmap,
    foamMap_resting V.rightPiece V'.rightPiece V.same_side V'.same_side h''
      (by simpa using hQ') huB (by simpa using hsB)]
  rfl

/-- **A membrane in the right half plane acts on the right factor.** -/
theorem foamMap_membrane_right (V : WebUnion Γ Δ Θ) (V' : WebUnion Γ Δ' Θ')
    (hΓ : HasIntegralSplitting N Γ) (hΔ : HasIntegralSplitting N Δ)
    (hΔ' : HasIntegralSplitting N Δ') {Q'' : Fin 4 → ℝ × ℝ} (h'' : IsSquareStep Θ Θ' Q'')
    (h : IsSquareStep Δ Δ' Q) (e : Q'' = Q) (hQ : ∀ j, 0 < (Q j).1) :
    StateSpace.foamMap N ℤ (FoamBetween.membrane h'') (joinMap V hΓ hΔ x y) =
      joinMap V' hΓ hΔ' x (StateSpace.foamMap N ℤ (FoamBetween.membrane h) y) := by
  subst e
  have hQ' : ∀ j, 0 < (1 : ℝ) * (Q'' j).1 := fun j => by linarith [hQ j]
  have hoff := membrane_off_axis V.same_side V'.same_side h'' hQ'
  obtain ⟨A, B, U, hU, hUm, hA, hB, hsA, -, hu⟩ := exists_split _ hoff V V'
  obtain ⟨huA, huB⟩ := hu fun _ => rfl
  have hBmap : StateSpace.foamMap N ℤ B = StateSpace.foamMap N ℤ (FoamBetween.membrane h) := by
    refine foamMap_moving V.rightPiece V'.rightPiece h hQ' hB huB U.right
      (fun t => funext fun i => (U.transR.vertex_eq t i).trans (congrFun hU.2 _))
      (fun t => U.thicknessR t) fun t ht => (U.cover t).resolve_left ?_
    rintro ⟨t₀, rfl⟩
    have e0 : membraneVertex Θ Θ' Q'' (U.left t₀) 0 = A.vertex t₀ 0 :=
      (U.transL.vertex_eq t₀ 0).trans (congrFun hU.1 _)
    have := hA _ (vertex_mem_points A.vertex t₀ 0)
    have := ht 0
    rw [e0] at this
    linarith
  rw [foamMap_joinMap V hΓ hΔ V' hΓ hΔ' hU hUm, hBmap,
    foamMap_resting V.leftPiece V'.leftPiece V.same_side V'.same_side h''
      (by simpa using hQ') huA (by simpa using hsA)]
  rfl

/-! ### Steps of joint states -/

/-- The nodes at the crossings of a diagram over a half plane lie over it. -/
theorem node_half {E : DrawnDiagram}
    (h : ∀ e, 0 < σ * (E.tail e).1 ∧ 0 < σ * (E.head e).1) (c : Fin E.numCrossings) (i : Fin 8) :
    0 < σ * (E.node c i).1 := by
  refine convexHull_min ?_ (convex_halfSpace_gt (σ • LinearMap.fst ℝ ℝ ℝ).isLinear 0)
    (E.node_mem_hull c i)
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨(h _).1, (h _).2, (h _).1, (h _).2⟩

variable {D D' D'' : DrawnDiagram} (B : Beside D D' D'')

/-- **A step of the first diagram acts on the first factor.** -/
theorem Beside.foamMap_stepFoam_left {c : Fin D.numCrossings} {r u : D.State} {r' : D'.State}
    (h'' : D''.IsStepAt (B.cross (.inl c)) (B.joint (r, r')) (B.joint (u, r')))
    (h : D.IsStepAt c r u) (x : StateSpace N ℤ (D.resolution r))
    (y : StateSpace N ℤ (D'.resolution r')) :
    StateSpace.foamMap N ℤ (D''.stepFoam h'')
        (joinMap (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
          (D'.hasIntegralSplitting_resolution N r') x y) =
      joinMap (B.webUnion u r') (D.hasIntegralSplitting_resolution N u)
        (D'.hasIntegralSplitting_resolution N r') (StateSpace.foamMap N ℤ (D.stepFoam h) x) y := by
  have hn : ∀ i, D''.node (B.cross (.inl c)) i = D.node c i := B.node_eq (.inl c)
  have hl : ∀ i, (D.node c i).1 < 0 := fun i => by
    have := node_half (σ := -1) (E := D)
      (fun e => ⟨by linarith [(B.left e).1], by linarith [(B.left e).2]⟩) c i
    linarith
  have hp := B.isPositive_iff (.inl c)
  unfold DrawnDiagram.stepFoam
  by_cases hpos : D.IsPositive c
  · rw [dif_pos hpos, dif_pos (hp.2 hpos)]
    exact foamMap_membrane_left _ _ _ _ _ _ _ (by simp [hn])
      fun j => by fin_cases j <;> simp [hl]
  · rw [dif_neg hpos, dif_neg (mt hp.1 hpos)]
    exact foamMap_membrane_left _ _ _ _ _ _ _ (by simp [hn])
      fun j => by fin_cases j <;> simp [hl]

/-- **A step of the second diagram acts on the second factor.** -/
theorem Beside.foamMap_stepFoam_right {c : Fin D'.numCrossings} {r : D.State} {r' u' : D'.State}
    (h'' : D''.IsStepAt (B.cross (.inr c)) (B.joint (r, r')) (B.joint (r, u')))
    (h : D'.IsStepAt c r' u') (x : StateSpace N ℤ (D.resolution r))
    (y : StateSpace N ℤ (D'.resolution r')) :
    StateSpace.foamMap N ℤ (D''.stepFoam h'')
        (joinMap (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
          (D'.hasIntegralSplitting_resolution N r') x y) =
      joinMap (B.webUnion r u') (D.hasIntegralSplitting_resolution N r)
        (D'.hasIntegralSplitting_resolution N u') x (StateSpace.foamMap N ℤ (D'.stepFoam h) y) := by
  have hn : ∀ i, D''.node (B.cross (.inr c)) i = D'.node c i := B.node_eq (.inr c)
  have hl : ∀ i, 0 < (D'.node c i).1 := fun i => by
    have := node_half (σ := 1) (E := D')
      (fun e => ⟨by linarith [(B.right e).1], by linarith [(B.right e).2]⟩) c i
    linarith
  have hp := B.isPositive_iff (.inr c)
  unfold DrawnDiagram.stepFoam
  by_cases hpos : D'.IsPositive c
  · rw [dif_pos hpos, dif_pos (hp.2 hpos)]
    exact foamMap_membrane_right _ _ _ _ _ _ _ (by simp [hn])
      fun j => by fin_cases j <;> simp [hl]
  · rw [dif_neg hpos, dif_neg (mt hp.1 hpos)]
    exact foamMap_membrane_right _ _ _ _ _ _ _ (by simp [hn])
      fun j => by fin_cases j <;> simp [hl]

end FurtherProofs.SplitProduct
