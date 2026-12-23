import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.Lemmas.Bordism.Higher.ShiftEmbedding
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerFamily

/-!
# Pushed products with a half-interval as cells

The part of a pushed product in the half-space is a cell of the framed bordisms with free
boundary.  At the time `0` it is the product with a half-interval, and the two ends are joined by
an edge.

## Main definitions

* `HigherFusion.Push.cell`: the cell.

## Main results

* `HigherFusion.Push.cell_reindex`, `HigherFusion.Push.π₀_mk_cell_eq`: the cell under selection
  of intervals, and its two ends.
* `HigherFusion.Push.cell_zero_eq`: the time `0`.
-/

open CategoryTheory Bundle Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace HigherFusion

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold

namespace Push

variable {n r l l' : ℕ} {K : Fin n → ℕ} {kk kk' : Fin (n + 1) → ℕ} {P : Push n r}
  {k : Fin (n + 1)} {c : ℝ}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K 0}
  {T : Set ℝ} {J J' : ∀ i, IntSimplex (kk i) 0}

/-- The pushed tangent vectors are combinations of the pushed frame. -/
theorem exists_sum_frame (τ : ℝ) (y : σ.M) (a : ℝ) {v : (Fin r → ℝ) × (Fin n → ℝ)}
    (hv : v ∈ verticalSpace σ.M y.1) (b : ℝ) :
    ∃ e : Fin (n + 1) → ℝ,
      ∑ i, e i • P.frame k c (τ, (y.1.1, y.1.2.1), a) (Fold.frame σ y) i =
        P.deriv k c (τ, (y.1.1, y.1.2.1), a) (v, b) := by
  let A := σ.triv y ⟨v, hv⟩
  have hA : ∑ i, A i • Fold.frame σ y i = v := by
    rw [← frameVec_eq_sum]
    exact congrArg Subtype.val ((σ.triv y).symm_apply_apply ⟨v, hv⟩)
  refine ⟨Fin.snoc A.ofLp (b + τ * fderiv ℝ P.height (y.1.1, y.1.2.1) v), ?_⟩
  simp only [frame, ← map_smul, ← map_sum]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp [Fin.sum_univ_castSucc, Prod.fst_sum, hA]
  · have h : ∑ i, A i * fderiv ℝ P.height (y.1.1, y.1.2.1) (Fold.frame σ y i) =
        fderiv ℝ P.height (y.1.1, y.1.2.1) v := by
      conv_rhs => rw [← hA, map_sum]
      simp
    simp [Fin.sum_univ_castSucc, Prod.snd_sum, mul_left_comm _ τ, ← Finset.mul_sum, h]

/-- A pushed product meets the hyperplane transversally, also inside the cuts, and is inward
framed. -/
theorem isTransverse_graph (h : P.IsCell k c σ T J J') (w : Fin (l + 1) → ℝ)
    (hw : ∀ s, ExtSimplex.stepTime w s ∈ T) :
    GraphInf.IsTransverse (BdryChart.moving J J' w) (P.graph k c σ w J J') ∧
      GraphInf.IsInwardFramed (P.graph k c σ w J J') := by
  have key : ∀ z ∈ P.graph k c σ w J J', ∀ (y : σ.M) (a : ℝ),
      (z.1.1.1, z.1.1.2.1) = extendZeroProd (r + 1) (n + 1)
          (P.pos k c (ExtSimplex.stepTime w z.1.1.2.2, (y.1.1, y.1.2.1), a)) →
      ∀ v ∈ verticalSpace σ.M y.1, ∀ b,
        ∃ z' ∈ P.graph k c σ w J J', z'.1.1 = z.1.1 ∧ z'.1.2 = extendZeroProd (r + 1) (n + 1)
          (P.deriv k c (ExtSimplex.stepTime w z.1.1.2.2, (y.1.1, y.1.2.1), a) (v, b)) := by
    rintro z ⟨hbox, -⟩ y a hp v hv b
    obtain ⟨e, he⟩ := P.exists_sum_frame (k := k) (c := c)
        (ExtSimplex.stepTime w z.1.1.2.2) y a hv b
    exact ⟨((z.1.1, extendZeroProd (r + 1) (n + 1) _),
        TotalSpace.mk' _ PUnit.unit (WithLp.toLp 2 e)),
      ⟨hbox, y, a, hp, congrArg (extendZeroProd (r + 1) (n + 1)) he.symm⟩, rfl, rfl⟩
  refine ⟨⟨fun z hz h0 => ?_, fun i j z hz h0 h₁ h₂ => ?_⟩, fun z hz _ => ?_⟩
  · obtain ⟨-, y, a, hp, -⟩ := id hz
    obtain ⟨z', hz', hpt, hvec⟩ := key z hz y a hp 0 (Submodule.zero_mem _) 1
    refine ⟨z', hz', hpt, ?_⟩
    rw [hvec]
    simp [extendZeroProd, extendZero, deriv_apply]
  · obtain ⟨hbox, y, a, hp, -⟩ := id hz
    have ht : (P.pos k c (ExtSimplex.stepTime w z.1.1.2.2, (y.1.1, y.1.2.1), a)).2 =
        z.1.1.2.1 := (congrArg Prod.snd hp).symm
    have hx : (P.pos k c (ExtSimplex.stepTime w z.1.1.2.2, (y.1.1, y.1.2.1), a)).1 0 = 0 := by
      rw [congrArg Prod.fst hp] at h0
      simpa [extendZeroProd, extendZero] using h0
    rw [BdryChart.moving_a, ← ht] at h₁
    rw [BdryChart.moving_b, ← ht] at h₂
    obtain ⟨v, hv, b, hb, hb'⟩ := h.cut_wall i j _ (hw _)
      (y.1.1, y.1.2.1) ((atVertex_fst y.1).symm ▸ y.2) a (ht.symm ▸ hbox) hx h₁ h₂
    rw [atVertex_fst] at hv
    obtain ⟨z', hz', hpt, hvec⟩ := key z hz y a hp v hv b
    refine ⟨z', hz', hpt, ?_, fun m hm => ?_⟩
    · rw [hvec]
      simpa [extendZeroProd, extendZero] using hb
    · rw [hvec]
      exact hb' m hm
  · obtain ⟨-, y, a, -, hvec⟩ := id hz
    rw [hvec]
    show SignType.sign (frameCoord z (Fin.last n)) = SignType.sign ((extendZero (r + 1) _) 0)
    simp only [extendZero, Nat.zero_lt_succ, dif_pos]
    exact congrArg _ (P.sum_frame_zero k c _ _ fun i => frameCoord z i).symm

/-- The cell of a pushed product over moving intervals: the part of its graph in the
half-space. -/
def cell (h : P.IsCell k c σ T J J') (w : Fin (l + 1) → ℝ)
    (hw : ∀ s, ExtSimplex.stepTime w s ∈ T) : StableFrBdryTuple n (n + 1) 1 kk l :=
  ⟨⟨(BdryChart.moving J J' w,
      fun _ => P.graph k c σ w J J' ∩ GraphInf.halfSpace _ _ (n + 1) l),
    ⟨⟨(BdryChart.moving J J' w, fun _ => P.graph k c σ w J J'),
      ⟨r + 1, fun _ => exists_strSimplex h w hw⟩, Subsingleton.pairwise⟩, rfl,
      fun _ => (isTransverse_graph h w hw).1, fun _ => rfl⟩⟩,
    fun _ z hz h0 => (isTransverse_graph h w hw).2 z hz.1 h0⟩

/-- Cells pull back to cells along maps of vertex sets. -/
theorem cell_spatial (h : P.IsCell k c σ T J J') (w : Fin (l + 1) → ℝ)
    (hw : ∀ s, ExtSimplex.stepTime w s ∈ T) (f : Fin (l' + 1) → Fin (l + 1))
    (hf : ∀ s, ExtSimplex.stepTime (w ∘ f) s ∈ T) :
    (cell h w hw).spatial f = cell h (w ∘ f) hf := by
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun _ => ?_)))
  · refine (IntSimplex.conv_spatial f w _ _).trans ?_
    exact congrArg₂ (IntSimplex.conv (w ∘ f)) (IntSimplex.spatial_comp f _ (J i)).symm
      (IntSimplex.spatial_comp f _ (J' i)).symm
  · ext z
    simp only [cell, StableFrBdryTuple.spatial, StableBdryTuple.spatial, graph, Set.mem_preimage,
      Set.mem_inter_iff, Set.mem_ofPred_eq, GraphInf.map, TotalInf.map, GraphInf.halfSpace,
      ExtSimplex.stepTime_map, frameCoord]

/-- A cell cut down to selected intervals is a cell. -/
theorem cell_reindex (h : P.IsCell k c σ T J J') (w : Fin (l + 1) → ℝ)
    (hw : ∀ s, ExtSimplex.stepTime w s ∈ T) (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) :
    (cell h w hw).reindex g = cell (h.reindex g) w hw := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ => ?_)))
  ext z
  have hb : z.1.1.2 ∈ boxFamily (fun i => (BdryChart.moving J J' w i).reindex (g i)) ↔
      z.1.1.2.1 ∈ BdryChart.box (fun i => (J i).reindex (g i)) (fun i => (J' i).reindex (g i))
        (ExtSimplex.stepTime w z.1.1.2.2) :=
    BdryChart.mem_boxFamily_moving (J := fun i => (J i).reindex (g i))
      (J' := fun i => (J' i).reindex (g i))
  constructor
  · rintro ⟨⟨⟨_, hp⟩, hhalf⟩, hbox⟩
    exact ⟨⟨hb.1 hbox, hp⟩, hhalf⟩
  · rintro ⟨⟨hbox, hp⟩, hhalf⟩
    exact ⟨⟨⟨BdryChart.mem_box_of_reindex g (BdryChart.stepTime_mem_Icc _) hbox, hp⟩, hhalf⟩,
      hb.2 hbox⟩

/-- Cells of the same pushed product agree when their moving intervals do. -/
theorem cell_congr {T' : Set ℝ} {I I' : ∀ i, IntSimplex (kk i) 0} (h : P.IsCell k c σ T J J')
    (h' : P.IsCell k c σ T' I I') (w : Fin (l + 1) → ℝ)
    (hw : ∀ s, ExtSimplex.stepTime w s ∈ T) (hw' : ∀ s, ExtSimplex.stepTime w s ∈ T')
    (hI : BdryChart.moving J J' w = BdryChart.moving I I' w) :
    cell h w hw = cell h' w hw' := by
  refine Subtype.ext (Subtype.ext (Prod.ext hI (funext fun _ => Set.ext fun z => ?_)))
  have hb : z.1.1.2.1 ∈ BdryChart.box J J' (ExtSimplex.stepTime w z.1.1.2.2) ↔
      z.1.1.2.1 ∈ BdryChart.box I I' (ExtSimplex.stepTime w z.1.1.2.2) := by
    rw [← BdryChart.mem_boxFamily_moving (q := z.1.1.2), hI, BdryChart.mem_boxFamily_moving]
  exact ⟨fun h => ⟨⟨hb.1 h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨hb.2 h.1.1, h.1.2⟩, h.2⟩⟩

/-- The cells at the two ends of a pushed product are joined by an edge. -/
theorem π₀_mk_cell_eq {L : Fin (n + 1) → SimplexCategory} {I I' : ∀ i, IntSimplex (L i).len 0}
    (h : P.IsCell k c σ (Set.Icc 0 1) I I') :
    SSet.π₀.mk (X := ((freeBoundaryBord n).obj (1 : ℕ)).obj (op L))
        (cell h (fun _ : Fin 1 => 0) fun _ => BdryChart.stepTime_mem_Icc _) =
      SSet.π₀.mk (cell h (fun _ : Fin 1 => (1 : ℝ)) fun _ => BdryChart.stepTime_mem_Icc _) := by
  refine SSet.π₀.sound (SSet.Edge.mk
    (X := ((freeBoundaryBord n).obj (1 : ℕ)).obj (op L))
    (cell h ![(0 : ℝ), 1] fun _ => BdryChart.stepTime_mem_Icc _) ?_ ?_)
  · refine (cell_spatial h _ _ _ fun _ => BdryChart.stepTime_mem_Icc _).trans ?_
    congr 1
    exact funext fun j => by fin_cases j; rfl
  · refine (cell_spatial h _ _ _ fun _ => BdryChart.stepTime_mem_Icc _).trans ?_
    congr 1
    exact funext fun j => by fin_cases j; rfl

/-- A combination of the pushed frame at the time `0`. -/
theorem sum_frame_at_zero (y : (Fin r → ℝ) × (Fin n → ℝ)) (a : ℝ)
    (v : Fin n → (Fin r → ℝ) × (Fin n → ℝ)) (e : Fin (n + 1) → ℝ) :
    ∑ i, e i • P.frame k c (0, y, a) v i =
      (Fin.cons (e (Fin.last n)) (∑ i, e i.castSucc • v i).1,
        k.insertNth (e (Fin.last n)) (∑ i, e i.castSucc • v i).2) := by
  simp only [frame, ← map_smul, deriv_apply, zero_mul, neg_zero, zero_smul, add_zero]
  simp only [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · cases i using Fin.cases <;> simp [Prod.fst_sum, Finset.sum_apply]
  · cases i using k.succAboveCases <;> simp [Prod.snd_sum, Finset.sum_apply]

/-- At the time `0` the pushed product is the product with a half-interval. -/
theorem cell_zero_eq {L : Fin (n + 1) → SimplexCategory}
    (p : (((freeBoundaryBord n).obj (1 : ℕ)).obj (op L)) _⦋0⦌)
    {I' : ∀ i, IntSimplex (L i).len 0}
    (hp : ∀ z, z ∈ p.1.1.2 0 ↔
      0 ≤ z.1.1.1 0 ∧ z.1.1.2 ∈ boxFamily p.1.1.1 ∧ z.1.1.1 0 = z.1.1.2.1 k - c ∧
        z.1.2.1 0 = z.1.2.2 k ∧ GraphInf.lastCoord z = z.1.2.2 k ∧
          dropHalfInterval k z ∈ σ.graphInf)
    (h : P.IsCell k c σ T p.1.1.1 I')
    (hw : ∀ s, ExtSimplex.stepTime (fun _ : Fin 1 => (0 : ℝ)) s ∈ T) :
    cell h (fun _ : Fin 1 => 0) hw = p := by
  refine Subtype.ext (Subtype.ext (Prod.ext (BdryChart.moving_zero _ _) (funext fun β => ?_)))
  obtain rfl : β = 0 := Subsingleton.elim _ _
  ext z
  rw [hp]
  show (_ ∧ _) ∧ 0 ≤ z.1.1.1 0 ↔ _
  have hbox : z.1.1.2.1 ∈ BdryChart.box p.1.1.1 I' (ExtSimplex.stepTime (fun _ => 0) z.1.1.2.2) ↔
      z.1.1.2 ∈ boxFamily p.1.1.1 := by
    rw [← BdryChart.mem_boxFamily_moving (q := z.1.1.2), BdryChart.moving_zero]
  simp only [ExtSimplex.stepTime_zero] at hbox ⊢
  constructor
  · rintro ⟨⟨hb, y, a, hpt, hv⟩, hhalf⟩
    rw [sum_frame_at_zero] at hv
    have hx : z.1.1.1 = shiftInf (a - c) (extendZero r y.1.1) := by
      rw [← extendZero_cons]
      simpa [extendZeroProd, pos] using congrArg Prod.fst hpt
    have ht : z.1.1.2.1 = k.insertNth a y.1.2.1 := by
      simpa [extendZeroProd, pos] using congrArg Prod.snd hpt
    have hv₁ : z.1.2.1 = shiftInf (frameCoord z (Fin.last n))
        (extendZero r (∑ i, frameCoord z i.castSucc • Fold.frame σ y i).1) := by
      rw [← extendZero_cons]
      exact congrArg Prod.fst hv
    have hv₂ : z.1.2.2 = k.insertNth (frameCoord z (Fin.last n))
        (∑ i, frameCoord z i.castSucc • Fold.frame σ y i).2 := congrArg Prod.snd hv
    refine ⟨hhalf, hbox.1 hb, ?_, ?_, ?_, (mem_graphInf_iff σ _).2 ⟨y, ?_, ?_⟩⟩
    · rw [hx, ht, shiftInf_zero, Fin.insertNth_apply_same]
    · rw [hv₁, hv₂, shiftInf_zero, Fin.insertNth_apply_same]
    · rw [hv₂, Fin.insertNth_apply_same]
      rfl
    · refine Prod.ext (funext fun i => congrFun hx (i + 1)) (Prod.ext ?_ (Subsingleton.elim _ _))
      exact (congrArg (Fin.removeNth k) ht).trans (Fin.removeNth_insertNth _ _ _)
    · refine Prod.ext (funext fun i => congrFun hv₁ (i + 1)) ?_
      exact (congrArg (Fin.removeNth k) hv₂).trans (Fin.removeNth_insertNth _ _ _)
  · rintro ⟨hhalf, hb, hx0, hv0, hlast, hdrop⟩
    obtain ⟨y, hy, hyv⟩ := (mem_graphInf_iff σ _).1 hdrop
    refine ⟨⟨hbox.2 hb, y, z.1.1.2.1 k, ?_, ?_⟩, hhalf⟩
    · refine Prod.ext (funext fun i => ?_) ?_
      · show z.1.1.1 i = extendZero (r + 1) (Fin.cons _ _) i
        rw [extendZero_cons]
        cases i with
        | zero => simp [hx0, shiftInf_zero]
        | succ i => exact congrFun (congrArg Prod.fst hy) i
      · show z.1.1.2.1 = k.insertNth _ (_ + (0 : ℝ) • _)
        rw [zero_smul, add_zero]
        exact (Fin.insertNth_self_removeNth k z.1.1.2.1).symm.trans
          (congrArg (fun u : TotalInf n 0 => k.insertNth (α := fun _ => ℝ) (z.1.1.2.1 k)
              u.2.1) hy :)
    · rw [sum_frame_at_zero]
      refine Prod.ext (funext fun i => ?_) ?_
      · show z.1.2.1 i = extendZero (r + 1) (Fin.cons _ _) i
        rw [extendZero_cons]
        cases i with
        | zero => exact hv0.trans hlast.symm
        | succ i => exact congrFun (congrArg Prod.fst hyv) i
      · refine (Fin.insertNth_self_removeNth k z.1.2.2).symm.trans ?_
        exact congrArg₂ (fun a u => k.insertNth (α := fun _ => ℝ) a u) hlast.symm
          (congrArg Prod.snd hyv)

end Push

end HigherFusion
