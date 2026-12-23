import Canon.Lemmas.HigherFusion.Ribbon.Examples.Maps.Choices

/-!
# Maps of a cell are maps of its grid

The box of a cell is read on its grid by ramps over the gaps between the intervals, each interval
going to a vertex.  With the placement of the grid by middle choices this is a homotopy
equivalence between the maps of the cell and those of the grid.

## Main results

* `HigherFusion.MapsExample.isEquivalence_evaluate`: reading at the middle choice is an
  equivalence of fundamental groupoids.
-/

open CategoryTheory Set HigherBord Simplicial Topology
open scoped unitInterval ContinuousMap

noncomputable section

namespace HigherFusion.MapsExample

variable {k d : ℕ} (T : IntSimplex k d)

/-- The ramp over the gap after an interval, at a point. -/
def ramp (j : Fin k) (x : ℝ) (s : ExtSimplex d) : ℝ :=
  projIcc 0 1 zero_le_one ((x - T.b j.castSucc s) / (T.a j.succ s - T.b j.castSucc s))

/-- The ramps, continued by `1` before and `0` after. -/
def ramps (x : ℝ) (s : ExtSimplex d) : Fin (k + 2) → ℝ :=
  Fin.cons 1 (Fin.snoc (fun j => ramp T j x s) 0)

variable {T} (hT : ∀ j j', j < j' → ∀ s, T.b j s < T.a j' s)
include hT

/-- A gap has positive width. -/
theorem gap_pos (j : Fin k) (s : ExtSimplex d) : 0 < T.a j.succ s - T.b j.castSucc s :=
  sub_pos.2 (hT _ _ (Fin.castSucc_lt_succ (i := j)) s)

/-- Before the gap the ramp is `0`. -/
theorem ramp_eq_zero {j : Fin k} {x : ℝ} {s : ExtSimplex d} (h : x ≤ T.b j.castSucc s) :
    ramp T j x s = 0 := by
  rw [ramp, projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
    (gap_pos hT j s).le)]

/-- After the gap the ramp is `1`. -/
theorem ramp_eq_one {j : Fin k} {x : ℝ} {s : ExtSimplex d} (h : T.a j.succ s ≤ x) :
    ramp T j x s = 1 := by
  rw [ramp, projIcc_of_right_le _ ((one_le_div (gap_pos hT j s)).2 (sub_le_sub_right h _))]

/-- The ramps decrease. -/
theorem ramps_succ_le (x : ℝ) (s : ExtSimplex d) (j : Fin (k + 1)) :
    ramps T x s j.succ ≤ ramps T x s j.castSucc := by
  have h₀ : ∀ i : Fin k, 0 ≤ ramp T i x s ∧ ramp T i x s ≤ 1 := fun i =>
    ⟨(projIcc 0 1 zero_le_one _).2.1, (projIcc 0 1 zero_le_one _).2.2⟩
  induction j using Fin.cases with
  | zero =>
    simp only [ramps, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero]
    induction (0 : Fin (k + 1)) using Fin.lastCases with
    | last => simp
    | cast i => simpa using (h₀ i).2
  | succ i =>
    simp only [ramps, Fin.cons_succ, Fin.castSucc_succ, Fin.snoc_castSucc]
    induction hi : i.succ using Fin.lastCases with
    | last => simpa using (h₀ i).1
    | cast i' =>
      simp only [Fin.snoc_castSucc]
      rcases le_or_gt x (T.b i'.castSucc s) with h | h
      · rw [ramp_eq_zero hT h]
        exact (h₀ i).1
      · rw [ramp_eq_one hT (j := i) (hi ▸ ((T.lt _ s).trans h).le)]
        exact (h₀ i').2

/-- The reading of a point on the simplex. -/
def readPoint (x : ℝ) (s : ExtSimplex d) : Simplex k :=
  ⟨fun j => ramps T x s j.castSucc - ramps T x s j.succ,
    fun j => sub_nonneg.2 (ramps_succ_le hT x s j), by
      rw [Finset.sum_sub_distrib, Fin.sum_univ_succ fun j => ramps T x s j.castSucc,
        Fin.sum_univ_castSucc fun j => ramps T x s j.succ]
      simp [ramps]⟩

/-- A point of an interval is read at its vertex. -/
theorem readPoint_of_mem {x : ℝ} {s : ExtSimplex d} {j : Fin (k + 1)}
    (h : T.a j s ≤ x ∧ x ≤ T.b j s) : readPoint hT x s = stdSimplex.vertex j := by
  have key : ∀ i : Fin (k + 2), ramps T x s i = if (i : ℕ) ≤ j then 1 else 0 := by
    intro i
    induction i using Fin.cases with
    | zero => simp [ramps]
    | succ i =>
      simp only [ramps, Fin.cons_succ, Fin.val_succ]
      induction i using Fin.lastCases with
      | last => simp [(Nat.lt_succ_of_le (Fin.is_le j)).not_ge]
      | cast i =>
        rw [Fin.snoc_castSucc]
        simp only [Fin.val_castSucc]
        split_ifs with hij
        · exact ramp_eq_one hT ((T.a_mono _ _ (Fin.le_def.2 (by simpa using hij)) s).trans h.1)
        · exact ramp_eq_zero hT (h.2.trans (T.b_mono _ _ (Fin.le_def.2 (by simp; omega)) s))
  refine stdSimplex.ext (funext fun i => ?_)
  change ramps T x s i.castSucc - ramps T x s i.succ = (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ) i
  rw [key, key, Pi.single_apply]
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- The reading is continuous. -/
theorem continuous_readPoint :
    Continuous fun p : ℝ × ExtSimplex d => readPoint hT p.1 p.2 := by
  have hr : ∀ i : Fin (k + 2), Continuous fun p : ℝ × ExtSimplex d => ramps T p.1 p.2 i := by
    intro i
    induction i using Fin.cases with
    | zero => simp only [ramps, Fin.cons_zero]; fun_prop
    | succ i =>
      simp only [ramps, Fin.cons_succ]
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; fun_prop
      | cast i =>
        simp only [Fin.snoc_castSucc, ramp]
        refine continuous_subtype_val.comp' (continuous_projIcc.comp' ?_)
        refine Continuous.div₀ (continuous_fst.sub ?_) (Continuous.sub ?_ ?_)
          fun p => (gap_pos hT i p.2).ne'
        all_goals
          refine Continuous.comp' (Cell.continuous_of_isSmooth ?_) continuous_snd
        exacts [T.smooth_b _, T.smooth_a _, T.smooth_b _]
  exact Continuous.subtype_mk (continuous_pi fun j => (hr _).sub (hr _)) _

/-- The reading, as a continuous map. -/
def readMap : C(ℝ × ExtSimplex d, Simplex k) :=
  ⟨fun p => readPoint hT p.1 p.2, continuous_readPoint hT⟩

/-- A point of an interval is read at its vertex by the continuous map. -/
theorem readMap_of_mem {x : ℝ} {s : ExtSimplex d} {j : Fin (k + 1)}
    (h : T.a j s ≤ x ∧ x ≤ T.b j s) : readMap hT (x, s) = stdSimplex.vertex j :=
  readPoint_of_mem hT h

omit hT

variable {X : Type} [TopologicalSpace X] (o : X) (J : BoxCell)

/-- A coordinate of a point of the box, with its parameter. -/
def coordinate (i : Fin 3) : C(Box J.cell, ℝ × ExtSimplex J.cell.dim) :=
  ((ContinuousMap.eval i).prodMap (ContinuousMap.id _)).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The intervals of a cell are separated. -/
theorem separated_intervals (i : Fin 3) :
    ∀ j j', j < j' → ∀ s, (J.cell.I i).b j s < (J.cell.I i).a j' s :=
  fun _ _ h s => J.cell.separated i h s

/-- One direction of the box read on a simplex. -/
def readDirection (i : Fin 3) : C(Box J.cell, Simplex (J.cell.len i)) :=
  (readMap (separated_intervals J i)).comp (coordinate J i)

/-- A point over an interval is read at its vertex. -/
theorem readDirection_of_mem (i : Fin 3) {x : Box J.cell} {j : Fin (J.cell.len i + 1)}
    (h : (J.cell.I i).a j x.1.2 ≤ x.1.1 i ∧ x.1.1 i ≤ (J.cell.I i).b j x.1.2) :
    readDirection J i x = stdSimplex.vertex j :=
  readMap_of_mem (separated_intervals J i) h

/-- The box of a cell read on its grid. -/
def readBox : C(Box J.cell, GridPoint J) :=
  (readDirection J 0).prodMk (readDirection J 1)

/-- Outside the strand region a point is read over the vertices. -/
theorem readBox_mem {x : Box J.cell} (hx : x ∈ outside J.cell) :
    readBox J x ∈ overVertices _ (vertices (J.cell.len 1)) := by
  by_contra h
  refine hx ⟨x.2, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact h (Or.inl ⟨j, (readDirection_of_mem J 0 hj).symm⟩)
  · rintro ⟨j, hj⟩
    exact h (Or.inr ⟨j, (readDirection_of_mem J 1 hj).symm⟩)

/-- The grid placed by the middle choice at a parameter. -/
def placeMiddle : C(ExtSimplex J.cell.dim × GridPoint J, Box J.cell) :=
  (place (𝟙 J)).comp ((middleAt (𝟙 J)).prodMap (ContinuousMap.id _))

/-- It keeps the parts. -/
theorem placeMiddle_mem (s : ExtSimplex J.cell.dim) {p : GridPoint J}
    (hp : p ∈ overVertices _ (vertices (J.cell.len 1))) :
    placeMiddle J (s, p) ∈ outside J.cell :=
  place_mem_outside _ _ _ hp

/-- Maps of the grid, as maps of the cell. -/
def unread : C(GridMaps X o ⦋J.cell.len 0⦌ ⦋J.cell.len 1⦌, CellMaps X o J.cell) :=
  PointedMaps.pre (readBox J) fun _ hx => readBox_mem J hx

/-- The placed grid over a fixed parameter. -/
def placeAt (s : ExtSimplex J.cell.dim) : C(GridPoint J, Box J.cell) :=
  (placeMiddle J).comp ((ContinuousMap.const _ s).prodMk (ContinuousMap.id _))

/-- Placing a read point is homotopic to the identity, keeping the parts. -/
theorem homotopic_unread_place :
    ((unread o J).comp (PointedMaps.pre (X := X) (placeAt J (ExtSimplex.vertex 0))
      fun _ hp => placeMiddle_mem J _ hp)).Homotopic (ContinuousMap.id _) := by
  let Φ : C(Box J.cell, Box J.cell) :=
    (placeMiddle J).comp ((⟨fun x => x.1.2, by fun_prop⟩ : C(Box J.cell, _)).prodMk (readBox J))
  let Ψ : C(Box J.cell, Box J.cell) := (placeAt J (ExtSimplex.vertex 0)).comp (readBox J)
  have hΦ : MapsTo Φ (outside J.cell) (outside J.cell) := fun x hx =>
    placeMiddle_mem J _ (readBox_mem J hx)
  have hΨ : MapsTo Ψ (outside J.cell) (outside J.cell) := fun x hx =>
    placeMiddle_mem J _ (readBox_mem J hx)
  let H₁ : Ψ.Homotopy Φ :=
    { toFun := fun p => placeMiddle J (paramLine p.1 (ExtSimplex.vertex 0) p.2.1.2, readBox J p.2)
      continuous_toFun := (placeMiddle J).continuous.comp' (Continuous.prodMk
        (Continuous.subtype_mk (by fun_prop) _) ((readBox J).continuous.comp' continuous_snd))
      map_zero_left := fun x => by
        have e : paramLine 0 (ExtSimplex.vertex 0) x.1.2 = ExtSimplex.vertex 0 :=
          Subtype.ext (by simp [paramLine])
        simp only [Icc.coe_zero, e]
        rfl
      map_one_left := fun x => by
        have e : paramLine 1 (ExtSimplex.vertex 0) x.1.2 = x.1.2 :=
          Subtype.ext (by simp [paramLine])
        simp only [Icc.coe_one, e]
        rfl }
  have hmem : ∀ (r : I) (x : Box J.cell),
      (((1 - (r : ℝ)) • (Φ x).1.1 + (r : ℝ) • x.1.1, x.1.2) : SpacePoint J.cell.dim) ∈
        boxFamily J.cell.I := fun r x i =>
    (convex_Ioo _ _) ((Φ x).2 i) (x.2 i) (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel 1 _)
  let H₂ : Φ.Homotopy (ContinuousMap.id _) :=
    { toFun := fun p => ⟨_, hmem p.1 p.2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.prodMk (Continuous.add
        ((continuous_const.sub (continuous_subtype_val.comp' continuous_fst)).smul
          ((continuous_fst.comp continuous_subtype_val).comp'
            (Φ.continuous.comp' continuous_snd)))
        ((continuous_subtype_val.comp' continuous_fst).smul
          ((continuous_fst.comp continuous_subtype_val).comp' continuous_snd)))
        ((continuous_snd.comp continuous_subtype_val).comp' continuous_snd)) _
      map_zero_left := fun x => Subtype.ext (Prod.ext (by simp) rfl)
      map_one_left := fun x => Subtype.ext (Prod.ext (by simp) rfl) }
  have e : (unread o J).comp (PointedMaps.pre (X := X) (placeAt J (ExtSimplex.vertex 0))
      fun _ hp => placeMiddle_mem J _ hp) = PointedMaps.pre (o := o) Ψ hΨ := rfl
  rw [e]
  refine ContinuousMap.Homotopic.trans (g := PointedMaps.pre (o := o) Φ hΦ)
    ⟨PointedMaps.homotopyPre H₁ fun r x hx => placeMiddle_mem J _ (readBox_mem J hx)⟩
    ⟨PointedMaps.homotopyPre (hψ := mapsTo_id _) H₂ fun r x hx => ?_⟩
  intro ht
  refine hx ⟨x.2, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    refine ht.2.1 ⟨j, ?_⟩
    have hp : (Φ x).1.1 0 ∈ Icc ((J.cell.I 0).a j x.1.2) ((J.cell.I 0).b j x.1.2) := by
      change ∑ i, readDirection J 0 x i * (middleAt (𝟙 J) x.1.2).1.2.1 0 i ∈ _
      rw [readDirection_of_mem J 0 hj, sum_vertex_mul]
      exact Ioo_subset_Icc_self (((middleAt (𝟙 J)) x.1.2).2.1 0 j)
    exact (convex_Icc _ _) hp hj (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel 1 _)
  · rintro ⟨j, hj⟩
    refine ht.2.2 ⟨j, ?_⟩
    have hp : (Φ x).1.1 1 ∈ Icc ((J.cell.I 1).a j x.1.2) ((J.cell.I 1).b j x.1.2) := by
      change ∑ i, readDirection J 1 x i * (middleAt (𝟙 J) x.1.2).1.2.1 1 i ∈ _
      rw [readDirection_of_mem J 1 hj, sum_vertex_mul]
      exact Ioo_subset_Icc_self (((middleAt (𝟙 J)) x.1.2).2.1 1 j)
    exact (convex_Icc _ _) hp hj (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel 1 _)

/-- Reading a placed point is homotopic to the identity, keeping the parts. -/
theorem homotopic_place_unread :
    ((PointedMaps.pre (X := X) (o := o) (placeAt J (ExtSimplex.vertex 0))
      fun _ hp => placeMiddle_mem J _ hp).comp (unread o J)).Homotopic (ContinuousMap.id _) := by
  let φ : C(GridPoint J, GridPoint J) := (readBox J).comp (placeAt J (ExtSimplex.vertex 0))
  let H : φ.Homotopy (ContinuousMap.id _) :=
    { toFun := fun p => (between p.1 (φ p.2).1 p.2.1, between p.1 (φ p.2).2 p.2.2)
      continuous_toFun := (continuous_between continuous_fst (by fun_prop) (by fun_prop)).prodMk
        (continuous_between continuous_fst (by fun_prop) (by fun_prop))
      map_zero_left := fun p => Prod.ext (between_zero _ _) (between_zero _ _)
      map_one_left := fun p => Prod.ext (between_one _ _) (between_one _ _) }
  have hφ : MapsTo φ (overVertices _ (vertices (J.cell.len 1)))
      (overVertices (J.cell.len 0) (vertices (J.cell.len 1))) :=
    fun p hp => readBox_mem J (placeMiddle_mem J _ hp)
  have e : (PointedMaps.pre (X := X) (o := o) (placeAt J (ExtSimplex.vertex 0))
      fun _ hp => placeMiddle_mem J _ hp).comp (unread o J) = PointedMaps.pre φ hφ := rfl
  rw [e]
  refine ⟨PointedMaps.homotopyPre (hψ := mapsTo_id _) H fun r p hp => ?_⟩
  rcases hp with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine Or.inl ⟨j, ?_⟩
    change _ = between r (readDirection J 0 (placeAt J (ExtSimplex.vertex 0) p)) p.1
    rw [readDirection_of_mem J 0 (j := j), ← hj, between_self]
    change _ ≤ ∑ i, p.1 i * (middle (𝟙 J)).1.2.1 0 i ∧
      ∑ i, p.1 i * (middle (𝟙 J)).1.2.1 0 i ≤ _
    rw [← hj, sum_vertex_mul]
    exact Ioo_subset_Icc_self (((middleAt (𝟙 J)) (ExtSimplex.vertex 0)).2.1 0 j)
  · refine Or.inr ⟨j, ?_⟩
    change _ = between r (readDirection J 1 (placeAt J (ExtSimplex.vertex 0) p)) p.2
    rw [readDirection_of_mem J 1 (j := j), ← hj, between_self]
    change _ ≤ ∑ i, p.2 i * (middle (𝟙 J)).1.2.1 1 i ∧
      ∑ i, p.2 i * (middle (𝟙 J)).1.2.1 1 i ≤ _
    rw [← hj, sum_vertex_mul]
    exact Ioo_subset_Icc_self (((middleAt (𝟙 J)) (ExtSimplex.vertex 0)).2.1 1 j)

/-- **Reading at the middle choice is an equivalence of fundamental groupoids.** -/
theorem isEquivalence_evaluate :
    (FundamentalGroupoid.map ((evaluate (X := X) o (𝟙 J)).comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (middle (𝟙 J)))))).IsEquivalence :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    ({ toFun := PointedMaps.pre (X := X) (placeAt J (ExtSimplex.vertex 0))
        fun _ hp => placeMiddle_mem J _ hp
       invFun := unread o J
       left_inv := homotopic_unread_place o J
       right_inv := homotopic_place_unread o J } :
      CellMaps X o J.cell ≃ₕ GridMaps X o ⦋J.cell.len 0⦌ ⦋J.cell.len 1⦌)).isEquivalence_functor

end HigherFusion.MapsExample

end
