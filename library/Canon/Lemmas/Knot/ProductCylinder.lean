/-
The product cylinder over a locally flat link of the three-sphere is locally flat.
-/
import Canon.Lemmas.Knot.GreatCircleCylinder

/-!
# The product cylinder over a locally flat link

Let `A` be a subset of the unit sphere `S³` of `ℝ⁴` that is locally flat of dimension one: every
point of `A` has an open neighbourhood `V` in `S³` with a homeomorphism of `V` onto the hyperplane
`v₃ = 0` of `ℝ⁴` that carries `A ∩ V` onto the line `v₁ = v₂ = v₃ = 0`. Then an embedding with
range `A × [0, 1]` in `S³ × [0, 1]` is a locally flat embedding relative to the boundary
`S³ × {0, 1}` (`ProductCylinder.isLocallyFlatEmbedding_of_range`): the charts are the products of
the charts of `A` with charts of the interval.
-/

namespace ProductCylinder

open Set Topology GreatCircleCylinder

/-- The hyperplane `v₃ = 0` of `ℝ⁴`, a copy of `ℝ³`. -/
abbrev Edge : Type := {v : EuclideanSpace ℝ (Fin 4) // v 3 = 0}

/-- The point `(a, b, c, 0)` of the hyperplane `v₃ = 0`. -/
noncomputable def mk3 (a b c : ℝ) : Edge := ⟨WithLp.toLp 2 ![a, b, c, 0], rfl⟩

/-- A point of the hyperplane `v₃ = 0` is given by its first three coordinates. -/
lemma mk3_coords (w : Edge) : mk3 (w.1 0) (w.1 1) (w.1 2) = w := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact w.2.symm

/-- A map into the hyperplane given by three continuous coordinates is continuous. -/
lemma continuous_mk3 {Y : Type*} [TopologicalSpace Y] {f₀ f₁ f₂ : Y → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous fun y => mk3 (f₀ y) (f₁ y) (f₂ y) :=
  Continuous.subtype_mk (continuous_vec4 h₀ h₁ h₂ continuous_const) _

variable {V : Set S3}

/-- A coordinate of a chart is continuous along a continuous map into its domain. -/
lemma continuous_chart_coord (g : V ≃ₜ Edge) {Y : Type*} [TopologicalSpace Y] {f : Y → S3}
    (hf : Continuous f) (hV : ∀ y, f y ∈ V) (j : Fin 4) :
    Continuous fun y => (g ⟨f y, hV y⟩).1 j :=
  (continuous_v j).comp (continuous_subtype_val.comp (g.continuous.comp (hf.subtype_mk hV)))

/-- A chart that carries `A ∩ V` onto the line `v₁ = v₂ = 0` of the hyperplane detects `A`. -/
lemma mem_iff_of_image {A : Set S3} {g : V ≃ₜ Edge}
    (hg : g '' {u | (u : S3) ∈ A} = {w | w.1 1 = 0 ∧ w.1 2 = 0}) (y : V) :
    (y : S3) ∈ A ↔ (g y).1 1 = 0 ∧ (g y).1 2 = 0 := by
  have h : g y ∈ g '' {u : V | (u : S3) ∈ A} ↔ y ∈ {u : V | (u : S3) ∈ A} :=
    g.injective.mem_set_image
  rw [hg] at h
  exact h.symm

/-- The open set `V × (0, 1)` of `S³ × [0, 1]`. -/
def Uint (V : Set S3) : Set (S3 × unitInterval) :=
  {p | p.1 ∈ V ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}

/-- The set `V × (0, 1)` is open. -/
lemma isOpen_Uint (hV : IsOpen V) : IsOpen (Uint V) :=
  (hV.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_t).inter (isOpen_lt continuous_t continuous_const))

/-- The chart of `V × (0, 1)` onto `ℝ⁴`: `(x, t) ↦ (a, lo t, b, c)` with `(a, b, c, 0)` the image
of `x` under the chart `g` of `V`. -/
noncomputable def hint (g : V ≃ₜ Edge) : Uint V ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun u := WithLp.toLp 2 ![(g ⟨u.1.1, u.2.1⟩).1 0, lo u.1.2, (g ⟨u.1.1, u.2.1⟩).1 1,
    (g ⟨u.1.1, u.2.1⟩).1 2]
  invFun v := ⟨((g.symm (mk3 (v 0) (v 2) (v 3))).1, ⟨sg (v 1), (sg_pos _).le, (sg_lt_one _).le⟩),
    (g.symm (mk3 (v 0) (v 2) (v 3))).2, sg_pos _, sg_lt_one _⟩
  left_inv u := by
    obtain ⟨⟨x, t⟩, hx, ht0, ht1⟩ := u
    refine Subtype.ext (Prod.ext ?_ (Subtype.ext (sg_lo ht0 ht1)))
    show ((g.symm (mk3 ((g ⟨x, hx⟩).1 0) ((g ⟨x, hx⟩).1 1) ((g ⟨x, hx⟩).1 2))).1 : S3) = x
    rw [mk3_coords, g.symm_apply_apply]
  right_inv v := by
    have e : g ⟨(g.symm (mk3 (v 0) (v 2) (v 3))).1, (g.symm (mk3 (v 0) (v 2) (v 3))).2⟩ =
        mk3 (v 0) (v 2) (v 3) := g.apply_symm_apply _
    refine PiLp.ext fun i => ?_
    fin_cases i
    · show (g ⟨_, _⟩).1 0 = v 0
      rw [e]
      rfl
    · exact lo_sg _
    · show (g ⟨_, _⟩).1 1 = v 2
      rw [e]
      rfl
    · show (g ⟨_, _⟩).1 2 = v 3
      rw [e]
      rfl
  continuous_toFun := by
    have hf : Continuous fun u : Uint V => (u : S3 × unitInterval).1 :=
      continuous_fst.comp continuous_subtype_val
    exact continuous_vec4 (continuous_chart_coord g hf (fun u => u.2.1) 0)
      (continuous_lo (continuous_t.comp continuous_subtype_val) (fun u => u.2.2.1)
        (fun u => u.2.2.2))
      (continuous_chart_coord g hf (fun u => u.2.1) 1)
      (continuous_chart_coord g hf (fun u => u.2.1) 2)
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.prodMk
      (continuous_subtype_val.comp (g.symm.continuous.comp
        (continuous_mk3 (continuous_v 0) (continuous_v 2) (continuous_v 3))))
      (Continuous.subtype_mk (continuous_sg.comp (continuous_v 1)) _)) _

/-- The interior chart carries the cylinder over `A` onto the plane `v₂ = v₃ = 0`. -/
lemma hint_image {A : Set S3} (g : V ≃ₜ Edge)
    (hg : g '' {u | (u : S3) ∈ A} = {w | w.1 1 = 0 ∧ w.1 2 = 0}) :
    hint g '' {u | (u : S3 × unitInterval) ∈ {q : S3 × unitInterval | q.1 ∈ A}} =
      {v | v 2 = 0 ∧ v 3 = 0} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_iff_of_image hg ⟨u.1.1, u.2.1⟩).1 hu
  · rintro ⟨h₂, h₃⟩
    refine ⟨(hint g).symm v, ?_, (hint g).apply_symm_apply v⟩
    show ((g.symm (mk3 (v 0) (v 2) (v 3))).1 : S3) ∈ A
    rw [mem_iff_of_image hg, g.apply_symm_apply, h₂, h₃]
    exact ⟨rfl, rfl⟩

/-- The open set `V × [0, 1)` of `S³ × [0, 1]`. -/
def U₀ (V : Set S3) : Set (S3 × unitInterval) := {p | p.1 ∈ V ∧ (p.2 : ℝ) < 1}

/-- The set `V × [0, 1)` is open. -/
lemma isOpen_U₀ (hV : IsOpen V) : IsOpen (U₀ V) :=
  (hV.preimage continuous_fst).inter (isOpen_lt continuous_t continuous_const)

/-- The chart of `V × [0, 1)` onto the half-space: `(x, t) ↦ (a, b, c, t / (1 - t))`. -/
noncomputable def h₀ (g : V ≃ₜ Edge) : U₀ V ≃ₜ {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} where
  toFun u := ⟨WithLp.toLp 2 ![(g ⟨u.1.1, u.2.1⟩).1 0, (g ⟨u.1.1, u.2.1⟩).1 1,
      (g ⟨u.1.1, u.2.1⟩).1 2, (u.1.2 : ℝ) / (1 - u.1.2)],
    div_nonneg (unitInterval.nonneg _) (sub_pos.2 u.2.2).le⟩
  invFun v := ⟨((g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).1,
      ⟨v.1 3 / (1 + v.1 3), div_nonneg v.2 (by linarith [v.2]),
        (div_le_one (by linarith [v.2])).2 (by linarith)⟩),
    (g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).2, (div_lt_one (by linarith [v.2])).2 (by linarith)⟩
  left_inv u := by
    obtain ⟨⟨x, t⟩, hx, ht⟩ := u
    have ht' : (t : ℝ) < 1 := ht
    have hd : 1 - (t : ℝ) ≠ 0 := (sub_pos.2 ht').ne'
    refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
    · show ((g.symm (mk3 ((g ⟨x, hx⟩).1 0) ((g ⟨x, hx⟩).1 1) ((g ⟨x, hx⟩).1 2))).1 : S3) = x
      rw [mk3_coords, g.symm_apply_apply]
    · show (t : ℝ) / (1 - t) / (1 + (t : ℝ) / (1 - t)) = t
      field_simp
      ring
  right_inv v := by
    have hw : 0 < 1 + v.1 3 := by linarith [v.2]
    have e : g ⟨(g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).1,
        (g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).2⟩ = mk3 (v.1 0) (v.1 1) (v.1 2) :=
      g.apply_symm_apply _
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · show (g ⟨_, _⟩).1 0 = v.1 0
      rw [e]
      rfl
    · show (g ⟨_, _⟩).1 1 = v.1 1
      rw [e]
      rfl
    · show (g ⟨_, _⟩).1 2 = v.1 2
      rw [e]
      rfl
    · show v.1 3 / (1 + v.1 3) / (1 - v.1 3 / (1 + v.1 3)) = v.1 3
      field_simp
      ring
  continuous_toFun := by
    have hf : Continuous fun u : U₀ V => (u : S3 × unitInterval).1 :=
      continuous_fst.comp continuous_subtype_val
    have ht := continuous_t.comp (continuous_subtype_val (p := fun p => p ∈ U₀ V))
    exact Continuous.subtype_mk (continuous_vec4 (continuous_chart_coord g hf (fun u => u.2.1) 0)
      (continuous_chart_coord g hf (fun u => u.2.1) 1)
      (continuous_chart_coord g hf (fun u => u.2.1) 2)
      (ht.div (continuous_const.sub ht) fun u => (sub_pos.2 u.2.2).ne')) _
  continuous_invFun := by
    have hc : ∀ i, Continuous fun v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} => v.1 i :=
      fun i => (continuous_v i).comp continuous_subtype_val
    exact Continuous.subtype_mk (Continuous.prodMk
      (continuous_subtype_val.comp (g.symm.continuous.comp (continuous_mk3 (hc 0) (hc 1) (hc 2))))
      (Continuous.subtype_mk ((hc 3).div (continuous_const.add (hc 3))
        fun v => (add_pos_of_pos_of_nonneg one_pos v.2).ne') _)) _

/-- The chart at `t = 0` carries the cylinder over `A` onto the surface `v₁ = v₂ = 0`. -/
lemma h₀_image {A : Set S3} (g : V ≃ₜ Edge)
    (hg : g '' {u | (u : S3) ∈ A} = {w | w.1 1 = 0 ∧ w.1 2 = 0}) :
    h₀ g '' {u | (u : S3 × unitInterval) ∈ {q : S3 × unitInterval | q.1 ∈ A}} =
      {v | v.1 1 = 0 ∧ v.1 2 = 0} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_iff_of_image hg ⟨u.1.1, u.2.1⟩).1 hu
  · rintro ⟨h₁, h₂⟩
    refine ⟨(h₀ g).symm v, ?_, (h₀ g).apply_symm_apply v⟩
    show ((g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).1 : S3) ∈ A
    rw [mem_iff_of_image hg, g.apply_symm_apply, h₁, h₂]
    exact ⟨rfl, rfl⟩

/-- The chart at `t = 0` carries the boundary `S³ × {0, 1}` onto the hyperplane `v₃ = 0`. -/
lemma h₀_boundary (g : V ≃ₜ Edge) :
    h₀ g '' {u | (u : S3 × unitInterval) ∈ {x : S3 × unitInterval | x.2 = 0 ∨ x.2 = 1}} =
      {v | v.1 3 = 0} := by
  ext v
  constructor
  · rintro ⟨⟨⟨x, t⟩, hx, ht⟩, hB, rfl⟩
    have ht' : (t : ℝ) < 1 := ht
    show (t : ℝ) / (1 - t) = 0
    rcases hB with h | h
    · have h' : (t : ℝ) = 0 := congrArg Subtype.val h
      rw [h', zero_div]
    · have h' : (t : ℝ) = 1 := congrArg Subtype.val h
      linarith
  · intro hv
    have hv' : v.1 3 = 0 := hv
    refine ⟨(h₀ g).symm v, Or.inl (Subtype.ext ?_), (h₀ g).apply_symm_apply v⟩
    show v.1 3 / (1 + v.1 3) = 0
    rw [hv', zero_div]

/-- The open set `V × (0, 1]` of `S³ × [0, 1]`. -/
def U₁ (V : Set S3) : Set (S3 × unitInterval) := {p | p.1 ∈ V ∧ 0 < (p.2 : ℝ)}

/-- The set `V × (0, 1]` is open. -/
lemma isOpen_U₁ (hV : IsOpen V) : IsOpen (U₁ V) :=
  (hV.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_t)

/-- The chart of `V × (0, 1]` onto the half-space: `(x, t) ↦ (a, b, c, (1 - t) / t)`. -/
noncomputable def h₁ (g : V ≃ₜ Edge) : U₁ V ≃ₜ {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} where
  toFun u := ⟨WithLp.toLp 2 ![(g ⟨u.1.1, u.2.1⟩).1 0, (g ⟨u.1.1, u.2.1⟩).1 1,
      (g ⟨u.1.1, u.2.1⟩).1 2, (1 - (u.1.2 : ℝ)) / u.1.2],
    div_nonneg (sub_nonneg.2 (unitInterval.le_one _)) u.2.2.le⟩
  invFun v := ⟨((g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).1,
      ⟨1 / (1 + v.1 3), div_nonneg zero_le_one (by linarith [v.2]),
        (div_le_one (by linarith [v.2])).2 (by linarith [v.2])⟩),
    (g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).2, div_pos one_pos (by linarith [v.2])⟩
  left_inv u := by
    obtain ⟨⟨x, t⟩, hx, ht⟩ := u
    have ht' : 0 < (t : ℝ) := ht
    refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
    · show ((g.symm (mk3 ((g ⟨x, hx⟩).1 0) ((g ⟨x, hx⟩).1 1) ((g ⟨x, hx⟩).1 2))).1 : S3) = x
      rw [mk3_coords, g.symm_apply_apply]
    · show 1 / (1 + (1 - (t : ℝ)) / t) = t
      field_simp
      ring
  right_inv v := by
    have hw : 0 < 1 + v.1 3 := by linarith [v.2]
    have e : g ⟨(g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).1,
        (g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).2⟩ = mk3 (v.1 0) (v.1 1) (v.1 2) :=
      g.apply_symm_apply _
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · show (g ⟨_, _⟩).1 0 = v.1 0
      rw [e]
      rfl
    · show (g ⟨_, _⟩).1 1 = v.1 1
      rw [e]
      rfl
    · show (g ⟨_, _⟩).1 2 = v.1 2
      rw [e]
      rfl
    · show (1 - 1 / (1 + v.1 3)) / (1 / (1 + v.1 3)) = v.1 3
      field_simp
      ring
  continuous_toFun := by
    have hf : Continuous fun u : U₁ V => (u : S3 × unitInterval).1 :=
      continuous_fst.comp continuous_subtype_val
    have ht := continuous_t.comp (continuous_subtype_val (p := fun p => p ∈ U₁ V))
    exact Continuous.subtype_mk (continuous_vec4 (continuous_chart_coord g hf (fun u => u.2.1) 0)
      (continuous_chart_coord g hf (fun u => u.2.1) 1)
      (continuous_chart_coord g hf (fun u => u.2.1) 2)
      ((continuous_const.sub ht).div ht fun u => u.2.2.ne')) _
  continuous_invFun := by
    have hc : ∀ i, Continuous fun v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3} => v.1 i :=
      fun i => (continuous_v i).comp continuous_subtype_val
    exact Continuous.subtype_mk (Continuous.prodMk
      (continuous_subtype_val.comp (g.symm.continuous.comp (continuous_mk3 (hc 0) (hc 1) (hc 2))))
      (Continuous.subtype_mk (continuous_const.div (continuous_const.add (hc 3))
        fun v => (add_pos_of_pos_of_nonneg one_pos v.2).ne') _)) _

/-- The chart at `t = 1` carries the cylinder over `A` onto the surface `v₁ = v₂ = 0`. -/
lemma h₁_image {A : Set S3} (g : V ≃ₜ Edge)
    (hg : g '' {u | (u : S3) ∈ A} = {w | w.1 1 = 0 ∧ w.1 2 = 0}) :
    h₁ g '' {u | (u : S3 × unitInterval) ∈ {q : S3 × unitInterval | q.1 ∈ A}} =
      {v | v.1 1 = 0 ∧ v.1 2 = 0} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_iff_of_image hg ⟨u.1.1, u.2.1⟩).1 hu
  · rintro ⟨hb, hc⟩
    refine ⟨(h₁ g).symm v, ?_, (h₁ g).apply_symm_apply v⟩
    show ((g.symm (mk3 (v.1 0) (v.1 1) (v.1 2))).1 : S3) ∈ A
    rw [mem_iff_of_image hg, g.apply_symm_apply, hb, hc]
    exact ⟨rfl, rfl⟩

/-- The chart at `t = 1` carries the boundary `S³ × {0, 1}` onto the hyperplane `v₃ = 0`. -/
lemma h₁_boundary (g : V ≃ₜ Edge) :
    h₁ g '' {u | (u : S3 × unitInterval) ∈ {x : S3 × unitInterval | x.2 = 0 ∨ x.2 = 1}} =
      {v | v.1 3 = 0} := by
  ext v
  constructor
  · rintro ⟨⟨⟨x, t⟩, hx, ht⟩, hB, rfl⟩
    have ht' : 0 < (t : ℝ) := ht
    show (1 - (t : ℝ)) / t = 0
    rcases hB with h | h
    · have h' : (t : ℝ) = 0 := congrArg Subtype.val h
      linarith
    · have h' : (t : ℝ) = 1 := congrArg Subtype.val h
      rw [h', sub_self, zero_div]
  · intro hv
    have hv' : v.1 3 = 0 := hv
    refine ⟨(h₁ g).symm v, Or.inr (Subtype.ext ?_), (h₁ g).apply_symm_apply v⟩
    show 1 / (1 + v.1 3) = 1
    rw [hv', add_zero, div_one]

/-- An embedding with range `A × [0, 1]` in `S³ × [0, 1]`, for a subset `A` of `S³` that is locally
flat of dimension one, is a locally flat embedding relative to the boundary `S³ × {0, 1}`. -/
theorem isLocallyFlatEmbedding_of_range {T : Type*} [TopologicalSpace T] {A : Set S3}
    {c : T → S3 × unitInterval} (hc : IsEmbedding c) (hr : range c = {q | q.1 ∈ A})
    (hA : ∀ x ∈ A, ∃ V : Set S3, IsOpen V ∧ x ∈ V ∧ ∃ g : V ≃ₜ Edge,
      g '' {u | (u : S3) ∈ A} = {w | w.1 1 = 0 ∧ w.1 2 = 0}) :
    IsLocallyFlatEmbedding {x : S3 × unitInterval | x.2 = 0 ∨ x.2 = 1} c := by
  refine ⟨hc, ?_⟩
  rw [hr]
  intro p hp
  obtain ⟨V, hV, hxV, g, hg⟩ := hA p.1 hp
  refine ⟨fun hp' => ?_, fun hp' => ?_⟩
  · have h0 : 0 < (p.2 : ℝ) := lt_of_le_of_ne (unitInterval.nonneg _)
      fun h => hp' (Or.inl (Subtype.ext h.symm))
    have h1 : (p.2 : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one _)
      fun h => hp' (Or.inr (Subtype.ext h))
    exact ⟨Uint V, isOpen_Uint hV, ⟨hxV, h0, h1⟩, hint g, hint_image g hg⟩
  · rcases hp' with h | h
    · have h1 : (p.2 : ℝ) < 1 := by
        rw [h]
        norm_num
      exact ⟨U₀ V, isOpen_U₀ hV, ⟨hxV, h1⟩, h₀ g, h₀_image g hg, h₀_boundary g⟩
    · have h0 : 0 < (p.2 : ℝ) := by
        rw [h]
        norm_num
      exact ⟨U₁ V, isOpen_U₁ hV, ⟨hxV, h0⟩, h₁ g, h₁_image g hg, h₁_boundary g⟩

end ProductCylinder
