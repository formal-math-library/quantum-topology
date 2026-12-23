/-
The angles of pairs at the corners of triangles.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.EdgeCancel
import Canon.Lemmas.FurtherTheory.RegionGleam.LiftProduct
import Canon.Lemmas.FurtherTheory.RegionGleam.ParityWings

/-!
# Angles at the corners

In a chart a pair of points off the polyhedron, ordered by a path between them, has as angle
minus twice the argument of the first normal coordinate less the turning along the path, and a
pair on the boundary, with one point chosen, has the angle `0` or `-2 π` as the chosen point is
the first lift or not.  The signed turning along a side plus the difference of the angles at its
ends is then the same in all charts modulo `4 π`.

## Main definitions and results

* `FurtherTheory.RegionGleam.vertexAngle`, `FurtherTheory.RegionGleam.labelAngle`: the angles.
* `FurtherTheory.RegionGleam.IsPairPath`: a path between the two points of a pair.
* `FurtherTheory.RegionGleam.IsSheetChart.exists_angle_interior`: a side off the boundary.
* `FurtherTheory.RegionGleam.IsSheetChart.exists_angle_boundary`: a side from a boundary point.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open Complex (segTurn)
open scoped Real

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- The turning of the normal coordinate along a curve. -/
def normalArgTurn {E : Type*} (g : (Fin 4 → ℝ) → E) (γ : unitInterval → E) : ℝ :=
  (Complex.logChange fun t => normalCoord (cubeCoord g (γ t))).im

/-- The angle of a pair of points off the polyhedron joined by a path. -/
def vertexAngle {E : Type*} (g : (Fin 4 → ℝ) → E) (p : unitInterval → E) : ℝ :=
  -(2 * Complex.arg (normalCoord (cubeCoord g (p 0)))) - normalArgTurn g p

open scoped Classical in
/-- The angle of a boundary pair with a chosen point: `0` for the lift `l`, else `-2 π`. -/
def labelAngle {E T : Type*} (g : (Fin 4 → ℝ) → E) (l : T → Fin 4 → ℝ) (z : T) (e : E) : ℝ :=
  if g (l z) = e then 0 else -(2 * π)

/-- A path in `U` off `Y` between the two points of a pair. -/
structure IsPairPath {F : Type*} [TopologicalSpace F] (U Y : Set F) (P : Sym2 F)
    (p : unitInterval → F) : Prop where
  continuous : Continuous p
  mem : ∀ t, p t ∈ U ∧ p t ∉ Y
  pair : P = s(p 0, p 1)

/-- A path of a pair stays one in a larger set. -/
theorem IsPairPath.mono {F : Type*} [TopologicalSpace F] {U V Y : Set F} {P : Sym2 F}
    {p : unitInterval → F} (h : IsPairPath U Y P p) (hUV : U ⊆ V) : IsPairPath V Y P p :=
  { h with mem := fun t => ⟨hUV (h.mem t).1, (h.mem t).2⟩ }

/-- The sign of a real number is an integer. -/
theorem exists_int_sign (D : ℝ) : ∃ z : ℤ, (z : ℝ) = Real.sign D := by
  rcases Real.sign_apply_eq D with e | e | e
  exacts [⟨-1, by simp [e]⟩, ⟨0, by simp [e]⟩, ⟨1, by simp [e]⟩]

/-- The sign of a determinant as an integer. -/
theorem exists_int_ite (d : ℝ) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ (m : ℝ) = if 0 < d then 1 else -1 := by
  by_cases h : 0 < d
  exacts [⟨1, Or.inl rfl, by simp [h]⟩, ⟨-1, Or.inr rfl, by simp [h]⟩]

/-- Signed values that agree up to the sign and a multiple of `4 π` agree modulo `4 π`. -/
theorem exists_signed_eq {d D D' A A' : ℝ} (hd : d ≠ 0) (hD : D' = d * D) {m : ℤ}
    (hm : m = 1 ∨ m = -1) (hmd : (m : ℝ) = if 0 < d then 1 else -1) {n : ℤ}
    (h : A' - m * A = n * (4 * π)) :
    ∃ j : ℤ, Real.sign D' * A' - Real.sign D * A = j * (4 * π) := by
  obtain ⟨z, hz⟩ := exists_int_sign D
  refine ⟨z * m * n, ?_⟩
  have hm2 : (m : ℝ) * m = 1 := by rcases hm with rfl | rfl <;> norm_num
  rw [hD, sign_det_mul hd, ← hmd, ← hz]
  push_cast
  linear_combination (z * m : ℝ) * h + (z * A : ℝ) * hm2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3} {O O' : Set E} {N N' : Set (Fin k → ℝ)}
  {v w x : Fin k → ℝ} {a a' : (Fin k → ℝ) →ᴬ[ℝ] ℂ} {U : Set E}

/-- A point off the polyhedron over the core has a nonzero normal coordinate. -/
theorem IsSidePatch.normalCoord_ne (h : IsSidePatch ω X g κ O) {e : E}
    (he : e ∈ O ∩ W.space ∩ coreRegion g κ) (heX : e ∉ X) : normalCoord (cubeCoord g e) ≠ 0 :=
  sideValue_eq_normalCoord he.2 1 ▸ h.sideValue_ne he.1 heX abs_one

/-- Over the core the product of two curves turns as the two curves. -/
theorem IsSidePatch.bridgeTurn_eq_normalArgTurn (h : IsSidePatch ω X g κ O)
    {α β : unitInterval → E} (hα : Continuous α) (hβ : Continuous β)
    (hαm : ∀ t, α t ∈ O ∩ W.space ∩ coreRegion g κ ∧ α t ∉ X)
    (hβm : ∀ t, β t ∈ O ∩ W.space ∩ coreRegion g κ ∧ β t ∉ X) :
    bridgeTurn g α β = normalArgTurn g α + normalArgTurn g β := by
  have hc : ∀ {γ : unitInterval → E}, Continuous γ → (∀ t, γ t ∈ O ∩ W.space) →
      Continuous fun t => normalCoord (cubeCoord g (γ t)) := fun hγ hm =>
    continuous_normalCoord.comp ((h.continuousOn_coord.mono h.inter_subset_image).comp_continuous
      hγ hm)
  rw [bridgeTurn, normalArgTurn, normalArgTurn, ← Complex.add_im,
    ← Complex.logChange_mul (γ := fun t => normalCoord (cubeCoord g (α t)))
      (γ' := fun t => normalCoord (cubeCoord g (β t)))
      (hc hα fun t => (hαm t).1.1) (fun t => h.normalCoord_ne (hαm t).1 (hαm t).2)
      (hc hβ fun t => (hβm t).1.1) (fun t => h.normalCoord_ne (hβm t).1 (hβm t).2)]
  rfl

/-- **The law over the core.**  The normal turning follows the law, and the excess of the argument
in the second chart over `m` times that in the first, less the function, changes by full turns. -/
theorem IsSidePatch.exists_core_law (h : IsSidePatch ω X g κ O) (h' : IsSidePatch ω X g' κ' O')
    {σ τ : ℝ} {m : ℤ} {Λ : E → ℝ} (hl : TurnLaw g g' κ κ' σ τ m U Λ) (hσ : |σ| = 1)
    {γ : unitInterval → E} (hγ : Continuous γ)
    (hmem : ∀ t, (γ t ∈ U ∧ γ t ∈ O ∩ W.space ∩ coreRegion g κ ∧
      γ t ∈ O' ∩ W.space ∩ coreRegion g' κ') ∧ γ t ∉ X) :
    normalArgTurn g' γ = m * normalArgTurn g γ + (Λ (γ 1) - Λ (γ 0)) ∧
      ∃ n : ℤ, (Complex.arg (normalCoord (cubeCoord g' (γ 1))) -
          m * Complex.arg (normalCoord (cubeCoord g (γ 1))) - Λ (γ 1)) -
        (Complex.arg (normalCoord (cubeCoord g' (γ 0))) -
          m * Complex.arg (normalCoord (cubeCoord g (γ 0))) - Λ (γ 0)) = n * (2 * π) := by
  have e := hl.turn γ hγ fun t =>
    ⟨(hmem t).1.1, h.sideValue_ne (hmem t).1.2.1.1 (hmem t).2 hσ⟩
  have e1 : sideTurn g' κ' τ γ = normalArgTurn g' γ := by
    simp only [sideTurn, normalArgTurn, sideValue_eq_normalCoord (hmem _).1.2.2.2]
  have e2 : sideTurn g κ σ γ = normalArgTurn g γ := by
    simp only [sideTurn, normalArgTurn, sideValue_eq_normalCoord (hmem _).1.2.1.2]
  rw [e1, e2] at e
  refine ⟨e, ?_⟩
  have hc : ∀ {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E}, IsSidePatch ω X g κ O →
      (∀ t, γ t ∈ O ∩ W.space) → Continuous fun t => normalCoord (cubeCoord g (γ t)) :=
    fun hp hm => continuous_normalCoord.comp
      ((hp.continuousOn_coord.mono hp.inter_subset_image).comp_continuous hγ hm)
  obtain ⟨n, hn⟩ := exists_turn_eq (hc h fun t => (hmem t).1.2.1.1)
    fun t => h.normalCoord_ne (hmem t).1.2.1 (hmem t).2
  obtain ⟨n', hn'⟩ := exists_turn_eq (hc h' fun t => (hmem t).1.2.2.1)
    fun t => h'.normalCoord_ne (hmem t).1.2.2 (hmem t).2
  refine ⟨m * n - n', ?_⟩
  rw [normalArgTurn, hn', normalArgTurn, hn] at e
  push_cast
  linear_combination e

namespace IsSheetChart

/-- **The angles along a side off the boundary.** -/
theorem exists_angle_interior (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hind : AffineIndependent ℝ ![v, w, x]) (hsub : convexHull ℝ {v, w, x} ⊆ N ∩ N')
    (ha : EqOn (sheetParam g f) a (convexHull ℝ {v, w, x}))
    (ha' : EqOn (sheetParam g' f) a' (convexHull ℝ {v, w, x}))
    (hAB : Disjoint (sidePart v w x) (C.boundary 2).space) {P : (Fin k → ℝ) → ℝ → Sym2 E}
    (hP : ∀ z ∈ segment ℝ v w, IsPushOffAt W.space X C.space (C.boundary 2).space f P z) :
    ∃ U : Set E, U ∈ 𝓝[W.space] f v ∧ U ∈ 𝓝[W.space] f w ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ p q : unitInterval → E, IsPairPath U X (P v s) p → IsPairPath U X (P w s) q →
        ∃ n : ℤ, Real.sign (paramDet g' f v w x) *
            (segTurn (fun z => pairProduct g' (P z s)) v w + vertexAngle g' q - vertexAngle g' p) -
          Real.sign (paramDet g f v w x) *
            (segTurn (fun z => pairProduct g (P z s)) v w + vertexAngle g q - vertexAngle g p) =
          n * (4 * π) := by
  classical
  obtain ⟨hA, hAc, ⟨z₀, hz₀, -, hint⟩, b, hb, hparam, hdet⟩ :=
    hc.exists_sidePart hc' hind hsub ha ha'
  have hAN := (sidePart_subset (v := v) (w := w) (x := x)).trans hsub
  obtain ⟨m, hm, hmd⟩ := exists_int_ite (LinearMap.det b.linear)
  obtain ⟨U₀, Λ, -, hU₀, hn, hl, -⟩ := hc.exists_laws hc' h (η := 1) hA hAN hAc
    (fun z hz => hc.sidesMatch_of_notMem_boundary hc' h (hAN hz).1 (hAN hz).2
      (disjoint_left.1 hAB hz) 1) hz₀ (disjoint_left.1 hAB hz₀) hint b hb hparam
  rw [← hmd] at hl
  set U := U₀ ∩ (coreRegion g κ ∩ coreRegion g' κ')
  have hUn : ∀ z ∈ sidePart v w x, U ∈ 𝓝[W.space] f z := fun z hz => inter_mem (hn z hz)
    (inter_mem (hc.coreRegion_mem_nhds h (hAN hz).1 (disjoint_left.1 hAB hz))
      (hc'.coreRegion_mem_nhds h (hAN hz).2 (disjoint_left.1 hAB hz)))
  have hseg : segment ℝ v w ⊆ sidePart v w x := segment_subset_sidePart
  have hvs : IsCompact (segment ℝ v w) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hsC : segment ℝ v w ⊆ C.space :=
    (hseg.trans hAN).trans (inter_subset_left.trans hc.subset)
  refine ⟨U, hUn v (hseg (left_mem_segment ℝ v w)), hUn w (hseg (right_mem_segment ℝ v w)), ?_⟩
  filter_upwards [eventually_lifts hvs hsC hP, eventually_pair_forall hvs hsC hP
    (p := fun _ e => e ∈ U) fun z hz => tendsto_snd.eventually (hUn z (hseg hz))]
    with s hlift hmem p q hp hq
  obtain ⟨α, β, hα, hβ, he⟩ :=
    exists_lift_segment (P := P) (subset_rfl : segment ℝ v w ⊆ _) hlift
  have hin : ∀ {e : E}, e ∈ U ∧ e ∉ X → (e ∈ U₀ ∧ e ∈ O ∩ W.space ∩ coreRegion g κ ∧
      e ∈ O' ∩ W.space ∩ coreRegion g' κ') ∧ e ∉ X := fun {e} he => ⟨⟨he.1.1,
    ⟨⟨(hU₀ he.1.1).1.1, (hU₀ he.1.1).2⟩, he.1.2.1⟩,
      ⟨(hU₀ he.1.1).1.2, (hU₀ he.1.1).2⟩, he.1.2.2⟩, he.2⟩
  have hm' : ∀ t, (α t ∈ U ∧ α t ∉ X) ∧ β t ∈ U ∧ β t ∉ X := fun t => by
    have hz : (1 - (t : ℝ)) • v + (t : ℝ) • w ∈ segment ℝ v w :=
      ⟨1 - (t : ℝ), t, sub_nonneg.2 t.2.2, t.2.1, by ring, rfl⟩
    have key : ∀ e ∈ P ((1 - (t : ℝ)) • v + (t : ℝ) • w) s, e ∈ U ∧ e ∉ X := fun e he' =>
      ⟨(hmem _ hz e he').1, fun hX => disjoint_left.1 hAB (hseg hz) ((hmem _ hz e he').2.2.1 hX)⟩
    exact ⟨key _ (he t ▸ Sym2.mem_mk_left _ _), key _ (he t ▸ Sym2.mem_mk_right _ _)⟩
  obtain ⟨ea, na, hna⟩ := hc.patch.exists_core_law hc'.patch hl abs_one hα fun t => hin (hm' t).1
  obtain ⟨eb, nb, hnb⟩ := hc.patch.exists_core_law hc'.patch hl abs_one hβ fun t => hin (hm' t).2
  obtain ⟨ep, np, hnp⟩ :=
    hc.patch.exists_core_law hc'.patch hl abs_one hp.continuous fun t => hin (hp.mem t)
  obtain ⟨eq, nq, hnq⟩ :=
    hc.patch.exists_core_law hc'.patch hl abs_one hq.continuous fun t => hin (hq.mem t)
  have hv : s(α 0, β 0) = s(p 0, p 1) := by
    rw [← hp.pair, ← he 0]; simp
  have hw : s(α 1, β 1) = s(q 0, q 1) := by
    rw [← hq.pair, ← he 1]; simp
  rw [hdet]
  rw [segTurn_pairProduct_eq he, segTurn_pairProduct_eq he,
    hc'.patch.bridgeTurn_eq_normalArgTurn hα hβ (fun t => ⟨(hin (hm' t).1).1.2.2, (hm' t).1.2⟩)
      (fun t => ⟨(hin (hm' t).2).1.2.2, (hm' t).2.2⟩),
    hc.patch.bridgeTurn_eq_normalArgTurn hα hβ (fun t => ⟨(hin (hm' t).1).1.2.1, (hm' t).1.2⟩)
      (fun t => ⟨(hin (hm' t).2).1.2.1, (hm' t).2.2⟩), vertexAngle, vertexAngle, vertexAngle,
    vertexAngle]
  rcases Sym2.eq_iff.1 hv with ⟨v0, v1⟩ | ⟨v0, v1⟩ <;>
    rcases Sym2.eq_iff.1 hw with ⟨w0, w1⟩ | ⟨w0, w1⟩ <;>
      simp only [v0, v1, w0, w1] at hna hnb ea eb
  · exact exists_signed_eq hb rfl hm hmd (n := -na)
      (by push_cast; linear_combination ea + eb + -eq + ep - 2 * hna)
  · exact exists_signed_eq hb rfl hm hmd (n := -(na - nq))
      (by push_cast; linear_combination ea + eb + -eq + ep - 2 * hna + 2 * hnq)
  · exact exists_signed_eq hb rfl hm hmd (n := -(na + np))
      (by push_cast; linear_combination ea + eb + -eq + ep - 2 * hna - 2 * hnp)
  · exact exists_signed_eq hb rfl hm hmd (n := -(na + np - nq))
      (by push_cast; linear_combination ea + eb + -eq + ep - 2 * hna - 2 * hnp + 2 * hnq)

/-- **The angles along a side from a boundary point.** -/
theorem exists_angle_boundary (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hind : AffineIndependent ℝ ![v, w, x]) (hsub : convexHull ℝ {v, w, x} ⊆ N ∩ N')
    (ha : EqOn (sheetParam g f) a (convexHull ℝ {v, w, x}))
    (ha' : EqOn (sheetParam g' f) a' (convexHull ℝ {v, w, x}))
    (hvB : v ∈ (C.boundary 2).space) (hAB : sidePart v w x ∩ (C.boundary 2).space ⊆ {v})
    (hwv : w ≠ v) {P : (Fin k → ℝ) → ℝ → Sym2 E}
    (hP : ∀ z ∈ segment ℝ v w, IsPushOffAt W.space X C.space (C.boundary 2).space f P z)
    {M M' : Set (Fin k → ℝ)} (hM : M ∈ 𝓝[C.space] v) (hM' : M' ∈ 𝓝[C.space] v)
    (hsM : segment ℝ v w ⊆ M) (hsM' : segment ℝ v w ⊆ M') {ε ε' : ℝ}
    {l₁ l₂ l₁' l₂' : (Fin k → ℝ) × ℝ → Fin 4 → ℝ} (hl : IsSideLift C f P g κ M ε l₁ l₂)
    (hl' : IsSideLift C f P g' κ' M' ε' l₁' l₂') :
    ∃ U : Set E, U ∈ 𝓝[W.space] f w ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ (e : E) (q : unitInterval → E), e ∈ P v s → IsPairPath U X (P w s) q →
        ∃ n : ℤ, Real.sign (paramDet g' f v w x) *
            (segTurn (liftProduct κ' l₁' l₂' s) v w + vertexAngle g' q -
              labelAngle g' l₁' (v, s) e) -
          Real.sign (paramDet g f v w x) *
            (segTurn (liftProduct κ l₁ l₂ s) v w + vertexAngle g q - labelAngle g l₁ (v, s) e) =
          n * (4 * π) := by
  classical
  obtain ⟨hA, hAc, ⟨z₀, hz₀, hz₀v, hint⟩, b, hb, hparam, hdet⟩ :=
    hc.exists_sidePart hc' hind hsub ha ha'
  have hAN := (sidePart_subset (v := v) (w := w) (x := x)).trans hsub
  have hseg : segment ℝ v w ⊆ sidePart v w x := segment_subset_sidePart
  have hvA := hseg (left_mem_segment ℝ v w)
  have hwA := hseg (right_mem_segment ℝ v w)
  have hnotB : ∀ {z}, z ∈ sidePart v w x → z ≠ v → z ∉ (C.boundary 2).space :=
    fun hz hne hzB => hne (hAB ⟨hz, hzB⟩)
  obtain ⟨η, hη₁, hmatch⟩ := hc.exists_sidesMatch hc' h (hAN hvA).1 (hAN hvA).2 hvB
  have hη : η = 1 ∨ η = -1 := abs_eq (zero_le_one (α := ℝ)) |>.1 hη₁
  obtain ⟨m, hm, hmd⟩ := exists_int_ite (LinearMap.det b.linear)
  obtain ⟨U₀, Λ, Λ', hU₀, hn, hΛ, hΛ'⟩ := hc.exists_laws hc' h hA hAN hAc (η := η)
    (fun z hz => by
      by_cases hzv : z = v
      · exact hzv ▸ hmatch
      · exact hc.sidesMatch_of_notMem_boundary hc' h (hAN hz).1 (hAN hz).2 (hnotB hz hzv) η)
    hz₀ (hnotB hz₀ hz₀v) hint b hb hparam
  rw [← hmd] at hΛ hΛ'
  -- the constant along the side
  obtain ⟨K, hK⟩ := hc.exists_lawDiff hc' h (hAN hwA).1 (hAN hwA).2 (hnotB hwA hwv) (hn w hwA)
    hΛ hΛ'
  obtain ⟨M₀, hM₀, V₀, hV₀, hwing⟩ := hc.exists_wing_difference hc' h (hAN hvA).1 (hAN hvA).2 hvB
    hη hmatch hU₀ (hn v hvA) hΛ hΛ'
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap v w t ∈ segment ℝ v w ∧
      AffineMap.lineMap v w t ≠ v := fun t ht => by
    refine ⟨segment_eq_image_lineMap ℝ v w ▸ mem_image_of_mem _ ⟨ht.1.le, ht.2⟩, fun e => ?_⟩
    rw [AffineMap.lineMap_apply_module'] at e
    have h0 : t • (w - v) = 0 := by simpa using e
    rcases smul_eq_zero.1 h0 with h1 | h1
    exacts [ht.1.ne' h1, hwv (sub_eq_zero.1 h1)]
  have hKv : ∀ e₀ ∈ V₀ ∩ X, ∀ e₁ ∈ V₀ ∩ X, sideValue g κ 1 e₀ ≠ 0 →
      sideValue g κ (-1) e₁ ≠ 0 → Λ e₀ - Λ' e₁ = K := by
    intro e₀ he₀ e₁ he₁ h0 h1
    have hlim : Tendsto (fun t : ℝ => AffineMap.lineMap v w t) (𝓝[>] 0) (𝓝[C.space] v) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((AffineMap.lineMap_continuous (R := ℝ)).tendsto' 0 v
        (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact hc.subset (hAN (hseg (hpt t ht).1)).1
    obtain ⟨t, ht, ht'⟩ :=
      ((hlim.eventually_mem hM₀).and (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    have hS : IsPreconnected ((fun t : ℝ => AffineMap.lineMap v w t) '' Ioc 0 1) :=
      isPreconnected_Ioc.image _ AffineMap.lineMap_continuous.continuousOn
    have hw' := hc.lawDiff_of_isPreconnected hc' h hΛ hΛ' hS (fun y hy => by
        obtain ⟨t, ht, rfl⟩ := hy
        exact ⟨(hAN (hseg (hpt t ht).1)).1, (hAN (hseg (hpt t ht).1)).2,
          hnotB (hseg (hpt t ht).1) (hpt t ht).2, hn _ (hseg (hpt t ht).1)⟩)
      (mem_image_of_mem _ ht') (z := w) ⟨1, right_mem_Ioc.2 zero_lt_one, by simp⟩
      (hwing _ ht (hnotB (hseg (hpt t ht').1) (hpt t ht').2) e₀ he₀ e₁ he₁ h0 h1)
    obtain ⟨e, he, h1', h2'⟩ := ((hc.frequently_notMem h (hAN hwA).1
      (hnotB hwA hwv)).and_eventually (hw'.and hK)).exists
    exact (h1' he).symm.trans (h2' he)
  set U := U₀ ∩ (coreRegion g κ ∩ coreRegion g' κ') ∩ {e | e ∉ X → Λ e - Λ' e = K}
  have hUw : U ∈ 𝓝[W.space] f w := inter_mem (inter_mem (hn w hwA) (inter_mem
    (hc.coreRegion_mem_nhds h (hAN hwA).1 (hnotB hwA hwv))
    (hc'.coreRegion_mem_nhds h (hAN hwA).2 (hnotB hwA hwv)))) hK
  have hvs : IsCompact (segment ℝ v w) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hsC : segment ℝ v w ⊆ C.space :=
    (hseg.trans hAN).trans (inter_subset_left.trans hc.subset)
  have hvC : ({v} : Set (Fin k → ℝ)) ⊆ C.space :=
    singleton_subset_iff.2 (hsC (left_mem_segment ℝ v w))
  have hwC : ({w} : Set (Fin k → ℝ)) ⊆ C.space :=
    singleton_subset_iff.2 (hsC (right_mem_segment ℝ v w))
  obtain ⟨δ₀, hδ₀, hd⟩ := exists_not_isDiag_near (hP v (left_mem_segment ℝ v w))
  obtain ⟨δ, hδ, hlab⟩ := hc.exists_labels hc' h hl hl' hM hM' (hAN hvA).1 (hAN hvA).2 hvB hη
    hmatch hδ₀ hd
  refine ⟨U, hUw, ?_⟩
  filter_upwards [eventually_pair_forall hvs hsC hP (p := fun _ e => e ∈ U₀)
      (fun z hz => tendsto_snd.eventually (hn z (hseg hz))),
    eventually_pair_forall isCompact_singleton hvC
      (fun z hz => hP z (mem_singleton_iff.1 hz ▸ left_mem_segment ℝ v w))
      (p := fun _ e => e ∈ V₀) (fun z hz => tendsto_snd.eventually (mem_singleton_iff.1 hz ▸ hV₀)),
    eventually_pair_forall isCompact_singleton hwC
      (fun z hz => hP z (mem_singleton_iff.1 hz ▸ right_mem_segment ℝ v w))
      (p := fun _ e => e ∈ U) (fun z hz => tendsto_snd.eventually (mem_singleton_iff.1 hz ▸ hUw)),
    eventually_not_isDiag hvs hsC hP, Ioc_mem_nhdsGT hl.pos, Ioc_mem_nhdsGT hl'.pos,
    Ioc_mem_nhdsGT hδ] with s hs₀ hsv hsw hsd hsε hsε' hsδ e q he hq
  let γ : unitInterval → Fin k → ℝ := fun t => AffineMap.lineMap v w (t : ℝ)
  have hγ : ∀ t, γ t ∈ segment ℝ v w := fun t => by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ t.2
  have hγc : Continuous γ := AffineMap.lineMap_continuous.comp continuous_subtype_val
  have hγ0 : γ 0 = v := by simp [γ]
  have hγ1 : γ 1 = w := by simp [γ]
  let α : unitInterval → E := fun t => g (l₁ (γ t, s))
  let β : unitInterval → E := fun t => g (l₂ (γ t, s))
  let α' : unitInterval → E := fun t => g' (l₁' (γ t, s))
  let β' : unitInterval → E := fun t => g' (l₂' (γ t, s))
  have hcont : ∀ {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {M : Set (Fin k → ℝ)} {ε : ℝ}
      {a b : (Fin k → ℝ) × ℝ → Fin 4 → ℝ}, IsSidePatch ω X g κ O →
      IsSideLift C f P g κ M ε a b → segment ℝ v w ⊆ M → s ∈ Ioc 0 ε →
      (Continuous fun t => g (a (γ t, s))) ∧ Continuous fun t => g (b (γ t, s)) :=
    fun hp hl hsM hs' =>
      ⟨hp.isPositive.1.continuousOn.comp_continuous (hl.continuousOn_fst.comp_continuous
        (hγc.prodMk continuous_const) fun t => ⟨hsM (hγ t), hs'.1.le, hs'.2⟩)
        fun t => (hl.mem_cube (hsM (hγ t)) ⟨hs'.1.le, hs'.2⟩).1,
      hp.isPositive.1.continuousOn.comp_continuous (hl.continuousOn_snd.comp_continuous
        (hγc.prodMk continuous_const) fun t => ⟨hsM (hγ t), hs'.1.le, hs'.2⟩)
        fun t => (hl.mem_cube (hsM (hγ t)) ⟨hs'.1.le, hs'.2⟩).2⟩
  obtain ⟨cα, cβ⟩ := hcont hc.patch hl hsM hsε
  obtain ⟨cα', cβ'⟩ := hcont hc'.patch hl' hsM' hsε'
  have hπ : ∀ t, P (γ t) s = s(α t, β t) ∧ P (γ t) s = s(α' t, β' t) := fun t =>
    ⟨hl.eq _ (hsM (hγ t)) s hsε, hl'.eq _ (hsM' (hγ t)) s hsε'⟩
  have hU₀m : ∀ t, α t ∈ U₀ ∧ β t ∈ U₀ ∧ α' t ∈ U₀ ∧ β' t ∈ U₀ := fun t => by
    refine ⟨(hs₀ _ (hγ t) _ ?_).1, (hs₀ _ (hγ t) _ ?_).1, (hs₀ _ (hγ t) _ ?_).1,
      (hs₀ _ (hγ t) _ ?_).1⟩
    · rw [(hπ t).1]; exact Sym2.mem_mk_left _ _
    · rw [(hπ t).1]; exact Sym2.mem_mk_right _ _
    · rw [(hπ t).2]; exact Sym2.mem_mk_left _ _
    · rw [(hπ t).2]; exact Sym2.mem_mk_right _ _
  have hOW : ∀ {e : E}, e ∈ U₀ → e ∈ O ∩ W.space ∧ e ∈ O' ∩ W.space := fun he =>
    ⟨⟨(hU₀ he).1.1, (hU₀ he).2⟩, (hU₀ he).1.2, (hU₀ he).2⟩
  have hsame : η = 1 ∧ α' = α ∧ β' = β ∨ η = -1 ∧ α' = β ∧ β' = α := by
    have hd0 : g (l₁ (v, s)) ≠ g (l₂ (v, s)) := fun e' => hsd _ (left_mem_segment ℝ v w)
      (hl.eq v (hsM (left_mem_segment ℝ v w)) s hsε ▸ Sym2.mk_isDiag_iff.2 e')
    rcases eq_or_swap (S := (univ : Set unitInterval)) isPreconnected_univ cα.continuousOn
      cβ.continuousOn cα'.continuousOn (fun t _ => (hπ t).2.symm.trans (hπ t).1)
      (fun t _ e' => hsd _ (hγ t) ((hπ t).1 ▸ Sym2.mk_isDiag_iff.2 e')) with e' | e'
    all_goals
      have e0 := e' 0 (mem_univ _)
      simp only [hγ0] at e0
      rcases hlab s hsδ with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, funext fun t => (e' t trivial).1, funext fun t => (e' t trivial).2⟩
    · exact absurd (e0.1.symm.trans h2) hd0
    · exact absurd (h2.symm.trans e0.1) hd0
    · exact Or.inr ⟨h1, funext fun t => (e' t trivial).1, funext fun t => (e' t trivial).2⟩
  have hval : ∀ t, sideValue g κ 1 (α t) ≠ 0 ∧ sideValue g κ (-1) (β t) ≠ 0 := fun t =>
    ⟨(hl.sideValue_lift hc.patch (hsM (hγ t)) ⟨hsε.1.le, hsε.2⟩ 1).1 ▸
        (hl.ne _ (hsM (hγ t)) s hsε).1,
      (hl.sideValue_lift hc.patch (hsM (hγ t)) ⟨hsε.1.le, hsε.2⟩ (-1)).2 ▸
        (hl.ne _ (hsM (hγ t)) s hsε).2⟩
  have htrans := pairTurn_transition (α' := α') (β' := β') hΛ hΛ' cα cβ
    (fun t => ⟨(hU₀m t).1, (hval t).1⟩) (fun t => ⟨(hU₀m t).2.1, (hval t).2⟩) hη
    (hsame.elim Or.inl fun h' => Or.inr (Or.inl h'))
  rw [hl.pairTurn_segment hc.patch hsM hsε cα cβ (fun t => (hOW (hU₀m t).1).1)
      (fun t => (hOW (hU₀m t).2.1).1) (fun _ => rfl) (fun _ => rfl),
    hl'.pairTurn_segment hc'.patch hsM' hsε' cα' cβ' (fun t => (hOW (hU₀m t).2.2.1).2)
      (fun t => (hOW (hU₀m t).2.2.2).2) (fun _ => rfl) (fun _ => rfl)] at htrans
  -- the ends at the interior point
  have hq' : ∀ t, (q t ∈ U₀ ∧ q t ∈ O ∩ W.space ∩ coreRegion g κ ∧
      q t ∈ O' ∩ W.space ∩ coreRegion g' κ') ∧ q t ∉ X := fun t =>
    ⟨⟨(hq.mem t).1.1.1, ⟨(hOW (hq.mem t).1.1.1).1, (hq.mem t).1.1.2.1⟩,
      (hOW (hq.mem t).1.1.1).2, (hq.mem t).1.1.2.2⟩, (hq.mem t).2⟩
  obtain ⟨-, nq, hnq⟩ := hc.patch.exists_core_law hc'.patch hΛ abs_one hq.continuous hq'
  have hqe : normalArgTurn g' q = m * normalArgTurn g q + (Λ (q 1) - Λ (q 0)) :=
    (hc.patch.exists_core_law hc'.patch hΛ abs_one hq.continuous hq').1
  have hendw : ∀ e' ∈ P w s, (e' ∈ coreRegion g κ ∧ e' ∈ coreRegion g' κ') ∧
      Λ e' - Λ' e' = K := fun e' he' => by
    obtain ⟨hU', -, hX⟩ := hsw w (mem_singleton w) e' he'
    exact ⟨hU'.1.2, hU'.2 fun h' => hnotB hwA hwv (hX.1 h')⟩
  have hw1 : P w s = s(α 1, β 1) := hγ1 ▸ (hπ 1).1
  have hKw := (hendw (β 1) (hw1 ▸ Sym2.mem_mk_right _ _)).2
  -- the ends at the boundary point
  have hv0 : P v s = s(α 0, β 0) := hγ0 ▸ (hπ 0).1
  have hendv : ∀ e' ∈ P v s, e' ∈ V₀ ∩ X := fun e' he' =>
    ⟨(hsv v (mem_singleton v) e' he').1, (hsv v (mem_singleton v) e' he').2.2.2 hvB⟩
  have hK0 := hKv _ (hendv _ (hv0 ▸ Sym2.mem_mk_left (α 0) (β 0))) _
    (hendv _ (hv0 ▸ Sym2.mem_mk_right (α 0) (β 0))) (hval 0).1 (hval 0).2
  -- the first curve
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℤ, Complex.arg (normalCoord (cubeCoord g' (α 1))) -
      m * Complex.arg (normalCoord (cubeCoord g (α 1))) - Λ (α 1) -
        ((1 - η) / 2 * π - Λ (α 0)) = n * (2 * π) := by
    have e1 := hΛ.turn α cα fun t => ⟨(hU₀m t).1, (hval t).1⟩
    have hα1 := (hendw (α 1) (hw1 ▸ Sym2.mem_mk_left _ _)).1
    have hnv : γ 0 ∈ M ∧ γ 0 ∈ M' ∧ γ 0 ∈ (C.boundary 2).space :=
      ⟨hsM (hγ 0), hsM' (hγ 0), by rwa [hγ0]⟩
    have hpos : Complex.arg (sideValue g κ 1 (α 0)) = 0 := by
      rw [(hl.sideValue_lift hc.patch hnv.1 ⟨hsε.1.le, hsε.2⟩ 1).1]
      obtain ⟨h1, h2⟩ := sideCoord_pos_of_inModel (hl.boundary _ hnv.1 hnv.2.2 s hsε).1
        (hl.ne _ hnv.1 s hsε).1
      exact Complex.arg_eq_zero_iff.2 ⟨h1.le, h2⟩
    have harg : Complex.arg (sideValue g' κ' (η * 1) (α 0)) = (1 - η) / 2 * π := by
      obtain ⟨h1, h2⟩ := hl'.boundary _ hnv.2.1 hnv.2.2 s hsε'
      obtain ⟨h3, h4⟩ := hl'.ne _ hnv.2.1 s hsε'
      rcases hsame with ⟨rfl, ea, -⟩ | ⟨rfl, -, eb⟩
      · rw [← ea, mul_one, (hl'.sideValue_lift hc'.patch hnv.2.1 ⟨hsε'.1.le, hsε'.2⟩ 1).1]
        obtain ⟨h5, h6⟩ := sideCoord_pos_of_inModel h1 h3
        rw [Complex.arg_eq_zero_iff.2 ⟨h5.le, h6⟩]
        ring
      · rw [← eb, mul_one, (hl'.sideValue_lift hc'.patch hnv.2.1 ⟨hsε'.1.le, hsε'.2⟩ (-1)).2,
          Complex.arg_eq_pi_iff.2 (sideCoord_neg_of_inModel h2 h4)]
        ring
    obtain ⟨i, hi⟩ := exists_turn_eq (γ := fun t => sideValue g κ 1 (α t))
      ((hc.patch.continuousOn_sideValue 1).comp_continuous cα fun t => (hOW (hU₀m t).1).1)
      fun t => (hval t).1
    obtain ⟨i', hi'⟩ := exists_turn_eq (γ := fun t => sideValue g' κ' (η * 1) (α t))
      ((hc'.patch.continuousOn_sideValue (η * 1)).comp_continuous
      cα fun t => (hOW (hU₀m t).1).2) fun t => hΛ.ne _ (hU₀m t).1 (hval t).1
    simp only [sideTurn] at e1
    rw [hi', hi, hpos, harg, sideValue_eq_normalCoord hα1.1,
      sideValue_eq_normalCoord hα1.2] at e1
    refine ⟨m * i - i', ?_⟩
    push_cast
    linear_combination e1
  have hlabel : ∃ n : ℤ, -(1 - η) * π - (labelAngle g' l₁' (v, s) e -
      m * labelAngle g l₁ (v, s) e) = n * (4 * π) := by
    have hd0 : α 0 ≠ β 0 := fun e' => hsd _ (hγ 0) ((hπ 0).1 ▸ Sym2.mk_isDiag_iff.2 e')
    have hg1 : g (l₁ (v, s)) = α 0 := by simp only [α, hγ0]
    have hg2 : g' (l₁' (v, s)) = α' 0 := by simp only [α', hγ0]
    rw [hv0, Sym2.mem_iff] at he
    simp only [labelAngle, hg1, hg2]
    rcases hsame with ⟨rfl, ea, -⟩ | ⟨rfl, ea, -⟩ <;> rcases he with rfl | rfl <;>
      simp only [ea, if_pos, if_neg hd0, if_neg hd0.symm]
    · exact ⟨0, by simp⟩
    · rcases hm with rfl | rfl
      exacts [⟨0, by push_cast; ring⟩, ⟨1, by push_cast; ring⟩]
    · exact ⟨0, by push_cast; ring⟩
    · rcases hm with rfl | rfl
      exacts [⟨-1, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩]
  obtain ⟨nl, hnl⟩ := hlabel
  rw [hdet, vertexAngle, vertexAngle]
  rcases Sym2.eq_iff.1 (hw1.symm.trans hq.pair) with ⟨w0, w1⟩ | ⟨w0, w1⟩
  · rw [← w0, ← w1] at hqe
    rw [← w0]
    exact exists_signed_eq hb rfl hm hmd (n := nl - n₁)
      (by push_cast; linear_combination htrans - hqe + hnl + hK0 - hKw - 2 * hn₁)
  · rw [← w0, ← w1] at hqe hnq
    rw [← w1]
    exact exists_signed_eq hb rfl hm hmd (n := nl - n₁ + nq)
      (by push_cast; linear_combination htrans - hqe + hnl + hK0 - hKw - 2 * hn₁ + 2 * hnq)

end IsSheetChart

end FurtherTheory.RegionGleam

end
