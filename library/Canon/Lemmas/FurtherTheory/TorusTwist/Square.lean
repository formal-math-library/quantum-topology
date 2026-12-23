/-
A lift of the square over the once-punctured torus, with its four cusps and its two translations.
-/
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Teichmuller.Penner.WPLiftFaces
import Canon.Lemmas.FareySet.Circular

/-!
# The square over the once-punctured torus

The two faces of the triangulated once-punctured torus lift to two adjacent triangles: a square
without its corners, which two deck transformations glue along its opposite sides.

## Main definitions and statements

* `FurtherTheory.TorusTwist.IsSquareLift`: such a lift, with the cusps at the corners.
* `FurtherTheory.TorusTwist.exists_isSquareLift`: every marking of the triangulation has one.
* `FurtherTheory.TorusTwist.exists_meridian_lift`: its middle segment lifts the meridian.
-/

open Topology Filter Set FareySet FareySet.IdealTriangulation

noncomputable section

namespace FurtherTheory.TorusTwist

/-- The unit square without its corners. -/
def squareDom : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 ∧ ¬((z.1 = 0 ∨ z.1 = 1) ∧ (z.2 = 0 ∨ z.2 = 1))}

/-- The point of the torus under a point of the square. -/
def squarePoint (z : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * z.1), Circle.exp (2 * Real.pi * z.2))

variable {G C E : Type*} [Group G] [MulAction G C] [MulAction G E] [TopologicalSpace E]

/-- A lift `Q` of the square without corners, whose opposite sides differ by `A` and `B`, with
the cusps `v`, `x`, `y`, `w` at the corners `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)`. -/
structure IsSquareLift (p : E → Surface.puncturedTorus) (cusp : C → Filter E) (Q : ℝ × ℝ → E)
    (A B : G) (v x y w : C) : Prop where
  /-- The lift is continuous. -/
  continuousOn : ContinuousOn Q squareDom
  /-- It lies over the square. -/
  proj : ∀ z ∈ squareDom, (p (Q z) : Circle × Circle) = squarePoint z
  /-- The right side is the translate of the left one. -/
  right : ∀ t ∈ Ioo (0 : ℝ) 1, Q (1, t) = A • Q (0, t)
  /-- The upper side is the translate of the lower one. -/
  top : ∀ s ∈ Ioo (0 : ℝ) 1, Q (s, 1) = B • Q (s, 0)
  /-- The first translation carries the left corners to the right ones. -/
  smul_left : A • v = x ∧ A • w = y
  /-- The second translation carries the lower corners to the upper ones. -/
  smul_bottom : B • v = w ∧ B • x = y
  /-- The upper side runs into the upper right corner. -/
  tendsto_top : Tendsto (fun s => Q (s, 1)) (𝓝[<] (1 : ℝ)) (cusp y)

section Extend

open Classical in
/-- A map of the ideal triangle, continued arbitrarily to all triples. -/
def extend [Nonempty E] (L : Surface.idealTriangle → E) (x : Fin 3 → ℝ) : E :=
  if h : x ∈ Surface.idealTriangle then L ⟨x, h⟩ else Classical.arbitrary E

variable [Nonempty E] {L : Surface.idealTriangle → E}

omit [TopologicalSpace E] in
/-- The continuation on the triangle. -/
theorem extend_of_mem {x : Fin 3 → ℝ} (h : x ∈ Surface.idealTriangle) :
    extend L x = L ⟨x, h⟩ :=
  dif_pos h

/-- The continuation of a continuous map along a continuous family of points of the triangle. -/
theorem continuousOn_extend {α : Type*} [TopologicalSpace α] (hL : Continuous L)
    {β : α → Fin 3 → ℝ} (hβ : Continuous β) {s : Set α}
    (hs : ∀ a ∈ s, β a ∈ Surface.idealTriangle) : ContinuousOn (fun a => extend L (β a)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hL.comp ((hβ.comp continuous_subtype_val).subtype_mk fun a => hs a a.2)).congr
    fun a => (extend_of_mem (hs a a.2)).symm

omit [TopologicalSpace E] in
/-- A family running into a vertex is carried into the end of that vertex. -/
theorem tendsto_extend {α : Type*} {f : Filter α} {F : Filter E} {k : Fin 3}
    (hL : Tendsto L (vertexFilter k) F) {β : α → Fin 3 → ℝ}
    (hβ : ∀ᶠ a in f, β a ∈ Surface.idealTriangle) (h1 : Tendsto (fun a => β a k) f (𝓝 1)) :
    Tendsto (fun a => extend L (β a)) f F := by
  intro W hW
  obtain ⟨U, hU, hUW⟩ := mem_comap.1 (hL hW)
  show ∀ᶠ a in f, extend L (β a) ∈ W
  filter_upwards [hβ, h1.eventually_mem hU] with a ha haU
  rw [extend_of_mem ha]
  exact hUW (show (⟨β a, ha⟩ : Surface.idealTriangle).1 k ∈ U from haU)

end Extend

variable [SimplyConnectedSpace E] [CircularOrder C] {p : E → Surface.puncturedTorus}
  {cusp : C → Filter E} {T : FareySet.IdealTriangulation G p cusp (Fin 3)}
  {π : C × C × C → Fin 2 × Fin 3}

/-- A family runs into one cusp only. -/
theorem cusp_unique (T : FareySet.IdealTriangulation G p cusp (Fin 3)) {α : Type*}
    {f : Filter α} [f.NeBot] {γ : α → E} {a b : C} (ha : Tendsto γ f (cusp a))
    (hb : Tendsto γ f (cusp b)) : a = b :=
  by_contra fun h => ha.not_tendsto (T.disjoint_cusp a b h) hb

/-- Translates of a family run into translates of its cusp. -/
theorem tendsto_smul_cusp (T : FareySet.IdealTriangulation G p cusp (Fin 3)) {α : Type*}
    {f : Filter α} {γ : α → E} {a : C} (ha : Tendsto γ f (cusp a)) (g : G) :
    Tendsto (fun t => g • γ t) f (cusp (g • a)) :=
  T.map_smul_cusp g a ▸ tendsto_map.comp ha

/-- Two lifts of one path that agree somewhere agree. -/
theorem lift_eqOn (T : FareySet.IdealTriangulation G p cusp (Fin 3)) {γ γ' : ℝ → E}
    (h : ContinuousOn γ (Ioo 0 1)) (h' : ContinuousOn γ' (Ioo 0 1))
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, (p (γ t) : Circle × Circle) = p (γ' t))
    (hm : γ (1 / 2) = γ' (1 / 2)) : EqOn γ γ' (Ioo 0 1) :=
  T.isQuotientCoveringMap.isCoveringMap.eqOn_of_comp_eqOn isPreconnected_Ioo h h'
    (fun t ht => Subtype.ext (he t ht)) (a := 1 / 2) (by norm_num) hm

/-- The points of the square below the diagonal, in barycentric coordinates. -/
def lowerCoord (z : ℝ × ℝ) : Fin 3 → ℝ := ![1 - z.1, z.1 - z.2, z.2]

/-- The points of the square above the diagonal, in barycentric coordinates. -/
def upperCoord (z : ℝ × ℝ) : Fin 3 → ℝ := ![1 - z.2, z.1, z.2 - z.1]

/-- Below the diagonal the coordinates are in the triangle, and lie over the square. -/
theorem lowerCoord_mem {z : ℝ × ℝ} (hz : z ∈ squareDom) (h : z.2 ≤ z.1) :
    ∃ hm : lowerCoord z ∈ Surface.idealTriangle,
      (Surface.IdealTriangulation.puncturedTorus.faceMap 0 ⟨lowerCoord z, hm⟩ : Circle × Circle) =
        squarePoint z := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, hc⟩ := hz
  have hm : lowerCoord z ∈ Surface.idealTriangle := by
    rw [Surface.mem_idealTriangle_iff]
    refine ⟨fun i => ?_, by simp [lowerCoord], fun i e => hc ?_⟩
    · fin_cases i <;> simp [lowerCoord] <;> linarith
    · fin_cases i <;> simp [lowerCoord] at e
      · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inr e⟩
  refine ⟨hm, ?_⟩
  rw [Surface.IdealTriangulation.puncturedTorus_faceMap_coe,
    Surface.IdealTriangulation.torusMap_zero]
  simp [lowerCoord, squarePoint]

/-- Above the diagonal likewise. -/
theorem upperCoord_mem {z : ℝ × ℝ} (hz : z ∈ squareDom) (h : z.1 ≤ z.2) :
    ∃ hm : upperCoord z ∈ Surface.idealTriangle,
      (Surface.IdealTriangulation.puncturedTorus.faceMap 1 ⟨upperCoord z, hm⟩ : Circle × Circle) =
        squarePoint z := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, hc⟩ := hz
  have hm : upperCoord z ∈ Surface.idealTriangle := by
    rw [Surface.mem_idealTriangle_iff]
    refine ⟨fun i => ?_, by simp [upperCoord], fun i e => hc ?_⟩
    · fin_cases i <;> simp [upperCoord] <;> linarith
    · fin_cases i <;> simp [upperCoord] at e
      · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inr e, Or.inr (by linarith)⟩
      · exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
  refine ⟨hm, ?_⟩
  rw [Surface.IdealTriangulation.puncturedTorus_faceMap_coe,
    Surface.IdealTriangulation.torusMap_one]
  simp [upperCoord, squarePoint]

/-- **The square.**  A marking of the triangulated torus has a lift of the square; its two
triangles follow each other counterclockwise, and its sides and diagonal are the three edges. -/
theorem exists_isSquareLift
    (hπ : IsCornerMap G T.label Surface.IdealTriangulation.puncturedTorus.side π)
    (hL : HasFaceLifts p cusp T.label Surface.IdealTriangulation.puncturedTorus π) :
    ∃ (Q : ℝ × ℝ → E) (A B : G) (v x y w : C), IsSquareLift p cusp Q A B v x y w ∧
      sbtw v x y ∧ sbtw v y w ∧
      (T.label s(v, x) = some 0 ∧ T.label s(x, y) = some 1 ∧ T.label s(y, v) = some 2) ∧
      T.label s(y, w) = some 0 ∧ T.label s(w, v) = some 1 := by
  classical
  have hp := T.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  have := T.isFareyAction
  have hside : ∀ f k, Surface.IdealTriangulation.puncturedTorus.side f k =
      Surface.IdealTriangulation.torusSide f k := fun _ _ => rfl
  obtain ⟨v, x, y, hc, hπ0⟩ := hπ.surj (0, 0)
  obtain ⟨v', y', w', hc', hπ1⟩ := hπ.surj (1, 0)
  obtain ⟨L0, hL0c, hL0p, l00, l01, l02⟩ := hL v x y hc
  obtain ⟨L1, hL1c, hL1p, l10, l11, l12⟩ := hL v' y' w' hc'
  rw [hπ0] at hL0p l00 l01 l02
  rw [hπ1] at hL1p l10 l11 l12
  simp only [zero_add] at hL0p l00 l01 l02 hL1p l10 l11 l12
  have : Nonempty E := ⟨L0 ⟨fun _ => 1 / 3, by
    rw [Surface.mem_idealTriangle_iff]; norm_num⟩⟩
  have hlow : ∀ z ∈ squareDom, z.2 ≤ z.1 →
      (p (extend L0 (lowerCoord z)) : Circle × Circle) = squarePoint z := fun z hz h => by
    obtain ⟨hm, e⟩ := lowerCoord_mem hz h
    rw [extend_of_mem hm, hL0p, e]
  have hupp : ∀ z ∈ squareDom, z.1 ≤ z.2 →
      (p (extend L1 (upperCoord z)) : Circle × Circle) = squarePoint z := fun z hz h => by
    obtain ⟨hm, e⟩ := upperCoord_mem hz h
    rw [extend_of_mem hm, hL1p, e]
  have hdiag : ∀ t ∈ Ioo (0 : ℝ) 1, ((t, t) : ℝ × ℝ) ∈ squareDom := fun t ht =>
    ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self ht,
      fun h => h.1.elim (fun e => ht.1.ne' e) fun e => ht.2.ne e⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (Subtype.ext
    ((hlow _ (hdiag _ hhalf) le_rfl).trans (hupp _ (hdiag _ hhalf) le_rfl).symm))
  dsimp only at hg
  let low : Set (ℝ × ℝ) := {z | z ∈ squareDom ∧ z.2 ≤ z.1}
  let upp : Set (ℝ × ℝ) := {z | z ∈ squareDom ∧ z.1 ≤ z.2}
  let Q : ℝ × ℝ → E := fun z =>
    if z.2 ≤ z.1 then extend L0 (lowerCoord z) else g • extend L1 (upperCoord z)
  have hclow : ContinuousOn (fun z => extend L0 (lowerCoord z)) low :=
    continuousOn_extend hL0c (by unfold lowerCoord; fun_prop) fun z hz =>
      (lowerCoord_mem hz.1 hz.2).1
  have hcupp : ContinuousOn (fun z => g • extend L1 (upperCoord z)) upp :=
    (continuous_const_smul g).comp_continuousOn
      (continuousOn_extend hL1c (by unfold upperCoord; fun_prop) fun z hz =>
        (upperCoord_mem hz.1 hz.2).1)
  have hd : ∀ z ∈ squareDom, z.1 = z.2 →
      extend L0 (lowerCoord z) = g • extend L1 (upperCoord z) := by
    intro z hz e
    have ht : z.1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨hz.1.1.lt_of_ne fun h => hz.2.2 ⟨Or.inl h.symm, Or.inl (by linarith)⟩,
        hz.1.2.lt_of_ne fun h => hz.2.2 ⟨Or.inr h, Or.inr (by linarith)⟩⟩
    have h := lift_eqOn T (γ := fun t => extend L0 (lowerCoord (t, t)))
      (γ' := fun t => g • extend L1 (upperCoord (t, t)))
      (hclow.comp (continuous_id.prodMk continuous_id).continuousOn
        fun t ht => ⟨hdiag t ht, le_rfl⟩)
      (hcupp.comp (continuous_id.prodMk continuous_id).continuousOn
        fun t ht => ⟨hdiag t ht, le_rfl⟩)
      (fun t ht => by
        rw [hlow _ (hdiag t ht) le_rfl, hp.map_smul, hupp _ (hdiag t ht) le_rfl])
      hg.symm ht
    simpa only [show (z.1, z.1) = z from Prod.ext rfl e] using h
  have hQl : EqOn Q (fun z => extend L0 (lowerCoord z)) low := fun z hz => if_pos hz.2
  have hQu : EqOn Q (fun z => g • extend L1 (upperCoord z)) upp := fun z hz => by
    by_cases h : z.2 ≤ z.1
    · exact (if_pos h).trans (hd z hz.1 (le_antisymm hz.2 h))
    · exact if_neg h
  have hQc : ContinuousOn Q squareDom := by
    intro z hz
    have hsub : squareDom ⊆ (squareDom ∩ {z | z.2 ≤ z.1}) ∪ (squareDom ∩ {z | z.1 ≤ z.2}) :=
      fun z hz => (le_total z.2 z.1).imp (⟨hz, ·⟩) (⟨hz, ·⟩)
    refine ContinuousWithinAt.mono ?_ hsub
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : z.2 ≤ z.1
      · exact (hclow.congr hQl) z ⟨hz, h⟩
      · refine continuousWithinAt_of_notMem_closure fun h' => h ?_
        exact closure_minimal inter_subset_right (isClosed_le continuous_snd continuous_fst) h'
    · by_cases h : z.1 ≤ z.2
      · exact (hcupp.congr hQu) z ⟨hz, h⟩
      · refine continuousWithinAt_of_notMem_closure fun h' => h ?_
        exact closure_minimal inter_subset_right (isClosed_le continuous_fst continuous_snd) h'
  have hQp : ∀ z ∈ squareDom, (p (Q z) : Circle × Circle) = squarePoint z := fun z hz => by
    by_cases h : z.2 ≤ z.1
    · rw [hQl ⟨hz, h⟩, hlow z hz h]
    · rw [hQu ⟨hz, (not_le.1 h).le⟩, hp.map_smul, hupp z hz (not_le.1 h).le]
  have hm : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ∀ c : ℝ, c = 0 ∨ c = 1 →
      (c, t) ∈ squareDom ∧ (t, c) ∈ squareDom := by
    intro t ht c hc'
    have hI : c ∈ Icc (0 : ℝ) 1 := by rcases hc' with rfl | rfl <;> simp
    exact ⟨⟨hI, Ioo_subset_Icc_self ht, fun h => h.2.elim (fun e => ht.1.ne' e) fun e => ht.2.ne e⟩,
      ⟨Ioo_subset_Icc_self ht, hI, fun h => h.1.elim (fun e => ht.1.ne' e) fun e => ht.2.ne e⟩⟩
  have e0 : squarePoint (1, 1 / 2) = squarePoint (0, 1 / 2) := by simp [squarePoint]
  have e1 : squarePoint (1 / 2, 1) = squarePoint (1 / 2, 0) := by simp [squarePoint]
  obtain ⟨A, hA⟩ := hp.apply_eq_iff_mem_orbit.1 (Subtype.ext
    (((hQp _ (hm hhalf 1 (Or.inr rfl)).1).trans e0).trans (hQp _ (hm hhalf 0 (Or.inl rfl)).1).symm))
  obtain ⟨B, hB⟩ := hp.apply_eq_iff_mem_orbit.1 (Subtype.ext
    (((hQp _ (hm hhalf 1 (Or.inr rfl)).2).trans e1).trans (hQp _ (hm hhalf 0 (Or.inl rfl)).2).symm))
  dsimp only at hA hB
  have hcont : ∀ c : ℝ, c = 0 ∨ c = 1 → ContinuousOn (fun t => Q (c, t)) (Ioo 0 1) ∧
      ContinuousOn (fun t => Q (t, c)) (Ioo 0 1) := fun c hc' =>
    ⟨hQc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => (hm ht c hc').1,
      hQc.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => (hm ht c hc').2⟩
  have hright : ∀ t ∈ Ioo (0 : ℝ) 1, Q (1, t) = A • Q (0, t) :=
    lift_eqOn T (hcont 1 (Or.inr rfl)).1
      ((continuous_const_smul A).comp_continuousOn (hcont 0 (Or.inl rfl)).1)
      (fun t ht => by
        rw [hQp _ (hm ht 1 (Or.inr rfl)).1]
        show _ = (p (A • Q (0, t)) : Circle × Circle)
        rw [hp.map_smul, hQp _ (hm ht 0 (Or.inl rfl)).1]
        simp [squarePoint]) hA.symm
  have htop : ∀ s ∈ Ioo (0 : ℝ) 1, Q (s, 1) = B • Q (s, 0) :=
    lift_eqOn T (hcont 1 (Or.inr rfl)).2
      ((continuous_const_smul B).comp_continuousOn (hcont 0 (Or.inl rfl)).2)
      (fun t ht => by
        rw [hQp _ (hm ht 1 (Or.inr rfl)).2]
        show _ = (p (B • Q (t, 0)) : Circle × Circle)
        rw [hp.map_smul, hQp _ (hm ht 0 (Or.inl rfl)).2]
        simp [squarePoint]) hB.symm
  -- the cusps at the ends of the diagonal and of the sides
  let a₀ : Filter ℝ := 𝓝[>] 0
  let a₁ : Filter ℝ := 𝓝[<] 1
  have ev0 : ∀ᶠ t in a₀, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have ev1 : ∀ᶠ t in a₁, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have limL : ∀ {f : Filter ℝ} {γ : ℝ → ℝ × ℝ} {k : Fin 3} {c : C},
      Tendsto L0 (vertexFilter k) (cusp c) →
      (∀ᶠ t in f, γ t ∈ squareDom ∧ (γ t).2 ≤ (γ t).1) →
      Tendsto (fun t => lowerCoord (γ t) k) f (𝓝 1) →
      Tendsto (fun t => Q (γ t)) f (cusp c) := fun hk hev h1 =>
    (tendsto_extend hk (hev.mono fun t ht => (lowerCoord_mem ht.1 ht.2).1) h1).congr'
      (hev.mono fun t ht => (hQl ht).symm)
  have limU : ∀ {f : Filter ℝ} {γ : ℝ → ℝ × ℝ} {k : Fin 3} {c : C},
      Tendsto L1 (vertexFilter k) (cusp c) →
      (∀ᶠ t in f, γ t ∈ squareDom ∧ (γ t).1 ≤ (γ t).2) →
      Tendsto (fun t => upperCoord (γ t) k) f (𝓝 1) →
      Tendsto (fun t => Q (γ t)) f (cusp (g • c)) := fun hk hev h1 =>
    (tendsto_smul_cusp T (tendsto_extend hk (hev.mono fun t ht => (upperCoord_mem ht.1 ht.2).1)
      h1) g).congr' (hev.mono fun t ht => (hQu ht).symm)
  have t0 : ∀ {h : ℝ → ℝ}, Continuous h → h 0 = 1 → Tendsto h a₀ (𝓝 1) := fun {h} hh e =>
    e ▸ hh.continuousWithinAt
  have t1 : ∀ {h : ℝ → ℝ}, Continuous h → h 1 = 1 → Tendsto h a₁ (𝓝 1) := fun {h} hh e =>
    e ▸ hh.continuousWithinAt
  have dv : Tendsto (fun t => Q (t, t)) a₀ (cusp v) :=
    limL l00 (ev0.mono fun t ht => ⟨hdiag t ht, le_rfl⟩) (t0 (by simp [lowerCoord]; fun_prop)
      (by simp [lowerCoord]))
  have dy : Tendsto (fun t => Q (t, t)) a₁ (cusp y) :=
    limL l02 (ev1.mono fun t ht => ⟨hdiag t ht, le_rfl⟩) (t1 (by simp [lowerCoord]; fun_prop)
      (by simp [lowerCoord]))
  have hgv : g • v' = v := cusp_unique T
    (limU l10 (ev0.mono fun t ht => ⟨hdiag t ht, le_rfl⟩) (t0 (by simp [upperCoord]; fun_prop)
      (by simp [upperCoord]))) dv
  have hgy : g • y' = y := cusp_unique T
    (limU l11 (ev1.mono fun t ht => ⟨hdiag t ht, le_rfl⟩) (t1 (by simp [upperCoord]; fun_prop)
      (by simp [upperCoord]))) dy
  set w : C := g • w' with hw
  have sv : Tendsto (fun t => Q (0, t)) a₀ (cusp v) :=
    hgv ▸ limU l10 (ev0.mono fun t ht => ⟨(hm ht 0 (Or.inl rfl)).1, ht.1.le⟩)
      (t0 (by simp [upperCoord]; fun_prop) (by simp [upperCoord]))
  have sw : Tendsto (fun t => Q (0, t)) a₁ (cusp w) :=
    limU l12 (ev1.mono fun t ht => ⟨(hm ht 0 (Or.inl rfl)).1, ht.1.le⟩)
      (t1 (by simp [upperCoord]; fun_prop) (by simp [upperCoord]))
  have rx : Tendsto (fun t => Q (1, t)) a₀ (cusp x) :=
    limL l01 (ev0.mono fun t ht => ⟨(hm ht 1 (Or.inr rfl)).1, ht.2.le⟩)
      (t0 (by simp [lowerCoord]; fun_prop) (by simp [lowerCoord]))
  have ry : Tendsto (fun t => Q (1, t)) a₁ (cusp y) :=
    limL l02 (ev1.mono fun t ht => ⟨(hm ht 1 (Or.inr rfl)).1, ht.2.le⟩)
      (t1 (by simp [lowerCoord]; fun_prop) (by simp [lowerCoord]))
  have bv : Tendsto (fun t => Q (t, 0)) a₀ (cusp v) :=
    limL l00 (ev0.mono fun t ht => ⟨(hm ht 0 (Or.inl rfl)).2, ht.1.le⟩)
      (t0 (by simp [lowerCoord]; fun_prop) (by simp [lowerCoord]))
  have bx : Tendsto (fun t => Q (t, 0)) a₁ (cusp x) :=
    limL l01 (ev1.mono fun t ht => ⟨(hm ht 0 (Or.inl rfl)).2, ht.1.le⟩)
      (t1 (by simp [lowerCoord]; fun_prop) (by simp [lowerCoord]))
  have uw : Tendsto (fun t => Q (t, 1)) a₀ (cusp w) :=
    limU l12 (ev0.mono fun t ht => ⟨(hm ht 1 (Or.inr rfl)).2, ht.2.le⟩)
      (t0 (by simp [upperCoord]; fun_prop) (by simp [upperCoord]))
  have uy : Tendsto (fun t => Q (t, 1)) a₁ (cusp y) :=
    hgy ▸ limU l11 (ev1.mono fun t ht => ⟨(hm ht 1 (Or.inr rfl)).2, ht.2.le⟩)
      (t1 (by simp [upperCoord]; fun_prop) (by simp [upperCoord]))
  refine ⟨Q, A, B, v, x, y, w, ⟨hQc, hQp, hright, htop, ?_, ?_, uy⟩, hc.1, ?_, ?_, ?_⟩
  · exact ⟨cusp_unique T ((tendsto_smul_cusp T sv A).congr' (ev0.mono fun t ht =>
      (hright t ht).symm)) rx, cusp_unique T ((tendsto_smul_cusp T sw A).congr'
        (ev1.mono fun t ht => (hright t ht).symm)) ry⟩
  · exact ⟨cusp_unique T ((tendsto_smul_cusp T bv B).congr' (ev0.mono fun t ht =>
      (htop t ht).symm)) uw, cusp_unique T ((tendsto_smul_cusp T bx B).congr'
        (ev1.mono fun t ht => (htop t ht).symm)) uy⟩
  · rw [← hgv, ← hgy, hw, sbtw_smul_iff]
    exact hc'.1
  · have r1 := hπ.rotate v x y hc
    have c1 : IsCorner T.label x y v := ⟨sbtw_cyclic_left hc.1, hc.2.2.1, hc.2.2.2, hc.2.1⟩
    have r2 := hπ.rotate x y v c1
    have c2 : IsCorner T.label y v x := ⟨sbtw_cyclic_left c1.1, c1.2.2.1, c1.2.2.2, c1.2.1⟩
    rw [hπ.label_eq v x y hc, hπ.label_eq x y v c1, hπ.label_eq y v x c2, r2, r1, hπ0, hside,
      hside, hside]
    exact ⟨rfl, rfl, rfl⟩
  · have r1 := hπ.rotate v' y' w' hc'
    have c1 : IsCorner T.label y' w' v' := ⟨sbtw_cyclic_left hc'.1, hc'.2.2.1, hc'.2.2.2, hc'.2.1⟩
    have r2 := hπ.rotate y' w' v' c1
    have c2 : IsCorner T.label w' v' y' := ⟨sbtw_cyclic_left c1.1, c1.2.2.1, c1.2.2.2, c1.2.1⟩
    rw [← hgv, ← hgy, hw, ← Sym2.map_mk (fun c => g • c) y' w',
      ← Sym2.map_mk (fun c => g • c) w' v', T.label_smul, T.label_smul,
      hπ.label_eq y' w' v' c1, hπ.label_eq w' v' y' c2, r2, r1, hπ1, hside, hside]
    exact ⟨rfl, rfl⟩

/-- **The lift of the meridian**: it runs along the middle segment of the square and moves on by
the first translation. -/
theorem exists_meridian_lift (T : FareySet.IdealTriangulation G p cusp (Fin 3)) {Q : ℝ × ℝ → E}
    {A B : G} {v x y w : C} (hQ : IsSquareLift p cusp Q A B v x y w)
    {d : C(Circle, Surface.puncturedTorus)}
    (hmer : ∀ z, (d z : Circle × Circle) = (z, Circle.exp Real.pi)) :
    ∃ l : C(ℝ, E), (∀ s : ℝ, p (l s) = d (Circle.exp (2 * Real.pi * s))) ∧ A • l 0 = l 1 ∧
      EqOn l (fun s => Q (s, 1 / 2)) (Icc 0 1) := by
  have hp := T.isQuotientCoveringMap
  have hpi : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 1 / 2) : ℝ × ℝ) ∈ squareDom := fun s hs =>
    ⟨hs, by norm_num, fun h => by rcases h.2 with e | e <;> norm_num at e⟩
  have hover : ∀ s ∈ Icc (0 : ℝ) 1,
      p (Q (s, 1 / 2)) = d (Circle.exp (2 * Real.pi * s)) := fun s hs => by
    refine Subtype.ext ?_
    rw [hQ.proj _ (hmid s hs), hmer]
    simp [squarePoint, hpi, -one_div]
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun s : ℝ => d (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ 0 (Q (0, 1 / 2))
    (hover 0 (by simp))
  have hl' : ∀ s : ℝ, p (l s) = d (Circle.exp (2 * Real.pi * s)) := congrFun hl
  have hlQ : EqOn l (fun s => Q (s, 1 / 2)) (Icc 0 1) :=
    hp.isCoveringMap.eqOn_of_comp_eqOn isPreconnected_Icc l.continuous.continuousOn
      (hQ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmid)
      (fun s hs => (hl' s).trans (hover s hs).symm) (left_mem_Icc.2 zero_le_one) hl0
  refine ⟨l, hl', ?_, hlQ⟩
  rw [hlQ (left_mem_Icc.2 zero_le_one), hlQ (right_mem_Icc.2 zero_le_one)]
  exact (hQ.right _ (by norm_num)).symm

end FurtherTheory.TorusTwist

end
