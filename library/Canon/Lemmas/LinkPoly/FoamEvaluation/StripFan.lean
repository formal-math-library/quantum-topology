/-
Walls between two segments at different heights.
-/
import Canon.LinkPoly.FoamEvaluation.Slab
import Canon.Lemmas.LinkPoly.FoamEvaluation.ConvexFan
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelMove

/-!
# Slanted walls

The wall from a segment at one height to a segment at another, as the fan of four triangles about
the mean of its corners.  Seen along the levels, such walls are fans of convex quadrilaterals, so
two of them meet in common corners if their segments have the same levels and lie side by side, or
one has no level above those of the other.

* `GlFoam.stripFan`: the wall.
* `GlFoam.strip_affineIndependent`: its triangles are not degenerate.
* `GlFoam.strip_inter_beside`, `GlFoam.strip_inter_apart`: two walls.
* `GlFoam.strip_face`: a wall at one of its two heights.
-/

namespace GlFoam

open PlaneWeb (level)

/-- The four corners of the wall from the segment `a b` at height `z` to `a' b'` at `z'`. -/
def stripCorner (a b a' b' : ℝ × ℝ) (z z' : ℝ) : Fin 4 → (ℝ × ℝ) × ℝ :=
  ![(a, z), (b, z), (b', z'), (a', z')]

/-- The mean of the corners of a wall. -/
noncomputable def stripCentre (a b a' b' : ℝ × ℝ) (z z' : ℝ) : (ℝ × ℝ) × ℝ :=
  ((1 / 4 : ℝ) • (a + b + b' + a'), (z + z') / 2)

/-- The four triangles of the wall from a segment to another. -/
noncomputable def stripFan (a b a' b' : ℝ × ℝ) (z z' : ℝ) : Fin 4 → Fin 3 → (ℝ × ℝ) × ℝ :=
  quadFan (stripCorner a b a' b' z z') (stripCentre a b a' b' z z')

/-- An upright wall. -/
theorem stripFan_wall (a b : ℝ × ℝ) (z z' : ℝ) : stripFan a b a b z z' = collarFan a b z z' := by
  have hm : (1 / 4 : ℝ) • (a + b + b + a) = (1 / 2 : ℝ) • (a + b) := by module
  funext j k
  fin_cases j <;> fin_cases k <;> first
    | rfl
    | exact Prod.ext hm rfl

/-- The wall with the segments turned round has the same triangles. -/
theorem range_stripFan_swap (a b a' b' : ℝ × ℝ) (z z' : ℝ) (q : Fin 4) :
    Set.range (stripFan b a b' a' z z' q) =
      Set.range (stripFan a b a' b' z z' (![0, 3, 2, 1] q)) := by
  have hc : stripCentre b a b' a' z z' = stripCentre a b a' b' z z' :=
    Prod.ext (show (1 / 4 : ℝ) • (b + a + a' + b') = (1 / 4 : ℝ) • (a + b + b' + a') by module) rfl
  simp only [stripFan, range_quadFan, hc]
  fin_cases q <;> simp [stripCorner, Set.insert_comm]

/-- A point of space seen along the levels: its level and its height. -/
noncomputable def sideView (ε : ℝ) : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ × ℝ :=
  (((LinearMap.snd ℝ ℝ ℝ - ε • LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
    (LinearMap.snd ℝ (ℝ × ℝ) ℝ)).toAffineMap

/-- The view of a point. -/
theorem sideView_apply (ε : ℝ) (v : (ℝ × ℝ) × ℝ) : sideView ε v = (level ε v.1, v.2) := by
  simp [sideView, level]

/-- The corners of a wall seen along the levels. -/
def stripSide (l m l' m' z z' : ℝ) : Fin 4 → ℝ × ℝ := ![(l, z), (m, z), (m', z'), (l', z')]

/-- The centre of a wall seen along the levels. -/
noncomputable def stripMiddle (l m l' m' z z' : ℝ) : ℝ × ℝ :=
  ((l + m + m' + l') / 4, (z + z') / 2)

section

variable {ε : ℝ} {a b a' b' c d c' d' : ℝ × ℝ} {z z' : ℝ}

/-- The view of a corner. -/
theorem sideView_corner (j : Fin 4) : sideView ε (stripCorner a b a' b' z z' j) =
    stripSide (level ε a) (level ε b) (level ε a') (level ε b') z z' j := by
  fin_cases j <;> exact sideView_apply _ _

/-- The view of the centre. -/
theorem sideView_centre : sideView ε (stripCentre a b a' b' z z') =
    stripMiddle (level ε a) (level ε b) (level ε a') (level ε b') z z' := by
  rw [sideView_apply]
  simp only [stripCentre, stripMiddle, level, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul]
  exact Prod.ext (by ring) rfl

/-- The view of a triangle. -/
theorem sideView_comp (q : Fin 4) : sideView ε ∘ stripFan a b a' b' z z' q =
    ![stripSide (level ε a) (level ε b) (level ε a') (level ε b') z z' q,
      stripSide (level ε a) (level ε b) (level ε a') (level ε b') z z' (q + 1),
      stripMiddle (level ε a) (level ε b) (level ε a') (level ε b') z z'] := by
  funext k
  fin_cases k
  · exact sideView_corner q
  · exact sideView_corner (q + 1)
  · exact sideView_centre

/-- The view of a wall is the fan of a convex quadrilateral, in the sense in which its two
segments run. -/
theorem stripSide_convex {l m l' m' σ : ℝ} (h : 0 < σ * (m - l)) (h' : 0 < σ * (m' - l'))
    (hz : z < z') :
    IsConvexFan (stripSide l m l' m' z z') (stripMiddle l m l' m' z z') σ := by
  have h₁ := mul_pos h (sub_pos.2 hz)
  have h₂ := mul_pos h' (sub_pos.2 hz)
  have n₁ : m - l ≠ 0 := fun e => by simp [e] at h
  have n₂ : m' - l' ≠ 0 := fun e => by simp [e] at h'
  refine ⟨fun j => ?_, fun j k => ?_, fun i j e => ?_⟩
  · fin_cases j <;> simp [stripSide, stripMiddle, det2] <;> nlinarith
  · fin_cases j <;> fin_cases k <;> simp [stripSide, det2] <;> nlinarith
  · fin_cases i <;> fin_cases j <;> simp [stripSide, hz.ne, hz.ne', sub_ne_zero.1 n₁,
      (sub_ne_zero.1 n₁).symm, sub_ne_zero.1 n₂, (sub_ne_zero.1 n₂).symm] at e ⊢

/-- The triangles of a wall are not degenerate. -/
theorem strip_affineIndependent {σ : ℝ} (h : 0 < σ * (level ε b - level ε a))
    (h' : 0 < σ * (level ε b' - level ε a')) (hz : z < z') (q : Fin 4) :
    AffineIndependent ℝ (stripFan a b a' b' z z' q) :=
  AffineIndependent.of_comp (sideView ε)
    (by rw [sideView_comp]; exact (stripSide_convex h h' hz).fan_affineIndependent q)

/-- The corners and the centre are all points of a triangle. -/
theorem mem_stripFan_cases {q : Fin 4} {v : (ℝ × ℝ) × ℝ}
    (hv : v ∈ Set.range (stripFan a b a' b' z z' q)) :
    (∃ j, v = stripCorner a b a' b' z z' j) ∨ v = stripCentre a b a' b' z z' := by
  rw [stripFan, range_quadFan] at hv
  rcases hv with rfl | rfl | rfl
  exacts [Or.inl ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inr rfl]

/-- An injective view of two figures that lie side by side: they meet in their common points. -/
theorem graph_inter {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (π : E →ᵃ[ℝ] F) (g : E →ᵃ[ℝ] ℝ) {T T' : Set E} (hT : Set.InjOn π (convexHull ℝ T))
    (hT' : Set.InjOn π (convexHull ℝ T'))
    (hcommon : convexHull ℝ (π '' T) ∩ convexHull ℝ (π '' T') ⊆
      convexHull ℝ (π '' T ∩ π '' T'))
    (hsep : ∀ u ∈ T, ∀ u' ∈ T', π u = π u' → g u ≤ g u' ∧ (g u = g u' → u = u')) :
    convexHull ℝ T ∩ convexHull ℝ T' ⊆ convexHull ℝ (T ∩ T') := by
  rintro x ⟨hx, hx'⟩
  have hπ : π x ∈ convexHull ℝ (π '' T ∩ π '' T') := by
    refine hcommon ⟨?_, ?_⟩
    · rw [← AffineMap.image_convexHull]; exact ⟨x, hx, rfl⟩
    · rw [← AffineMap.image_convexHull]; exact ⟨x, hx', rfl⟩
  set R : Set (E × E) := {p | p.1 ∈ T ∧ p.2 ∈ T' ∧ π p.1 = π p.2}
  let fst : E × E →ᵃ[ℝ] E := (LinearMap.fst ℝ E E).toAffineMap
  let snd : E × E →ᵃ[ℝ] E := (LinearMap.snd ℝ E E).toAffineMap
  have himg : π '' T ∩ π '' T' ⊆ π.comp fst '' R := by
    rintro _ ⟨⟨u, hu, rfl⟩, u', hu', e⟩
    exact ⟨(u, u'), ⟨hu, hu', e.symm⟩, rfl⟩
  have hpre := convexHull_mono himg hπ
  rw [← AffineMap.image_convexHull] at hpre
  obtain ⟨⟨y, y'⟩, hy, hyx⟩ := hpre
  replace hyx : π y = π x := hyx
  have h₁ : y ∈ convexHull ℝ T := by
    refine convexHull_mono ?_ (fst.image_convexHull R ▸ Set.mem_image_of_mem fst hy)
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  have h₂ : y' ∈ convexHull ℝ T' := by
    refine convexHull_mono ?_ (snd.image_convexHull R ▸ Set.mem_image_of_mem snd hy)
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2.1
  have hπy : π y' = π x := by
    let D : E × E →ᵃ[ℝ] F := π.comp snd - π.comp fst
    have : D (y, y') = 0 := convexHull_min (t := D ⁻¹' {0})
      (fun p hp => by simpa [D, fst, snd, sub_eq_zero] using hp.2.2.symm)
      ((convex_singleton (0 : F)).affine_preimage D) hy
    rw [← hyx]
    simpa [D, fst, snd, sub_eq_zero] using this
  obtain rfl := hT h₁ hx hyx
  obtain rfl := hT' h₂ hx' hπy
  let D : E × E →ᵃ[ℝ] ℝ := g.comp snd - g.comp fst
  have hzero := mem_convexHull_face D
    (fun p hp => by simpa [D, fst, snd] using (hsep _ hp.1 _ hp.2.1 hp.2.2).1) hy
    (by simp [D, fst, snd])
  refine convexHull_mono ?_ (fst.image_convexHull _ ▸ Set.mem_image_of_mem fst hzero)
  rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
  have : g p.2 = g p.1 := by simpa [D, fst, snd, sub_eq_zero] using hp0
  refine ⟨hp.1, ?_⟩
  have he : p.1 = p.2 := (hsep _ hp.1 _ hp.2.1 hp.2.2).2 this.symm
  show p.1 ∈ T'
  rw [he]
  exact hp.2.1

/-- A point of a triangle is fixed by its view. -/
theorem injOn_sideView (h : level ε a < level ε b) (h' : level ε a' < level ε b') (hz : z < z')
    (q : Fin 4) :
    Set.InjOn (sideView ε) (convexHull ℝ (Set.range (stripFan a b a' b' z z' q))) := by
  intro x hx y hy e
  rw [convexHull_range_eq_exists_affineCombination] at hx hy
  obtain ⟨s, w, -, hw, rfl⟩ := hx
  obtain ⟨s', w', -, hw', rfl⟩ := hy
  rw [Finset.map_affineCombination _ _ _ hw, Finset.map_affineCombination _ _ _ hw',
    sideView_comp] at e
  have := (stripSide_convex (σ := 1) (by simpa using sub_pos.2 h) (by simpa using sub_pos.2 h')
    hz).fan_affineIndependent q |>.indicator_eq_of_affineCombination_eq
    s s' w w' hw hw' e
  rw [Finset.affineCombination_indicator_subset w _ (Finset.subset_univ s),
    Finset.affineCombination_indicator_subset w' _ (Finset.subset_univ s'), this]

/-- Two walls over segments with the same levels, one weakly left of the other. -/
theorem strip_inter_beside (h : level ε a < level ε b) (h' : level ε a' < level ε b') (hz : z < z')
    (ea : level ε c = level ε a) (eb : level ε d = level ε b) (ea' : level ε c' = level ε a')
    (eb' : level ε d' = level ε b') (xa : a.1 ≤ c.1) (xb : b.1 ≤ d.1) (xa' : a'.1 ≤ c'.1)
    (xb' : b'.1 ≤ d'.1) (q r : Fin 4) :
    convexHull ℝ (Set.range (stripFan a b a' b' z z' q)) ∩
        convexHull ℝ (Set.range (stripFan c d c' d' z z' r)) ⊆
      convexHull ℝ (Set.range (stripFan a b a' b' z z' q) ∩
        Set.range (stripFan c d c' d' z z' r)) := by
  have hconv := stripSide_convex (σ := 1) (by simpa using sub_pos.2 h)
    (by simpa using sub_pos.2 h') hz
  let g : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  refine graph_inter (sideView ε) g (injOn_sideView h h' hz q)
    (injOn_sideView (ea ▸ eb ▸ h) (ea' ▸ eb' ▸ h') hz r) ?_ ?_
  · simp only [← Set.range_comp, sideView_comp, ea, eb, ea', eb']
    exact hconv.fan_inter q r
  intro u hu u' hu' e
  refine ⟨?_, fun hg => ?_⟩
  · show u.1.1 ≤ u'.1.1
    rcases mem_stripFan_cases hu with ⟨j, rfl⟩ | rfl <;>
      rcases mem_stripFan_cases hu' with ⟨k, rfl⟩ | rfl <;>
      simp only [sideView_corner, sideView_centre, ea, eb, ea', eb'] at e
    · obtain rfl := hconv.injective e
      fin_cases j <;> assumption
    · exact absurd e (fun e => by simpa [e, det2] using hconv.turn j)
    · exact absurd e (fun e => by simpa [← e, det2] using hconv.turn k)
    · simp only [stripCentre, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      linarith
  · rw [sideView_apply, sideView_apply, Prod.ext_iff] at e
    exact Prod.ext (PlaneWeb.ext_level e.1 hg) e.2

/-- Two walls, the second with no level below those of the first. -/
theorem strip_inter_apart (h : level ε a < level ε b) (h' : level ε a' < level ε b')
    (k : level ε c < level ε d) (k' : level ε c' < level ε d') (hz : z < z')
    (hle : level ε b ≤ level ε c) (hle' : level ε b' ≤ level ε c')
    (hiff : level ε b = level ε c ↔ level ε b' = level ε c')
    (hside : level ε b = level ε c → (b = c ∧ b' = c') ∨ 0 < (b.1 - c.1) * (b'.1 - c'.1))
    (q r : Fin 4) :
    convexHull ℝ (Set.range (stripFan a b a' b' z z' q)) ∩
        convexHull ℝ (Set.range (stripFan c d c' d' z z' r)) ⊆
      convexHull ℝ (Set.range (stripFan a b a' b' z z' q) ∩
        Set.range (stripFan c d c' d' z z' r)) := by
  rintro x ⟨hx, hx'⟩
  set T := Set.range (stripFan a b a' b' z z' q)
  set T' := Set.range (stripFan c d c' d' z z' r)
  -- the upright line over the upper side of the first wall
  set P := stripSide (level ε a) (level ε b) (level ε a') (level ε b') z z'
  let L : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ := (sideForm 1 (P 1) (P 2)).comp (sideView ε)
  have hL : ∀ v, L v = (level ε b' - level ε b) * (v.2 - z) -
      (z' - z) * (level ε v.1 - level ε b) := fun v => by
    show sideForm 1 (P 1) (P 2) (sideView ε v) = _
    simp [sideForm_apply, sideView_apply, P, stripSide, det2]
  have e₁ := mul_pos (sub_pos.2 hz) (sub_pos.2 h)
  have e₂ := mul_pos (sub_pos.2 hz) (sub_pos.2 h')
  have e₃ := mul_pos (sub_pos.2 hz) (sub_pos.2 k)
  have e₄ := mul_pos (sub_pos.2 hz) (sub_pos.2 k')
  have e₅ := mul_nonneg (sub_pos.2 hz).le (sub_nonneg.2 hle)
  have e₆ := mul_nonneg (sub_pos.2 hz).le (sub_nonneg.2 hle')
  have hpos : ∀ v ∈ T, 0 ≤ L v ∧ (L v = 0 → v = (b, z) ∨ v = (b', z')) := by
    intro v hv
    rw [hL]
    rcases mem_stripFan_cases hv with ⟨j, rfl⟩ | rfl
    · fin_cases j <;> simp [stripCorner, -mul_eq_zero] <;> first
        | linarith
        | exact ⟨by linarith, fun e => by exfalso; linarith⟩
    · have := congrArg Prod.fst (sideView_centre (ε := ε) (a := a) (b := b) (a' := a') (b' := b')
        (z := z) (z' := z'))
      rw [sideView_apply] at this
      rw [show level ε (stripCentre a b a' b' z z').1 = _ from this]
      simp only [stripCentre, stripMiddle]
      exact ⟨by nlinarith, fun e => by exfalso; nlinarith⟩
  have hneg : ∀ v ∈ T', L v ≤ 0 ∧
      (L v = 0 → level ε b = level ε c ∧ (v = (c, z) ∨ v = (c', z'))) := by
    intro v hv
    rw [hL]
    rcases mem_stripFan_cases hv with ⟨j, rfl⟩ | rfl
    · fin_cases j <;> simp [stripCorner, -mul_eq_zero] <;> refine ⟨by linarith, fun e => ?_⟩
      · nlinarith
      · exfalso; linarith
      · exfalso; linarith
      · exact hiff.2 (by nlinarith)
    · have := congrArg Prod.fst (sideView_centre (ε := ε) (a := c) (b := d) (a' := c') (b' := d')
        (z := z) (z' := z'))
      rw [sideView_apply] at this
      rw [show level ε (stripCentre c d c' d' z z').1 = _ from this]
      simp only [stripCentre, stripMiddle]
      exact ⟨by nlinarith, fun e => by exfalso; nlinarith⟩
  have hx0 : L x = 0 := le_antisymm
    (convexHull_min (t := L ⁻¹' Set.Iic 0) (fun v hv => (hneg v hv).1)
      ((convex_Iic (0 : ℝ)).affine_preimage L) hx')
    (convexHull_min (t := L ⁻¹' Set.Ici 0) (fun v hv => (hpos v hv).1)
      ((convex_Ici (0 : ℝ)).affine_preimage L) hx)
  have hA := mem_convexHull_face L (fun v hv => (hpos v hv).1) hx hx0
  have hB := mem_convexHull_face (-L) (fun v hv => by simpa using (hneg v hv).1) hx'
    (by simp [hx0])
  by_cases heq : level ε b = level ε c
  swap
  · have hnone : T' ∩ {v | (-L) v = 0} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v hv =>
      heq ((hneg v hv.1).2 (by simpa using hv.2)).1
    rw [hnone, convexHull_empty] at hB
    exact hB.elim
  have hA' : T ∩ {v | L v = 0} ⊆ {(b, z), (b', z')} := fun v hv => (hpos v hv.1).2 hv.2
  have hB' : T' ∩ {v | (-L) v = 0} ⊆ {(c, z), (c', z')} := fun v hv =>
    ((hneg v hv.1).2 (by simpa using hv.2)).2
  rcases hside heq with ⟨rfl, rfl⟩ | hstrict
  · exact convexHull_mono (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left)
      (convexHull_inter_of_subset_pair hA' hB' ⟨hA, hB⟩)
  -- on the line the two walls are strictly apart
  exfalso
  let K : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ := (((z' - z) * (b.1 - c.1)) •
    (((z' - z) • (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ) -
      (c'.1 - c.1) • LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap -
      AffineMap.const ℝ _ ((z' - z) * c.1 - (c'.1 - c.1) * z)))
  have hK : ∀ v, K v = (z' - z) * (b.1 - c.1) *
      ((z' - z) * (v.1.1 - c.1) - (c'.1 - c.1) * (v.2 - z)) := fun v => by
    simp [K]
    left
    ring
  have hbne : b.1 - c.1 ≠ 0 := fun e => by simp [e] at hstrict
  have h₀ : K x = 0 := convexHull_min (t := K ⁻¹' {0}) (fun v hv => by
      show K v = 0
      rcases hB' hv with rfl | rfl <;> rw [hK] <;> simp only <;> ring_nf)
    ((convex_singleton (0 : ℝ)).affine_preimage K) hB
  have h₁ : 0 < K x := convexHull_min (t := K ⁻¹' Set.Ioi 0) (fun v hv => by
      show 0 < K v
      rw [hK]
      rcases hA' hv with rfl | rfl
      · have hp := mul_self_pos.2 (mul_ne_zero (sub_pos.2 hz).ne' hbne)
        simp only
        linarith
      · have hp := mul_pos (mul_pos (sub_pos.2 hz) (sub_pos.2 hz)) hstrict
        simp only
        linarith)
    ((convex_Ioi (0 : ℝ)).affine_preimage K) hA
  linarith

/-- A wall stays between its two heights. -/
theorem strip_height (hz : z ≤ z') {q : Fin 4} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (stripFan a b a' b' z z' q))) : x.2 ∈ Set.Icc z z' := by
  refine convexHull_min (t := {v : (ℝ × ℝ) × ℝ | v.2 ∈ Set.Icc z z'}) ?_
    ((convex_Icc z z').linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) hx
  intro v hv
  rcases mem_stripFan_cases hv with ⟨j, rfl⟩ | rfl
  · fin_cases j <;> simp [stripCorner, hz]
  · exact ⟨by simp only [stripCentre]; linarith, by simp only [stripCentre]; linarith⟩

/-- At its two heights a wall is spanned by its ends there. -/
theorem strip_face (hz : z < z') {q : Fin 4} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (stripFan a b a' b' z z' q))) :
    (x.2 = z → x ∈ convexHull ℝ (Set.range (stripFan a b a' b' z z' q) ∩ {(a, z), (b, z)})) ∧
      (x.2 = z' →
        x ∈ convexHull ℝ (Set.range (stripFan a b a' b' z z' q) ∩ {(a', z'), (b', z')})) := by
  let f : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap - AffineMap.const ℝ _ z
  let g : (ℝ × ℝ) × ℝ →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ z' - (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  have hf : ∀ v ∈ Set.range (stripFan a b a' b' z z' q), 0 ≤ f v ∧ 0 ≤ g v := fun v hv => by
    have := strip_height hz.le (subset_convexHull ℝ _ hv)
    exact ⟨by simpa [f] using this.1, by simpa [g] using this.2⟩
  constructor <;> intro he
  · refine convexHull_mono ?_ (mem_convexHull_face f (fun v hv => (hf v hv).1) hx (by simp [f, he]))
    rintro v ⟨hv, h0⟩
    refine ⟨hv, ?_⟩
    rcases mem_stripFan_cases hv with ⟨j, rfl⟩ | rfl
    · fin_cases j <;> simp [f, stripCorner, sub_eq_zero, hz.ne'] at h0 ⊢
    · simp [f, stripCentre] at h0
      linarith
  · refine convexHull_mono ?_ (mem_convexHull_face g (fun v hv => (hf v hv).2) hx (by simp [g, he]))
    rintro v ⟨hv, h0⟩
    refine ⟨hv, ?_⟩
    rcases mem_stripFan_cases hv with ⟨j, rfl⟩ | rfl
    · fin_cases j <;> simp [g, stripCorner, sub_eq_zero, hz.ne'] at h0 ⊢
    · simp [g, stripCentre] at h0
      linarith

end

end GlFoam
