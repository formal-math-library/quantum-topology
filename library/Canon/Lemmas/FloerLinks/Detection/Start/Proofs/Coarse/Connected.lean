/-
Lemmas only: connected values of a side give connected cubes and chained boundary squares.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideValue
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutCurve
import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Connectedness through the value of a side

Near a point where the value of a two-sided set is strictly between zero and one a weighted square
has the nearest vertices of all close points, so along a connected set of such values the squares
at the nearest vertices are chained by common edges; each square is at the nearest vertex of a
point with value one sixteenth.  Where the value is at most one sixteenth, close points have
cubes in one region, so a connected outside gives one region.

## Main results

* `FloerLinks.Lattice.IsTwoSided.edgeChained_of_isPreconnected`
* `FloerLinks.Lattice.exists_sideValue_eq_of_mem_outerFaces`
* `FloerLinks.Lattice.IsTwoSided.exists_edgeChained_mixed`: squares chained to the other sign.
* `FloerLinks.Lattice.IsTwoSided.sameRegion_of_outside`: one region outside.
-/

noncomputable section

open Set Filter Topology Grid.Cubical Finset Metric
open FloerLinks.Detection (outerFaces mem_outerFaces squareVertices mem_squareVertices)
open Canon (toSphereThree SphereThree)

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {P : Finset Vertex} {v : Vertex} {y : Space}

/-- Boundary squares chained by common edges are chained backwards too. -/
theorem EdgeChained.symm {s t : Square} (hs : s ∈ outerFaces P) (h : EdgeChained P s t) :
    EdgeChained P t s := by
  suffices t ∈ outerFaces P ∧ EdgeChained P t s from this.2
  induction h with
  | refl => exact ⟨hs, .refl⟩
  | @tail a b _ hab ih =>
    obtain ⟨hb, u, w, ha, hb'⟩ := hab
    exact ⟨hb, (Relation.ReflTransGen.single ⟨ih.1, u, w, hb', ha⟩).trans ih.2⟩

/-- The squares of a two-sided set at a vertex are chained by common edges. -/
theorem IsTwoSided.edgeChained_at_vertex (h : IsTwoSided P) {s t : Square} (hs : s ∈ outerFaces P)
    (hsv : v ∈ squareVertices s) (ht : t ∈ outerFaces P) (htv : v ∈ squareVertices t) :
    EdgeChained P s t := by
  obtain ⟨o, hf, he, hm⟩ := exists_face_of_mem hs hsv true
  obtain ⟨o', hf', he', hm'⟩ := exists_face_of_mem ht htv true
  have hreg := (h.isRegular_signedLayout (σ := fun _ => true) fun v => .inl fun _ _ _ _ _ _ => rfl)
  have hn : IsNegFace (signedLayout P fun _ => true).sheets (signedLayout P fun _ => true).neg v o
      s.plane := (isNegFace_signedLayout_iff he).2 (by simpa using of_decide_eq_true hm)
  have hn' : IsNegFace (signedLayout P fun _ => true).sheets (signedLayout P fun _ => true).neg v
      o' t.plane := (isNegFace_signedLayout_iff he').2 (by simpa using of_decide_eq_true hm')
  have hchain := hreg.negFaces v o o' _ _
    ((h.sameSector v o o').2 (iff_of_true (of_decide_eq_true hm) (of_decide_eq_true hm'))) hn hn'
  rw [← hf, ← hf']
  clear hn' hm' he' hf'
  suffices ∀ x : Octant × Plane, Relation.ReflTransGen
      (EdgeJoinedAt (signedLayout P fun _ => true).sheets (signedLayout P fun _ => true).neg v)
      (o, s.plane) x → EdgeChained P (octantFace v o s.plane) (octantFace v x.1 x.2) from
    this _ hchain
  intro x hx
  induction hx with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨hb, r, har, hbr, hsteps⟩ := hab
    refine ih.tail ⟨Finset.mem_coe.1 hb.1, v, edgeEnd v a.1 r,
      boundary_face_ne_zero v a.1 har.symm, ?_⟩
    rw [← edgeEnd_eq_of_side (sameSector_of_isEdgeStep hsteps).2]
    exact boundary_face_ne_zero v b.1 hbr.symm

/-- Of two weighted octants on different sides of the set some pair across a face are weighted. -/
theorem exists_weighted_face {p : ℝ × ℝ × ℝ} {a b : Octant} (ha : 0 < octantWeight v a p)
    (hb : 0 < octantWeight v b p)
    (hne : ¬(octantCube v a ∈ P ↔ octantCube v b ∈ P)) :
    ∃ o q, IsExposed (↑(outerFaces P) : Set Square) v o q ∧
      0 < octantWeight v o p ∧ 0 < octantWeight v (o.flip q) p := by
  by_contra hno
  push Not at hno
  -- moving one axis towards `b` keeps weight and side
  have move : ∀ q (c : Octant), 0 < octantWeight v c p → (octantCube v c ∈ P ↔ octantCube v a ∈ P) →
      ∃ c' : Octant, 0 < octantWeight v c' p ∧ (octantCube v c' ∈ P ↔ octantCube v a ∈ P) ∧
        c'.side q = b.side q ∧ ∀ r, r ≠ q → c'.side r = c.side r := by
    intro q c hc hca
    by_cases hq : c.side q = b.side q
    · exact ⟨c, hc, hca, hq, fun _ _ => rfl⟩
    · have hflip := octantWeight_pos_flip hc hb hq
      refine ⟨c.flip q, hflip, ?_, ?_, fun r hr => c.side_flip_of_ne hr⟩
      · refine (Iff.trans ?_ hca)
        by_contra hh
        exact (hno c q (isExposed_outerFaces_iff.2 hh) hc).not_gt hflip
      · rw [Octant.side_flip_self]
        exact (Bool.eq_not_of_ne (Ne.symm hq)).symm
  obtain ⟨c₁, h₁, m₁, e₁, k₁⟩ := move .yz a ha Iff.rfl
  obtain ⟨c₂, h₂, m₂, e₂, k₂⟩ := move .xz c₁ h₁ m₁
  obtain ⟨c₃, -, m₃, e₃, k₃⟩ := move .xy c₂ h₂ m₂
  have hcb : c₃ = b := Octant.ext_side fun r => by
    cases r
    · exact e₃
    · exact (k₃ .xz (by decide)).trans e₂
    · exact ((k₃ .yz (by decide)).trans (k₂ .yz (by decide))).trans e₁
  exact hne (hcb ▸ m₃).symm

/-- A lattice point one step or none from the vertex towards an octant, and none across its face,
is a vertex of the face. -/
theorem mem_squareVertices_of_normalCoord {o : Octant} {p : Plane} {v' : Vertex}
    (h₀ : normalCoord p v' = normalCoord p v)
    (h : ∀ q, normalCoord q v' = normalCoord q v ∨
      normalCoord q v' = normalCoord q v + if o.side q then 1 else -1) :
    v' ∈ squareVertices (octantFace v o p) := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨x', y', z'⟩ := v'
  obtain ⟨i, j, k⟩ := o
  have h₁ := h .yz
  have h₂ := h .xz
  have h₃ := h .xy
  rw [mem_squareVertices]
  cases p <;> cases i <;> cases j <;> cases k <;>
    simp [octantFace, normalCoord, Octant.side, Square.top, Square.middle₁, Square.middle₂]
      at h₀ h₁ h₂ h₃ ⊢ <;> omega

/-- Where the value is strictly between zero and one a square of the set is at the nearest vertex
and at those of all close points. -/
theorem eventually_exists_common_face (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (h₀ : 0 < sideValue N κ P y) (h₁ : sideValue N κ P y < 1) :
    ∀ᶠ z in 𝓝 y, ∃ s ∈ outerFaces P,
      vertexNear N y ∈ squareVertices s ∧ vertexNear N z ∈ squareVertices s := by
  classical
  set v := vertexNear N y with hv
  have hn : IsNear v (latticeCoords N y) := isNear_nearestVertex _
  rw [sideValue_eq_sum hκ hκ₁ hn] at h₀ h₁
  obtain ⟨a, ha, ha'⟩ := exists_ne_zero_of_sum_ne_zero h₀.ne'
  obtain ⟨b, hb, hb'⟩ : ∃ b, octantCube v b ∉ P ∧
      0 < octantWeight v b (magnified N κ v y) := by
    by_contra! hall
    refine h₁.ne ?_
    rw [← sum_octantWeight v (magnified N κ v y)]
    refine sum_subset (subset_univ _) fun b _ hb => ?_
    exact le_antisymm (hall b fun hm => hb (mem_filter.2 ⟨mem_univ b, hm⟩))
      (octantWeight_nonneg _ _ _)
  obtain ⟨o, p, he, hwo, hwf⟩ := exists_weighted_face
    ((octantWeight_nonneg _ _ _).lt_of_ne' ha') hb'
    (fun h => hb (h.1 (mem_filter.1 ha).2))
  have hclose : ∀ q, ∀ᶠ z in 𝓝 y,
      |pointCoord q (latticeCoords N z) - pointCoord q (latticeCoords N y)| < 1 / 8 := by
    intro q
    obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
    have hc : Continuous fun z : Space => pointCoord q (latticeCoords N z) :=
      hT ▸ (contDiff_pointCoord q).continuous.comp T.continuous
    exact Metric.tendsto_nhds.1 (hc.tendsto y) _ (by norm_num)
  filter_upwards [hclose .yz, hclose .xz, hclose .xy] with z hz₁ hz₂ hz₃
  refine ⟨octantFace v o p, Finset.mem_coe.1 he, Detection.squareVertices_octantFace v o p, ?_⟩
  have key : ∀ q, normalCoord q (vertexNear N z) = normalCoord q v ∨
      (q ≠ p ∧ normalCoord q (vertexNear N z) =
        normalCoord q v + if o.side q then 1 else -1) := by
    intro q
    have hz : |pointCoord q (latticeCoords N z) - pointCoord q (latticeCoords N y)| < 1 / 8 := by
      cases q <;> assumption
    obtain ⟨e₁, e₂⟩ := abs_lt.1 hz
    obtain ⟨f₁, f₂⟩ := abs_le.1 (abs_sub_nearestVertex (latticeCoords N y) q)
    obtain ⟨g₁, g₂⟩ := abs_le.1 (abs_sub_nearestVertex (latticeCoords N z) q)
    rw [← vertexNear, ← hv] at f₁ f₂
    rw [← vertexNear] at g₁ g₂
    set n := normalCoord q (vertexNear N z)
    set m := normalCoord q v
    have hd₁ : n - m < 2 := by
      have : ((n - m : ℤ) : ℝ) < 2 := by push_cast; linarith
      exact_mod_cast this
    have hd₂ : -2 < n - m := by
      have : (-2 : ℝ) < ((n - m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    by_cases heq : n = m
    · exact .inl heq
    refine .inr ?_
    have hmag : pointCoord q (magnified N κ v y) - m =
        (pointCoord q (latticeCoords N y) - m) / κ := by
      rw [magnified_eq_magnifyAt, magnifyAt, pointCoord_ofCoord]
      ring
    have hside : ∀ c : Octant, 0 < octantWeight v c (magnified N κ v y) →
        n = m + if c.side q then 1 else -1 := by
      intro c hc
      have hc' := (octantWeight_pos_iff.1 hc) q
      rw [hmag] at hc'
      rcases (show n = m + 1 ∨ n = m - 1 by omega) with e | e
      · cases hs : c.side q
        · exfalso
          have : (n : ℝ) = m + 1 := by exact_mod_cast e
          rw [hs, sideWeight, if_neg (by simp), step_of_ge (by rw [le_div_iff₀ hκ]; linarith),
            sub_self] at hc'
          exact lt_irrefl _ hc'
        · simpa using e
      · cases hs : c.side q
        · simpa [sub_eq_add_neg] using e
        · exfalso
          have : (n : ℝ) = m - 1 := by exact_mod_cast e
          rw [hs, sideWeight, if_pos rfl, step_of_le (by rw [div_le_iff₀ hκ]; linarith)] at hc'
          exact lt_irrefl _ hc'
    refine ⟨fun hqp => ?_, hside o hwo⟩
    subst hqp
    have e₁ := hside o hwo
    have e₂ := hside (o.flip q) hwf
    rw [Octant.side_flip_self] at e₂
    cases hs : o.side q <;> rw [hs] at e₁ e₂ <;> simp at e₁ e₂ <;> omega
  refine mem_squareVertices_of_normalCoord ?_ fun q => (key q).imp_right And.right
  exact (key p).elim id fun h => absurd rfl h.1

/-- Where the value is strictly between zero and one a square is at the nearest vertex. -/
theorem exists_face_vertexNear (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (h₀ : 0 < sideValue N κ P y) (h₁ : sideValue N κ P y < 1) :
    ∃ s ∈ outerFaces P, vertexNear N y ∈ squareVertices s :=
  let ⟨s, hs, hv, _⟩ := (eventually_exists_common_face hκ hκ₁ h₀ h₁).self_of_nhds
  ⟨s, hs, hv⟩

/-- **Chains along a connected set of values** strictly between zero and one. -/
theorem IsTwoSided.edgeChained_of_isPreconnected (h : IsTwoSided P) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {A : Set Space} (hA : IsPreconnected A) (hval : ∀ z ∈ A, sideValue N κ P z ∈ Set.Ioo (0 : ℝ) 1)
    {y y' : Space} (hy : y ∈ A) (hy' : y' ∈ A) {s t : Square} (hs : s ∈ outerFaces P)
    (hsv : vertexNear N y ∈ squareVertices s) (ht : t ∈ outerFaces P)
    (htv : vertexNear N y' ∈ squareVertices t) : EdgeChained P s t := by
  refine hA.induction₂ (fun a b => ∀ s ∈ outerFaces P, vertexNear N a ∈ squareVertices s →
    ∀ t ∈ outerFaces P, vertexNear N b ∈ squareVertices t → EdgeChained P s t) (fun a ha => ?_)
    (fun a b c _ hb _ hab hbc s hs hsv t ht htv => ?_)
    (fun a b _ _ hab s hs hsv t ht htv => (hab t ht htv s hs hsv).symm ht) hy hy' s hs hsv t ht htv
  · refine nhdsWithin_le_nhds ?_
    filter_upwards [eventually_exists_common_face hκ hκ₁ (hval a ha).1 (hval a ha).2]
      with z ⟨f, hf, hfa, hfz⟩ s hs hsv t ht htv
    exact (h.edgeChained_at_vertex hs hsv hf hfa).trans (h.edgeChained_at_vertex hf hfz ht htv)
  · obtain ⟨f, hf, hfb⟩ := exists_face_vertexNear hκ hκ₁ (hval b hb).1 (hval b hb).2
    exact (hab s hs hsv f hf hfb).trans (hbc f hf hfb t ht htv)

/-- The value at the centre of a cube tells whether it is in the set. -/
theorem sideValue_latticeSpace_centre (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (c : Vertex) :
    sideValue N κ P (latticeSpace N (centre c)) = if c ∈ P then 1 else 0 := by
  classical
  have hcell : ∀ (q : Plane) (d : Vertex), cellWeight (normalCoord q d) (pointCoord q (centre c)) =
      if normalCoord q d = normalCoord q c then 1 else 0 := by
    intro q d
    rw [show pointCoord q (centre c) = (normalCoord q c : ℝ) + 1 / 2 by cases q <;> rfl, cellWeight]
    rcases lt_trichotomy (normalCoord q d) (normalCoord q c) with hlt | heq | hgt
    · have : (normalCoord q d : ℝ) + 1 ≤ normalCoord q c := by exact_mod_cast hlt
      rw [if_neg hlt.ne, step_of_ge (by linarith), step_of_ge (by linarith), sub_self]
    · rw [if_pos heq, heq, step_of_ge (by linarith), step_of_le (by linarith), sub_zero]
    · have : (normalCoord q c : ℝ) + 1 ≤ normalCoord q d := by exact_mod_cast hgt
      rw [if_neg hgt.ne', step_of_le (by linarith), step_of_le (by linarith), sub_self]
  rw [sideValue, latticeCoords_latticeSpace hN, shrinkPoint_centre hκ hκ₁]
  have hcube : ∀ d, cubeWeight d (centre c) = if d = c then 1 else 0 := by
    intro d
    by_cases hd : d = c
    · subst hd
      rw [if_pos rfl, cubeWeight]
      exact prod_eq_one fun q _ => by rw [hcell, if_pos rfl]
    · obtain ⟨q, hq⟩ : ∃ q, normalCoord q d ≠ normalCoord q c := by
        by_contra! hall
        exact hd (ext_normalCoord hall)
      rw [if_neg hd, cubeWeight]
      exact prod_eq_zero (mem_planes q) (by rw [hcell, if_neg hq])
  rw [sum_congr rfl fun d _ => hcube d, sum_ite_eq']

/-- **Each square is at the nearest vertex of a point with value one sixteenth.** -/
theorem exists_sideValue_eq_of_mem_outerFaces (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {s : Square} (hs : s ∈ outerFaces P) :
    ∃ y, sideValue N κ P y = 1 / 16 ∧ vertexNear N y ∈ squareVertices s := by
  classical
  set g : ℝ → Space := fun r =>
    latticeSpace N ((1 - r) • centre (s.cubeOn false) + r • centre (s.cubeOn true))
  have hg : Continuous g := (contDiff_latticeSpace (N := N)).continuous.comp (by fun_prop)
  have hend : ∀ up, sideValue N κ P (g (if up then 1 else 0)) =
      if s.cubeOn up ∈ P then 1 else 0 := fun up => by
    rw [← sideValue_latticeSpace_centre hN hκ hκ₁ (s.cubeOn up)]
    cases up <;> simp [g]
  have h0 := hend false
  have h1 := hend true
  simp only [Bool.false_eq_true, if_false] at h0
  simp only [if_true] at h1
  have hdiff := mem_outerFaces.1 hs
  have hsub : (1 / 16 : ℝ) ∈ Set.uIcc (sideValue N κ P (g 0)) (sideValue N κ P (g 1)) := by
    rw [h0, h1, Set.mem_uIcc]
    split_ifs <;> first | (exfalso; tauto) | norm_num
  obtain ⟨r, hr, hrv⟩ := intermediate_value_uIcc (f := fun r => sideValue N κ P (g r))
    ((contDiff_sideValue hκ hκ₁).continuous.comp hg).continuousOn hsub
  rw [Set.uIcc_of_le zero_le_one] at hr
  have hrv' : sideValue N κ P (g r) = 1 / 16 := hrv
  refine ⟨g r, hrv', ?_⟩
  have hr0 : r ≠ 0 := fun e => by rw [e, h0] at hrv'; split_ifs at hrv' <;> norm_num at hrv'
  have hr1 : r ≠ 1 := fun e => by rw [e, h1] at hrv'; split_ifs at hrv' <;> norm_num at hrv'
  have hlo : 0 < r := hr.1.lt_of_ne' hr0
  have hhi : r < 1 := hr.2.lt_of_ne hr1
  rw [mem_squareVertices]
  refine .inr (.inl ?_)
  simp only [vertexNear, g]
  rw [latticeCoords_latticeSpace hN]
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  have k₁ : ∀ n : ℤ, ⌊(1 - r) * ((n : ℝ) + 1 / 2) + r * ((n : ℝ) + 1 / 2) + 1 / 2⌋ = n + 1 :=
    fun n => by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
  have k₂ : ∀ n : ℤ, ⌊(1 - r) * (((n - 1 : ℤ) : ℝ) + 1 / 2) + r * ((n : ℝ) + 1 / 2) + 1 / 2⌋ = n :=
    fun n => by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
  cases p <;>
    simp only [nearestVertex, centre, Square.cubeOn, Square.top, Plane.normal, Prod.smul_mk,
      Prod.mk_add_mk, smul_eq_mul, Bool.false_eq_true, if_false, if_true, sub_zero,
      k₁, k₂]

/-- **Squares chained to the other sign**, if every component of the level comes to a vertex with
both signs. -/
theorem IsTwoSided.exists_edgeChained_mixed (h : IsTwoSided P) (hN : 0 < N) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {σ : Square → Bool}
    (hmeet : ∀ y, sideValue N κ P y = 1 / 16 →
      ∃ y' ∈ connectedComponentIn {y | sideValue N κ P y = 1 / 16} y,
        ∃ s ∈ outerFaces P, ∃ t ∈ outerFaces P, vertexNear N y' ∈ squareVertices s ∧
          vertexNear N y' ∈ squareVertices t ∧ σ s ≠ σ t) :
    ∀ s ∈ outerFaces P, ∃ t ∈ outerFaces P, σ t ≠ σ s ∧ EdgeChained P s t := by
  intro s hs
  obtain ⟨y, hy, hsv⟩ := exists_sideValue_eq_of_mem_outerFaces hN hκ hκ₁ hs
  obtain ⟨y', hy', a, ha, b, hb, hav, hbv, hab⟩ := hmeet y hy
  have hchain : ∀ t ∈ outerFaces P, vertexNear N y' ∈ squareVertices t → EdgeChained P s t :=
    fun t ht htv => h.edgeChained_of_isPreconnected hκ hκ₁ isPreconnected_connectedComponentIn
      (fun z hz => by
        have hz' : z ∈ {y | sideValue N κ P y = 1 / 16} := connectedComponentIn_subset _ _ hz
        rw [show sideValue N κ P z = 1 / 16 from hz']
        constructor <;> norm_num)
      (mem_connectedComponentIn hy) hy' hs hsv ht htv
  by_cases hsa : σ a = σ s
  · exact ⟨b, hb, fun e => hab (hsa.trans e.symm), hchain b hb hbv⟩
  · exact ⟨a, ha, hsa, hchain a ha hav⟩

/-- Close points of small value have cubes in one region. -/
theorem IsTwoSided.eventually_sameRegion_cubeOf (h : IsTwoSided P) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hy : sideValue N κ P y ≤ 1 / 16) :
    ∀ᶠ z in 𝓝 y, sideValue N κ P z ≤ 1 / 16 →
      SameRegion (↑(outerFaces P) : Set Square) (cubeOf N y) (cubeOf N z) := by
  filter_upwards [eventually_isNear_latticeCoords
    (isNear_nearestVertex (latticeCoords N y))] with z hz hzv
  set v := nearestVertex (latticeCoords N y)
  have key : ∀ {x : Space}, IsNear v (latticeCoords N x) → sideValue N κ P x ≤ 1 / 16 →
      ∃ a, octantCube v a = cubeOf N x ∧ octantCube v a ∉ P := by
    intro x hx hxv
    obtain ⟨a, ha, h8⟩ :=
      exists_octantCube_eq_of_mem_closedCube (κ := κ) hκ hκ₁ hx (mem_closedCube_cubeOf N x)
    refine ⟨a, ha, fun hm => ?_⟩
    have : octantWeight v a (magnified N κ v x) ≤ sideValue N κ P x := by
      rw [sideValue_eq_sum hκ hκ₁ hx]
      exact single_le_sum (f := fun b => octantWeight v b (magnified N κ v x))
        (fun b _ => octantWeight_nonneg _ _ _) (mem_filter.2 ⟨mem_univ a, hm⟩)
    linarith
  obtain ⟨a, ha, hap⟩ := key (isNear_nearestVertex _) hy
  obtain ⟨b, hb, hbp⟩ := key hz hzv
  rw [← ha, ← hb]
  exact ((h.sameSector v a b).2 (iff_of_false hap hbp)).sameRegion

/-- **One region outside**, if the points of small value are connected. -/
theorem IsTwoSided.sameRegion_of_outside (h : IsTwoSided P) (hN : 0 < N) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hA : IsPreconnected {y | sideValue N κ P y ≤ 1 / 16}) {c c' : Vertex}
    (hc : c ∉ P) (hc' : c' ∉ P) : SameRegion (↑(outerFaces P) : Set Square) c c' := by
  have key : ∀ d, d ∉ P → latticeSpace N (centre d) ∈ {y | sideValue N κ P y ≤ 1 / 16} ∧
      cubeOf N (latticeSpace N (centre d)) = d := fun d hd => by
    refine ⟨by
      show sideValue N κ P (latticeSpace N (centre d)) ≤ 1 / 16
      rw [sideValue_latticeSpace_centre hN hκ hκ₁, if_neg hd]
      norm_num, ext_normalCoord fun q => ?_⟩
    obtain ⟨h₁, h₂⟩ := mem_closedCube_cubeOf N (latticeSpace N (centre d)) q
    rw [latticeCoords_latticeSpace hN,
      show pointCoord q (centre d) = (normalCoord q d : ℝ) + 1 / 2 by cases q <;> rfl] at h₁ h₂
    set n := normalCoord q (cubeOf N (latticeSpace N (centre d)))
    have e₁ : n < normalCoord q d + 1 := by
      exact_mod_cast (show (n : ℝ) < normalCoord q d + 1 by linarith)
    have e₂ : normalCoord q d < n + 1 := by
      exact_mod_cast (show (normalCoord q d : ℝ) < n + 1 by linarith)
    omega
  obtain ⟨hm, e⟩ := key c hc
  obtain ⟨hm', e'⟩ := key c' hc'
  rw [← e, ← e']
  exact hA.induction₂
    (fun a b => SameRegion (↑(outerFaces P) : Set Square) (cubeOf N a) (cubeOf N b))
    (fun a ha => eventually_nhdsWithin_iff.2 (h.eventually_sameRegion_cubeOf hκ hκ₁ ha))
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hm hm'

/-- Space outside a ball is connected. -/
theorem isPreconnected_norm_gt {r : ℝ} (hr : 0 ≤ r) : IsPreconnected {y : Space | r < ‖y‖} := by
  have e : {y : Space | r < ‖y‖} =
      (fun q : ℝ × Space => q.1 • q.2) '' (Set.Ioi r ×ˢ Metric.sphere (0 : Space) 1) := by
    ext y
    refine ⟨fun (hy : r < ‖y‖) => ⟨(‖y‖, ‖y‖⁻¹ • y), ⟨hy, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hr.trans_lt hy).ne']
    · simp [smul_smul, mul_inv_cancel₀ (hr.trans_lt hy).ne']
    · rintro ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      show r < ‖a • u‖
      rwa [norm_smul, hu, mul_one, Real.norm_of_nonneg (hr.trans (le_of_lt ha))]
  rw [e]
  refine (isPreconnected_Ioi.prod (isPreconnected_sphere ?_ _ _)).image _ (by fun_prop)
  simp [← Module.finrank_eq_rank]

/-- A set containing the outside of a ball is connected in space if it is with the point at
infinity. -/
theorem isPreconnected_of_insert_northPole {A : Set Space} {r : ℝ}
    (hA : ∀ y : Space, r < ‖y‖ → y ∈ A)
    (h : IsPreconnected (insert SphereThree.northPole (toSphereThree '' A))) :
    IsPreconnected A := by
  set R := max r 0
  have hsub : {y : Space | R < ‖y‖} ⊆ A := fun y hy => hA y ((le_max_left r 0).trans_lt hy)
  have hout := isPreconnected_norm_gt (le_max_right r 0)
  intro U V hU hV hcover hUne hVne
  wlog hside : {y : Space | R < ‖y‖} ⊆ U generalizing U V
  · have hsideV : {y : Space | R < ‖y‖} ⊆ V ∨ (A ∩ (U ∩ V)).Nonempty := by
      refine or_iff_not_imp_left.2 fun hnV => ?_
      obtain ⟨y, hy, hyU⟩ := Set.not_subset.1 hside
      obtain ⟨z, hz, hzV⟩ := Set.not_subset.1 hnV
      obtain ⟨x, hx, hxUV⟩ := hout U V hU hV (hsub.trans hcover)
        ⟨z, hz, (hcover (hsub hz)).resolve_right hzV⟩
        ⟨y, hy, (hcover (hsub hy)).resolve_left hyU⟩
      exact ⟨x, hsub hx, hxUV⟩
    rcases hsideV with h₁ | h₁
    · have := this V U hV hU (by rwa [Set.union_comm]) hVne hUne h₁
      rwa [Set.inter_comm U V]
    · exact h₁
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hVball : ∀ y ∈ A, y ∈ V → ‖y‖ ≤ R := fun y hy hyV => not_lt.1 fun hlt =>
    (Set.eq_empty_iff_forall_notMem.1 hempty) y ⟨hy, hside hlt, hyV⟩
  set K := toSphereThree '' Metric.closedBall (0 : Space) R
  have hK : IsClosed K :=
    ((isCompact_closedBall _ _).image Canon.continuous_toSphereThree).isClosed
  have hpoleK : SphereThree.northPole ∉ K := by
    rintro ⟨y, -, hy⟩
    exact (Canon.range_toSphereThree.le ⟨y, hy⟩) rfl
  obtain ⟨z, hz, hzU, hzV⟩ := h (toSphereThree '' U ∪ Kᶜ) (toSphereThree '' V)
    ((Canon.isOpenEmbedding_toSphereThree.isOpenMap _ hU).union hK.isOpen_compl)
    (Canon.isOpenEmbedding_toSphereThree.isOpenMap _ hV)
    (by
      rintro z (rfl | ⟨y, hy, rfl⟩)
      · exact .inl (.inr hpoleK)
      · rcases hcover hy with hy' | hy'
        exacts [.inl (.inl ⟨y, hy', rfl⟩), .inr ⟨y, hy', rfl⟩])
    ⟨_, Set.mem_insert _ _, .inr hpoleK⟩
    (hVne.elim fun y hy => ⟨toSphereThree y, .inr ⟨y, hy.1, rfl⟩, y, hy.2, rfl⟩)
  obtain ⟨y, hyV, rfl⟩ := hzV
  rcases hz with hz | ⟨y', hy', e⟩
  · exact Canon.range_toSphereThree.le ⟨y, rfl⟩ hz
  obtain rfl := Canon.toSphereThree_injective e
  rcases hzU with ⟨u, hu, e'⟩ | hu
  · obtain rfl := Canon.toSphereThree_injective e'
    exact (Set.eq_empty_iff_forall_notMem.1 hempty) _ ⟨hy', hu, hyV⟩
  · exact hu ⟨_, mem_closedBall_zero_iff.2 (hVball _ hy' hyV), rfl⟩

end FloerLinks.Lattice

end
