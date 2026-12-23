/-
The edges of a membrane triangulation.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs

/-!
# The edges of a membrane triangulation

Over a segment the bottom and the top edges have one side; over a point of a web the vertical edge
carries the walls of the segments there; in the middle plane an edge carries a lower wall, an
upper wall and the membrane, as many of them as the step of the flow prescribes.  So every edge is
that of a foam.

* `GlFoam.sidesAlong_lowerVertical`, `GlFoam.sidesAlong_upperVertical`,
  `GlFoam.mem_sidesAlong_middle`: the sides along the edges.
* `GlFoam.edgeShape_membrane`: every edge is a boundary edge, a regular edge or a binding.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

/-- A vertical edge carries the walls of the segments at its point. -/
theorem edgeShape_vertical {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {label : Fin T → ℕ}
    (Δ : PlaneWeb) {p : ℝ × ℝ} {z₀ z₁ zc : ℝ} (hz : z₀ ≠ z₁)
    (side : Fin Δ.numEdges → Fin T × Fin 3)
    (hinj : ∀ e e', side e = side e' → e = e')
    (hout : ∀ e, Δ.tail e = p →
      tail vertex (side e) = (p, z₀) ∧ head vertex (side e) = (p, z₁))
    (hin : ∀ e, Δ.head e = p →
      tail vertex (side e) = (p, z₁) ∧ head vertex (side e) = (p, z₀))
    (hapex : ∀ e ∈ Δ.segmentsThrough p, vertex (side e).1 ((side e).2 + 2) =
      ((1 / 2 : ℝ) • (Δ.tail e + Δ.head e), zc))
    (hlabel : ∀ e ∈ Δ.segmentsThrough p, label (side e).1 = Δ.thickness e)
    (hsides : ∀ e ∈ Δ.segmentsThrough p,
      sidesAlong vertex (side e) = (Δ.segmentsThrough p).image side)
    {e₀ : Fin Δ.numEdges} (he₀ : e₀ ∈ Δ.segmentsThrough p) :
    EdgeShape vertex label (side e₀) := by
  classical
  have hside : ∀ {e e' : Fin Δ.numEdges}, e ≠ e' → side e ≠ side e' := fun hne h =>
    hne (hinj _ _ h)
  rcases PlaneWeb.card_segmentsThrough he₀ with hc | hc
  · obtain ⟨e', hA, hne, hdir, hl⟩ := PlaneWeb.exists_opposite he₀ hc
    refine Or.inr (Or.inl ⟨side e', ?_, hside hne, ?_, ?_⟩)
    · rw [hsides e₀ he₀, hA, Finset.image_insert, Finset.image_singleton]
    · rcases hdir with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [(hin e' h').1, (hout e₀ h).2]
      · rw [(hout e' h').1, (hin e₀ h).2]
    · rw [hlabel e' (by rw [hA]; simp), hlabel e₀ he₀, hl]
  · obtain ⟨a, b, c, hA, hab, hbc, hac, hdir, hl⟩ := PlaneWeb.exists_split hc
    have ha : a ∈ Δ.segmentsThrough p := by rw [hA]; simp
    have hb : b ∈ Δ.segmentsThrough p := by rw [hA]; simp
    have hc' : c ∈ Δ.segmentsThrough p := by rw [hA]; simp
    refine exists_rightHandThree (a := side a) (b := side b) (c := side c) ?_
      ⟨hside hab, hside hbc, hside hac⟩ ?_ ?_ ?_ ?_ ?_
    · rw [hsides a ha, hA, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    · rcases hdir with ⟨h, h', -⟩ | ⟨h, h', -⟩
      · simp only [hout a h, hin b h', and_self]
      · simp only [hin a h, hout b h', and_self]
    · rcases hdir with ⟨h, -, h'⟩ | ⟨h, -, h'⟩
      · simp only [hout a h, hin c h', and_self]
      · simp only [hin a h, hout c h', and_self]
    · rw [hlabel a ha, hlabel b hb, hlabel c hc', hl]
    · obtain ⟨d, z, hd, he, hh⟩ : ∃ d z, d ≠ 0 ∧
          tail vertex (side a) - head vertex (side a) = ((0, 0), d) ∧
            head vertex (side a) = (p, z) := by
        rcases hdir with ⟨h, -⟩ | ⟨h, -⟩
        · exact ⟨z₀ - z₁, z₁, sub_ne_zero.2 hz, by rw [(hout a h).1, (hout a h).2]; ext <;> simp,
            (hout a h).2⟩
        · exact ⟨z₁ - z₀, z₀, sub_ne_zero.2 hz.symm, by rw [(hin a h).1, (hin a h).2]; ext <;> simp,
            (hin a h).2⟩
      rw [he, hh, hapex a ha, hapex b hb, hapex c hc']
      simp only [Prod.mk_sub_mk]
      exact rightHandOrder_vertical_or hd (PlaneWeb.middle_ne ha) (PlaneWeb.middle_ne hb)
        (PlaneWeb.middle_ne hc') (PlaneWeb.middle_not_ray ha hb hab)
        (PlaneWeb.middle_not_ray hb hc' hbc) (PlaneWeb.middle_not_ray hc' ha hac.symm)
        (PlaneWeb.middle_not_ray ha hc' hac)
    · rw [hsides a ha]
      exact Finset.mem_image_of_mem side he₀

open Classical in
/-- The side of a lower wall over a point of the lower web. -/
noncomputable def lowerVertical (Γ Γ' : PlaneWeb) (p : ℝ × ℝ) (e : Fin Γ.numEdges) :
    Fin (membraneSize Γ Γ') × Fin 3 :=
  rimSide Γ Γ' (Sum.inl e) (if Γ.tail e = p then 1 else 3)

open Classical in
/-- The side of an upper wall under a point of the upper web. -/
noncomputable def upperVertical (Γ Γ' : PlaneWeb) (p : ℝ × ℝ) (e : Fin Γ'.numEdges) :
    Fin (membraneSize Γ Γ') × Fin 3 :=
  rimSide Γ Γ' (Sum.inr (Sum.inl e)) (if Γ'.tail e = p then 3 else 1)

/-- The edge over which the rim `j` of a fan lies. -/
theorem mem_sidesAlong_rimSide (h : IsSquareStep Γ Γ' P) (i : MembraneFanIndex Γ Γ') (j : Fin 4)
    (x : Fin (membraneSize Γ Γ') × Fin 3) :
    x ∈ sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) ↔
      ∃ i' j', x = rimSide Γ Γ' i' j' ∧
        s(fanCorner Γ Γ' P i' j', fanCorner Γ Γ' P i' (j' + 1)) =
          s(fanCorner Γ Γ' P i j, fanCorner Γ Γ' P i (j + 1)) := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨t, k⟩ := x
    obtain ⟨i', j', rfl⟩ := membraneFan_surjective t
    have hcc := fanCentre_ne_corner h
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · exact ⟨i', j', rfl, by simpa [sidesAlong, edge, tail, head, membraneVertex_membraneFan]
        using hx⟩
    · simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan, hcc] at hx
    · simp [sidesAlong, edge, tail, head, membraneVertex_membraneFan, hcc] at hx
  · rintro ⟨i', j', rfl, he⟩
    simpa [sidesAlong, edge, tail, head, membraneVertex_membraneFan] using he

/-- The sides along a bottom edge. -/
theorem sidesAlong_bottom (h : IsSquareStep Γ Γ' P) (e : Fin Γ.numEdges) :
    sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' (Sum.inl e) 0) =
      {rimSide Γ Γ' (Sum.inl e) 0} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨self_mem_sidesAlong _, fun x hx => ?_⟩
  obtain ⟨i, j, rfl, he⟩ := (mem_sidesAlong_rimSide h _ _ x).1 hx
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals rcases i with e' | e' | u <;> simp [fanCorner] at he <;> try norm_num at he
  obtain rfl : e' = e := Γ.eq_of_ends (by
    rw [Sym2.eq_iff]
    tauto)
  rfl

/-- The sides along a top edge. -/
theorem sidesAlong_top (h : IsSquareStep Γ Γ' P) (e : Fin Γ'.numEdges) :
    sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' (Sum.inr (Sum.inl e)) 0) =
      {rimSide Γ Γ' (Sum.inr (Sum.inl e)) 0} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨self_mem_sidesAlong _, fun x hx => ?_⟩
  obtain ⟨i, j, rfl, he⟩ := (mem_sidesAlong_rimSide h _ _ x).1 hx
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals rcases i with e' | e' | u <;> simp [fanCorner] at he <;> try norm_num at he
  obtain rfl : e' = e := Γ'.eq_of_ends (by
    rw [Sym2.eq_iff]
    tauto)
  rfl

/-- The sides along a vertical edge over a point of the lower web. -/
theorem sidesAlong_lowerVertical (h : IsSquareStep Γ Γ' P) {p : ℝ × ℝ} {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) :
    sidesAlong (membraneVertex Γ Γ' P) (lowerVertical Γ Γ' p e) =
      (Γ.segmentsThrough p).image (lowerVertical Γ Γ' p) := by
  classical
  have hends : ∀ a ∈ Γ.segmentsThrough p, ∀ j, j = (if Γ.tail a = p then 1 else 3 : Fin 4) →
      s(fanCorner Γ Γ' P (Sum.inl a) j, fanCorner Γ Γ' P (Sum.inl a) (j + 1)) =
        s((p, (0 : ℝ)), (p, 1 / 2)) := by
    intro a ha j hj
    by_cases hp : Γ.tail a = p
    · rw [if_pos hp] at hj; subst hj; simp [fanCorner, hp]
    · rw [if_neg hp] at hj; subst hj
      simp [fanCorner, (PlaneWeb.mem_segmentsThrough.1 ha).resolve_left hp]
  ext x
  rw [lowerVertical, mem_sidesAlong_rimSide h, hends e he _ rfl]
  simp only [Finset.mem_image, lowerVertical]
  refine ⟨?_, fun ⟨a, ha, hx⟩ => ⟨_, _, hx.symm, hends a ha _ rfl⟩⟩
  rintro ⟨i, j, rfl, hij⟩
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals rcases i with a | a | u <;> simp [fanCorner] at hij <;> try norm_num at hij
  · exact ⟨a, PlaneWeb.mem_segmentsThrough.2 (Or.inl hij), by rw [if_pos hij]⟩
  · have : Γ.tail a ≠ p := fun hp => Γ.tail_ne_head a (hp.trans hij.symm)
    exact ⟨a, PlaneWeb.mem_segmentsThrough.2 (Or.inr hij), by rw [if_neg this]⟩

/-- The sides along a vertical edge under a point of the upper web. -/
theorem sidesAlong_upperVertical (h : IsSquareStep Γ Γ' P) {p : ℝ × ℝ} {e : Fin Γ'.numEdges}
    (he : e ∈ Γ'.segmentsThrough p) :
    sidesAlong (membraneVertex Γ Γ' P) (upperVertical Γ Γ' p e) =
      (Γ'.segmentsThrough p).image (upperVertical Γ Γ' p) := by
  classical
  have hends : ∀ a ∈ Γ'.segmentsThrough p, ∀ j, j = (if Γ'.tail a = p then 3 else 1 : Fin 4) →
      s(fanCorner Γ Γ' P (Sum.inr (Sum.inl a)) j,
          fanCorner Γ Γ' P (Sum.inr (Sum.inl a)) (j + 1)) =
        s((p, (1 : ℝ)), (p, 1 / 2)) := by
    intro a ha j hj
    by_cases hp : Γ'.tail a = p
    · rw [if_pos hp] at hj; subst hj; simp [fanCorner, hp]
    · rw [if_neg hp] at hj; subst hj
      simp [fanCorner, (PlaneWeb.mem_segmentsThrough.1 ha).resolve_left hp]
  ext x
  rw [upperVertical, mem_sidesAlong_rimSide h, hends e he _ rfl]
  simp only [Finset.mem_image, upperVertical]
  refine ⟨?_, fun ⟨a, ha, hx⟩ => ⟨_, _, hx.symm, hends a ha _ rfl⟩⟩
  rintro ⟨i, j, rfl, hij⟩
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals rcases i with a | a | u <;> simp [fanCorner] at hij <;> try norm_num at hij
  · have : Γ'.tail a ≠ p := fun hp => Γ'.tail_ne_head a (hp.trans hij.symm)
    exact ⟨a, PlaneWeb.mem_segmentsThrough.2 (Or.inr hij), by rw [if_neg this]⟩
  · exact ⟨a, PlaneWeb.mem_segmentsThrough.2 (Or.inl hij), by rw [if_pos hij]⟩

/-- A vertical edge over a point of the lower web. -/
theorem edgeShape_lowerVertical (h : IsSquareStep Γ Γ' P) {p : ℝ × ℝ} {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) :
    EdgeShape (membraneVertex Γ Γ' P) (membraneLabel Γ Γ') (lowerVertical Γ Γ' p e) := by
  classical
  refine edgeShape_vertical Γ (z₀ := 0) (z₁ := 1 / 2) (zc := (0 + 1 / 2) / 2) (by norm_num)
    (lowerVertical Γ Γ' p) (fun a b hab => Sum.inl_injective (rimSide_injective hab).1) ?_ ?_ ?_
    ?_ (fun a ha => sidesAlong_lowerVertical h ha) he
  · intro a ha
    simp [lowerVertical, ha, ends_rimSide, fanCorner]
  · intro a ha
    have : Γ.tail a ≠ p := fun hp => Γ.tail_ne_head a (hp.trans ha.symm)
    simp [lowerVertical, this, ha, ends_rimSide, fanCorner]
  · intro a _
    rw [lowerVertical, (ends_rimSide P _ _).2.2]
    simp [fanCentre, add_comm]
  · intro a _
    rw [lowerVertical]
    exact membraneLabel_membraneFan _ _

/-- A vertical edge under a point of the upper web. -/
theorem edgeShape_upperVertical (h : IsSquareStep Γ Γ' P) {p : ℝ × ℝ} {e : Fin Γ'.numEdges}
    (he : e ∈ Γ'.segmentsThrough p) :
    EdgeShape (membraneVertex Γ Γ' P) (membraneLabel Γ Γ') (upperVertical Γ Γ' p e) := by
  classical
  refine edgeShape_vertical Γ' (z₀ := 1 / 2) (z₁ := 1) (zc := (1 + 1 / 2) / 2) (by norm_num)
    (upperVertical Γ Γ' p)
    (fun a b hab => Sum.inl_injective (Sum.inr_injective (rimSide_injective hab).1)) ?_ ?_ ?_
    ?_ (fun a ha => sidesAlong_upperVertical h ha) he
  · intro a ha
    simp [upperVertical, ha, ends_rimSide, fanCorner]
  · intro a ha
    have : Γ'.tail a ≠ p := fun hp => Γ'.tail_ne_head a (hp.trans ha.symm)
    simp [upperVertical, this, ha, ends_rimSide, fanCorner]
  · intro a _
    rw [upperVertical, (ends_rimSide P _ _).2.2]
    simp [fanCentre]
  · intro a _
    rw [upperVertical]
    exact membraneLabel_membraneFan _ _

/-- The membrane, the lower and the upper walls over the segment from `p` to `q`. -/
theorem mem_sidesAlong_middle (h : IsSquareStep Γ Γ' P) {p q : ℝ × ℝ}
    (hpq : ∃ x, unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) {i : MembraneFanIndex Γ Γ'}
    {j : Fin 4} (hij : s(fanCorner Γ Γ' P i j, fanCorner Γ Γ' P i (j + 1)) =
      s((p, (1 / 2 : ℝ)), (q, 1 / 2)))
    (x : Fin (membraneSize Γ Γ') × Fin 3) :
    x ∈ sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) ↔
      (∃ a, Γ.tail a = p ∧ Γ.head a = q ∧ x = rimSide Γ Γ' (Sum.inl a) 2) ∨
      (∃ b, Γ'.tail b = p ∧ Γ'.head b = q ∧ x = rimSide Γ Γ' (Sum.inr (Sum.inl b)) 2) ∨
      ∃ k, s(P k, P (k + 1)) = s(p, q) ∧ x = rimSide Γ Γ' (Sum.inr (Sum.inr ())) k := by
  obtain ⟨y, hy, hy'⟩ := hpq
  rw [mem_sidesAlong_rimSide h, hij]
  constructor
  · rintro ⟨i', j', rfl, he⟩
    rcases i' with a | a | u
    · obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
      all_goals simp [fanCorner] at he <;> try norm_num at he
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨a, h₁, h₂, rfl⟩
      · exact absurd ⟨h₁.trans hy'.symm, h₂.trans hy.symm⟩ (h.not_against (Sum.inl a) y)
    · obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
      all_goals simp [fanCorner] at he <;> try norm_num at he
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact absurd ⟨h₂.trans hy'.symm, h₁.trans hy.symm⟩ (h.not_against (Sum.inr a) y)
      · exact Or.inr (Or.inl ⟨a, h₂, h₁, rfl⟩)
    · exact Or.inr (Or.inr ⟨j', by simpa [fanCorner] using he, rfl⟩)
  · rintro (⟨a, h₁, h₂, rfl⟩ | ⟨a, h₁, h₂, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨_, _, rfl, by simp [fanCorner, h₁, h₂]⟩
    · exact ⟨_, _, rfl, by simp [fanCorner, h₁, h₂]⟩
    · exact ⟨_, _, rfl, by simpa [fanCorner] using hk⟩

/-- The sides of the quadrilateral that run from one point to another. -/
theorem IsSquareStep.card_quadSides (h : IsSquareStep Γ Γ' P) (p q : ℝ × ℝ) :
    (Finset.univ.filter fun k => P k = p ∧ P (k + 1) = q).card =
      if ∃ k, P k = p ∧ P (k + 1) = q then 1 else 0 := by
  classical
  split_ifs with hk
  · obtain ⟨k, hk⟩ := hk
    refine Finset.card_eq_one.2 ⟨k, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [hk],
      fun l hl => h.corner_injective ?_⟩⟩
    rw [(Finset.mem_filter.1 hl).2.1, hk.1]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun k _ hk' => hk ⟨k, hk'⟩

/-- An edge of the middle plane. -/
theorem edgeShape_middle (h : IsSquareStep Γ Γ' P) {p q : ℝ × ℝ}
    (hpq : ∃ x, unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) {i : MembraneFanIndex Γ Γ'}
    {j : Fin 4} (hij : s(fanCorner Γ Γ' P i j, fanCorner Γ Γ' P i (j + 1)) =
      s((p, (1 / 2 : ℝ)), (q, 1 / 2))) :
    EdgeShape (membraneVertex Γ Γ' P) (membraneLabel Γ Γ') (rimSide Γ Γ' i j) := by
  classical
  have hmem := mem_sidesAlong_middle h hpq hij
  obtain ⟨y, hy, hy'⟩ := id hpq
  have hne : p ≠ q := fun e => by
    rcases y with y | y
    · exact Γ.tail_ne_head y (hy.trans (e.trans hy'.symm))
    · exact Γ'.tail_ne_head y (hy.trans (e.trans hy'.symm))
  have hstep := h.step p q
  rw [h.card_quadSides, h.card_quadSides] at hstep
  have hflow : ∀ Δ : PlaneWeb, (∀ x, ¬ (Δ.tail x = q ∧ Δ.head x = p)) →
      (∃ a, Δ.tail a = p ∧ Δ.head a = q ∧ Δ.netFlow p q = Δ.thickness a ∧
        ∀ a', Δ.tail a' = p ∧ Δ.head a' = q → a' = a) ∨
      ((∀ a, ¬ (Δ.tail a = p ∧ Δ.head a = q)) ∧ Δ.netFlow p q = 0) := by
    intro Δ hΔ
    by_cases hex : ∃ a, Δ.tail a = p ∧ Δ.head a = q
    · obtain ⟨a, ha⟩ := hex
      exact Or.inl ⟨a, ha.1, ha.2, PlaneWeb.netFlow_eq ha.1 ha.2,
        fun a' ha' => Δ.eq_of_ends (by rw [ha'.1, ha'.2, ha.1, ha.2])⟩
    · push Not at hex
      have hno : ∀ a, ¬ (Δ.tail a = p ∧ Δ.head a = q) := fun a ha => hex a ha.1 ha.2
      exact Or.inr ⟨hno, PlaneWeb.netFlow_eq_zero fun x => ⟨hno x, hΔ x⟩⟩
  have hΓ := hflow Γ fun x ⟨e₁, e₂⟩ =>
    h.not_against (Sum.inl x) y ⟨e₁.trans hy'.symm, e₂.trans hy.symm⟩
  have hΓ' := hflow Γ' fun x ⟨e₁, e₂⟩ =>
    h.not_against (Sum.inr x) y ⟨e₁.trans hy'.symm, e₂.trans hy.symm⟩
  have hfb : ∀ k l, P k = p ∧ P (k + 1) = q → P l = q ∧ P (l + 1) = p → False := by
    intro k l hk hl
    have e₁ := h.corner_injective (hk.2.trans hl.1.symm)
    have e₂ := h.corner_injective (hl.2.trans hk.1.symm)
    omega
  have hquad : ∀ k, s(P k, P (k + 1)) = s(p, q) ↔
      (P k = p ∧ P (k + 1) = q) ∨ (P k = q ∧ P (k + 1) = p) := fun k => Sym2.eq_iff
  have hcase : (∀ k, s(P k, P (k + 1)) ≠ s(p, q)) ∨ (∃ k, P k = p ∧ P (k + 1) = q ∧
      ∀ k', s(P k', P (k' + 1)) = s(p, q) → k' = k) ∨ ∃ k, P k = q ∧ P (k + 1) = p ∧
      ∀ k', s(P k', P (k' + 1)) = s(p, q) → k' = k := by
    by_cases hf : ∃ k, P k = p ∧ P (k + 1) = q
    · obtain ⟨k, hk⟩ := hf
      refine Or.inr (Or.inl ⟨k, hk.1, hk.2, fun k' hk' => ?_⟩)
      rcases (hquad k').1 hk' with e | e
      exacts [h.corner_injective (e.1.trans hk.1.symm), (hfb k k' hk e).elim]
    · by_cases hb : ∃ k, P k = q ∧ P (k + 1) = p
      · obtain ⟨k, hk⟩ := hb
        refine Or.inr (Or.inr ⟨k, hk.1, hk.2, fun k' hk' => ?_⟩)
        rcases (hquad k').1 hk' with e | e
        exacts [(hf ⟨k', e⟩).elim, h.corner_injective (e.1.trans hk.1.symm)]
      · exact Or.inl fun k hk => ((hquad k).1 hk).elim (fun e => hf ⟨k, e⟩) fun e => hb ⟨k, e⟩
  have hself : rimSide Γ Γ' i j ∈ sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) :=
    self_mem_sidesAlong _
  have hpair : ∀ x x', sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) = {x, x'} →
      x ≠ x' → tail (membraneVertex Γ Γ' P) x' = head (membraneVertex Γ Γ' P) x →
      head (membraneVertex Γ Γ' P) x' = tail (membraneVertex Γ Γ' P) x →
      membraneLabel Γ Γ' x'.1 = membraneLabel Γ Γ' x.1 →
      EdgeShape (membraneVertex Γ Γ' P) (membraneLabel Γ Γ') (rimSide Γ Γ' i j) := by
    intro x x' hs hxx ht hh hl
    rw [hs] at hself
    simp only [Finset.mem_insert, Finset.mem_singleton] at hself
    rcases hself with e | e <;> rw [e] at hs ⊢
    · exact Or.inr (Or.inl ⟨x', hs, hxx, ht, hl⟩)
    · exact Or.inr (Or.inl ⟨x, by rw [hs, Finset.pair_comm], hxx.symm, hh.symm, hl.symm⟩)
  set M : Fin 4 → _ := fun k => rimSide Γ Γ' (Sum.inr (Sum.inr ())) k
  rcases hcase with hno | ⟨k, hk, hk', huniq⟩ | ⟨k, hk, hk', huniq⟩
  · rw [if_neg fun ⟨k, e⟩ => hno k (Sym2.eq_iff.2 (Or.inl e)),
      if_neg fun ⟨k, e⟩ => hno k (Sym2.eq_iff.2 (Or.inr e))] at hstep
    rcases hΓ with ⟨a, ha, ha', hn, hau⟩ | ⟨hnoa, hn⟩ <;>
      rcases hΓ' with ⟨b, hb, hb', hn', hbu⟩ | ⟨hnob, hn'⟩ <;> rw [hn, hn'] at hstep
    · refine hpair (rimSide Γ Γ' (Sum.inl a) 2) (rimSide Γ Γ' (Sum.inr (Sum.inl b)) 2) ?_
        (fun e => by simpa using (rimSide_injective e).1) ?_ ?_ ?_
      · ext x
        rw [hmem]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨a', h₁, h₂, rfl⟩ | ⟨b', h₁, h₂, rfl⟩ | ⟨l, hl, -⟩)
          · rw [hau a' ⟨h₁, h₂⟩]; simp
          · rw [hbu b' ⟨h₁, h₂⟩]; simp
          · exact absurd hl (hno l)
        · rintro (rfl | rfl)
          exacts [Or.inl ⟨a, ha, ha', rfl⟩, Or.inr (Or.inl ⟨b, hb, hb', rfl⟩)]
      · simp [ends_rimSide, fanCorner, ha', hb']
      · simp [ends_rimSide, fanCorner, ha, hb]
      · simp only [membraneLabel_membraneFan, fanLabel]
        push_cast at hstep
        omega
    all_goals
      push_cast at hstep
      first
        | (have := Γ.thickness_pos a; omega)
        | (have := Γ'.thickness_pos b; omega)
        | (rcases y with y | y
           exacts [(hnoa y ⟨hy, hy'⟩).elim, (hnob y ⟨hy, hy'⟩).elim])
  · rw [if_pos ⟨k, hk, hk'⟩, if_neg fun ⟨l, e⟩ => hfb k l ⟨hk, hk'⟩ e] at hstep
    rcases hΓ' with ⟨b, hb, hb', hn', hbu⟩ | ⟨hnob, hn'⟩
    swap
    · rcases hΓ with ⟨a, ha, ha', hn, hau⟩ | ⟨hnoa, hn⟩ <;> rw [hn, hn'] at hstep <;> omega
    rcases hΓ with ⟨a, ha, ha', hn, hau⟩ | ⟨hnoa, hn⟩ <;> rw [hn, hn'] at hstep
    · have hs : sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) =
          {rimSide Γ Γ' (Sum.inr (Sum.inl b)) 2, rimSide Γ Γ' (Sum.inl a) 2, M k} := by
        ext x
        rw [hmem]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨a', h₁, h₂, rfl⟩ | ⟨b', h₁, h₂, rfl⟩ | ⟨l, hl, rfl⟩)
          · rw [hau a' ⟨h₁, h₂⟩]; simp
          · rw [hbu b' ⟨h₁, h₂⟩]; simp
          · rw [huniq l hl]; simp [M]
        · rintro (rfl | rfl | rfl)
          exacts [Or.inr (Or.inl ⟨b, hb, hb', rfl⟩), Or.inl ⟨a, ha, ha', rfl⟩,
            Or.inr (Or.inr ⟨k, (hquad k).2 (Or.inl ⟨hk, hk'⟩), rfl⟩)]
      have hthick : sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' (Sum.inr (Sum.inl b)) 2) =
          sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) :=
        sidesAlong_eq_of_mem (by rw [hs]; simp)
      refine exists_rightHandThree (hthick.trans hs)
        ⟨fun e => by simpa using (rimSide_injective e).1,
        fun e => by simpa [M] using (rimSide_injective e).1,
        fun e => by simpa [M] using (rimSide_injective e).1⟩ ?_ ?_ ?_ ?_
        (by rw [hthick]; exact hself)
      · simp [ends_rimSide, fanCorner, ha, ha', hb, hb']
      · simp [M, ends_rimSide, fanCorner, hk, hk', hb, hb']
      · simp only [M, membraneLabel_membraneFan, fanLabel]
        push_cast at hstep
        omega
      · have hD : det2 (q - p) (quadCentre P - p) ≠ 0 := by
          have := h.turn_ne_zero k
          rwa [hk, hk'] at this
        simp only [M, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1, (ends_rimSide P _ _).2.2]
        simp [fanCorner, fanCentre, hb, hb', ha, ha']
        convert rightHandOrder_horizontal_or (e := q - p) (w := quadCentre P - p) (a := 1 / 2)
          (b := 1 / 2) (s := 1 / 4) (by norm_num) hD using 3 <;>
          first | (ext <;> simp <;> ring) | (simp; ring_nf)
    · refine hpair (rimSide Γ Γ' (Sum.inr (Sum.inl b)) 2) (M k) ?_
        (fun e => by simpa [M] using (rimSide_injective e).1) ?_ ?_ ?_
      · ext x
        rw [hmem]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨a', h₁, h₂, rfl⟩ | ⟨b', h₁, h₂, rfl⟩ | ⟨l, hl, rfl⟩)
          · exact absurd ⟨h₁, h₂⟩ (hnoa a')
          · rw [hbu b' ⟨h₁, h₂⟩]; simp
          · rw [huniq l hl]; simp [M]
        · rintro (rfl | rfl)
          exacts [Or.inr (Or.inl ⟨b, hb, hb', rfl⟩),
            Or.inr (Or.inr ⟨k, (hquad k).2 (Or.inl ⟨hk, hk'⟩), rfl⟩)]
      · simp [M, ends_rimSide, fanCorner, hk, hb]
      · simp [M, ends_rimSide, fanCorner, hk', hb']
      · simp only [M, membraneLabel_membraneFan, fanLabel]
        push_cast at hstep
        omega
  · rw [if_neg fun ⟨l, e⟩ => hfb l k e ⟨hk, hk'⟩, if_pos ⟨k, hk, hk'⟩] at hstep
    rcases hΓ with ⟨a, ha, ha', hn, hau⟩ | ⟨hnoa, hn⟩
    swap
    · rcases hΓ' with ⟨b, hb, hb', hn', hbu⟩ | ⟨hnob, hn'⟩ <;> rw [hn, hn'] at hstep <;> omega
    rcases hΓ' with ⟨b, hb, hb', hn', hbu⟩ | ⟨hnob, hn'⟩ <;> rw [hn, hn'] at hstep
    · have hs : sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) =
          {rimSide Γ Γ' (Sum.inl a) 2, rimSide Γ Γ' (Sum.inr (Sum.inl b)) 2, M k} := by
        ext x
        rw [hmem]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨a', h₁, h₂, rfl⟩ | ⟨b', h₁, h₂, rfl⟩ | ⟨l, hl, rfl⟩)
          · rw [hau a' ⟨h₁, h₂⟩]; simp
          · rw [hbu b' ⟨h₁, h₂⟩]; simp
          · rw [huniq l hl]; simp [M]
        · rintro (rfl | rfl | rfl)
          exacts [Or.inl ⟨a, ha, ha', rfl⟩, Or.inr (Or.inl ⟨b, hb, hb', rfl⟩),
            Or.inr (Or.inr ⟨k, (hquad k).2 (Or.inr ⟨hk, hk'⟩), rfl⟩)]
      have hthick : sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' (Sum.inl a) 2) =
          sidesAlong (membraneVertex Γ Γ' P) (rimSide Γ Γ' i j) :=
        sidesAlong_eq_of_mem (by rw [hs]; simp)
      refine exists_rightHandThree (hthick.trans hs)
        ⟨fun e => by simpa using (rimSide_injective e).1,
        fun e => by simpa [M] using (rimSide_injective e).1,
        fun e => by simpa [M] using (rimSide_injective e).1⟩ ?_ ?_ ?_ ?_
        (by rw [hthick]; exact hself)
      · simp [ends_rimSide, fanCorner, ha, ha', hb, hb']
      · simp [M, ends_rimSide, fanCorner, hk, hk', ha, ha']
      · simp only [M, membraneLabel_membraneFan, fanLabel]
        push_cast at hstep
        omega
      · have hD : det2 (p - q) (quadCentre P - q) ≠ 0 := by
          have := h.turn_ne_zero k
          rwa [hk, hk'] at this
        simp only [M, (ends_rimSide P _ _).1, (ends_rimSide P _ _).2.1, (ends_rimSide P _ _).2.2]
        simp [fanCorner, fanCentre, hb, hb', ha, ha']
        convert rightHandOrder_horizontal_or (e := p - q) (w := quadCentre P - q) (a := 1 / 2)
          (b := 1 / 2) (s := -(1 / 4)) (by norm_num) hD using 3 <;>
          first | (ext <;> simp <;> ring) | (simp; ring_nf)
    · refine hpair (rimSide Γ Γ' (Sum.inl a) 2) (M k) ?_
        (fun e => by simpa [M] using (rimSide_injective e).1) ?_ ?_ ?_
      · ext x
        rw [hmem]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨a', h₁, h₂, rfl⟩ | ⟨b', h₁, h₂, rfl⟩ | ⟨l, hl, rfl⟩)
          · rw [hau a' ⟨h₁, h₂⟩]; simp
          · exact absurd ⟨h₁, h₂⟩ (hnob b')
          · rw [huniq l hl]; simp [M]
        · rintro (rfl | rfl)
          exacts [Or.inl ⟨a, ha, ha', rfl⟩,
            Or.inr (Or.inr ⟨k, (hquad k).2 (Or.inr ⟨hk, hk'⟩), rfl⟩)]
      · simp [M, ends_rimSide, fanCorner, hk, ha']
      · simp [M, ends_rimSide, fanCorner, hk', ha]
      · simp only [M, membraneLabel_membraneFan, fanLabel]
        push_cast at hstep
        omega

/-- A side of the quadrilateral lies on a segment of one of the webs. -/
theorem IsSquareStep.exists_segment (h : IsSquareStep Γ Γ' P) (j : Fin 4) :
    ∃ x, s(unionTail Γ Γ' x, unionHead Γ Γ' x) = s(P j, P (j + 1)) := by
  classical
  by_contra hno
  push Not at hno
  have hz : ∀ (Δ : PlaneWeb) (f : Fin Δ.numEdges → Fin Γ.numEdges ⊕ Fin Γ'.numEdges),
      (∀ a, unionTail Γ Γ' (f a) = Δ.tail a ∧ unionHead Γ Γ' (f a) = Δ.head a) →
      Δ.netFlow (P j) (P (j + 1)) = 0 := fun Δ f hf => by
    refine PlaneWeb.netFlow_eq_zero fun a => ⟨fun e => hno (f a) ?_, fun e => hno (f a) ?_⟩
    · rw [(hf a).1, (hf a).2, e.1, e.2]
    · rw [(hf a).1, (hf a).2, e.1, e.2, Sym2.eq_swap]
  have hstep := h.step (P j) (P (j + 1))
  rw [hz Γ Sum.inl fun a => ⟨rfl, rfl⟩, hz Γ' Sum.inr fun a => ⟨rfl, rfl⟩, h.card_quadSides,
    h.card_quadSides, if_pos ⟨j, rfl, rfl⟩, if_neg] at hstep
  · simp at hstep
  · rintro ⟨l, hl, hl'⟩
    have e₁ := h.corner_injective hl
    have e₂ := h.corner_injective hl'
    omega

/-- Every edge of a membrane triangulation is the edge of a foam. -/
theorem edgeShape_membrane (h : IsSquareStep Γ Γ' P) (s : Fin (membraneSize Γ Γ') × Fin 3) :
    EdgeShape (membraneVertex Γ Γ' P) (membraneLabel Γ Γ') s := by
  classical
  rcases membraneFan_edge_cases h s with hs | ⟨i, j, rfl, -⟩
  · exact Or.inr (Or.inl hs)
  rcases i with e | e | u
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · exact Or.inl ⟨by rw [sidesAlong_bottom h]; rfl, Or.inl (by simp [ends_rimSide, fanCorner])⟩
    · have := edgeShape_lowerVertical h (p := Γ.tail e)
        (PlaneWeb.mem_segmentsThrough.2 (Or.inl rfl))
      simpa [lowerVertical] using this
    · exact edgeShape_middle h (p := Γ.tail e) (q := Γ.head e) ⟨Sum.inl e, rfl, rfl⟩
        (by simp [fanCorner])
    · have := edgeShape_lowerVertical h (p := Γ.head e)
        (PlaneWeb.mem_segmentsThrough.2 (Or.inr rfl))
      simpa [lowerVertical, Γ.tail_ne_head e] using this
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · exact Or.inl ⟨by rw [sidesAlong_top h]; rfl, Or.inr (by simp [ends_rimSide, fanCorner])⟩
    · have := edgeShape_upperVertical h (p := Γ'.head e)
        (PlaneWeb.mem_segmentsThrough.2 (Or.inr rfl))
      simpa [upperVertical, Γ'.tail_ne_head e] using this
    · exact edgeShape_middle h (p := Γ'.tail e) (q := Γ'.head e) ⟨Sum.inr e, rfl, rfl⟩
        (by simp [fanCorner])
    · have := edgeShape_upperVertical h (p := Γ'.tail e)
        (PlaneWeb.mem_segmentsThrough.2 (Or.inl rfl))
      simpa [upperVertical] using this
  · obtain ⟨x, hx⟩ := h.exists_segment j
    exact edgeShape_middle h (p := unionTail Γ Γ' x) (q := unionHead Γ Γ' x) ⟨x, rfl, rfl⟩
      (by simpa [fanCorner] using hx.symm)

end GlFoam
