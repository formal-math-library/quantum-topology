/-
Two stacked foams between webs lie in space.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackLaws
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Stacked foams in space

Squeezing the slab into a half of itself is affine, so each of two stacked foams stays embedded,
keeps the sense of its cyclic orders and keeps its outer collar.  The two meet in the middle plane,
where both are the same segments of the common web.

* `GlFoam.FoamBetween.stack_injOn`, `stack_affineIndependent`, `stack_inter`,
  `stack_rightHandOrder_castAdd`, `stack_rightHandOrder_natAdd`: the clauses of `IsEmbedded`.
* `GlFoam.FoamBetween.stack_mem_slab`, `stack_lower_collar`, `stack_upper_collar`,
  `stack_boundary_mem_planes`: the fields of `FoamBetween`.
-/

namespace GlFoam

open Triangulation

/-- The points of space, the plane times the vertical line. -/
abbrev Space : Type := (ℝ × ℝ) × ℝ

/-- The squeeze into the lower half, as an affine map. -/
noncomputable def lowerHalfMap : Space →ᵃ[ℝ] Space :=
  (LinearMap.prodMap LinearMap.id ((1 / 2 : ℝ) • LinearMap.id)).toAffineMap

/-- The affine squeeze into the lower half is the squeeze. -/
theorem lowerHalfMap_apply (v : Space) : lowerHalfMap v = lowerHalf v := by
  simp [lowerHalfMap, lowerHalf, div_eq_inv_mul]

/-- The squeeze into the upper half, as an affine map. -/
noncomputable def upperHalfMap : Space →ᵃ[ℝ] Space :=
  lowerHalfMap + AffineMap.const ℝ Space (((0 : ℝ), (0 : ℝ)), (1 / 2 : ℝ))

/-- The affine squeeze into the upper half is the squeeze. -/
theorem upperHalfMap_apply (v : Space) : upperHalfMap v = upperHalf v := by
  simp [upperHalfMap, lowerHalfMap_apply, lowerHalf, upperHalf, Prod.ext_iff]
  ring

/-- The squeeze into the lower half scales determinants of differences by one half. -/
theorem det3_lowerHalf (p₀ p a₀ a b₀ b : Space) :
    det3 (lowerHalf p - lowerHalf p₀) (lowerHalf a - lowerHalf a₀) (lowerHalf b - lowerHalf b₀) =
      det3 (p - p₀) (a - a₀) (b - b₀) / 2 := by
  simp only [det3, lowerHalf, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The squeeze into the upper half scales determinants of differences by one half. -/
theorem det3_upperHalf (p₀ p a₀ a b₀ b : Space) :
    det3 (upperHalf p - upperHalf p₀) (upperHalf a - upperHalf a₀) (upperHalf b - upperHalf b₀) =
      det3 (p - p₀) (a - a₀) (b - b₀) / 2 := by
  simp only [det3, upperHalf, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The convex hull of finitely many points below a level meets the level in the convex hull of
those of them that are on it. -/
theorem mem_convexHull_level {ι : Type*} [Fintype ι] (p : ι → Space) (c : ℝ)
    (hle : ∀ i, (p i).2 ≤ c) {x : Space} (hx : x ∈ convexHull ℝ (Set.range p)) (hxc : x.2 = c) :
    x ∈ convexHull ℝ (p '' {i | (p i).2 = c}) := by
  let H := convexHull ℝ (p '' {i | (p i).2 = c})
  have hH : ∀ y ∈ H, y.2 = c := fun y hy =>
    (convexHull_min (t := {y : Space | y.2 = c}) (by rintro _ ⟨i, hi, rfl⟩; exact hi)
      (convex_hyperplane (LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear c)) hy
  let C : Set Space := {y | y.2 < c ∨ y ∈ H}
  have hC : Convex ℝ C := by
    intro a ha b hb u v hu hv huv
    have hle' : ∀ y ∈ C, y.2 ≤ c := fun y hy => hy.elim le_of_lt fun h => (hH y h).le
    rcases hu.eq_or_lt with rfl | hu'
    · rw [zero_add] at huv; simpa [huv] using hb
    rcases hv.eq_or_lt with rfl | hv'
    · rw [add_zero] at huv; simpa [huv] using ha
    rcases ha with ha | ha
    · exact Or.inl (by
        have h1 : u * a.2 < u * c := mul_lt_mul_of_pos_left ha hu'
        have h2 : v * b.2 ≤ v * c := mul_le_mul_of_nonneg_left (hle' b hb) hv
        have h3 : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linarith)
    rcases hb with hb | hb
    · exact Or.inl (by
        have h1 : v * b.2 < v * c := mul_lt_mul_of_pos_left hb hv'
        have h3 : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hH a ha]
        linarith)
    · exact Or.inr (convex_convexHull ℝ _ ha hb hu hv huv)
  have hsub : Set.range p ⊆ C := by
    rintro _ ⟨i, rfl⟩
    exact (hle i).lt_or_eq.elim Or.inl fun h => Or.inr (subset_convexHull ℝ _ ⟨i, h, rfl⟩)
  exact (convexHull_min hsub hC hx).resolve_left (not_lt.2 hxc.ge)

/-- A vertex of a collar fan is over an end of the segment at one of the two levels, or in the
middle between the levels. -/
theorem collarFan_cases (a b : ℝ × ℝ) (z z' : ℝ) (j : Fin 4) (m : Fin 3) :
    ((collarFan a b z z' j m).1 = a ∨ (collarFan a b z z' j m).1 = b) ∧
        ((collarFan a b z z' j m).2 = z ∨ (collarFan a b z z' j m).2 = z') ∨
      (collarFan a b z z' j m).2 = (z + z') / 2 := by
  fin_cases j <;> fin_cases m <;> first
    | exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
    | exact Or.inl ⟨Or.inl rfl, Or.inr rfl⟩
    | exact Or.inl ⟨Or.inr rfl, Or.inl rfl⟩
    | exact Or.inl ⟨Or.inr rfl, Or.inr rfl⟩
    | exact Or.inr rfl

/-- Moving the levels of a collar fan by a map that preserves midpoints moves its vertices. -/
theorem collarFan_map (f : ℝ → ℝ) (hf : ∀ x y, f ((x + y) / 2) = (f x + f y) / 2) (a b : ℝ × ℝ)
    (z z' : ℝ) (j : Fin 4) (k : Fin 3) :
    ((collarFan a b z z' j k).1, f (collarFan a b z z' j k).2) =
      collarFan a b (f z) (f z') j k := by
  fin_cases j <;> fin_cases k <;> first
    | exact rfl
    | exact Prod.ext rfl (hf z z')

/-- The side at the first level of a collar fan. -/
theorem collarFan_first (a b : ℝ × ℝ) (z z' : ℝ) :
    collarFan a b z z' 0 0 = (a, z) ∧ collarFan a b z z' 0 1 = (b, z) :=
  ⟨rfl, rfl⟩

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- The vertices of a stacked triangle of the lower foam. -/
theorem stackVertex_castAdd (t : Fin F.numTriangles) :
    F.stackVertex G (Fin.castAdd G.numTriangles t) = fun k => lowerHalf (F.vertex t k) :=
  Fin.append_left _ _ t

/-- The vertices of a stacked triangle of the upper foam. -/
theorem stackVertex_natAdd (t : Fin G.numTriangles) :
    F.stackVertex G (Fin.natAdd F.numTriangles t) = fun k => upperHalf (G.vertex t k) :=
  Fin.append_right _ _ t

/-- The stacked vertices are at their own places. -/
theorem stack_injOn : Set.InjOn id (points (F.stackVertex G) : Set Space) :=
  Function.injective_id.injOn

/-- The stacked triangles are not degenerate. -/
theorem stack_affineIndependent (t : Fin (F.numTriangles + G.numTriangles)) :
    AffineIndependent ℝ (id ∘ F.stackVertex G t) := by
  induction t using Fin.addCases with
  | left t =>
    have h := (F.embedded.2.1 t).map' lowerHalfMap (by
      intro a b h; rw [lowerHalfMap_apply, lowerHalfMap_apply] at h
      exact lowerHalf_injective h)
    convert h using 1
    funext k
    simp [stackVertex_castAdd, lowerHalfMap_apply]
  | right t =>
    have h := (G.embedded.2.1 t).map' upperHalfMap (by
      intro a b h; rw [upperHalfMap_apply, upperHalfMap_apply] at h
      exact upperHalf_injective h)
    convert h using 1
    funext k
    simp [stackVertex_natAdd, upperHalfMap_apply]

/-- The vertices in the middle plane of a triangle of the lower foam are ends of one segment of
the common web. -/
theorem exists_segment_upper (t : Fin F.numTriangles) :
    (∀ k, (F.vertex t k).2 ≠ 1) ∨ ∃ e, ∀ k, (F.vertex t k).2 = 1 →
      (F.vertex t k).1 = Γ₁.tail e ∨ (F.vertex t k).1 = Γ₁.head e := by
  obtain ⟨ε, hε, fan, hfan, hfan'⟩ := F.upper_collar
  by_cases h : ∀ k, (F.vertex t k).2 ≠ 1
  · exact Or.inl h
  push Not at h
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨⟨e, j⟩, rfl⟩ := hfan' t k₀ hk₀
  refine Or.inr ⟨e, fun k hk => ?_⟩
  obtain ⟨-, r, hr⟩ := hfan e j
  have hk' := hr (k - r)
  rw [sub_add_cancel] at hk'
  rw [hk'] at hk ⊢
  have := hε.1
  rcases collarFan_cases (Γ₁.tail e) (Γ₁.head e) 1 (1 - ε) j (k - r) with ⟨h1, -⟩ | h2
  · exact h1
  · rw [h2] at hk; linarith

/-- The vertices in the middle plane of a triangle of the upper foam are ends of one segment of
the common web. -/
theorem exists_segment_lower (t : Fin G.numTriangles) :
    (∀ k, (G.vertex t k).2 ≠ 0) ∨ ∃ e, ∀ k, (G.vertex t k).2 = 0 →
      (G.vertex t k).1 = Γ₁.tail e ∨ (G.vertex t k).1 = Γ₁.head e := by
  obtain ⟨ε, hε, fan, hfan, hfan'⟩ := G.lower_collar
  by_cases h : ∀ k, (G.vertex t k).2 ≠ 0
  · exact Or.inl h
  push Not at h
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨⟨e, j⟩, rfl⟩ := hfan' t k₀ hk₀
  refine Or.inr ⟨e, fun k hk => ?_⟩
  obtain ⟨-, r, hr⟩ := hfan e j
  have hk' := hr (k - r)
  rw [sub_add_cancel] at hk'
  rw [hk'] at hk ⊢
  have := hε.1
  rcases collarFan_cases (Γ₁.head e) (Γ₁.tail e) 0 ε j (k - r) with ⟨h1, -⟩ | h2
  · exact h1.symm
  · rw [h2] at hk; linarith

/-- Some of the ends of a segment span that segment or one of its ends. -/
theorem mem_of_mem_convexHull_ends {a b : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : S ⊆ {a, b}) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S) :
    x ∈ segment ℝ a b ∧ (x = a ∨ x = b → x ∈ S) := by
  refine ⟨convexHull_pair (𝕜 := ℝ) a b ▸ convexHull_mono hS hx, ?_⟩
  intro hend
  by_contra hxS
  rcases Set.subset_pair_iff_eq.1 hS with rfl | rfl | rfl | rfl
  · simp at hx
  · simp at hx hxS; exact hxS hx
  · simp at hx hxS; exact hxS hx
  · exact hxS (by rcases hend with rfl | rfl <;> simp)

/-- Parts of two segments of a web meet in what is common to their ends. -/
theorem web_inter (Γ : PlaneWeb) {e e' : Fin Γ.numEdges} {S S' : Set (ℝ × ℝ)}
    (hS : S ⊆ {Γ.tail e, Γ.head e}) (hS' : S' ⊆ {Γ.tail e', Γ.head e'}) :
    convexHull ℝ S ∩ convexHull ℝ S' ⊆ convexHull ℝ (S ∩ S') := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨h1, h2⟩ := mem_of_mem_convexHull_ends hS hx
  obtain ⟨h1', h2'⟩ := mem_of_mem_convexHull_ends hS' hx'
  by_cases he : e = e'
  · subst he
    by_cases hend : x = Γ.tail e ∨ x = Γ.head e
    · exact subset_convexHull ℝ _ ⟨h2 hend, h2' hend⟩
    · rcases Set.subset_pair_iff_eq.1 hS with rfl | rfl | rfl | rfl
      · simp at hx
      · simp at hx; exact absurd (Or.inl hx) hend
      · simp at hx; exact absurd (Or.inr hx) hend
      · rwa [Set.inter_eq_right.2 hS']
  · obtain ⟨k1, k2⟩ := Γ.meet e e' he ⟨h1, h1'⟩
    exact subset_convexHull ℝ _ ⟨h2 k1, h2' k2⟩

/-- A triangle of the lower foam and one of the upper meet in what they have in common in the
middle plane. -/
theorem stack_inter_mixed (t : Fin F.numTriangles) (u : Fin G.numTriangles) :
    convexHull ℝ (Set.range fun k => lowerHalf (F.vertex t k)) ∩
        convexHull ℝ (Set.range fun k => upperHalf (G.vertex u k)) ⊆
      convexHull ℝ (Set.range (fun k => lowerHalf (F.vertex t k)) ∩
        Set.range fun k => upperHalf (G.vertex u k)) := by
  rintro x ⟨hx, hx'⟩
  have hle : ∀ k, (lowerHalf (F.vertex t k)).2 ≤ 1 / 2 := fun k => by
    simp only [lowerHalf]; exact div_le_div_of_nonneg_right (F.height_mem t k).2 zero_le_two
  have hge : ∀ k, 1 / 2 ≤ (upperHalf (G.vertex u k)).2 := fun k => by
    simp only [upperHalf]; linarith [(G.height_mem u k).1]
  have hxle : x.2 ≤ 1 / 2 := convexHull_min (by rintro _ ⟨k, rfl⟩; exact hle k)
    (convex_halfSpace_le (LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear _) hx
  have hxge : 1 / 2 ≤ x.2 := convexHull_min (by rintro _ ⟨k, rfl⟩; exact hge k)
    (convex_halfSpace_ge (LinearMap.snd ℝ (ℝ × ℝ) ℝ).isLinear _) hx'
  have hxm : x.2 = 1 / 2 := le_antisymm hxle hxge
  have h1 := mem_convexHull_level _ _ hle hx hxm
  -- the upper triangle, reflected in the middle plane
  let refl : Space →ᵃ[ℝ] Space :=
    (LinearMap.prodMap LinearMap.id (-LinearMap.id)).toAffineMap +
      AffineMap.const ℝ Space (((0 : ℝ), (0 : ℝ)), (1 : ℝ))
  have hrefl : ∀ y : Space, refl y = (y.1, 1 - y.2) := fun y => by
    simp [refl, Prod.ext_iff, sub_eq_neg_add]
  have hx'' : refl x ∈ convexHull ℝ (Set.range fun k => refl (upperHalf (G.vertex u k))) := by
    rw [Set.range_comp' refl, ← refl.image_convexHull]
    exact Set.mem_image_of_mem _ hx'
  have h2' := mem_convexHull_level _ (1 / 2)
    (fun k => by rw [hrefl]; dsimp only; linarith [hge k]) hx'' (by rw [hrefl]; simp [hxm]; norm_num)
  let proj : Space →ᵃ[ℝ] ℝ × ℝ := (LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap
  let lift : ℝ × ℝ →ᵃ[ℝ] Space :=
    (LinearMap.inl ℝ (ℝ × ℝ) ℝ).toAffineMap +
      AffineMap.const ℝ (ℝ × ℝ) (((0 : ℝ), (0 : ℝ)), (1 / 2 : ℝ))
  have hlift : ∀ y : ℝ × ℝ, lift y = (y, 1 / 2) := fun y => by simp [lift, Prod.ext_iff]
  let S := (fun k => (F.vertex t k).1) '' {k | (F.vertex t k).2 = 1}
  let S' := (fun k => (G.vertex u k).1) '' {k | (G.vertex u k).2 = 0}
  have hxS : x.1 ∈ convexHull ℝ S := by
    have := Set.mem_image_of_mem proj h1
    rw [proj.image_convexHull] at this
    refine convexHull_mono ?_ this
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨k, ?_, rfl⟩
    simp [lowerHalf] at hk
    show (F.vertex t k).2 = 1
    linarith
  have hxS' : x.1 ∈ convexHull ℝ S' := by
    have := Set.mem_image_of_mem proj h2'
    rw [proj.image_convexHull] at this
    refine convexHull_mono ?_ (by simpa [proj, hrefl] using this)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨k, ?_, by simp [upperHalf]⟩
    simp [upperHalf] at hk
    show (G.vertex u k).2 = 0
    linarith
  rcases F.exists_segment_upper t with hn | ⟨e, he⟩
  · have : S = ∅ := Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem hn)
    simp [this] at hxS
  rcases G.exists_segment_lower u with hn | ⟨e', he'⟩
  · have : S' = ∅ := Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem hn)
    simp [this] at hxS'
  have h3 := web_inter Γ₁ (S := S) (S' := S') (e := e) (e' := e')
    (by rintro _ ⟨k, hk, rfl⟩; simpa using he k hk)
    (by rintro _ ⟨k, hk, rfl⟩; simpa using he' k hk) ⟨hxS, hxS'⟩
  have h4 := Set.mem_image_of_mem lift h3
  rw [lift.image_convexHull, hlift, show (x.1, (1 / 2 : ℝ)) = x from Prod.ext rfl hxm.symm] at h4
  refine convexHull_mono ?_ h4
  rintro _ ⟨y, ⟨⟨k, hk, rfl⟩, ⟨k', hk', he''⟩⟩, rfl⟩
  refine ⟨⟨k, ?_⟩, ⟨k', ?_⟩⟩
  · simp only [hlift, lowerHalf]
    rw [show (F.vertex t k).2 = 1 from hk]
  · simp only [hlift, upperHalf] at he'' ⊢
    rw [show (G.vertex u k').2 = 0 from hk', he'']
    norm_num

/-- Two stacked triangles meet only in what their common vertices span. -/
theorem stack_inter (t t' : Fin (F.numTriangles + G.numTriangles)) :
    convexHull ℝ (Set.range (id ∘ F.stackVertex G t)) ∩
        convexHull ℝ (Set.range (id ∘ F.stackVertex G t')) ⊆
      convexHull ℝ
        (id '' (Set.range (F.stackVertex G t) ∩ Set.range (F.stackVertex G t'))) := by
  simp only [Function.id_comp, Set.image_id]
  have hF : ∀ f : Space →ᵃ[ℝ] Space, Function.Injective f → ∀ A B : Set Space,
      convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) →
        convexHull ℝ (f '' A) ∩ convexHull ℝ (f '' B) ⊆ convexHull ℝ (f '' A ∩ f '' B) := by
    intro f hf A B h
    rw [← f.image_convexHull, ← f.image_convexHull, ← Set.image_inter hf, ← Set.image_inter hf,
      ← f.image_convexHull]
    exact Set.image_mono h
  induction t using Fin.addCases with
  | left t =>
    induction t' using Fin.addCases with
    | left t' =>
      rw [stackVertex_castAdd, stackVertex_castAdd]
      have h := hF lowerHalfMap (fun a b h => lowerHalf_injective (by
          simpa only [lowerHalfMap_apply] using h)) (Set.range (F.vertex t)) (Set.range (F.vertex t'))
        (by simpa only [Function.id_comp, Set.image_id] using F.embedded.2.2.1 t t')
      simpa only [← Set.range_comp, Function.comp_def, lowerHalfMap_apply] using h
    | right u =>
      rw [stackVertex_castAdd, stackVertex_natAdd]
      exact F.stack_inter_mixed G t u
  | right u =>
    induction t' using Fin.addCases with
    | left t =>
      rw [stackVertex_castAdd, stackVertex_natAdd, Set.inter_comm, Set.inter_comm (Set.range _)]
      exact F.stack_inter_mixed G t u
    | right u' =>
      rw [stackVertex_natAdd, stackVertex_natAdd]
      have h := hF upperHalfMap (fun a b h => upperHalf_injective (by
          simpa only [upperHalfMap_apply] using h)) (Set.range (G.vertex u)) (Set.range (G.vertex u'))
        (by simpa only [Function.id_comp, Set.image_id] using G.embedded.2.2.1 u u')
      simpa only [← Set.range_comp, Function.comp_def, upperHalfMap_apply] using h

/-- A stacked binding of the lower foam turns by the right hand. -/
theorem stack_rightHandOrder_castAdd {s : Fin F.numTriangles × Fin 3}
    (h : IsThick F.vertex F.prev s) :
    let p := fun x : Fin F.numTriangles × Fin 3 =>
      F.stackVertex G (Fin.castAdd G.numTriangles x.1) x.2
    RightHandOrder (p s - p (s.1, s.2 + 1)) (p (s.1, s.2 + 2) - p (s.1, s.2 + 1))
      (p ((F.prev s).1, (F.prev s).2 + 2) - p (s.1, s.2 + 1))
      (p ((F.prev (F.prev s)).1, (F.prev (F.prev s)).2 + 2) - p (s.1, s.2 + 1)) := by
  have := F.embedded.2.2.2 s h
  have hpos : ∀ x : ℝ, 0 < x / 2 ↔ 0 < x := fun x => by constructor <;> intro <;> linarith
  simp only [RightHandOrder, LeftHandOrder, id_eq, tail, head] at this ⊢
  simpa only [stackVertex_castAdd, det3_lowerHalf, hpos] using this

/-- A stacked binding of the upper foam turns by the right hand. -/
theorem stack_rightHandOrder_natAdd {s : Fin G.numTriangles × Fin 3}
    (h : IsThick G.vertex G.prev s) :
    let p := fun x : Fin G.numTriangles × Fin 3 =>
      F.stackVertex G (Fin.natAdd F.numTriangles x.1) x.2
    RightHandOrder (p s - p (s.1, s.2 + 1)) (p (s.1, s.2 + 2) - p (s.1, s.2 + 1))
      (p ((G.prev s).1, (G.prev s).2 + 2) - p (s.1, s.2 + 1))
      (p ((G.prev (G.prev s)).1, (G.prev (G.prev s)).2 + 2) - p (s.1, s.2 + 1)) := by
  have := G.embedded.2.2.2 s h
  have hpos : ∀ x : ℝ, 0 < x / 2 ↔ 0 < x := fun x => by constructor <;> intro <;> linarith
  simp only [RightHandOrder, LeftHandOrder, id_eq, tail, head] at this ⊢
  simpa only [stackVertex_natAdd, det3_upperHalf, hpos] using this

/-- At every binding of the stacked foams the facets follow each other by the right hand. -/
theorem stack_rightHandOrder (s : Fin (F.numTriangles + G.numTriangles) × Fin 3)
    (hs : IsThick (F.stackVertex G) (F.stackNext G) s) :
    RightHandOrder
      (id (tail (F.stackVertex G) s) - id (head (F.stackVertex G) s))
      (id (F.stackVertex G s.1 (s.2 + 2)) - id (head (F.stackVertex G) s))
      (id (F.stackVertex G (F.stackNext G s).1 ((F.stackNext G s).2 + 2)) -
        id (head (F.stackVertex G) s))
      (id (F.stackVertex G (F.stackNext G (F.stackNext G s)).1
          ((F.stackNext G (F.stackNext G s)).2 + 2)) - id (head (F.stackVertex G) s)) := by
  rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨w, rfl⟩
  · rw [stackNext_lowerSide, stackNext_lowerSide]
    exact F.stack_rightHandOrder_castAdd G ((F.isThick_lowerSide G u).1 hs)
  · rw [stackNext_upperSide, stackNext_upperSide]
    exact F.stack_rightHandOrder_natAdd G ((F.isThick_upperSide G w).1 hs)

/-- The stacked foams lie in the slab. -/
theorem stack_mem_slab : ∀ v ∈ points (F.stackVertex G), v.2 ∈ Set.Icc (0 : ℝ) 1 := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  induction t using Fin.addCases with
  | left t =>
    have h := F.height_mem t k
    simp only [stackVertex_castAdd, lowerHalf, Set.mem_Icc] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | right t =>
    have h := G.height_mem t k
    simp only [stackVertex_natAdd, upperHalf, Set.mem_Icc] at h ⊢
    constructor <;> linarith [h.1, h.2]

/-- Near the lower plane the stacked foams are the collar of the lower foam, squeezed. -/
theorem stack_lower_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    ∃ fan : Fin Γ₀.numEdges × Fin 4 → Fin (F.numTriangles + G.numTriangles),
      (∀ e j, F.stackLabel G (fan (e, j)) = Γ₀.thickness e ∧
        ∃ r, ∀ k, F.stackVertex G (fan (e, j)) (k + r) =
          collarFan (Γ₀.head e) (Γ₀.tail e) 0 ε j k) ∧
      ∀ t k, (F.stackVertex G t k).2 = 0 → t ∈ Set.range fan := by
  obtain ⟨ε, hε, fan, hfan, hfan'⟩ := F.lower_collar
  refine ⟨ε / 2, ⟨div_pos hε.1 zero_lt_two, by linarith [hε.1, hε.2]⟩,
    fun x => Fin.castAdd G.numTriangles (fan x), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨ht, r, hr⟩ := hfan e j
    refine ⟨(Fin.append_left _ _ _).trans ht, r, fun k => ?_⟩
    rw [stackVertex_castAdd]
    simp only [hr]
    have h := collarFan_map (fun x => x / 2) (fun x y => by ring) (Γ₀.head e) (Γ₀.tail e) 0 ε j k
    simp only [zero_div] at h
    exact h
  · induction t using Fin.addCases with
    | left t =>
      obtain ⟨x, rfl⟩ := hfan' t k (by simpa [stackVertex_castAdd, lowerHalf] using hk)
      exact ⟨x, rfl⟩
    | right t =>
      have h := G.height_mem t k
      simp only [stackVertex_natAdd, upperHalf, Set.mem_Icc] at h hk
      linarith [h.1]

/-- Near the upper plane the stacked foams are the collar of the upper foam, squeezed. -/
theorem stack_upper_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    ∃ fan : Fin Γ₂.numEdges × Fin 4 → Fin (F.numTriangles + G.numTriangles),
      (∀ e j, F.stackLabel G (fan (e, j)) = Γ₂.thickness e ∧
        ∃ r, ∀ k, F.stackVertex G (fan (e, j)) (k + r) =
          collarFan (Γ₂.tail e) (Γ₂.head e) 1 (1 - ε) j k) ∧
      ∀ t k, (F.stackVertex G t k).2 = 1 → t ∈ Set.range fan := by
  obtain ⟨ε, hε, fan, hfan, hfan'⟩ := G.upper_collar
  refine ⟨ε / 2, ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩,
    fun x => Fin.natAdd F.numTriangles (fan x), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨ht, r, hr⟩ := hfan e j
    refine ⟨(Fin.append_right _ _ _).trans ht, r, fun k => ?_⟩
    rw [stackVertex_natAdd]
    simp only [hr]
    have h := collarFan_map (fun x => (x + 1) / 2) (fun x y => by ring) (Γ₂.tail e) (Γ₂.head e)
      1 (1 - ε) j k
    simp only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      show ((1 : ℝ) - ε + 1) / 2 = 1 - ε / 2 by ring] at h
    exact h
  · induction t using Fin.addCases with
    | right t =>
      obtain ⟨x, rfl⟩ := hfan' t k (by
        simp only [stackVertex_natAdd, upperHalf] at hk; linarith)
      exact ⟨x, rfl⟩
    | left t =>
      have h := F.height_mem t k
      simp only [stackVertex_castAdd, lowerHalf, Set.mem_Icc] at h hk
      linarith [h.2]

/-- A boundary side of the stacked foams does not lie in the middle plane. -/
theorem stack_boundary_mem_planes (s : Fin (F.numTriangles + G.numTriangles) × Fin 3)
    (hs : IsBoundary (F.stackVertex G) s) :
    ((tail (F.stackVertex G) s).2 = 0 ∧ (head (F.stackVertex G) s).2 = 0) ∨
      ((tail (F.stackVertex G) s).2 = 1 ∧ (head (F.stackVertex G) s).2 = 1) := by
  classical
  obtain ⟨t, k⟩ := s
  -- a side in the middle plane has a partner in the other foam
  have hno : ∀ s', edge (F.stackVertex G) s' = edge (F.stackVertex G) (t, k) → s' = (t, k) := by
    intro s' h'
    refine Finset.card_le_one.1 (le_of_eq hs) s' ?_ (t, k) ?_ <;> simp [sidesAlong, h']
  induction t using Fin.addCases with
  | left t =>
    have hb : IsBoundary F.vertex (t, k) := by
      refine Finset.card_eq_one.2 ⟨(t, k), Finset.eq_singleton_iff_unique_mem.2
        ⟨by simp [sidesAlong], fun x hx => ?_⟩⟩
      have h' := hno (Fin.castAdd G.numTriangles x.1, x.2) (by
        have hx' : edge F.vertex x = edge F.vertex (t, k) := (Finset.mem_filter.1 hx).2
        simp only [edge, tail, head, stackVertex_castAdd] at hx' ⊢
        rcases Sym2.eq_iff.1 hx' with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, Sym2.eq_swap])
      simp only [Prod.mk.injEq, Fin.castAdd_inj] at h'
      exact Prod.ext h'.1 h'.2
    rcases F.boundary_mem_planes (t, k) hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      simp only [tail, head, stackVertex_castAdd, lowerHalf] at h1 h2 ⊢
      rw [h1, h2]; norm_num
    · exfalso
      simp only [tail, head] at h1 h2
      rcases F.exists_segment_upper t with hn | ⟨e, he⟩
      · exact hn k h1
      obtain ⟨ε, hε, fan, hfan, -⟩ := G.lower_collar
      obtain ⟨-, r, hr⟩ := hfan e 0
      have e1 : (F.vertex t k).1 ≠ (F.vertex t (k + 1)).1 := fun h => by
        have := F.vertex_injective t (Prod.ext h (h1.trans h2.symm))
        omega
      have h' := hno (Fin.natAdd F.numTriangles (fan (e, 0)), 0 + r) (by
        have hr0 := hr 0
        have hr1 := hr 1
        simp only [edge, tail, head, stackVertex_natAdd, stackVertex_castAdd]
        rw [hr0, show 0 + r + 1 = 1 + r by omega, hr1]
        simp only [lowerHalf, upperHalf, h1, h2, (collarFan_first _ _ _ _).1,
          (collarFan_first _ _ _ _).2, zero_add]
        rcases he k h1 with a | a <;> rcases he (k + 1) h2 with b | b
        · exact absurd (a.trans b.symm) e1
        · rw [a, b, Sym2.eq_swap]
        · rw [a, b]
        · exact absurd (a.trans b.symm) e1)
      have := congrArg Fin.val (congrArg Prod.fst h')
      simp at this
      omega
  | right t =>
    have hb : IsBoundary G.vertex (t, k) := by
      refine Finset.card_eq_one.2 ⟨(t, k), Finset.eq_singleton_iff_unique_mem.2
        ⟨by simp [sidesAlong], fun x hx => ?_⟩⟩
      have h' := hno (Fin.natAdd F.numTriangles x.1, x.2) (by
        have hx' : edge G.vertex x = edge G.vertex (t, k) := (Finset.mem_filter.1 hx).2
        simp only [edge, tail, head, stackVertex_natAdd] at hx' ⊢
        rcases Sym2.eq_iff.1 hx' with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, Sym2.eq_swap])
      simp only [Prod.mk.injEq, Fin.natAdd_inj] at h'
      exact Prod.ext h'.1 h'.2
    rcases G.boundary_mem_planes (t, k) hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      simp only [tail, head] at h1 h2
      rcases G.exists_segment_lower t with hn | ⟨e, he⟩
      · exact hn k h1
      obtain ⟨ε, hε, fan, hfan, -⟩ := F.upper_collar
      obtain ⟨-, r, hr⟩ := hfan e 0
      have e1 : (G.vertex t k).1 ≠ (G.vertex t (k + 1)).1 := fun h => by
        have := G.vertex_injective t (Prod.ext h (h1.trans h2.symm))
        omega
      have h' := hno (Fin.castAdd G.numTriangles (fan (e, 0)), 0 + r) (by
        have hr0 := hr 0
        have hr1 := hr 1
        simp only [edge, tail, head, stackVertex_natAdd, stackVertex_castAdd]
        rw [hr0, show 0 + r + 1 = 1 + r by omega, hr1]
        simp only [lowerHalf, upperHalf, h1, h2, (collarFan_first _ _ _ _).1,
          (collarFan_first _ _ _ _).2, zero_add]
        rcases he k h1 with a | a <;> rcases he (k + 1) h2 with b | b
        · exact absurd (a.trans b.symm) e1
        · rw [a, b]
        · rw [a, b, Sym2.eq_swap]
        · exact absurd (a.trans b.symm) e1)
      have := congrArg Fin.val (congrArg Prod.fst h')
      simp at this
      omega
    · right
      simp only [tail, head, stackVertex_natAdd, upperHalf] at h1 h2 ⊢
      rw [h1, h2]; norm_num

end FoamBetween

end GlFoam
